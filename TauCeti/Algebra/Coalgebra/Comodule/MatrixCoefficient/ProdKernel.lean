/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Product
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap

/-!
# A common subcomodule for equal matrix coefficients

Let `M` and `N` be comodules over a coalgebra `C` that is flat over a commutative ring `R`, let
`φ` and `ψ` be functionals on `M` and `N`, and let `m : M` and `n : N`. If the matrix
coefficients `c(φ, m)` and `c(ψ, n)` are equal, then the pair `(m, n)` lies in a subcomodule `B`
of the product comodule `M × N` on which `φ ∘ fst` and `ψ ∘ snd` agree. This subcomodule is the
kernel of the matrix-coefficient morphism of the functional `φ ∘ fst - ψ ∘ snd`. The statements
do not need finiteness. A second statement adds finiteness of `B` when `R` is noetherian and `M`
and `N` are finite.

## Main results

* `TauCeti.Comodule.mem_ker_matrixCoefficientHom_coprod_neg_iff`: a pair lies in the kernel of
  the matrix-coefficient morphism of `φ ∘ fst - ψ ∘ snd` exactly when the two coefficients agree.
* `TauCeti.Comodule.apply_fst_eq_apply_snd_of_mem_ker_matrixCoefficientHom_coprod_neg`: on this
  kernel the functionals `φ ∘ fst` and `ψ ∘ snd` agree.
* `TauCeti.Comodule.exists_subcomodule_prod_of_matrixCoefficient_eq`: equal coefficients give a
  subcomodule of `M × N` that contains the pair and on which the two functionals agree.
* `TauCeti.Comodule.exists_finite_subcomodule_prod_of_matrixCoefficient_eq`: the same
  subcomodule is finite over a noetherian ring when `M` and `N` are finite.

## References

* M. Sweedler, *Hopf Algebras* (1969), Chapter 2.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories* (2015), Section 1.10.
-/

public section

namespace TauCeti.Comodule

universe u v w x

-- The product comodule on `M × N` is not a global instance, as in `Comodule.Product`.
attribute [local instance] Prod

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- A pair `(m, n)` lies in the kernel of the matrix-coefficient morphism of the functional
`φ ∘ fst - ψ ∘ snd` on the product comodule exactly when the matrix coefficients `c(φ, m)` and
`c(ψ, n)` are equal. -/
theorem mem_ker_matrixCoefficientHom_coprod_neg_iff (φ : Module.Dual R M) (ψ : Module.Dual R N)
    (m : M) (n : N) :
    (m, n) ∈ Hom.ker (matrixCoefficientHom (C := C) (φ.coprod (-ψ))) ↔
      matrixCoefficient (C := C) φ m = matrixCoefficient (C := C) ψ n := by
  have hneg : matrixCoefficient (C := C) (-ψ) n = -matrixCoefficient (C := C) ψ n := by
    rw [← neg_one_smul R ψ, matrixCoefficient_smul_functional, neg_one_smul]
  rw [Hom.mem_ker, matrixCoefficientHom_apply, matrixCoefficient_prod]
  simp [hneg, add_neg_eq_zero]

/-- On the kernel of the matrix-coefficient morphism of `φ ∘ fst - ψ ∘ snd`, the functionals
`φ ∘ fst` and `ψ ∘ snd` agree, because the counit of `c(ξ, z)` is `ξ z`. -/
theorem apply_fst_eq_apply_snd_of_mem_ker_matrixCoefficientHom_coprod_neg
    (φ : Module.Dual R M) (ψ : Module.Dual R N) {z : M × N}
    (hz : z ∈ Hom.ker (matrixCoefficientHom (C := C) (φ.coprod (-ψ)))) : φ z.1 = ψ z.2 := by
  have h := congrArg (Coalgebra.counit (R := R) (A := C)) (Hom.mem_ker.mp hz)
  rw [matrixCoefficientHom_apply, counit_matrixCoefficient, map_zero] at h
  simpa [add_neg_eq_zero] using h

/-- If two vectors have equal matrix coefficients, then the pair of the vectors lies in a
subcomodule of the product comodule on which the two functionals agree. -/
theorem exists_subcomodule_prod_of_matrixCoefficient_eq (φ : Module.Dual R M)
    (ψ : Module.Dual R N) {m : M} {n : N}
    (h : matrixCoefficient (C := C) φ m = matrixCoefficient (C := C) ψ n) :
    ∃ B : Subcomodule R C (M × N), (m, n) ∈ B ∧ ∀ z ∈ B, φ z.1 = ψ z.2 :=
  ⟨Hom.ker (matrixCoefficientHom (C := C) (φ.coprod (-ψ))),
    (mem_ker_matrixCoefficientHom_coprod_neg_iff φ ψ m n).2 h,
    fun _ hz => apply_fst_eq_apply_snd_of_mem_ker_matrixCoefficientHom_coprod_neg φ ψ hz⟩

/-- Over a noetherian ring and for finite `M` and `N`, the subcomodule of
`exists_subcomodule_prod_of_matrixCoefficient_eq` is finite. -/
theorem exists_finite_subcomodule_prod_of_matrixCoefficient_eq [IsNoetherianRing R]
    [Module.Finite R M] [Module.Finite R N] (φ : Module.Dual R M) (ψ : Module.Dual R N)
    {m : M} {n : N} (h : matrixCoefficient (C := C) φ m = matrixCoefficient (C := C) ψ n) :
    ∃ B : Subcomodule R C (M × N), Module.Finite R B.toSubmodule ∧ (m, n) ∈ B ∧
      ∀ z ∈ B, φ z.1 = ψ z.2 :=
  -- The noetherian instance asks for a group, and a module over a ring is one.
  have : IsNoetherian R (M × N) :=
    letI := Module.addCommMonoidToAddCommGroup R (M := M × N)
    isNoetherian_of_isNoetherianRing_of_finite R (M × N)
  ⟨Hom.ker (matrixCoefficientHom (C := C) (φ.coprod (-ψ))), Hom.ker_finite _,
    (mem_ker_matrixCoefficientHom_coprod_neg_iff φ ψ m n).2 h,
    fun _ hz => apply_fst_eq_apply_snd_of_mem_ker_matrixCoefficientHom_coprod_neg φ ψ hz⟩

end TauCeti.Comodule
