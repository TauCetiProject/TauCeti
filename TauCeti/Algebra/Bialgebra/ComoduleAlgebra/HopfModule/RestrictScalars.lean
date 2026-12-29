/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Free.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.BaseChange

/-!
# Comodules over a scalar extension as relative Hopf modules

Let `H` be a bialgebra over `R` and let `A` be a commutative `R`-algebra. A comodule `M` over
`A ⊗[R] H` is a comodule over `H` by restriction of scalars
(`TauCeti.Comodule.restrictScalars`), and its coaction is `A`-linear. So `M` is a relative Hopf
module for the trivial coaction on `A`. Geometrically, a representation over `A` of the group
`G = Spec H` is a `G`-equivariant module on `Spec A`, on which `G` acts trivially.

The results on relative Hopf modules then apply to representations over `A`. If `H` is projective
over `R` and `M` is finitely generated over `A`, then `M` is a quotient of the scalar extension of a
representation over `R` that is finitely generated. For this it is enough that `H` is flat over `R`
and that each element of `M` lies in a subcomodule that is finitely generated over `R`.

## Main results

* `TauCeti.Comodule.isRelativeHopfModule_restrictScalars_of_coact_eq`: a comodule over `A ⊗[R] H`
  is a relative Hopf module over `A` with the trivial coaction.
* `TauCeti.Comodule.exists_finite_subcomodule_surjective_baseChange`: a finite comodule over
  `A ⊗[R] H` is a quotient of the scalar extension of a finite comodule over `H`, for `H` projective
  over `R`. The version with the suffix `_of_exists_mem` is for a flat `H` and a comodule in which
  each element lies in a subcomodule that is finitely generated over `R`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2, for the change of base ring and the
  local finiteness of representations.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R A H M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Semiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M] [Comodule A (A ⊗[R] H) M]

/-- **Comodules over a scalar extension are relative Hopf modules.** If the coaction of `H` on `A`
is trivial, a comodule over `A ⊗[R] H` is a relative Hopf module over `A` for the coaction of `H`
which is obtained by restriction of scalars. -/
theorem isRelativeHopfModule_restrictScalars_of_coact_eq [ComoduleAlgebra R H A]
    (hA : ∀ a : A, coact (R := R) (C := H) a = a ⊗ₜ 1) :
    letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
    IsRelativeHopfModule R H A M := by
  let := restrictScalars (R := R) (A := A) (C := H) (M := M)
  refine ⟨fun a m ↦ ?_⟩
  rw [restrictScalars_coact, restrictScalarsCoact_smul,
    tensorCoact_tmul_of_coact_eq_tmul_one (hA a), restrictScalars_coact]
  induction restrictScalarsCoact (R := R) (A := A) (C := H) m with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul v c => simp [TensorProduct.smul_tmul']

/-- **Finite comodules are quotients of scalar extensions.** Let `H` be flat over `R`. Let `M` be a
comodule over `A ⊗[R] H` that is finitely generated over `A`, such that every element of `M` lies in
a subcomodule of the restriction of `M` to `R` that is finitely generated over `R`. Then this
restriction has a subcomodule `V`, finitely generated over `R`, for which `a ⊗ v ↦ a • v` is a
surjection of `A ⊗[R] H`-comodules from the scalar extension of `V` onto `M`. -/
theorem exists_finite_subcomodule_surjective_baseChange_of_exists_mem [Module.Flat R H]
    [Module.Finite A M]
    (hM : letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
      ∀ m : M, ∃ V : Subcomodule R H M, Module.Finite R V.toSubmodule ∧ m ∈ V) :
    letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
    ∃ V : Subcomodule R H M, Module.Finite R V.toSubmodule ∧
      letI := baseChange (R := R) (H := H) (M := V) A
      ∃ p : Hom A (A ⊗[R] H) (A ⊗[R] V) M, Function.Surjective p ∧
        ∀ (a : A) (v : V), p (a ⊗ₜ v) = a • (v : M) := by
  let := restrictScalars (R := R) (A := A) (C := H) (M := M)
  let := ComoduleAlgebra.trivial (R := R) (H := H) (A := A)
  have hA := ComoduleAlgebra.trivial_coact_apply (R := R) (H := H) (A := A)
  have := isRelativeHopfModule_restrictScalars_of_coact_eq (M := M) hA
  obtain ⟨V, hV, hsurj⟩ :=
    IsRelativeHopfModule.exists_finite_subcomodule_surjective_freeHomEquiv_of_exists_mem
      (A := A) hM
  let := baseChange (R := R) (H := H) (M := V) A
  let f := IsRelativeHopfModule.freeHomEquiv A (Subcomodule.subtype V)
  refine ⟨V, hV, .ofRestrictScalars f.val fun x ↦ ?_, fun m ↦ ?_, fun a v ↦ ?_⟩
  · rw [← tensorCoact_eq_restrictScalarsCoact_baseChange hA, ← restrictScalars_coact]
    exact IsRelativeHopfModule.isHopfModuleHom_iff.mp f.property x
  · simpa only [Hom.ofRestrictScalars_apply] using hsurj m
  · simp [f]

variable (R M) in
/-- Let `H` be projective over `R`, and let `M` be a comodule over `A ⊗[R] H` that is finitely
generated over `A`. Then the restriction of `M` to `R` has a subcomodule `V`, finitely generated
over `R`, for which `a ⊗ v ↦ a • v` is a surjection of `A ⊗[R] H`-comodules from the scalar
extension of `V` onto `M`. -/
theorem exists_finite_subcomodule_surjective_baseChange [Module.Projective R H]
    [Module.Finite A M] :
    letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
    ∃ V : Subcomodule R H M, Module.Finite R V.toSubmodule ∧
      letI := baseChange (R := R) (H := H) (M := V) A
      ∃ p : Hom A (A ⊗[R] H) (A ⊗[R] V) M, Function.Surjective p ∧
        ∀ (a : A) (v : V), p (a ⊗ₜ v) = a • (v : M) :=
  letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
  exists_finite_subcomodule_surjective_baseChange_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem

end TauCeti.Comodule
