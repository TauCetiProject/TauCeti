/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.Trace.BaseChange
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Twisted characters of comodules

Let `M` be a comodule over `H`, and let `F` be a linear endomorphism of `M`. If `H` is a commutative
Hopf algebra, then `M` is a representation of the affine group `G = Spec H`. The *twisted character*
of `F` is the regular function `tr(u F | H ⊗ M)` on `G`, where `u` is the universal point of `G`. If
`H ⊗ M` is free over `H`, for example if `M` is free, then its value at a point `g` is `tr(g F)`.
For `F = 1` it is the character of `M` (`TauCeti.Comodule.twistedCharacter_one`). For example, if
`M` is a free module with an action of `G ⋊ W` and `F` is the action of `w`, then the twisted
character is the restriction of the character of `M` to the component `G × {w}`.

The trace is zero by convention on a module without a finite basis. So the results need no
finiteness assumption.

If `M` is free of finite rank over `k`, then the *twisted characteristic polynomial* of `F` is the
characteristic polynomial of `u F` on `H ⊗ M`. Its specialization at a point `g` is the
characteristic polynomial of `g F`.

## Main definitions

* `TauCeti.Comodule.twistedCharacter`: the trace of `F` composed with the action of the
  universal point, linear in `F`.
* `TauCeti.Comodule.twistedCharpoly`: the characteristic polynomial of `F` composed with the action
  of the universal point.

## Main results

* `AlgHom.apply_twistedCharacter`: if `H ⊗ M` is free over `H`, then the value at a point `g` is
  `tr(g F)`.
* `Module.Basis.twistedCharacter_eq_trace_coefficientMatrix_mul`: the formula in a basis.
* `CoalgHom.twistedCharacter_corestrict`: compatibility with coalgebra morphisms, if `M` is free
  over `k`.
* `TauCeti.Comodule.map_twistedCharpoly`: the specialization of the twisted characteristic
  polynomial at a point.
* `TauCeti.Comodule.aeval_endOfPoint_comp_eq_zero_iff`: a polynomial annihilates `g F` exactly when
  it does so after an injective change of coefficients.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
-/

public section

open Module TensorProduct

namespace TauCeti.Comodule

noncomputable section

variable (k H M : Type*) [CommSemiring k] [CommSemiring H] [Algebra k H] [Coalgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- The **twisted character** of a linear endomorphism `F` of a comodule `M` over `H`: the trace of
the composite of `F` with the action of the universal point. If `H ⊗ M` is free over `H`, then its
value at a point `g` is the trace of `g ∘ F` (`AlgHom.apply_twistedCharacter`). -/
def twistedCharacter : End k M →ₗ[k] H :=
  (LinearMap.trace H (H ⊗[k] M)).restrictScalars k ∘ₗ
    (LinearMap.mulLeft k (endOfPoint M (AlgHom.id k H))) ∘ₗ
      (LinearMap.baseChangeHom k H M M)

variable {k H M}

theorem _root_.Module.End.twistedCharacter_apply (F : End k M) : twistedCharacter k H M F =
    LinearMap.trace H (H ⊗[k] M) (endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H) :=
  (rfl)

/-- In a finite basis, the twisted character of `F` is the trace of the product of the coefficient
matrix with the matrix of `F`. -/
theorem _root_.Module.Basis.twistedCharacter_eq_trace_coefficientMatrix_mul {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι k M) (F : End k M) :
    twistedCharacter k H M F =
      (coefficientMatrix (C := H) b * (LinearMap.toMatrix b b F).map (algebraMap k H)).trace := by
  rw [End.twistedCharacter_apply, LinearMap.trace_eq_matrix_trace H (b.baseChange H),
    LinearMap.toMatrix_comp _ (b.baseChange H), toMatrix_endOfPoint, AlgHom.coe_id, Matrix.map_id,
    Basis.toMatrix_baseChange_baseChange]

/-- **The twisted character computes traces.** Its value at a point `g` is the trace of `g ∘ F` on
the scalar extension. It is enough that `H ⊗ M` is free over `H`, which holds if `M` is free
over `k`. -/
@[simp]
theorem _root_.AlgHom.apply_twistedCharacter [Module.Free H (H ⊗[k] M)] {A : Type*}
    [CommSemiring A] [Algebra k A] (g : H →ₐ[k] A) (F : End k M) :
    g (twistedCharacter k H M F) =
      LinearMap.trace A (A ⊗[k] M) (endOfPoint M g ∘ₗ F.baseChange A) := by
  -- Make `A` an `H`-algebra through `g`.
  let _ : Algebra H A := g.toRingHom.toAlgebra
  have : IsScalarTower k H A := .of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have hg : (IsScalarTower.toAlgHom k H A).comp (AlgHom.id k H) = g :=
    AlgHom.ext g.algebraMap_toAlgebra_apply
  let e := AlgebraTensorModule.cancelBaseChange k H A A M
  -- The endomorphism of `A ⊗ M` is the scalar extension of the one of `H ⊗ M`.
  have he : endOfPoint M g ∘ₗ F.baseChange A =
      e.conj ((endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H).baseChange A) := by
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_baseChange]
    refine LinearMap.ext fun z ↦ ?_
    simp [e, LinearEquiv.conj_apply, cancelBaseChange_baseChange_endOfPoint, hg]
  rw [he, LinearMap.trace_linearEquiv_conj, LinearMap.trace_baseChange_of_free,
    End.twistedCharacter_apply, g.algebraMap_toAlgebra_apply]

/-- The twisted characters of a comodule vanish if its scalar extension to `H` is not free. -/
theorem twistedCharacter_eq_zero_of_not_free (h : ¬ Module.Free H (H ⊗[k] M)) (F : End k M) :
    twistedCharacter k H M F = 0 := by
  rw [End.twistedCharacter_apply, TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis
    fun ⟨_, ⟨b⟩⟩ ↦ h (.of_basis b), LinearMap.zero_apply]

/-- If `M` is free over `k`, then corestricting the comodule `M` along a coalgebra morphism maps its
twisted characters along that morphism. -/
theorem _root_.CoalgHom.twistedCharacter_corestrict [Module.Free k M] {H' : Type*}
    [CommSemiring H'] [Algebra k H'] [Coalgebra k H'] (φ : H →ₗc[k] H') (F : End k M) :
    letI : Comodule k H' M := Corestrict φ
    twistedCharacter k H' M F = φ (twistedCharacter k H M F) := by
  classical
  let _ : Comodule k H' M := Corestrict φ
  by_cases hfin : Module.Finite k M
  · let b := Free.chooseBasis k M
    rw [b.twistedCharacter_eq_trace_coefficientMatrix_mul,
      b.twistedCharacter_eq_trace_coefficientMatrix_mul, coefficientMatrix_corestrict,
      AddMonoidHom.map_trace]
    simpa using congrArg Matrix.trace
      (Matrix.map_map_algebraMap_mul_mul_map_algebraMap φ (1 : Matrix _ _ k)
        (coefficientMatrix (C := H) b) (LinearMap.toMatrix b b F)).symm
  · simp only [End.twistedCharacter_apply,
      LinearMap.trace_tensorProduct_eq_zero_of_not_finite _ hfin, LinearMap.zero_apply, map_zero]

end

section Charpoly

open Polynomial

variable (k H M : Type*) [CommSemiring k] [CommRing H] [Algebra k H] [Coalgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M] [Module.Free k M] [Module.Finite k M]

/-- The **twisted characteristic polynomial** of a linear endomorphism `F` of a comodule `M` that is
free of finite rank: the characteristic polynomial of the composite of `F` with the action of the
universal point. Its specialization at a point `g` is the characteristic polynomial of `g ∘ F`
(`TauCeti.Comodule.map_twistedCharpoly`). -/
noncomputable def twistedCharpoly (F : End k M) : H[X] :=
  (endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H).charpoly

variable {k H M}

theorem _root_.Module.End.twistedCharpoly_def (F : End k M) : twistedCharpoly k H M F =
    (endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H).charpoly :=
  (rfl)

theorem _root_.Module.End.monic_twistedCharpoly (F : End k M) : (twistedCharpoly k H M F).Monic :=
  LinearMap.charpoly_monic _

/-- The twisted characteristic polynomial specializes at a point `g` to the characteristic
polynomial of `g ∘ F` on the scalar extension. -/
theorem map_twistedCharpoly {A : Type*} [CommRing A] [Algebra k A] (g : H →ₐ[k] A) (F : End k M) :
    (twistedCharpoly k H M F).map (g : H →+* A) =
      (endOfPoint M g ∘ₗ F.baseChange A).charpoly := by
  classical
  let b := Module.Free.chooseBasis k M
  rw [End.twistedCharpoly_def, ← LinearMap.charpoly_toMatrix _ (b.baseChange H),
    ← LinearMap.charpoly_toMatrix _ (b.baseChange A), ← Matrix.charpoly_map,
    LinearMap.toMatrix_comp _ (b.baseChange H), LinearMap.toMatrix_comp _ (b.baseChange A),
    toMatrix_endOfPoint, toMatrix_endOfPoint, Basis.toMatrix_baseChange_baseChange,
    Basis.toMatrix_baseChange_baseChange, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
  congr 3
  ext i
  simp

/-- The values of the coefficients of the twisted characteristic polynomial at a point `g` are the
coefficients of the characteristic polynomial of `g ∘ F`. -/
@[simp]
theorem _root_.AlgHom.apply_coeff_twistedCharpoly {A : Type*} [CommRing A] [Algebra k A]
    (g : H →ₐ[k] A) (F : End k M) (n : ℕ) : g ((twistedCharpoly k H M F).coeff n) =
      (endOfPoint M g ∘ₗ F.baseChange A).charpoly.coeff n := by
  rw [← map_twistedCharpoly, coeff_map, AlgHom.coe_toRingHom]

end Charpoly

section Aeval

open Polynomial

variable {k H M B C : Type*} [CommSemiring k] [CommSemiring H] [Algebra k H] [Coalgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M]
  [CommSemiring B] [Algebra k B] [CommSemiring C] [Algebra k C]

/-- A change of coefficients `f : B → C` takes the value of a polynomial over `k` at `g ∘ F`, on the
scalar extension of `M` to `B`, to its value at `f(g) ∘ F` on the scalar extension to `C`. -/
theorem rTensor_aeval_endOfPoint_comp (F : End k M) (g : H →ₐ[k] B) (f : B →ₐ[k] C) (m : k[X])
    (x : B ⊗[k] M) : f.toLinearMap.rTensor M (aeval (endOfPoint M g ∘ₗ F.baseChange B) m x) =
      aeval (endOfPoint M (f.comp g) ∘ₗ F.baseChange C) m (f.toLinearMap.rTensor M x) := by
  have h (x : B ⊗[k] M) : f.toLinearMap.rTensor M ((endOfPoint M g ∘ₗ F.baseChange B) x) =
      (endOfPoint M (f.comp g) ∘ₗ F.baseChange C) (f.toLinearMap.rTensor M x) := by
    refine (LinearMap.congr_fun (rTensor_comp_endOfPoint M f g) (F.baseChange B x)).trans ?_
    refine congrArg (endOfPoint M (f.comp g)) ?_
    exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor ..).trans
      (LinearMap.lTensor_comp_rTensor ..).symm) x
  induction m using Polynomial.induction_on' generalizing x with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, map_smul]
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, h]

/-- If a polynomial over `k` annihilates `g ∘ F` on the scalar extension of `M` to `B`, then it also
does so after a change of coefficients `B → C`. -/
theorem aeval_endOfPoint_comp_eq_zero {F : End k M} {g : H →ₐ[k] B} {m : k[X]}
    (h : aeval (endOfPoint M g ∘ₗ F.baseChange B) m = 0) (f : B →ₐ[k] C) :
    aeval (endOfPoint M (f.comp g) ∘ₗ F.baseChange C) m = 0 := by
  refine AlgebraTensorModule.curry_injective (LinearMap.ext_ring (LinearMap.ext fun v ↦ ?_))
  simpa [h] using (rTensor_aeval_endOfPoint_comp F g f m (1 ⊗ₜ v)).symm

/-- If `M` is flat, then a polynomial over `k` annihilates `g ∘ F` exactly when it does so after an
injective change of coefficients. -/
theorem aeval_endOfPoint_comp_eq_zero_iff [Module.Flat k M] {F : End k M} {g : H →ₐ[k] B}
    {m : k[X]} {f : B →ₐ[k] C} (hf : Function.Injective f) :
    aeval (endOfPoint M (f.comp g) ∘ₗ F.baseChange C) m = 0 ↔
      aeval (endOfPoint M g ∘ₗ F.baseChange B) m = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ ?_, fun h ↦ aeval_endOfPoint_comp_eq_zero h f⟩
  refine Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf ?_
  rw [rTensor_aeval_endOfPoint_comp, h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end Aeval

end TauCeti.Comodule
