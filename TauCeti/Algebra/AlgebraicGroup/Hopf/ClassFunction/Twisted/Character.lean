/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Character
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.LinearAlgebra.Trace.BaseChange
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Twisted characters of representations

Let `M` be a representation of an affine group `G = Spec H` over `k`, given by a comodule that is
finite free as a `k`-module, and let `F` be a linear endomorphism of `M`. The *twisted character* of
`F` is the regular function `g ↦ tr(g F | M)`. Let `σ` be an endomorphism of `G`. If
`F g = σ(g) F` on `M` for all points `g`, then the twisted character is a twisted class function for
`σ`. For example, if `M` is a representation of `G ⋊ W` and `F` is the action of `w`, then the
twisted character is the restriction of the character of `M` to the component `G × {w}`.

For a diagonalizable group `D(X)` the coefficient of the twisted character at a character `x` is the
trace of `p_x ∘ F`, where `p_x` is the projection to the weight space of `x`.

The trace is zero by convention on a module without a finite basis. So the results on values,
coefficients and invariance need no finiteness assumption.

## Main definitions

* `TauCeti.Comodule.twistedCharacter`: the function `g ↦ tr(g F | M)`, linear in `F`.

## Main results

* `TauCeti.Comodule.apply_twistedCharacter`: the values at points.
* `TauCeti.Comodule.twistedCharacter_eq_trace_coefficientMatrix_mul`: the formula in a basis.
* `TauCeti.Comodule.twistedCharacter_corestrict`: compatibility with coalgebra morphisms.
* `TauCeti.Comodule.twistedCharacter_mem_twistedClassFunctions`: twisted characters are twisted
  class functions.
* `TauCeti.Comodule.coeff_twistedCharacter`: the coefficients for a diagonalizable group.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
-/

public section

open Module TensorProduct WithConv

namespace TauCeti

namespace Comodule

noncomputable section

section Coalgebra

variable (k H M : Type*) [CommSemiring k] [CommSemiring H] [Algebra k H] [Coalgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- The **twisted character** of a linear endomorphism `F` of a comodule `M` over `H`: the trace of
the composite of `F` with the action of the universal point. For `M` free over `k` its value at a
point `g` is the trace of `g ∘ F` (`TauCeti.Comodule.apply_twistedCharacter`). -/
def twistedCharacter : End k M →ₗ[k] H :=
  (LinearMap.trace H (H ⊗[k] M)).restrictScalars k ∘ₗ
    (LinearMap.mulLeft k (endOfPoint M (AlgHom.id k H))) ∘ₗ
      (LinearMap.baseChangeHom k H M M)

variable {k H M}

theorem twistedCharacter_apply (F : End k M) : twistedCharacter k H M F =
    LinearMap.trace H (H ⊗[k] M) (endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H) :=
  (rfl)

/-- The twisted character of the identity is the character. -/
@[simp]
theorem twistedCharacter_one : twistedCharacter k H M 1 = character k H M := by
  rw [twistedCharacter_apply, LinearMap.baseChange_one, Module.End.one_eq_id, LinearMap.comp_id,
    character_def]

/-- In a finite basis, the twisted character of `F` is the trace of the product of the coefficient
matrix with the matrix of `F`. -/
theorem twistedCharacter_eq_trace_coefficientMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k M) (F : End k M) :
    twistedCharacter k H M F =
      (coefficientMatrix (C := H) b * (LinearMap.toMatrix b b F).map (algebraMap k H)).trace := by
  rw [twistedCharacter_apply, LinearMap.trace_eq_matrix_trace H (b.baseChange H),
    LinearMap.toMatrix_comp _ (b.baseChange H), toMatrix_endOfPoint, AlgHom.coe_id, Matrix.map_id]
  congr 2
  ext i j
  simp [LinearMap.toMatrix_apply, Algebra.algebraMap_eq_smul_one]

/-- **The twisted character computes traces.** Its value at a point `g` is the trace of `g ∘ F` on
the scalar extension. It is enough that `H ⊗ M` is free over `H`, which holds if `M` is free
over `k`. -/
@[simp]
theorem apply_twistedCharacter [Module.Free H (H ⊗[k] M)] {A : Type*} [CommSemiring A] [Algebra k A]
    (g : H →ₐ[k] A) (F : End k M) :
    g (twistedCharacter k H M F) =
      LinearMap.trace A (A ⊗[k] M) (endOfPoint M g ∘ₗ F.baseChange A) := by
  -- Make `A` an `H`-algebra through `g`. Then `algebraMap H A` is `g` by definition.
  let _ : Algebra H A := g.toRingHom.toAlgebra
  have : IsScalarTower k H A := .of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have hg : (IsScalarTower.toAlgHom k H A).comp (AlgHom.id k H) = g := AlgHom.ext fun _ ↦ rfl
  let e := AlgebraTensorModule.cancelBaseChange k H A A M
  have hF (y : H ⊗[k] M) : F.baseChange A (e (1 ⊗ₜ y)) = e (1 ⊗ₜ F.baseChange H y) := by
    induction y with
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul h m => simp [e]
  -- The endomorphism of `A ⊗ M` is the scalar extension of the one of `H ⊗ M`.
  have he : endOfPoint M g ∘ₗ F.baseChange A =
      e.conj ((endOfPoint M (AlgHom.id k H) ∘ₗ F.baseChange H).baseChange A) := by
    rw [LinearEquiv.conj_apply, LinearEquiv.eq_comp_toLinearMap_symm]
    refine AlgebraTensorModule.ext fun a y ↦ ?_
    have h := cancelBaseChange_baseChange_endOfPoint (A' := A) (AlgHom.id k H)
      (1 ⊗ₜ[H] F.baseChange H y)
    rw [hg, LinearMap.baseChange_tmul] at h
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    exact congrArg (a • ·) ((congrArg (endOfPoint M g) (hF y)).trans h.symm)
  rw [he, LinearMap.trace_linearEquiv_conj, LinearMap.trace_baseChange_of_free,
    twistedCharacter_apply]
  rfl

/-- The twisted characters of a comodule vanish if its scalar extension to `H` is not free. -/
theorem twistedCharacter_eq_zero_of_not_free (h : ¬ Module.Free H (H ⊗[k] M)) (F : End k M) :
    twistedCharacter k H M F = 0 := by
  rw [twistedCharacter_apply, TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis
    fun ⟨_, ⟨b⟩⟩ ↦ h (.of_basis b), LinearMap.zero_apply]

/-- Corestricting a comodule along a coalgebra morphism maps its twisted characters along that
morphism. -/
theorem twistedCharacter_corestrict [Module.Free k M] {H' : Type*} [CommSemiring H'] [Algebra k H']
    [Coalgebra k H'] (φ : H →ₗc[k] H') (F : End k M) :
    letI : Comodule k H' M := Corestrict φ
    twistedCharacter k H' M F = φ (twistedCharacter k H M F) := by
  classical
  let _ : Comodule k H' M := Corestrict φ
  by_cases hfin : Module.Finite k M
  · let b := Free.chooseBasis k M
    rw [twistedCharacter_eq_trace_coefficientMatrix_mul b,
      twistedCharacter_eq_trace_coefficientMatrix_mul b, coefficientMatrix_corestrict]
    simp [Matrix.trace, Matrix.mul_apply, Algebra.algebraMap_eq_smul_one]
  · simp only [twistedCharacter_apply,
      LinearMap.trace_tensorProduct_eq_zero_of_not_finite _ hfin, LinearMap.zero_apply, map_zero]

end Coalgebra

section HopfAlgebra

variable {k H M : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M] {σ : H →ₐc[k] H} {F : End k M}

/-- If `F` is a morphism from `M` to its twist by `σ`, then `F g = σ(g) F` for all points `g`. -/
theorem baseChange_comp_endOfPoint_of_twist
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := M) =
      corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F)
    {A : Type*} [CommSemiring A] [Algebra k A] (g : WithConv (H →ₐ[k] A)) :
    F.baseChange A ∘ₗ endOfPoint M g.ofConv =
      endOfPoint M (BialgHom.mapDomain σ g).ofConv ∘ₗ F.baseChange A := by
  have h := @baseChange_comp_endOfPoint k H M A _ _ _ _ _ _ _ _ _ M _ _ (Corestrict σ.toCoalgHom)
    (@Hom.mk k H M M _ _ _ _ _ _ _ _ _ (Corestrict σ.toCoalgHom) F hF) g.ofConv
  rw [endOfPoint_corestrict] at h
  rwa [BialgHom.mapDomain_apply, ofConv_toConv]

/-- **Twisted characters are twisted class functions.** Let `F` be a morphism from `M` to its twist
by `σ`, that is `F g = σ(g) F` for all points `g`. Then `g ↦ tr(g F | M)` is a twisted class
function for `σ`. -/
theorem twistedCharacter_mem_twistedClassFunctions
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := M) =
      corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F) :
    twistedCharacter k H M F ∈ HopfAlgebra.twistedClassFunctions σ := by
  by_cases hfree : Module.Free H (H ⊗[k] M)
  swap
  · rw [twistedCharacter_eq_zero_of_not_free hfree]
    exact zero_mem _
  rw [HopfAlgebra.mem_twistedClassFunctions_iff_forall]
  intro A _ _ g x
  rw [apply_twistedCharacter, apply_twistedCharacter, endOfPoint_convMul, LinearMap.comp_assoc,
    ← map_inv, ← baseChange_comp_endOfPoint_of_twist hF, endOfPoint_convMul, ← LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, Module.End.mul_eq_comp,
    LinearMap.comp_assoc, ← LinearMap.comp_assoc, endOfPoint_inv_comp, LinearMap.id_comp]

end HopfAlgebra

section MonoidAlgebra

variable {k X M : Type*} [CommSemiring k] [CommGroup X] [AddCommMonoid M] [Module k M]
  [Comodule k (MonoidAlgebra k X) M]

/-- For a diagonalizable group, the coefficient of the twisted character of `F` at a character `x`
is the trace of `F` followed by the projection to the weight space of `x`. -/
theorem coeff_twistedCharacter (F : End k M) (x : X) :
    (twistedCharacter k (MonoidAlgebra k X) M F).coeff x =
      LinearMap.trace k M (weightProj k X M x ∘ₗ F) := by
  classical
  by_cases hfree : Module.Free k M
  swap
  · -- Both traces vanish: a basis of `k[X] ⊗ M` gives a basis of `M` by the counit.
    have h : ¬ Module.Free (MonoidAlgebra k X) (MonoidAlgebra k X ⊗[k] M) := fun _ ↦ hfree <| by
      let ε := Bialgebra.counitAlgHom k (MonoidAlgebra k X)
      let _ : Algebra (MonoidAlgebra k X) k := ε.toRingHom.toAlgebra
      have : IsScalarTower k (MonoidAlgebra k X) k := .of_algebraMap_eq fun r ↦ (ε.commutes r).symm
      exact .of_equiv ((AlgebraTensorModule.cancelBaseChange k (MonoidAlgebra k X) k k M).trans
        (TensorProduct.lid k M))
    rw [twistedCharacter_eq_zero_of_not_free h, TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis
      fun ⟨_, ⟨b⟩⟩ ↦ hfree (.of_basis b)]
    simp
  by_cases hfin : Module.Finite k M
  swap
  · rw [twistedCharacter_apply, LinearMap.trace_tensorProduct_eq_zero_of_not_finite _ hfin,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin]
    simp
  let b := Free.chooseBasis k M
  have hb : LinearMap.toMatrix b b (weightProj k X M x) =
      (coefficientMatrix (C := MonoidAlgebra k X) b).map (·.coeff x) := by
    ext i j
    rw [LinearMap.toMatrix_apply, weightProj_apply, coact_basis_eq_sum_coefficientMatrix]
    simp [Finsupp.single_apply]
  rw [twistedCharacter_eq_trace_coefficientMatrix_mul b, LinearMap.trace_eq_matrix_trace k b,
    LinearMap.toMatrix_comp b b b, hb]
  simp [Matrix.trace, Matrix.mul_apply, MonoidAlgebra.coeff_sum]

end MonoidAlgebra

end

end Comodule

end TauCeti
