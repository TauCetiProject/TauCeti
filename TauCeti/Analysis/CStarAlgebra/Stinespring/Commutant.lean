/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Stinespring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Lifting the commutant to the Stinespring dilation

Let `φ : A →CP (H →L[ℂ] H)` be a completely positive map on a possibly nonunital C⋆-algebra, with
minimal Stinespring dilation `π = φ.stinespringHom` on `K = φ.Stinespring` and
`V = φ.stinespringOp : H →L[ℂ] K`. Every operator `T` on `H` commuting with the range of `φ` lifts
to the operator `[a ⊗ ξ] ↦ [a ⊗ T ξ]` on `K`, of norm at most `‖T‖`, which commutes with `π(A)` and
is intertwined with `T` by `V`. A star homomorphism `ρ : B → B(H)` whose range commutes with the
range of `φ` therefore lifts to a star homomorphism `CompletelyPositiveMap.stinespringCommutantHom`
from `B` into the commutant of `π(A)`.

**The norm bound.** Since `φ` preserves adjoints, `T†` also commutes with the range of `φ`, and
`⟪a ⊗ T ξ, b ⊗ η⟫ = ⟪a ⊗ ξ, b ⊗ T† η⟫` for the Stinespring semi-inner product. The positive operator
`‖T‖ ^ 2 - T† T` has a square root `S` commuting with the range of `φ`, and then
`‖(1 ⊗ T) x‖ ^ 2 + ‖(1 ⊗ S) x‖ ^ 2 = ‖T‖ ^ 2 * ‖x‖ ^ 2`.

## Main declarations

* `CompletelyPositiveMap.norm_toPreStinespring_lTensor_le`: the bound `‖(1 ⊗ T) x‖ ≤ ‖T‖ * ‖x‖`.
* `CompletelyPositiveMap.stinespringCommutantHom`: the lift of a representation commuting with `φ`.
* `CompletelyPositiveMap.commute_stinespringHom_stinespringCommutantHom`: the lift commutes with
  the Stinespring representation.
* `CompletelyPositiveMap.stinespringCommutantHom_comp_stinespringOp`: the lift is intertwined with
  the original representation by `φ.stinespringOp`.

## References

* W. B. Arveson, *Subalgebras of C⋆-algebras*, Acta Math. 123 (1969), 141–224, §1.3.
-/

public section

universe u v

open Filter Topology TensorProduct
open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace CompletelyPositiveMap

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : A →CP (H →L[ℂ] H))

/-- An operator commuting with the range of `φ` has an adjoint commuting with the range of `φ`. -/
theorem commute_adjoint_of_forall_commute {T : H →L[ℂ] H} (hT : ∀ a, Commute (φ a) T) (a : A) :
    Commute (φ a) T.adjoint := by
  have h := (hT (star a)).star_star
  rwa [← φ.map_star, star_star, ContinuousLinearMap.star_eq_adjoint] at h

/-- For `T` commuting with the range of `φ`, the adjoint of `1 ⊗ T` for the Stinespring semi-inner
product is `1 ⊗ T†`. -/
theorem inner_toPreStinespring_lTensor {T : H →L[ℂ] H} (hT : ∀ a, Commute (φ a) T)
    (s t : A ⊗[ℂ] H) :
    ⟪φ.toPreStinespring ((T : H →ₗ[ℂ] H).lTensor A s), φ.toPreStinespring t⟫_ℂ =
      ⟪φ.toPreStinespring s, φ.toPreStinespring ((T.adjoint : H →ₗ[ℂ] H).lTensor A t)⟫_ℂ := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul a ξ =>
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul b η =>
      have h := congrArg (fun R : H →L[ℂ] H ↦ R η)
        (φ.commute_adjoint_of_forall_commute hT (star a * b)).eq
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h
      simp only [LinearMap.lTensor_tmul, ContinuousLinearMap.coe_coe,
        inner_toPreStinespring_tmul, h, ContinuousLinearMap.adjoint_inner_right]

/-- For `R` commuting with the range of `φ`, the squared Stinespring seminorm of `(1 ⊗ R) t` is
`⟪t, (1 ⊗ R† R) t⟫`. -/
theorem norm_toPreStinespring_lTensor_sq {R : H →L[ℂ] H} (hR : ∀ a, Commute (φ a) R)
    (t : A ⊗[ℂ] H) :
    (‖φ.toPreStinespring ((R : H →ₗ[ℂ] H).lTensor A t)‖ : ℂ) ^ 2 =
      ⟪φ.toPreStinespring t,
        φ.toPreStinespring (((star R * R : H →L[ℂ] H) : H →ₗ[ℂ] H).lTensor A t)⟫_ℂ := by
  rw [← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
    φ.inner_toPreStinespring_lTensor hR,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.lTensor_comp, LinearMap.comp_apply]

/-- For `T` commuting with the range of `φ`, the operator `1 ⊗ T` is bounded by `‖T‖` for the
Stinespring seminorm. -/
theorem norm_toPreStinespring_lTensor_le {T : H →L[ℂ] H} (hT : ∀ a, Commute (φ a) T)
    (t : A ⊗[ℂ] H) :
    ‖φ.toPreStinespring ((T : H →ₗ[ℂ] H).lTensor A t)‖ ≤ ‖T‖ * ‖φ.toPreStinespring t‖ := by
  let P : H →L[ℂ] H := algebraMap ℝ (H →L[ℂ] H) (‖T‖ ^ 2) - star T * T
  have hP : 0 ≤ P := sub_nonneg.2 (CStarAlgebra.star_mul_le_algebraMap_norm_sq T)
  have hTs : ∀ a, Commute (φ a) (star T) := φ.commute_adjoint_of_forall_commute hT
  have hPc (a : A) : Commute (φ a) P :=
    (Algebra.commute_algebraMap_right _ _).sub_right ((hTs a).mul_right (hT a))
  let S : H →L[ℂ] H := CFC.sqrt P
  have hSc (a : A) : Commute (φ a) S := by
    rw [show S = _ from CFC.sqrt_eq_cfc ..]
    exact ((hPc a).symm.cfc_nnreal NNReal.sqrt).symm
  have hS : star S * S = P := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq, CFC.sqrt_mul_sqrt_self P hP]
  have hsum : ‖φ.toPreStinespring ((T : H →ₗ[ℂ] H).lTensor A t)‖ ^ 2 +
      ‖φ.toPreStinespring ((S : H →ₗ[ℂ] H).lTensor A t)‖ ^ 2 =
        ‖T‖ ^ 2 * ‖φ.toPreStinespring t‖ ^ 2 := by
    have h : ((star T * T : H →L[ℂ] H) : H →ₗ[ℂ] H) + (P : H →ₗ[ℂ] H) =
        ((‖T‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
      ext ξ
      simp [P, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
    have := congrArg (⟪φ.toPreStinespring t, φ.toPreStinespring ·⟫_ℂ) (congrArg (·.lTensor A t) h)
    simp only [LinearMap.lTensor_add, LinearMap.add_apply, map_add, inner_add_right,
      LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← hS,
      ← φ.norm_toPreStinespring_lTensor_sq hT, ← φ.norm_toPreStinespring_lTensor_sq hSc] at this
    exact_mod_cast this
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← hsum]
  exact le_add_of_nonneg_right (sq_nonneg _)

section Hom

variable {B : Type*} [NonUnitalSemiring B] [Module ℂ B] [StarRing B]
  (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (h : ∀ a b, Commute (φ a) (ρ b))

/-- The operator `[a ⊗ ξ] ↦ [a ⊗ T ξ]` on the Stinespring space, for `T` commuting with the range
of `φ`. -/
private noncomputable def commutantLift (T : H →L[ℂ] H) (hT : ∀ a, Commute (φ a) T) :
    φ.Stinespring →L[ℂ] φ.Stinespring :=
  ((φ.toPreStinespring.toLinearMap.comp
    (((T : H →ₗ[ℂ] H).lTensor A).comp φ.ofPreStinespring.toLinearMap)).mkContinuous ‖T‖
      fun x ↦ by simpa using
        φ.norm_toPreStinespring_lTensor_le hT (φ.ofPreStinespring x)).completion

private theorem commutantLift_coe_preStinespring {T : H →L[ℂ] H} (hT : ∀ a, Commute (φ a) T)
    (x : φ.PreStinespring) :
    φ.commutantLift T hT x =
      φ.toPreStinespring ((T : H →ₗ[ℂ] H).lTensor A (φ.ofPreStinespring x)) := by
  simp [commutantLift, ContinuousLinearMap.completion_apply_coe]

private theorem commutantLift_coe {T : H →L[ℂ] H} (hT : ∀ a, Commute (φ a) T) (a : A) (ξ : H) :
    φ.commutantLift T hT (φ.toPreStinespring (a ⊗ₜ[ℂ] ξ)) =
      φ.toPreStinespring (a ⊗ₜ[ℂ] T ξ) := by
  simp [commutantLift_coe_preStinespring]

/-- **Lifting the commutant.** If the range of a star homomorphism `ρ : B → B(H)` commutes with the
range of the completely positive map `φ : A → B(H)`, then `ρ` lifts to the star homomorphism
`b ↦ ([a ⊗ ξ] ↦ [a ⊗ ρ b ξ])` on the Stinespring space of `φ`. -/
noncomputable def stinespringCommutantHom : B →⋆ₙₐ[ℂ] (φ.Stinespring →L[ℂ] φ.Stinespring) where
  toFun b := by exact φ.commutantLift (ρ b) (h · b)
  map_smul' c b := ext_toPreStinespring_tmul φ fun a ξ ↦ by
    simp [commutantLift_coe, tmul_smul, UniformSpace.Completion.coe_smul]
  map_zero' := ext_toPreStinespring_tmul φ fun a ξ ↦ by simp [commutantLift_coe]
  map_add' b c := ext_toPreStinespring_tmul φ fun a ξ ↦ by
    simp [commutantLift_coe, tmul_add, UniformSpace.Completion.coe_add]
  map_mul' b c := ext_toPreStinespring_tmul φ fun a ξ ↦ by simp [commutantLift_coe]
  map_star' b := (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (((ContinuousLinearMap.continuous _).comp continuous_fst).inner
        continuous_snd) (continuous_fst.inner ((ContinuousLinearMap.continuous _).comp
        continuous_snd))
    | ih x y =>
      rw [commutantLift_coe_preStinespring, commutantLift_coe_preStinespring,
        UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
      have := φ.inner_toPreStinespring_lTensor (h · (star b)) (φ.ofPreStinespring x)
        (φ.ofPreStinespring y)
      rwa [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star,
        toPreStinespring_ofPreStinespring, toPreStinespring_ofPreStinespring] at this

@[simp]
theorem stinespringCommutantHom_toPreStinespring_tmul (b : B) (a : A) (ξ : H) :
    φ.stinespringCommutantHom ρ h b (φ.toPreStinespring (a ⊗ₜ[ℂ] ξ)) =
      φ.toPreStinespring (a ⊗ₜ[ℂ] ρ b ξ) :=
  φ.commutantLift_coe (h · b) a ξ

theorem stinespringCommutantHom_toStinespring (b : B) (a : A) (ξ : H) :
    φ.stinespringCommutantHom ρ h b (φ.toStinespring a ξ) = φ.toStinespring a (ρ b ξ) := by
  simp

/-- The lift of a representation commuting with `φ` commutes with the Stinespring representation
of `φ`. -/
theorem commute_stinespringHom_stinespringCommutantHom (a : A) (b : B) :
    Commute (φ.stinespringHom a) (φ.stinespringCommutantHom ρ h b) :=
  ext_toPreStinespring_tmul φ fun c ξ ↦ by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← toStinespring_apply,
      stinespringCommutantHom_toStinespring, stinespringHom_toStinespring]

/-- The Stinespring operator intertwines a representation commuting with `φ` and its lift. -/
@[simp]
theorem stinespringCommutantHom_apply_stinespringOp (b : B) (ξ : H) :
    φ.stinespringCommutantHom ρ h b (φ.stinespringOp ξ) = φ.stinespringOp (ρ b ξ) := by
  have := (CStarAlgebra.increasingApproximateUnit A).neBot
  refine tendsto_nhds_unique (((φ.stinespringCommutantHom ρ h b).continuous.tendsto _).comp
    (φ.tendsto_toStinespring_approximateUnit ξ)) ?_
  simpa only [Function.comp_def, stinespringCommutantHom_toStinespring] using
    φ.tendsto_toStinespring_approximateUnit (ρ b ξ)

/-- The Stinespring operator intertwines a representation commuting with `φ` and its lift, as an
equality of operators. -/
theorem stinespringCommutantHom_comp_stinespringOp (b : B) :
    φ.stinespringCommutantHom ρ h b ∘L φ.stinespringOp = φ.stinespringOp ∘L ρ b :=
  ContinuousLinearMap.ext fun ξ ↦ φ.stinespringCommutantHom_apply_stinespringOp ρ h b ξ

/-- **The dilated product.** `φ a * ρ b` is the compression of `π a * ρ' b`, with `π` the
Stinespring representation of `φ` and `ρ'` the lift of `ρ`. -/
theorem adjoint_stinespringOp_comp_stinespringHom_mul_stinespringCommutantHom (a : A) (b : B) :
    φ.stinespringOp.adjoint ∘L
      (φ.stinespringHom a * φ.stinespringCommutantHom ρ h b) ∘L φ.stinespringOp = φ a * ρ b := by
  rw [← φ.stinespring_eq a]
  ext ξ
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    stinespringCommutantHom_apply_stinespringOp]

end Hom

end CompletelyPositiveMap
