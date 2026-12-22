/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
import TauCeti.Analysis.CStarAlgebra.MaxTensor.CompletelyPositive
import TauCeti.Analysis.CStarAlgebra.MaxTensor.Matrix
import TauCeti.Analysis.CStarAlgebra.MinTensor.CompletelyPositive

/-!
# The minimal and maximal tensor norms agree for a nuclear C*-algebra

Let `A` and `B` be C*-algebras, unital or not. If `A` is nuclear, in the sense that its identity is
a point-norm limit of composites `A → M_n(ℂ) → A` of completely positive contractions
(`TauCeti.CStarAlgebra.IsNuclear`), then the minimal and the maximal C*-norm agree on `A ⊗[ℂ] B`
(`TauCeti.minTensorNorm_eq_maxTensorNorm`), and the canonical surjection from the maximal to the
minimal tensor product is an isomorphism (`TauCeti.MaxTensorProduct.equivMin`). The same holds
when `B` is nuclear instead.

**From min to max.** More generally, let `φ : A → A'` be a nuclear completely positive contraction.
Then `φ ⊗ id` is contractive from the minimal norm of `A ⊗[ℂ] B` to the maximal norm of
`A' ⊗[ℂ] B`
(`CompletelyPositiveMap.IsNuclearContraction.maxTensorNorm_rTensor_le_minTensorNorm`). For a map
that factors as `β ∘ α` through `M_n(ℂ)` this is the chain
`‖(β α ⊗ id) x‖_max ≤ ‖(α ⊗ id) x‖_max = ‖(α ⊗ id) x‖_min ≤ ‖x‖_min`, since completely positive
contractions tensor to contractions for both norms and the two norms agree on `M_n(ℂ) ⊗[ℂ] B`. In
general `x = Σ aᵢ ⊗ bᵢ` is a finite sum, and `‖(φ ⊗ id) x - (β α ⊗ id) x‖_max` is at most
`Σ ‖φ aᵢ - β (α aᵢ)‖ ‖bᵢ‖`.

## Main declarations

* `CompletelyPositiveMap.IsNuclearContraction.maxTensorNorm_rTensor_le_minTensorNorm`: a nuclear
  contraction tensors to a contraction from the minimal to the maximal norm.
* `TauCeti.minTensorNorm_eq_maxTensorNorm`, `TauCeti.minTensorNorm_eq_maxTensorNorm_right`: the
  two norms agree on `A ⊗[ℂ] B` if `A`, respectively `B`, is nuclear.
* `TauCeti.MaxTensorProduct.equivMin`, `TauCeti.MaxTensorProduct.equivMinRight`: the canonical
  isomorphism `A ⊗max B ≃ A ⊗min B` if `A`, respectively `B`, is nuclear.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, IV.3.1.8.
-/

public section

noncomputable section

open TensorProduct TauCeti
open scoped CStarAlgebra ComplexOrder

namespace CompletelyPositiveMap

variable {A A' B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [NonUnitalCStarAlgebra B]

/-- A composite of completely positive contractions through `M_n(ℂ)` tensors to a contraction from
the minimal to the maximal norm. -/
private theorem maxTensorNorm_rTensor_comp_le {n : ℕ} (α : A →CP CStarMatrix (Fin n) (Fin n) ℂ)
    (β : CStarMatrix (Fin n) (Fin n) ℂ →CP A') (hα : ∀ a, ‖α a‖ ≤ ‖a‖) (hβ : ∀ m, ‖β m‖ ≤ ‖m‖)
    (x : A ⊗[ℂ] B) :
    maxTensorNorm A' B ((β.comp α).toLinearMap.rTensor B x) ≤ minTensorNorm A B x := by
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  have hα' : ‖α.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa using hα)
  have hβ' : ‖β.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa using hβ)
  have hcomp : (β.comp α).toLinearMap.rTensor B x =
      β.toLinearMap.rTensor B (α.toLinearMap.rTensor B x) := by
    have h : (β.comp α).toLinearMap = β.toLinearMap ∘ₗ α.toLinearMap :=
      LinearMap.ext fun a ↦ by simp
    rw [h, LinearMap.rTensor_comp, LinearMap.comp_apply]
  calc maxTensorNorm A' B ((β.comp α).toLinearMap.rTensor B x)
      ≤ ‖β.toContinuousLinearMap‖ * maxTensorNorm _ B (α.toLinearMap.rTensor B x) :=
        hcomp ▸ maxTensorNorm_rTensor_le β _
    _ ≤ maxTensorNorm _ B (α.toLinearMap.rTensor B x) :=
        mul_le_of_le_one_left (maxTensorNorm_nonneg _) hβ'
    _ = minTensorNorm _ B (α.toLinearMap.rTensor B x) := by
        rw [maxTensorNorm_eq_norm_cstarMatrixTensorEquiv,
          minTensorNorm_eq_norm_cstarMatrixTensorEquiv]
    _ ≤ ‖α.toContinuousLinearMap‖ * minTensorNorm A B x := minTensorNorm_rTensor_le α x
    _ ≤ minTensorNorm A B x := mul_le_of_le_one_left (minTensorNorm_nonneg _) hα'

/-- **Nuclear maps are continuous from the minimal to the maximal norm.** If `φ : A → A'` is a
nuclear contraction, then `‖(φ ⊗ id) x‖_max ≤ ‖x‖_min` for every C*-algebra `B` and every `x` in
`A ⊗[ℂ] B`. -/
theorem IsNuclearContraction.maxTensorNorm_rTensor_le_minTensorNorm {φ : A →CP A'}
    (hφ : φ.IsNuclearContraction) (x : A ⊗[ℂ] B) :
    maxTensorNorm A' B (φ.toLinearMap.rTensor B x) ≤ minTensorNorm A B x := by
  classical
  obtain ⟨k, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c : ℝ := ∑ i, ‖b i‖ + 1
  have hc : 0 < c := by positivity
  obtain ⟨n, α, β, hα, hβ, hF⟩ :=
    isNuclearContraction_iff.1 hφ (Finset.univ.image a) (ε / c) (by positivity)
  have hdiff : φ.toLinearMap.rTensor B (∑ i, a i ⊗ₜ[ℂ] b i) =
      (β.comp α).toLinearMap.rTensor B (∑ i, a i ⊗ₜ[ℂ] b i) +
        ∑ i, (φ (a i) - β (α (a i))) ⊗ₜ[ℂ] b i := by
    simp [map_sum, sub_tmul]
  rw [hdiff]
  refine (maxTensorNorm_add_le _ _).trans
    (add_le_add (maxTensorNorm_rTensor_comp_le α β hα hβ _) ?_)
  calc maxTensorNorm A' B (∑ i, (φ (a i) - β (α (a i))) ⊗ₜ[ℂ] b i)
      ≤ ∑ i, ‖φ (a i) - β (α (a i))‖ * ‖b i‖ := maxTensorNorm_le_sum _ _ _
    _ ≤ ∑ i, ε / c * ‖b i‖ := by
        gcongr with i
        rw [norm_sub_rev]
        exact (hF _ (Finset.mem_image_of_mem a (Finset.mem_univ i))).le
    _ ≤ ε / c * c := by
        rw [← Finset.mul_sum]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
    _ = ε := div_mul_cancel₀ ε hc.ne'

end CompletelyPositiveMap

namespace TauCeti

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **The minimal and maximal norms agree on `A ⊗[ℂ] B` for nuclear `A`** and every
C*-algebra `B`. -/
theorem minTensorNorm_eq_maxTensorNorm [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra.IsNuclear A] (x : A ⊗[ℂ] B) : minTensorNorm A B x = maxTensorNorm A B x := by
  refine le_antisymm (minTensorNorm_le_maxTensorNorm x) ?_
  have h := (CStarAlgebra.IsNuclear.isNuclearContraction_id (A := A))
    |>.maxTensorNorm_rTensor_le_minTensorNorm x
  have hid : (CompletelyPositiveMap.id A).toLinearMap = LinearMap.id :=
    LinearMap.ext CompletelyPositiveMap.id_apply
  rwa [hid, LinearMap.rTensor_id, LinearMap.id_apply] at h

/-- **The minimal and maximal norms agree on `A ⊗[ℂ] B` for nuclear `B`** and every
C*-algebra `A`. -/
theorem minTensorNorm_eq_maxTensorNorm_right [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra.IsNuclear B] (x : A ⊗[ℂ] B) : minTensorNorm A B x = maxTensorNorm A B x := by
  rw [← minTensorNorm_comm, ← maxTensorNorm_comm]
  exact minTensorNorm_eq_maxTensorNorm _

namespace MaxTensorProduct

open CStarTensorProduct

/-- If the minimal and maximal norms agree on `A ⊗[ℂ] B`, the canonical map from the maximal to
the minimal tensor product is isometric. -/
theorem norm_toMin_of_forall_eq (h : ∀ x : A ⊗[ℂ] B, minTensorNorm A B x = maxTensorNorm A B x)
    (x : MaxTensorProduct A B) : ‖toMin x‖ = ‖x‖ := by
  refine denseRange_of.induction_on (p := fun x ↦ ‖toMin x‖ = ‖x‖) x
    (isClosed_eq (map_continuous toMin).norm continuous_norm) fun y ↦ ?_
  rw [toMin_of, norm_of, norm_of, minCStarTensorNorm_apply, maxCStarTensorNorm_apply, h]

/-- The canonical map from the maximal to the minimal tensor product is injective exactly when the
minimal and maximal norms agree on the algebraic tensor product. -/
theorem toMin_injective_iff : Function.Injective (toMin (A := A) (B := B)) ↔
    ∀ x : A ⊗[ℂ] B, minTensorNorm A B x = maxTensorNorm A B x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_⟩
  · have := NonUnitalStarAlgHom.norm_map toMin h (of (maxCStarTensorNorm A B) x)
    rwa [toMin_of, norm_of, norm_of, minCStarTensorNorm_apply, maxCStarTensorNorm_apply] at this
  · rw [← norm_eq_zero, ← norm_toMin_of_forall_eq h, hx, norm_zero]

variable (A B) in
/-- **The canonical isomorphism `A ⊗max B ≃ A ⊗min B` for nuclear `A`**, extending the identity of
`A ⊗[ℂ] B`. -/
def equivMin [PartialOrder A] [StarOrderedRing A] [CStarAlgebra.IsNuclear A] :
    MaxTensorProduct A B ≃⋆ₐ[ℂ] MinTensorProduct A B :=
  .ofBijective toMin ⟨toMin_injective_iff.2 minTensorNorm_eq_maxTensorNorm, toMin_surjective⟩

@[simp]
theorem equivMin_apply [PartialOrder A] [StarOrderedRing A] [CStarAlgebra.IsNuclear A]
    (x : MaxTensorProduct A B) : equivMin A B x = toMin x :=
  (rfl)

variable (A B) in
/-- **The canonical isomorphism `A ⊗max B ≃ A ⊗min B` for nuclear `B`**, extending the identity of
`A ⊗[ℂ] B`. -/
def equivMinRight [PartialOrder B] [StarOrderedRing B] [CStarAlgebra.IsNuclear B] :
    MaxTensorProduct A B ≃⋆ₐ[ℂ] MinTensorProduct A B :=
  .ofBijective toMin
    ⟨toMin_injective_iff.2 minTensorNorm_eq_maxTensorNorm_right, toMin_surjective⟩

@[simp]
theorem equivMinRight_apply [PartialOrder B] [StarOrderedRing B] [CStarAlgebra.IsNuclear B]
    (x : MaxTensorProduct A B) : equivMinRight A B x = toMin x :=
  (rfl)

end MaxTensorProduct

end TauCeti
