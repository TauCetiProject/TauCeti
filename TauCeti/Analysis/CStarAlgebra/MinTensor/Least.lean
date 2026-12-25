/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Norm
public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.MaxTensor.Comparison
import TauCeti.Analysis.CStarAlgebra.MinTensor.CrossNorm
import TauCeti.Analysis.CStarAlgebra.Representation.Domination
import TauCeti.Analysis.CStarAlgebra.State.Excision
import TauCeti.Analysis.InnerProductSpace.Operator.VectorFunctional

/-!
# The minimal norm is the least C*-norm

Let `A` and `B` be unital C*-algebras. A C*-norm on the algebraic tensor product `A ⊗[ℂ] B` is
presented as `y ↦ ‖Ψ y‖` for an injective star homomorphism `Ψ : A ⊗[ℂ] B → D` into a C*-algebra
`D`. This file proves Takesaki's theorem that the minimal norm is the least of them,
`‖y‖_min ≤ ‖Ψ y‖` (`TauCeti.minTensorNorm_le_norm_apply_of_injective`). Together with
`‖Ψ y‖ ≤ ‖y‖_max` (`NonUnitalStarAlgHom.norm_apply_le_maxTensorNorm`) and the cross-norm property
(`TauCeti.norm_apply_tmul_of_injective`), this is the comparison of C*-norms on `A ⊗[ℂ] B`.

## The proof

For functionals `φ` of `A` and `ψ` of `B`, the product functional `φ ⊗ ψ` sends `a ⊗ b` to
`φ a * ψ b`.

* **Pure states.** Let `g` and `h` run through nets excising the pure states `φ` and `ψ`
  (`TauCeti.exists_tendsto_excision_of_mem_extremePoints_stateSpace`). Then
  `(g ⊗ h) * y * (g ⊗ h) - (φ ⊗ ψ) y • (g * g ⊗ h * h)` tends to `0` in the C*-norm, and
  `‖Ψ (g * g ⊗ h * h)‖ = ‖g‖ ^ 2 * ‖h‖ ^ 2` tends to `1` because every C*-norm is a cross norm. So
  `|(φ ⊗ ψ) y| ≤ ‖Ψ y‖`.
* **States.** The bound passes to convex combinations and weak-* limits, so by the Krein–Milman
  theorem it holds for all states (`TauCeti.norm_dualDistrib_le_of_mem_stateSpace`), and it scales
  to positive functionals.
* **Representations.** For representations `π` and `ρ`, the functional `z ↦ ⟪ζ, (π ⊗ ρ) z ζ⟫` of a
  pure tensor `ζ = ξ ⊗ η` is the product of the vector functionals of `ξ` and `η`, so
  `‖(π ⊗ ρ) z ζ‖ ≤ ‖ξ‖ ‖η‖ ‖Ψ z‖`. Pure tensors span a dense subspace, and
  `NonUnitalStarAlgHom.norm_apply_le_of_forall_exists_norm_apply_apply_le` gives
  `‖(π ⊗ ρ) z‖ ≤ ‖Ψ z‖`.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.5.1–II.9.5.2.
* M. Takesaki, *Theory of Operator Algebras I*, Chapter IV, §4.
-/

public section

noncomputable section

open Filter TensorProduct WeakDual UniformSpace
open scoped ComplexOrder CStarAlgebra InnerProductSpace Topology

universe u v w

namespace TauCeti

variable {A : Type u} {B : Type v} {D : Type w} [CStarAlgebra A] [CStarAlgebra B]
  [NonUnitalCStarAlgebra D]

section StateSpace

/-- By the Krein–Milman theorem, a weak-* closed convex set that contains the pure states contains
all states. -/
private theorem stateSpace_subset_of_isClosed_of_convex [PartialOrder A] [StarOrderedRing A]
    {S : Set (WeakDual ℂ A)} (hS : IsClosed S) (hS' : Convex ℝ S)
    (h : (stateSpace A).extremePoints ℝ ⊆ S) : stateSpace A ⊆ S := by
  rw [← closure_convexHull_extremePoints_stateSpace]
  exact closure_minimal (convexHull_min h hS') hS

/-- Product functionals are weak-* continuous in the first variable. -/
private theorem continuous_dualDistrib_toStrongDual
    (ψ : Module.Dual ℂ B) (y : A ⊗[ℂ] B) :
    Continuous fun φ : WeakDual ℂ A ↦
      dualDistrib ℂ A B ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a b => simpa using (WeakDual.continuous_eval continuous_id a).mul_const (ψ b)
  | add x z hx hz =>
    simp only [map_add]
    exact hx.add hz

/-- Product functionals are real-linear in the first variable. -/
private theorem dualDistrib_toStrongDual_smul_add_smul
    (ψ : Module.Dual ℂ B) (y : A ⊗[ℂ] B) (c d : ℝ) (φ₁ φ₂ : WeakDual ℂ A) :
    dualDistrib ℂ A B ((toStrongDual (c • φ₁ + d • φ₂) : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y =
      (c : ℂ) * dualDistrib ℂ A B ((toStrongDual φ₁ : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y +
        (d : ℂ) * dualDistrib ℂ A B ((toStrongDual φ₂ : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y := by
  have h : (toStrongDual (c • φ₁ + d • φ₂) : A →ₗ[ℂ] ℂ) =
      (c : ℂ) • (toStrongDual φ₁ : A →ₗ[ℂ] ℂ) + (d : ℂ) • (toStrongDual φ₂ : A →ₗ[ℂ] ℂ) := by
    ext a
    change c • φ₁ a + d • φ₂ a = (c : ℂ) • φ₁ a + (d : ℂ) • φ₂ a
    simp
  rw [h, add_tmul, ← smul_tmul', ← smul_tmul', map_add, map_smul, map_smul]
  rfl

/-- A bound for product functionals in the first variable passes from the pure states to all
states. -/
private theorem norm_dualDistrib_le_of_forall_mem_extremePoints [PartialOrder A]
    [StarOrderedRing A] (ψ : Module.Dual ℂ B) (y : A ⊗[ℂ] B) {r : ℝ}
    (h : ∀ φ ∈ (stateSpace A).extremePoints ℝ,
      ‖dualDistrib ℂ A B ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y‖ ≤ r)
    {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) :
    ‖dualDistrib ℂ A B ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y‖ ≤ r := by
  set S : Set (WeakDual ℂ A) :=
    {φ | ‖dualDistrib ℂ A B ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y‖ ≤ r} with hS
  have hconv : Convex ℝ S := by
    intro φ₁ h₁ φ₂ h₂ c d hc hd hcd
    rw [hS, Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [dualDistrib_toStrongDual_smul_add_smul]
    refine (norm_add_le_of_le (r₁ := c * r) (r₂ := d * r) ?_ ?_).trans_eq
      (by rw [← add_mul, hcd, one_mul])
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left h₁ hc
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left h₂ hd
  have hclosed : IsClosed S :=
    isClosed_le (continuous_dualDistrib_toStrongDual ψ y).norm continuous_const
  exact stateSpace_subset_of_isClosed_of_convex hclosed hconv h hφ

end StateSpace

section Order

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- The norm of the terms of a net excising a state tends to `1`. -/
private theorem tendsto_norm_of_tendsto_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A)
    {ι : Type*} {l : Filter ι} {g : ι → A} (hg₁ : ∀ i, ‖g i‖ ≤ 1)
    (hg : Tendsto (fun i ↦ φ (g i)) l (𝓝 1)) : Tendsto (fun i ↦ ‖g i‖) l (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hg.norm) tendsto_const_nhds
    (fun i ↦ norm_apply_le_of_mem_stateSpace hφ (g i)) hg₁

/-- Product functionals of pure states are contractive for every C*-norm. -/
private theorem norm_dualDistrib_le_of_mem_extremePoints {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D}
    (hΨ : Function.Injective Ψ) {φ : WeakDual ℂ A} {ψ : WeakDual ℂ B}
    (hφ : φ ∈ (stateSpace A).extremePoints ℝ) (hψ : ψ ∈ (stateSpace B).extremePoints ℝ)
    (y : A ⊗[ℂ] B) :
    ‖dualDistrib ℂ A B
      ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ)) y‖ ≤ ‖Ψ y‖ := by
  classical
  obtain ⟨g, hg₀, hg₁, hgφ, hg⟩ := exists_tendsto_excision_of_mem_extremePoints_stateSpace hφ
  obtain ⟨h, hh₀, hh₁, hhψ, hh⟩ := exists_tendsto_excision_of_mem_extremePoints_stateSpace hψ
  let l : Filter ((Finset A × ℕ) × (Finset B × ℕ)) := atTop ×ˢ atTop
  have hl₁ : Tendsto Prod.fst l atTop := tendsto_fst
  have hl₂ : Tendsto Prod.snd l atTop := tendsto_snd
  let G : (Finset A × ℕ) × (Finset B × ℕ) → A ⊗[ℂ] B := fun i ↦ g i.1 ⊗ₜ h i.2
  let ω : A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
    dualDistrib ℂ A B ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ))
  change ‖ω y‖ ≤ ‖Ψ y‖
  -- compression by `G i` replaces `z` by the scalar `ω z`, up to an error tending to `0`
  have hexc (z : A ⊗[ℂ] B) :
      Tendsto (fun i ↦ Ψ (G i * z * G i - ω z • (G i * G i))) l (𝓝 0) := by
    induction z using TensorProduct.inductionOn with
    | add x z hx hz =>
      have h := hx.add hz
      rw [add_zero] at h
      refine h.congr fun i ↦ ?_
      rw [← map_add]
      congr 1
      rw [map_add, add_smul, mul_add, add_mul]
      abel
    | tmul a b =>
      have hle (i : (Finset A × ℕ) × (Finset B × ℕ)) :
          ‖Ψ (G i * a ⊗ₜ b * G i - ω (a ⊗ₜ b) • (G i * G i))‖ ≤
            ‖g i.1 * a * g i.1 - φ a • (g i.1 * g i.1)‖ * ‖b‖ +
              ‖φ a‖ * ‖h i.2 * b * h i.2 - ψ b • (h i.2 * h i.2)‖ := by
        have hsplit : G i * a ⊗ₜ b * G i - ω (a ⊗ₜ b) • (G i * G i) =
            (g i.1 * a * g i.1 - φ a • (g i.1 * g i.1)) ⊗ₜ (h i.2 * b * h i.2) +
              (φ a • (g i.1 * g i.1)) ⊗ₜ (h i.2 * b * h i.2 - ψ b • (h i.2 * h i.2)) := by
          have hω : ω (a ⊗ₜ b) = φ a * ψ b := by simp [ω]
          simp only [G, hω, Algebra.TensorProduct.tmul_mul_tmul, sub_tmul, tmul_sub, smul_tmul',
            tmul_smul, smul_smul]
          rw [sub_add_sub_cancel, mul_comm (ψ b)]
        have hhb : ‖h i.2 * b * h i.2‖ ≤ ‖b‖ := by
          simpa using norm_mul_le_of_le (norm_mul_le_of_le (hh₁ i.2) (le_refl ‖b‖)) (hh₁ i.2)
        have hgg : ‖φ a • (g i.1 * g i.1)‖ ≤ ‖φ a‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (by simpa using norm_mul_le_of_le (hg₁ i.1) (hg₁ i.1))
        rw [hsplit, map_add]
        refine norm_add_le_of_le ((Ψ.norm_apply_tmul_le _ _).trans ?_)
          ((Ψ.norm_apply_tmul_le _ _).trans ?_) <;> gcongr
      refine squeeze_zero_norm hle ?_
      have h₁ := ((hg a).norm.comp hl₁).mul_const ‖b‖
      have h₂ := ((hh b).norm.comp hl₂).const_mul ‖φ a‖
      simpa [Function.comp_def] using h₁.add h₂
  -- compare norms, and let the net run
  have hnorm (i : (Finset A × ℕ) × (Finset B × ℕ)) :
      ‖Ψ (G i * G i)‖ = ‖g i.1‖ ^ 2 * ‖h i.2‖ ^ 2 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, norm_apply_tmul_of_injective hΨ,
      (IsSelfAdjoint.of_nonneg (hg₀ i.1)).norm_mul_self,
      (IsSelfAdjoint.of_nonneg (hh₀ i.2)).norm_mul_self]
  have hle (i : (Finset A × ℕ) × (Finset B × ℕ)) :
      ‖ω y‖ * (‖g i.1‖ ^ 2 * ‖h i.2‖ ^ 2) ≤
        ‖Ψ y‖ + ‖Ψ (G i * y * G i - ω y • (G i * G i))‖ := by
    have hG : ‖Ψ (G i)‖ ≤ 1 := (Ψ.norm_apply_tmul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hg₁ i.1)).trans (hh₁ i.2))
    have hGy : ‖Ψ (G i * y * G i)‖ ≤ ‖Ψ y‖ := by
      rw [map_mul, map_mul]
      simpa using norm_mul_le_of_le (norm_mul_le_of_le hG (le_refl ‖Ψ y‖)) hG
    calc ‖ω y‖ * (‖g i.1‖ ^ 2 * ‖h i.2‖ ^ 2) = ‖Ψ (ω y • (G i * G i))‖ := by
          rw [map_smul, norm_smul, hnorm]
      _ ≤ ‖Ψ (G i * y * G i)‖ + ‖Ψ (G i * y * G i - ω y • (G i * G i))‖ := by
          rw [map_sub]
          exact norm_le_norm_add_norm_sub _ _
      _ ≤ _ := by gcongr
  have hg₂ := (tendsto_norm_of_tendsto_apply hφ.1 hg₁ hgφ).comp hl₁
  have hh₂ := (tendsto_norm_of_tendsto_apply hψ.1 hh₁ hhψ).comp hl₂
  simpa using le_of_tendsto_of_tendsto' (((hg₂.pow 2).mul (hh₂.pow 2)).const_mul ‖ω y‖)
    ((hexc y).norm.const_add ‖Ψ y‖) hle

/-- **Products of states are contractive for every C*-norm.** For an injective star homomorphism
`Ψ` from `A ⊗[ℂ] B` into a C*-algebra and states `φ` of `A` and `ψ` of `B`, the functional
`a ⊗ b ↦ φ a * ψ b` is bounded by `y ↦ ‖Ψ y‖`. -/
theorem norm_dualDistrib_le_of_mem_stateSpace {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D}
    (hΨ : Function.Injective Ψ) {φ : WeakDual ℂ A} {ψ : WeakDual ℂ B} (hφ : φ ∈ stateSpace A)
    (hψ : ψ ∈ stateSpace B) (y : A ⊗[ℂ] B) :
    ‖dualDistrib ℂ A B
      ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ)) y‖ ≤ ‖Ψ y‖ := by
  have hcomm (φ : Module.Dual ℂ A) (ψ : Module.Dual ℂ B) :
      dualDistrib ℂ B A (ψ ⊗ₜ φ) (TensorProduct.comm ℂ A B y) = dualDistrib ℂ A B (φ ⊗ₜ ψ) y := by
    rw [dualDistrib_apply_comm, TensorProduct.comm_tmul]
  refine norm_dualDistrib_le_of_forall_mem_extremePoints _ y (fun φ hφ ↦ ?_) hφ
  rw [← hcomm]
  refine norm_dualDistrib_le_of_forall_mem_extremePoints _ _ (fun ψ hψ ↦ ?_) hψ
  rw [hcomm]
  exact norm_dualDistrib_le_of_mem_extremePoints hΨ hφ hψ y

/-- Products of positive functionals are bounded, for every C*-norm, by the product of their
norms. -/
private theorem norm_dualDistrib_le_of_positive {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D}
    (hΨ : Function.Injective Ψ) (φ : A →P[ℂ] ℂ) (ψ : B →P[ℂ] ℂ) (y : A ⊗[ℂ] B) :
    ‖dualDistrib ℂ A B
      (((φ : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) ⊗ₜ ((ψ : B →L[ℂ] ℂ) : B →ₗ[ℂ] ℂ)) y‖ ≤
      ‖(φ : A →L[ℂ] ℂ)‖ * ‖(ψ : B →L[ℂ] ℂ)‖ * ‖Ψ y‖ := by
  by_cases hφ : (φ : A →L[ℂ] ℂ) = 0
  · rw [hφ, ContinuousLinearMap.toLinearMap_zero, zero_tmul, map_zero]
    simp
  by_cases hψ : (ψ : B →L[ℂ] ℂ) = 0
  · rw [hψ, ContinuousLinearMap.toLinearMap_zero, tmul_zero, map_zero]
    simp
  have hφ' := (φ.normalize.toWeakDual_mem_stateSpace_iff).mpr (φ.opNorm_normalize hφ)
  have hψ' := (ψ.normalize.toWeakDual_mem_stateSpace_iff).mpr (ψ.opNorm_normalize hψ)
  have h := norm_dualDistrib_le_of_mem_stateSpace hΨ hφ' hψ' y
  rw [StrongDual.toStrongDual_toWeakDual, StrongDual.toStrongDual_toWeakDual,
    PositiveContinuousLinearMap.toContinuousLinearMap_normalize,
    PositiveContinuousLinearMap.toContinuousLinearMap_normalize] at h
  have hscale : (((‖(φ : A →L[ℂ] ℂ)‖⁻¹ • (φ : A →L[ℂ] ℂ) : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) ⊗ₜ[ℂ]
        ((‖(ψ : B →L[ℂ] ℂ)‖⁻¹ • (ψ : B →L[ℂ] ℂ) : B →L[ℂ] ℂ) : B →ₗ[ℂ] ℂ)) =
      ((‖(φ : A →L[ℂ] ℂ)‖⁻¹ * ‖(ψ : B →L[ℂ] ℂ)‖⁻¹ : ℝ) : ℂ) •
        (((φ : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) ⊗ₜ[ℂ] ((ψ : B →L[ℂ] ℂ) : B →ₗ[ℂ] ℂ)) := by
    rw [Complex.ofReal_mul, ← smul_tmul_smul]
    rfl
  have hφ₀ : 0 < ‖(φ : A →L[ℂ] ℂ)‖ := norm_pos_iff.mpr hφ
  have hψ₀ : 0 < ‖(ψ : B →L[ℂ] ℂ)‖ := norm_pos_iff.mpr hψ
  rwa [hscale, map_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← mul_inv, inv_mul_le_iff₀ (by positivity)] at h

end Order

/-- The vector functional `a ↦ ⟪ξ, π a ξ⟫` of a representation, as a positive functional. -/
private def vectorPositiveFunctional {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ξ : E) : A →P[ℂ] ℂ :=
  .mk₀ ((vectorFunctional ξ ξ).comp
      ⟨(π : A →ₗ[ℂ] E →L[ℂ] E), map_continuous π⟩) fun a ha ↦ by
    obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    change 0 ≤ vectorFunctional ξ ξ (π (star x * x))
    rw [vectorFunctional_apply, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

section VectorFunctional

variable {A E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ξ : E)

private theorem vectorPositiveFunctional_apply (a : A) :
    vectorPositiveFunctional π ξ a = ⟪ξ, π a ξ⟫_ℂ := by
  rw [vectorPositiveFunctional, PositiveContinuousLinearMap.mk₀_apply,
    ContinuousLinearMap.comp_apply, vectorFunctional_apply]
  rfl

private theorem norm_vectorPositiveFunctional_le :
    ‖(vectorPositiveFunctional π ξ : A →L[ℂ] ℂ)‖ ≤ ‖ξ‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  rw [PositiveContinuousLinearMap.coe_toContinuousLinearMap, vectorPositiveFunctional_apply]
  calc ‖⟪ξ, π a ξ⟫_ℂ‖ ≤ ‖ξ‖ * (‖a‖ * ‖ξ‖) :=
        (norm_inner_le_norm _ _).trans (by
          gcongr
          exact (π a).le_of_opNorm_le (NonUnitalStarAlgHom.norm_apply_le π a) ξ)
    _ = ‖ξ‖ ^ 2 * ‖a‖ := by ring

end VectorFunctional

/-- Every C*-norm dominates the norm of every spatial tensor representation. -/
private theorem norm_spatialTensorHom_le_of_injective {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (hΨ : Function.Injective Ψ)
    (π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ρ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F)) (y : A ⊗[ℂ] B) :
    ‖π.spatialTensorHom ρ y‖ ≤ ‖Ψ y‖ := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  refine NonUnitalStarAlgHom.norm_apply_le_of_forall_exists_norm_apply_apply_le _ Ψ
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (TensorProduct.dense_span_coe_tmul ℂ E F))
    ?_ y
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  refine ⟨‖ξ‖ * ‖η‖, fun z ↦ ?_⟩
  set ζ : Completion (E ⊗[ℂ] F) := ((ξ ⊗ₜ[ℂ] η : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))
  -- the vector functional of `ξ ⊗ η` is a product functional
  have hprod (x : A ⊗[ℂ] B) : ⟪ζ, π.spatialTensorHom ρ x ζ⟫_ℂ =
      dualDistrib ℂ A B (((vectorPositiveFunctional π ξ : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) ⊗ₜ
        ((vectorPositiveFunctional ρ η : B →L[ℂ] ℂ) : B →ₗ[ℂ] ℂ)) x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [NonUnitalStarAlgHom.spatialTensorHom_tmul, mapLCompletion_tmul, Completion.inner_coe,
        inner_tmul, dualDistrib_apply, ← vectorPositiveFunctional_apply π ξ a,
        ← vectorPositiveFunctional_apply ρ η b]
      rfl
    | add x x' hx hx' => rw [map_add, add_apply, inner_add_right, hx, hx', map_add]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq : ((‖π.spatialTensorHom ρ z ζ‖ ^ 2 : ℝ) : ℂ) =
      ⟪ζ, π.spatialTensorHom ρ (star z * z) ζ⟫_ℂ := by
    rw [map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  calc ‖π.spatialTensorHom ρ z ζ‖ ^ 2 = ‖((‖π.spatialTensorHom ρ z ζ‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 * ‖Ψ (star z * z)‖ := by
        rw [hsq, hprod]
        refine (norm_dualDistrib_le_of_positive hΨ _ _ _).trans ?_
        gcongr <;> exact norm_vectorPositiveFunctional_le _ _
    _ = (‖ξ‖ * ‖η‖ * ‖Ψ z‖) ^ 2 := by
        rw [map_mul, map_star, CStarRing.norm_star_mul_self]
        ring

/-- **The minimal norm is the least C*-norm** (Takesaki). For unital C*-algebras `A` and `B`, every
C*-norm on `A ⊗[ℂ] B`, given by an injective star homomorphism `Ψ` into a C*-algebra, dominates the
minimal norm. -/
theorem minTensorNorm_le_norm_apply_of_injective {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D}
    (hΨ : Function.Injective Ψ) (y : A ⊗[ℂ] B) : minTensorNorm A B y ≤ ‖Ψ y‖ :=
  minTensorNorm_le_of_forall fun p ↦
    norm_spatialTensorHom_le_of_injective hΨ p.left p.right y

end TauCeti
