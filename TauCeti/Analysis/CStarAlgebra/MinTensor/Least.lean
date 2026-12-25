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
import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional
import TauCeti.Analysis.CStarAlgebra.State.Excision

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
  to positive functionals (`TauCeti.norm_dualDistrib_toContinuousLinearMap_le`).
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
  -- by the Krein–Milman theorem, `S` contains all states
  have hsub : (stateSpace A).extremePoints ℝ ⊆ S := h
  have hle : stateSpace A ⊆ S := by
    rw [← closure_convexHull_extremePoints_stateSpace]
    exact closure_minimal (convexHull_min hsub hconv) hclosed
  exact hle hφ

end StateSpace

/-- The error of excising an elementary tensor by an elementary tensor, in terms of the errors in
the two factors. -/
private theorem norm_apply_compress_tmul_sub_le (Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) {g : A} {h : B}
    (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) (a : A) (b : B) (c d : ℂ) :
    ‖Ψ (g ⊗ₜ h * a ⊗ₜ b * g ⊗ₜ h - (c * d) • (g ⊗ₜ h * g ⊗ₜ h))‖ ≤
      ‖g * a * g - c • (g * g)‖ * ‖b‖ + ‖c‖ * ‖h * b * h - d • (h * h)‖ := by
  have hsplit : g ⊗ₜ h * a ⊗ₜ b * g ⊗ₜ h - (c * d) • (g ⊗ₜ[ℂ] h * g ⊗ₜ h) =
      (g * a * g - c • (g * g)) ⊗ₜ (h * b * h) +
        (c • (g * g)) ⊗ₜ (h * b * h - d • (h * h)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, sub_tmul, tmul_sub, smul_tmul', tmul_smul,
      smul_smul]
    rw [sub_add_sub_cancel, mul_comm d]
  have hhb : ‖h * b * h‖ ≤ ‖b‖ := by
    simpa using norm_mul_le_of_le (norm_mul_le_of_le hh (le_refl ‖b‖)) hh
  have hgg : ‖c • (g * g)‖ ≤ ‖c‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using norm_mul_le_of_le hg hg)
  rw [hsplit, map_add]
  refine norm_add_le_of_le ((Ψ.norm_apply_tmul_le _ _).trans ?_)
    ((Ψ.norm_apply_tmul_le _ _).trans ?_) <;> gcongr

/-- If the nets `g` and `h` excise `φ` and `ψ`, then the net `g ⊗ h` excises the product functional
`φ ⊗ ψ` on `A ⊗[ℂ] B`, in the seminorm of any star homomorphism. -/
private theorem tendsto_compress_sub (Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) (φ : WeakDual ℂ A)
    (ψ : WeakDual ℂ B) {ι : Type*} {l : Filter ι} {g : ι → A} {h : ι → B}
    (hg₁ : ∀ i, ‖g i‖ ≤ 1) (hh₁ : ∀ i, ‖h i‖ ≤ 1)
    (hg : ∀ a, Tendsto (fun i ↦ g i * a * g i - φ a • (g i * g i)) l (𝓝 0))
    (hh : ∀ b, Tendsto (fun i ↦ h i * b * h i - ψ b • (h i * h i)) l (𝓝 0)) (z : A ⊗[ℂ] B) :
    Tendsto (fun i ↦ Ψ (g i ⊗ₜ h i * z * g i ⊗ₜ h i - dualDistrib ℂ A B
      ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ)) z •
        (g i ⊗ₜ h i * g i ⊗ₜ h i))) l (𝓝 0) := by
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
    have hω : dualDistrib ℂ A B ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ))
        (a ⊗ₜ b) = φ a * ψ b := by simp
    simp only [hω]
    refine squeeze_zero_norm
      (fun i ↦ norm_apply_compress_tmul_sub_le Ψ (hg₁ i) (hh₁ i) a b (φ a) (ψ b)) ?_
    simpa using ((hg a).norm.mul_const ‖b‖).add ((hh b).norm.const_mul ‖φ a‖)

/-- If compression by a contraction `G` replaces `y` by `c • (G * G)` up to an error, then `‖c‖` is
controlled by `‖Ψ y‖` and the error. -/
private theorem norm_mul_norm_apply_mul_self_le (Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) {G : A ⊗[ℂ] B}
    (hG : ‖Ψ G‖ ≤ 1) (y : A ⊗[ℂ] B) (c : ℂ) :
    ‖c‖ * ‖Ψ (G * G)‖ ≤ ‖Ψ y‖ + ‖Ψ (G * y * G - c • (G * G))‖ := by
  have hGy : ‖Ψ (G * y * G)‖ ≤ ‖Ψ y‖ := by
    rw [map_mul, map_mul]
    simpa using norm_mul_le_of_le (norm_mul_le_of_le hG (le_refl ‖Ψ y‖)) hG
  rw [← norm_smul, ← map_smul]
  refine le_trans ?_ (add_le_add_left hGy _)
  rw [map_sub]
  exact norm_le_norm_add_norm_sub _ _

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
  have hl₁ : Tendsto Prod.fst ((atTop : Filter (Finset A × ℕ)) ×ˢ (atTop : Filter (Finset B × ℕ)))
    atTop := tendsto_fst
  have hl₂ : Tendsto Prod.snd ((atTop : Filter (Finset A × ℕ)) ×ˢ (atTop : Filter (Finset B × ℕ)))
    atTop := tendsto_snd
  have hexc := tendsto_compress_sub Ψ φ ψ
    (fun i : (Finset A × ℕ) × (Finset B × ℕ) ↦ hg₁ i.1) (fun i ↦ hh₁ i.2)
    (fun a ↦ (hg a).comp hl₁) (fun b ↦ (hh b).comp hl₂) y
  -- compare norms, and let the net run
  have hnorm (i : (Finset A × ℕ) × (Finset B × ℕ)) :
      ‖Ψ (g i.1 ⊗ₜ h i.2 * g i.1 ⊗ₜ h i.2)‖ = ‖g i.1‖ ^ 2 * ‖h i.2‖ ^ 2 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, norm_apply_tmul_of_injective hΨ,
      (IsSelfAdjoint.of_nonneg (hg₀ i.1)).norm_mul_self,
      (IsSelfAdjoint.of_nonneg (hh₀ i.2)).norm_mul_self]
  have hG (i : (Finset A × ℕ) × (Finset B × ℕ)) : ‖Ψ (g i.1 ⊗ₜ h i.2)‖ ≤ 1 :=
    (Ψ.norm_apply_tmul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hg₁ i.1)).trans (hh₁ i.2))
  have hle := fun i ↦ norm_mul_norm_apply_mul_self_le Ψ (hG i) y (dualDistrib ℂ A B
    ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ)) y)
  simp only [hnorm] at hle
  have hg₂ := (tendsto_norm_of_tendsto_apply hφ.1 hg₁ hgφ).comp hl₁
  have hh₂ := (tendsto_norm_of_tendsto_apply hψ.1 hh₁ hhψ).comp hl₂
  simpa using le_of_tendsto_of_tendsto' (((hg₂.pow 2).mul (hh₂.pow 2)).const_mul _)
    (hexc.norm.const_add ‖Ψ y‖) hle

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

/-- **Products of positive functionals are bounded for every C*-norm**, by the product of their
norms: `‖(φ ⊗ ψ) y‖ ≤ ‖φ‖ * ‖ψ‖ * ‖Ψ y‖` for an injective star homomorphism `Ψ` from `A ⊗[ℂ] B`
into a C*-algebra. -/
theorem norm_dualDistrib_toContinuousLinearMap_le {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D}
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
      dualDistrib ℂ A B (((π.vectorPositiveFunctional ξ : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) ⊗ₜ
        ((ρ.vectorPositiveFunctional η : B →L[ℂ] ℂ) : B →ₗ[ℂ] ℂ)) x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [NonUnitalStarAlgHom.spatialTensorHom_tmul, mapLCompletion_tmul, Completion.inner_coe,
        inner_tmul, dualDistrib_apply, ← π.vectorPositiveFunctional_apply ξ a,
        ← ρ.vectorPositiveFunctional_apply η b]
      rfl
    | add x x' hx hx' => rw [map_add, add_apply, inner_add_right, hx, hx', map_add]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖π.spatialTensorHom ρ z ζ‖ ^ 2 = ‖((‖π.spatialTensorHom ρ z ζ‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 * ‖Ψ (star z * z)‖ := by
        rw [← NonUnitalStarAlgHom.inner_apply_star_mul_self_apply, hprod]
        refine (norm_dualDistrib_toContinuousLinearMap_le hΨ _ _ _).trans ?_
        gcongr <;> exact NonUnitalStarAlgHom.norm_vectorPositiveFunctional_le _ _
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
