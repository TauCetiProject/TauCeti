/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic
public import TauCeti.Analysis.CStarAlgebra.Homotopy.KTheory
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Orthogonal

/-!
# Orientation reversal on `K₁` of suspensions

A continuous map `γ : I → I` of the unit interval sending each endpoint to an endpoint induces a
`⋆`-endomorphism `f ↦ f ∘ γ` of the suspension `SA = CStarSuspension A`, viewed as the loops
`I → A` vanishing at `0` and `1` (`TauCeti.CStarSuspension.reparam`). Reparametrizations along a
homotopy of such maps are homotopic (`TauCeti.CStarSuspension.reparamHomotopy`), so they induce
the same maps on `K₀(SA)` and `K₁(SA)`.

The orientation reversal `TauCeti.CStarSuspension.symmEquiv`, `f ↦ (t ↦ f (1 - t))`, is the
reparametrization along `t ↦ 1 - t`, and it acts on `K₁(SA)` by inversion
(`TauCeti.CStarSuspension.unitizationKOne_map_symmEquiv`). The proof deforms the identity and the
reversal to the reparametrizations along `a(t) = min(1, 2t)` and `b(t) = min(1, 2 - 2t)`, which
have orthogonal ranges in `SA` and add up to the reparametrization along `t ↦ 1 - |1 - 2t|`; the
latter contracts to the zero map. On `K₁` the orthogonal sum is the product of the two maps
(`TauCeti.UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero`), so `[u] · [u ∘ (1 - ·)] = 1`.

## Main declarations

* `TauCeti.CStarSuspension.reparamHomotopy`: the homotopy between the reparametrizations along the
  two ends of a homotopy of maps of the unit interval.
* `TauCeti.CStarSuspension.unitizationKOne_map_symmEquiv`: orientation reversal acts by inversion
  on `K₁(SA)`.
-/

public section

noncomputable section

open Set unitInterval

namespace TauCeti

namespace CStarSuspension

variable {A : Type*} [NonUnitalCStarAlgebra A]

section Reparam

variable (A) in
/-- The homotopy of `⋆`-endomorphisms of `SA` given by reparametrizing along each stage
`Γ.curry s` of a homotopy `Γ` of maps sending `0` and `1` to endpoints. -/
def reparamHomotopy (Γ : C(I × I, I))
    (h0 : ∀ s, Γ.curry s 0 = 0 ∨ Γ.curry s 0 = 1)
    (h1 : ∀ s, Γ.curry s 1 = 0 ∨ Γ.curry s 1 = 1) :
    NonUnitalStarAlgHom.Homotopy (reparam A (Γ.curry 0) (h0 0) (h1 0))
      (reparam A (Γ.curry 1) (h0 1) (h1 1)) where
  toHom := ContinuousMap.nonUnitalStarAlgHomOfPointwise
    (fun f ↦ ⟨fun s ↦ reparam A (Γ.curry s) (h0 s) (h1 s) f,
      isometry_toUnitIntervalMap.isEmbedding.isInducing.continuous_iff.2 <| by
        simpa only [Function.comp_def, toUnitIntervalMap_reparam] using
          (ContinuousMap.continuous_postcomp (toUnitIntervalMap f)).comp Γ.curry.continuous⟩)
    fun s ↦ ⟨reparam A (Γ.curry s) (h0 s) (h1 s), fun _ ↦ rfl⟩
  toHom_apply_zero _ := by rw [ContinuousMap.nonUnitalStarAlgHomOfPointwise_apply]; rfl
  toHom_apply_one _ := by rw [ContinuousMap.nonUnitalStarAlgHomOfPointwise_apply]; rfl

/-- At time `s`, `reparamHomotopy` sends `f` to its reparametrization along `Γ.curry s`. -/
@[simp]
theorem reparamHomotopy_toHom_apply (Γ : C(I × I, I))
    (h0 : ∀ s, Γ.curry s 0 = 0 ∨ Γ.curry s 0 = 1)
    (h1 : ∀ s, Γ.curry s 1 = 0 ∨ Γ.curry s 1 = 1) (f : CStarSuspension A) (s : I) :
    (reparamHomotopy A Γ h0 h1).toHom f s = reparam A (Γ.curry s) (h0 s) (h1 s) f := by
  rw [reparamHomotopy, ContinuousMap.nonUnitalStarAlgHomOfPointwise_apply]; rfl

/-- The stage of `reparamHomotopy` at time `s` is the reparametrization along `Γ.curry s`. -/
@[simp]
theorem eval_reparamHomotopy (Γ : C(I × I, I))
    (h0 : ∀ s, Γ.curry s 0 = 0 ∨ Γ.curry s 0 = 1)
    (h1 : ∀ s, Γ.curry s 1 = 0 ∨ Γ.curry s 1 = 1) (s : I) :
    (reparamHomotopy A Γ h0 h1).eval s = reparam A (Γ.curry s) (h0 s) (h1 s) := by
  ext f
  simp

end Reparam

section Orientation

/-- The homotopy `(s, t) ↦ min(1, (2 - s) t)` from `t ↦ min(1, 2t)` to the identity. -/
private def homotopyLeft : C(I × I, I) :=
  ⟨fun p ↦ projIcc (0 : ℝ) 1 zero_le_one ((2 - p.1) * p.2),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The homotopy `(s, t) ↦ min(1, (2 - s)(1 - t))` from `t ↦ min(1, 2 - 2t)` to
`t ↦ 1 - t`. -/
private def homotopyRight : C(I × I, I) :=
  ⟨fun p ↦ projIcc (0 : ℝ) 1 zero_le_one ((2 - p.1) * (1 - p.2)),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The homotopy `(s, t) ↦ (1 - s)(1 - |1 - 2t|)` from `t ↦ 1 - |1 - 2t|` to `0`. -/
private def homotopyTent : C(I × I, I) :=
  ⟨fun p ↦ projIcc (0 : ℝ) 1 zero_le_one ((1 - (p.1 : ℝ)) * (1 - |1 - 2 * (p.2 : ℝ)|)),
    continuous_projIcc.comp (by fun_prop)⟩

private theorem homotopyLeft_apply (p : I × I) :
    homotopyLeft p = projIcc (0 : ℝ) 1 zero_le_one ((2 - p.1) * p.2) :=
  (rfl)

private theorem homotopyRight_apply (p : I × I) :
    homotopyRight p = projIcc (0 : ℝ) 1 zero_le_one ((2 - p.1) * (1 - p.2)) :=
  (rfl)

private theorem homotopyTent_apply (p : I × I) :
    homotopyTent p =
      projIcc (0 : ℝ) 1 zero_le_one ((1 - (p.1 : ℝ)) * (1 - |1 - 2 * (p.2 : ℝ)|)) :=
  (rfl)

private theorem homotopyLeft_zero (s : I) :
    homotopyLeft.curry s 0 = 0 ∨ homotopyLeft.curry s 0 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyLeft_apply]
    exact projIcc_of_le_left _ (by simp)

private theorem homotopyLeft_one (s : I) :
    homotopyLeft.curry s 1 = 0 ∨ homotopyLeft.curry s 1 = 1 :=
  .inr <| by
    rw [ContinuousMap.curry_apply, homotopyLeft_apply]
    exact projIcc_of_right_le _ (by simp only [Icc.coe_one, mul_one]; linarith [le_one s])

private theorem homotopyRight_zero (s : I) :
    homotopyRight.curry s 0 = 0 ∨ homotopyRight.curry s 0 = 1 :=
  .inr <| by
    rw [ContinuousMap.curry_apply, homotopyRight_apply]
    exact projIcc_of_right_le _
      (by simp only [Icc.coe_zero, sub_zero, mul_one]; linarith [le_one s])

private theorem homotopyRight_one (s : I) :
    homotopyRight.curry s 1 = 0 ∨ homotopyRight.curry s 1 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyRight_apply]
    exact projIcc_of_le_left _ (by simp)

private theorem homotopyTent_zero (s : I) :
    homotopyTent.curry s 0 = 0 ∨ homotopyTent.curry s 0 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyTent_apply]
    exact projIcc_of_le_left _ (by norm_num)

private theorem homotopyTent_one (s : I) :
    homotopyTent.curry s 1 = 0 ∨ homotopyTent.curry s 1 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyTent_apply]
    exact projIcc_of_le_left _ (by norm_num)

private theorem homotopyLeft_curry_one : homotopyLeft.curry 1 = .id I := by
  ext t : 1
  rw [ContinuousMap.curry_apply, homotopyLeft_apply, ContinuousMap.id_apply]
  norm_num [projIcc_val]

private theorem homotopyRight_curry_one : homotopyRight.curry 1 = ⟨σ, continuous_symm⟩ := by
  ext t : 1
  rw [ContinuousMap.curry_apply, homotopyRight_apply, ContinuousMap.coe_mk]
  norm_num [← coe_symm_eq, projIcc_val]

private theorem homotopyTent_curry_one : homotopyTent.curry 1 = 0 := by
  ext t : 1
  rw [ContinuousMap.curry_apply, homotopyTent_apply, ContinuousMap.zero_apply]
  exact projIcc_of_le_left _ (by norm_num)

/-- At `s = 0`, at every time one of the reparametrizations along `homotopyLeft` and
`homotopyRight` is at the endpoint `1`, and `homotopyTent` agrees with the other one. -/
private theorem left_right_tent (t : I) :
    (homotopyLeft (0, t) = 1 ∧ homotopyTent (0, t) = homotopyRight (0, t)) ∨
      (homotopyRight (0, t) = 1 ∧ homotopyTent (0, t) = homotopyLeft (0, t)) := by
  simp only [homotopyLeft_apply, homotopyRight_apply, homotopyTent_apply, Icc.coe_zero,
    sub_zero, one_mul]
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · refine .inr ⟨projIcc_of_right_le _ (by linarith), ?_⟩
    rw [abs_of_nonneg (by linarith)]
    ring_nf
  · refine .inl ⟨projIcc_of_right_le _ (by linarith), ?_⟩
    rw [abs_of_nonpos (by linarith)]
    ring_nf

/-- **Orientation reversal acts by inversion on `K₁` of a suspension.** For a class `x` of
`K₁(SA)`, the reversal `symmEquiv : f ↦ (t ↦ f (1 - t))` sends `x` to `x⁻¹`. -/
theorem unitizationKOne_map_symmEquiv (x : UnitizationKOne ℂ (CStarSuspension A)) :
    UnitizationKOne.map (symmEquiv ℂ A).toNonUnitalStarAlgHom x = x⁻¹ := by
  set α := reparam A (homotopyLeft.curry 0) (homotopyLeft_zero 0) (homotopyLeft_one 0)
  set β := reparam A (homotopyRight.curry 0) (homotopyRight_zero 0) (homotopyRight_one 0)
  set τ := reparam A (homotopyTent.curry 0) (homotopyTent_zero 0) (homotopyTent_one 0)
  have hτ : ∀ f, τ f = α f + β f := fun f ↦ toUnitIntervalMap_injective <| by
    ext t : 1
    simp only [α, β, τ, toUnitIntervalMap_reparam, map_add, ContinuousMap.add_apply,
      ContinuousMap.comp_apply, ContinuousMap.curry_apply]
    rcases left_right_tent t with ⟨h, ht⟩ | ⟨h, ht⟩ <;> simp [h, ht]
  have hαβ : ∀ f g, α f * β g = 0 := fun f g ↦ toUnitIntervalMap_injective <| by
    ext t : 1
    simp only [α, β, toUnitIntervalMap_reparam, map_mul, map_zero, ContinuousMap.mul_apply,
      ContinuousMap.comp_apply, ContinuousMap.curry_apply, ContinuousMap.zero_apply]
    rcases left_right_tent t with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hα : UnitizationKOne.map α = MonoidHom.id _ := by
    rw [NonUnitalStarAlgHom.Homotopic.unitizationKOne_map_eq
      ⟨reparamHomotopy A homotopyLeft homotopyLeft_zero homotopyLeft_one⟩]
    simp_rw [homotopyLeft_curry_one, reparam_id, UnitizationKOne.map_id]
  have hβ : UnitizationKOne.map β = UnitizationKOne.map (symmEquiv ℂ A).toNonUnitalStarAlgHom := by
    rw [NonUnitalStarAlgHom.Homotopic.unitizationKOne_map_eq
      ⟨reparamHomotopy A homotopyRight homotopyRight_zero homotopyRight_one⟩]
    simp_rw [homotopyRight_curry_one, reparam_symm]
  have hτ' : UnitizationKOne.map τ = 1 := by
    have h : NonUnitalStarAlgHom.Homotopic τ _ :=
      ⟨reparamHomotopy A homotopyTent homotopyTent_zero homotopyTent_one⟩
    simp_rw [homotopyTent_curry_one, reparam_zero] at h
    exact h.unitizationKOne_map_eq_one
  have h := UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero hτ hαβ x
  rw [hτ', hα, hβ, MonoidHom.one_apply, MonoidHom.id_apply] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end Orientation

end CStarSuspension

end TauCeti
