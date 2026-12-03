/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Orthogonal

/-!
# Orientation reversal on `K₁` of suspensions

A continuous map `γ : I → I` of the unit interval sending each endpoint to an endpoint induces a
`⋆`-endomorphism `f ↦ f ∘ γ` of the suspension `SA = CStarSuspension A`, viewed as the loops
`I → A` vanishing at `0` and `1` (`TauCeti.CStarSuspension.reparam`). Reparametrizations along a
homotopy of such maps induce the same map on `K₁(SA)` (`TauCeti.CStarSuspension.map_reparam_eq`).

The orientation reversal `TauCeti.CStarSuspension.symmEquiv`, `f ↦ (t ↦ f (1 - t))`, is the
reparametrization along `t ↦ 1 - t`, and it acts on `K₁(SA)` by inversion
(`TauCeti.CStarSuspension.unitizationKOne_map_symmEquiv`). The proof deforms the identity and the
reversal to the reparametrizations along `a(t) = min(1, 2t)` and `b(t) = min(1, 2 - 2t)`, which
have orthogonal ranges in `SA` and add up to the reparametrization along `t ↦ 1 - |1 - 2t|`; the
latter contracts to the zero map. On `K₁` the orthogonal sum is the product of the two maps
(`TauCeti.UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero`), so `[u] · [u ∘ (1 - ·)] = 1`.

This is the action of orientation reversal on suspension classes in OperatorKTheory K2.3.

## Main declarations

* `TauCeti.CStarSuspension.reparam`: the reparametrization `⋆`-endomorphism of `SA`.
* `TauCeti.CStarSuspension.map_reparam_eq`: homotopy invariance on `K₁`.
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

/-- A loop vanishing at `0` and `1` vanishes at every endpoint. -/
private theorem toUnitIntervalMap_apply_of_endpoint (f : CStarSuspension A) {t : I}
    (ht : t = 0 ∨ t = 1) : toUnitIntervalMap f t = 0 := by
  rcases ht with rfl | rfl <;> simp

variable (A) in
/-- The reparametrization `f ↦ f ∘ γ` of the suspension along a continuous map `γ : I → I` sending
`0` and `1` to endpoints, a `⋆`-endomorphism of `CStarSuspension A`. -/
def reparam (γ : C(I, I)) (h0 : γ 0 = 0 ∨ γ 0 = 1) (h1 : γ 1 = 0 ∨ γ 1 = 1) :
    CStarSuspension A →⋆ₙₐ[ℂ] CStarSuspension A where
  toFun f := ofUnitIntervalMap ((toUnitIntervalMap f).comp γ)
    (toUnitIntervalMap_apply_of_endpoint f h0) (toUnitIntervalMap_apply_of_endpoint f h1)
  map_smul' c f := toUnitIntervalMap_injective <| by
    simp only [toUnitIntervalMap_ofUnitIntervalMap, map_smul]
    rfl
  map_zero' := toUnitIntervalMap_injective <| by
    simp only [toUnitIntervalMap_ofUnitIntervalMap, map_zero]
    rfl
  map_add' f g := toUnitIntervalMap_injective <| by
    simp only [toUnitIntervalMap_ofUnitIntervalMap, map_add]
    rfl
  map_mul' f g := toUnitIntervalMap_injective <| by
    simp only [toUnitIntervalMap_ofUnitIntervalMap, map_mul]
    rfl
  map_star' f := toUnitIntervalMap_injective <| by
    simp only [toUnitIntervalMap_ofUnitIntervalMap, map_star]
    rfl

@[simp]
theorem toUnitIntervalMap_reparam (γ : C(I, I)) (h0 : γ 0 = 0 ∨ γ 0 = 1)
    (h1 : γ 1 = 0 ∨ γ 1 = 1) (f : CStarSuspension A) :
    toUnitIntervalMap (reparam A γ h0 h1 f) = (toUnitIntervalMap f).comp γ :=
  toUnitIntervalMap_ofUnitIntervalMap _ _ _

/-- Reparametrizing along the identity is the identity. -/
theorem reparam_id :
    reparam A (.id I) (.inl rfl) (.inr rfl) = NonUnitalStarAlgHom.id ℂ (CStarSuspension A) :=
  NonUnitalStarAlgHom.ext fun f ↦ toUnitIntervalMap_injective (by simp)

/-- Reparametrizing along `t ↦ 1 - t` is the orientation reversal `symmEquiv`. -/
theorem reparam_symm :
    reparam A ⟨σ, continuous_symm⟩ (.inr symm_zero) (.inl symm_one) =
      (symmEquiv ℂ A).toNonUnitalStarAlgHom :=
  NonUnitalStarAlgHom.ext fun f ↦ toUnitIntervalMap_injective (by simp)

/-- Reparametrizing along the constant map `0` is the zero map. -/
theorem reparam_const_zero :
    reparam A (.const I 0) (.inl rfl) (.inl rfl) = 0 :=
  NonUnitalStarAlgHom.ext fun f ↦ toUnitIntervalMap_injective (by ext; simp)

/-- **Homotopy invariance of reparametrizations on `K₁`.** Reparametrizations along the two ends
of a homotopy `Γ` of maps sending `0` and `1` to endpoints induce the same map on `K₁(SA)`. -/
theorem map_reparam_eq (Γ : C(I × I, I)) (h0 : ∀ s, Γ.curry s 0 = 0 ∨ Γ.curry s 0 = 1)
    (h1 : ∀ s, Γ.curry s 1 = 0 ∨ Γ.curry s 1 = 1) :
    UnitizationKOne.map (reparam A (Γ.curry 0) (h0 0) (h1 0)) =
      UnitizationKOne.map (reparam A (Γ.curry 1) (h0 1) (h1 1)) :=
  UnitizationKOne.map_eq_of_continuous (φ := fun s ↦ reparam A (Γ.curry s) (h0 s) (h1 s))
    fun f ↦ continuous_ofUnitIntervalMap
      ((ContinuousMap.continuous_postcomp (toUnitIntervalMap f)).comp Γ.curry.continuous) _ _

end Reparam

section Orientation

/-- Clamping a real number into the unit interval. -/
private abbrev clamp (x : ℝ) : I := projIcc 0 1 zero_le_one x

private theorem continuous_clamp : Continuous clamp := continuous_projIcc

private theorem clamp_of_le_zero {x : ℝ} (hx : x ≤ 0) : clamp x = 0 :=
  projIcc_of_le_left _ hx

private theorem clamp_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp x = 1 :=
  projIcc_of_right_le _ hx

private theorem clamp_coe (t : I) : clamp t = t :=
  projIcc_val _ t

/-- The homotopy `(s, t) ↦ min(1, (2 - s) t)` from `t ↦ min(1, 2t)` to the identity. -/
private def homotopyLeft : C(I × I, I) :=
  ⟨fun p ↦ clamp ((2 - p.1) * p.2), continuous_clamp.comp (by fun_prop)⟩

/-- The homotopy `(s, t) ↦ min(1, (2 - s)(1 - t))` from `t ↦ min(1, 2 - 2t)` to `t ↦ 1 - t`. -/
private def homotopyRight : C(I × I, I) :=
  ⟨fun p ↦ clamp ((2 - p.1) * (1 - p.2)), continuous_clamp.comp (by fun_prop)⟩

/-- The homotopy `(s, t) ↦ (1 - s)(1 - |1 - 2t|)` from `t ↦ 1 - |1 - 2t|` to `0`. -/
private def homotopyTent : C(I × I, I) :=
  ⟨fun p ↦ clamp ((1 - (p.1 : ℝ)) * (1 - |1 - 2 * (p.2 : ℝ)|)),
    continuous_clamp.comp (by fun_prop)⟩

private theorem homotopyLeft_apply (p : I × I) :
    homotopyLeft p = clamp ((2 - p.1) * p.2) :=
  (rfl)

private theorem homotopyRight_apply (p : I × I) :
    homotopyRight p = clamp ((2 - p.1) * (1 - p.2)) :=
  (rfl)

private theorem homotopyTent_apply (p : I × I) :
    homotopyTent p = clamp ((1 - (p.1 : ℝ)) * (1 - |1 - 2 * (p.2 : ℝ)|)) :=
  (rfl)

private theorem homotopyLeft_zero (s : I) :
    homotopyLeft.curry s 0 = 0 ∨ homotopyLeft.curry s 0 = 1 :=
  .inl <| by rw [ContinuousMap.curry_apply, homotopyLeft_apply]; exact clamp_of_le_zero (by simp)

private theorem homotopyLeft_one (s : I) :
    homotopyLeft.curry s 1 = 0 ∨ homotopyLeft.curry s 1 = 1 :=
  .inr <| by
    rw [ContinuousMap.curry_apply, homotopyLeft_apply]
    exact clamp_of_one_le (by simp only [Icc.coe_one, mul_one]; linarith [le_one s])

private theorem homotopyRight_zero (s : I) :
    homotopyRight.curry s 0 = 0 ∨ homotopyRight.curry s 0 = 1 :=
  .inr <| by
    rw [ContinuousMap.curry_apply, homotopyRight_apply]
    exact clamp_of_one_le (by simp only [Icc.coe_zero, sub_zero, mul_one]; linarith [le_one s])

private theorem homotopyRight_one (s : I) :
    homotopyRight.curry s 1 = 0 ∨ homotopyRight.curry s 1 = 1 :=
  .inl <| by rw [ContinuousMap.curry_apply, homotopyRight_apply]; exact clamp_of_le_zero (by simp)

private theorem homotopyTent_zero (s : I) :
    homotopyTent.curry s 0 = 0 ∨ homotopyTent.curry s 0 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyTent_apply]
    exact clamp_of_le_zero (by norm_num)

private theorem homotopyTent_one (s : I) :
    homotopyTent.curry s 1 = 0 ∨ homotopyTent.curry s 1 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyTent_apply]
    exact clamp_of_le_zero (by norm_num)

private theorem homotopyLeft_curry_one : homotopyLeft.curry 1 = .id I := by
  ext t : 1
  rw [ContinuousMap.curry_apply, homotopyLeft_apply, ContinuousMap.id_apply]
  norm_num [clamp_coe]

private theorem homotopyRight_curry_one : homotopyRight.curry 1 = ⟨σ, continuous_symm⟩ := by
  ext t : 1
  rw [ContinuousMap.curry_apply, homotopyRight_apply, ContinuousMap.coe_mk]
  norm_num
  rw [← coe_symm_eq, clamp_coe]

private theorem homotopyTent_curry_one : homotopyTent.curry 1 = .const I 0 := by
  ext t : 1
  rw [ContinuousMap.curry_apply, homotopyTent_apply, ContinuousMap.const_apply]
  exact clamp_of_le_zero (by norm_num)

/-- At `s = 0`, at every time one of the reparametrizations along `homotopyLeft` and
`homotopyRight` is at the endpoint `1`, and `homotopyTent` agrees with the other one. -/
private theorem left_right_tent (t : I) :
    (homotopyLeft (0, t) = 1 ∧ homotopyTent (0, t) = homotopyRight (0, t)) ∨
      (homotopyRight (0, t) = 1 ∧ homotopyTent (0, t) = homotopyLeft (0, t)) := by
  simp only [homotopyLeft_apply, homotopyRight_apply, homotopyTent_apply, Icc.coe_zero,
    sub_zero, one_mul]
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · refine .inr ⟨clamp_of_one_le (by linarith), ?_⟩
    rw [abs_of_nonneg (by linarith)]
    ring_nf
  · refine .inl ⟨clamp_of_one_le (by linarith), ?_⟩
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
    rw [map_reparam_eq homotopyLeft homotopyLeft_zero homotopyLeft_one]
    simp_rw [homotopyLeft_curry_one, reparam_id, UnitizationKOne.map_id]
  have hβ : UnitizationKOne.map β = UnitizationKOne.map (symmEquiv ℂ A).toNonUnitalStarAlgHom := by
    rw [map_reparam_eq homotopyRight homotopyRight_zero homotopyRight_one]
    simp_rw [homotopyRight_curry_one, reparam_symm]
  have hτ' : UnitizationKOne.map τ = 1 := by
    rw [map_reparam_eq homotopyTent homotopyTent_zero homotopyTent_one]
    simp_rw [homotopyTent_curry_one, reparam_const_zero, UnitizationKOne.map_zero_eq_one]
  have h := UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero hτ hαβ x
  rw [hτ', hα, hβ, MonoidHom.one_apply, MonoidHom.id_apply] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end Orientation

end CStarSuspension

end TauCeti
