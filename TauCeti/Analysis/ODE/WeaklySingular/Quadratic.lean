/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.WeaklySingular.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.BilinearFixedPoint
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Quadratic Duhamel equations with a scale-invariant time weight

Let `X` be a Banach space and `Y` a normed space, let `B : X →L[ℝ] X →L[ℝ] Y` be bilinear with
`‖B x y‖ ≤ K ‖x‖ ‖y‖`, and let `S t : Y →L[ℝ] X`, `t > 0`, be strongly continuous with
`‖S t‖ ≤ C t ^ (-(1 - κ))`, where `0 < κ < 1 / 2`. This file solves the integral equation

`u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))`, `0 < t ≤ T`,

in the class of functions `u` for which `t ↦ t ^ κ • u t` is continuous on `[0, T]`. Since
`0 ^ κ = 0`, this says that `u` is continuous on `(0, T]` and that `t ^ κ ‖u t‖ → 0` as `t → 0⁺`.
The weight is scale invariant: if `u` and `v` are in the class, then `B (u s) (v s)` is
`s ^ (-2κ)` times a bounded function, and the Duhamel integral is again in the class, with

`‖t ^ κ • ∫ s in 0..t, S (t - s) (B (u s) (v s))‖ ≤ C Β(1 - 2κ, κ) K M N`

for `M` and `N` bounds on `‖s ^ κ • u s‖` and `‖s ^ κ • v s‖`. The constant does not depend on `T`,
so the bilinear fixed-point lemma gives a solution on `[0, T]` for every `T` when the free term
`U` is small. For every `U` in the class it gives a solution on a short interval, because
`t ^ κ • U t` vanishes at `t = 0`. Solutions in the class are unique, with no smallness assumption.

This is the abstract form of the Fujita–Kato method for parabolic equations with a quadratic
nonlinearity and data in a scale-invariant space, such as the Navier–Stokes equations in `L^d`.

## Main results

* `TauCeti.rpow_two_mul_smul_bilin`, `TauCeti.continuousOn_rpow_two_mul_smul_bilin`: the weight of
  a bilinear expression.
* `TauCeti.norm_rpow_smul_integral_clm_apply_bilin_le`: the bilinear estimate above, and
  `TauCeti.continuousOn_rpow_smul_integral_clm_apply_bilin`: the Duhamel integral is in the class.
* `TauCeti.exists_eq_add_integral_clm_apply_bilin`: existence for a small free term.
* `TauCeti.exists_pos_eq_add_integral_clm_apply_bilin`: existence on a short time interval.
* `TauCeti.eqOn_of_eq_add_integral_clm_apply_bilin`: uniqueness.

* `TauCeti.norm_rpow_smul_sub_le_of_eq_add_integral_clm_apply_bilin`: comparison of two
  solutions in a common small weighted ball in terms of the difference of their free terms.

## References

* T. Kato, *Strong `Lᵖ`-solutions of the Navier–Stokes equation in `ℝᵐ`*, Math. Z. 187 (1984),
  471–480.
* F. B. Weissler, *The Navier–Stokes initial value problem in `Lᵖ`*, Arch. Rational Mech. Anal. 74
  (1980), 219–230.
-/

public section

namespace TauCeti

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {S : ℝ → Y →L[ℝ] X} {B : X →L[ℝ] X →L[ℝ] Y} {u v U : ℝ → X}
  {κ C K T t : ℝ}

/-- The time weight of a bilinear expression is the product of the weights of its factors. -/
theorem rpow_two_mul_smul_bilin (B : X →L[ℝ] X →L[ℝ] Y) {s : ℝ} (hs : 0 ≤ s) (κ : ℝ) (x y : X) :
    s ^ (2 * κ) • B x y = B (s ^ κ • x) (s ^ κ • y) := by
  rw [map_smul, map_smul, smul_apply, smul_smul, mul_comm 2 κ, Real.rpow_mul hs, Real.rpow_two, sq]

/-- If `s ^ κ • u s` and `s ^ κ • v s` are continuous on `[0, T]`, so is
`s ^ (2 κ) • B (u s) (v s)`. -/
theorem continuousOn_rpow_two_mul_smul_bilin (B : X →L[ℝ] X →L[ℝ] Y)
    (hu : ContinuousOn (fun s ↦ s ^ κ • u s) (Icc 0 T))
    (hv : ContinuousOn (fun s ↦ s ^ κ • v s) (Icc 0 T)) :
    ContinuousOn (fun s ↦ s ^ (2 * κ) • B (u s) (v s)) (Icc 0 T) :=
  ((B.continuous.comp_continuousOn hu).clm_apply hv).congr fun _ hs ↦
    rpow_two_mul_smul_bilin B hs.1 κ _ _

/-- **The bilinear estimate in weighted spaces.** Let `‖S t‖ ≤ C t ^ (-(1 - κ))` for `t > 0`, with
`0 < κ < 1 / 2`, let `‖B x y‖ ≤ K ‖x‖ ‖y‖`, and let `‖s ^ κ • u s‖ ≤ M` and
`‖s ^ κ • v s‖ ≤ N` for `s ∈ [0, t]`, where `t ≥ 0`. Then
`‖t ^ κ • ∫ s in 0..t, S (t - s) (B (u s) (v s))‖ ≤ C Β(1 - 2κ, κ) K M N`. -/
theorem norm_rpow_smul_integral_clm_apply_bilin_le (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-(1 - κ))) (hK : 0 ≤ K)
    (hB : ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖) (ht : 0 ≤ t) {M N : ℝ}
    (hM : ∀ s ∈ Icc 0 t, ‖s ^ κ • u s‖ ≤ M) (hN : ∀ s ∈ Icc 0 t, ‖s ^ κ • v s‖ ≤ N) :
    ‖t ^ κ • ∫ s in 0..t, S (t - s) (B (u s) (v s))‖ ≤
      C * beta (1 - 2 * κ) κ * K * M * N := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 ht))
  have h := norm_rpow_smul_integral_clm_apply_le_beta (a := 1 - κ) (b := 2 * κ)
    (M := K * M * N) (by linarith) (by linarith) hSC ht fun s hs ↦ by
      rw [rpow_two_mul_smul_bilin B hs.1]
      exact (hB _ _).trans (by gcongr; exacts [hM s hs, hN s hs])
  rw [sub_sub_cancel, show 1 - κ + 2 * κ - 1 = κ by ring] at h
  exact h.trans_eq (by ring)

section StronglyContinuous

variable (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
  (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-(1 - κ)))
  (hu : ContinuousOn (fun s ↦ s ^ κ • u s) (Icc 0 T))

include hκ hκ' hS hSC hu

/-- The Duhamel integral of a bilinear expression in the weighted class converges. -/
theorem intervalIntegrable_clm_apply_bilin
    (hv : ContinuousOn (fun s ↦ s ^ κ • v s) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ S (t - s) (B (u s) (v s))) volume 0 t :=
  intervalIntegrable_clm_apply_of_norm_le_rpow hS hSC
    (continuousOn_rpow_two_mul_smul_bilin B hu hv) (by linarith) (by linarith) ht

/-- The Duhamel integral of a bilinear expression in the weighted class is again in the class. -/
theorem continuousOn_rpow_smul_integral_clm_apply_bilin
    (hv : ContinuousOn (fun s ↦ s ^ κ • v s) (Icc 0 T)) :
    ContinuousOn (fun t ↦ t ^ κ • ∫ s in 0..t, S (t - s) (B (u s) (v s))) (Icc 0 T) := by
  have h := continuousOn_rpow_smul_integral_clm_apply hS hSC
    (continuousOn_rpow_two_mul_smul_bilin B hu hv) (by linarith) (by linarith) (by linarith)
  rwa [show 1 - κ + 2 * κ - 1 = κ by ring] at h

/-- **Uniqueness for quadratic Duhamel equations in the weighted class.** Two solutions `u`, `v`
of `u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` on `(0, T]` for which `t ^ κ • u t` and
`t ^ κ • v t` are continuous on `[0, T]` agree on `(0, T]`. -/
theorem eqOn_of_eq_add_integral_clm_apply_bilin
    (hv : ContinuousOn (fun s ↦ s ^ κ • v s) (Icc 0 T))
    (hu_eq : ∀ t ∈ Ioc 0 T, u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)))
    (hv_eq : ∀ t ∈ Ioc 0 T, v t = U t + ∫ s in 0..t, S (t - s) (B (v s) (v s))) :
    EqOn u v (Ioc 0 T) := by
  have hw : ContinuousOn (fun s ↦ s ^ κ • (u s - v s)) (Icc 0 T) := by
    simp only [smul_sub]
    exact hu.sub hv
  -- The difference solves a linear equation whose coefficients have a vanishing weight at `0`.
  have hdiff : ∀ t ∈ Ioc 0 T, u t - v t =
      ∫ s in 0..t, S (t - s) (B (u s) (u s - v s) + B (u s - v s) (v s)) := fun t ht ↦ by
    have ht' := Ioc_subset_Icc_self ht
    rw [hu_eq t ht, hv_eq t ht, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_clm_apply_bilin hκ hκ' hS hSC hu hu ht')
      (intervalIntegrable_clm_apply_bilin hκ hκ' hS hSC hv hv ht')]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [map_sub, map_add, sub_apply]
    abel
  have hk : IntervalIntegrable
      (fun τ : ℝ ↦ C * ‖B‖ * (τ ^ (-(2 * κ)) * (1 - τ) ^ (-(1 - κ)))) volume 0 1 :=
    (intervalIntegrable_rpow_neg_mul_one_sub_rpow_neg (by linarith) (by linarith)).const_mul _
  have hzero := eqOn_zero_of_le_integral_mul_comp_mul (φ := fun s ↦ ‖s ^ κ • (u s - v s)‖) hk
    (hu.norm.add hv.norm) (by simp [Real.zero_rpow hκ.ne']) hw.norm (fun _ _ ↦ norm_nonneg _)
    fun t ht ↦ ?_
  · intro t ht
    have := hzero (Ioc_subset_Icc_self ht)
    simpa [(Real.rpow_pos_of_pos ht.1 κ).ne', sub_eq_zero] using this
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simp [Real.zero_rpow hκ.ne']
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h := norm_rpow_smul_integral_clm_apply_le (a := 1 - κ) (b := 2 * κ) (by linarith)
    (by linarith) hSC ht.1
    (f := fun s ↦ B (u s) (u s - v s) + B (u s - v s) (v s))
    (g := fun s ↦ ‖B‖ * ((‖s ^ κ • u s‖ + ‖s ^ κ • v s‖) * ‖s ^ κ • (u s - v s)‖))
    (((hu.norm.add hv.norm).mul hw.norm).const_smul ‖B‖ |>.mono hsub) fun s hs ↦ ?_
  · rw [show 1 - κ + 2 * κ - 1 = κ by ring, ← hdiff t ⟨ht₀, ht.2⟩] at h
    refine h.trans_eq (intervalIntegral.integral_congr fun τ _ ↦ ?_)
    simp only [Pi.add_apply]
    ring
  · rw [smul_add, rpow_two_mul_smul_bilin B hs.1, rpow_two_mul_smul_bilin B hs.1]
    refine (norm_add_le_of_le (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)).trans_eq ?_
    ring

end StronglyContinuous

/-! ### Existence

A function `u` in the weighted class is represented by `w t = t ^ κ • u t`, a continuous function
on `[0, T]` with `w 0 = 0`. These functions form a closed subspace of `C([0, T], X)`. -/

section Existence

/-- The continuous functions on `[0, T]` that vanish at `0`, as a closed subspace. -/
private noncomputable def vanishingAtZero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} (hT : 0 ≤ T) : Submodule ℝ C(Icc 0 T, X) :=
  (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.2 hT⟩ : Icc 0 T) :
    C(Icc 0 T, X) →L[ℝ] X).toLinearMap.ker

/-- The Banach space of continuous functions on `[0, T]` that vanish at `0`. It is a separate
type, so that instance search does not unfold the subspace inside spaces of bilinear maps. -/
private def VanishingAtZero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}
    (hT : 0 ≤ T) : Type _ :=
  vanishingAtZero X hT

variable {hT : 0 ≤ T}

private noncomputable instance : NormedAddCommGroup (VanishingAtZero X hT) :=
  inferInstanceAs (NormedAddCommGroup (vanishingAtZero X hT))

private noncomputable instance : NormedSpace ℝ (VanishingAtZero X hT) :=
  inferInstanceAs (NormedSpace ℝ (vanishingAtZero X hT))

private instance [CompleteSpace X] : CompleteSpace (VanishingAtZero X hT) :=
  (ContinuousLinearMap.isClosed_ker (ContinuousMap.evalCLM ℝ
    (⟨0, left_mem_Icc.2 hT⟩ : Icc 0 T) : C(Icc 0 T, X) →L[ℝ] X)).completeSpace_coe

/-- The inclusion of the functions vanishing at `0` into all continuous functions. -/
private noncomputable def inclₗᵢ : VanishingAtZero X hT →ₗᵢ[ℝ] C(Icc 0 T, X) :=
  (vanishingAtZero X hT).subtypeₗᵢ

private theorem inclₗᵢ_zero (w : VanishingAtZero X hT) :
    inclₗᵢ w ⟨0, left_mem_Icc.2 hT⟩ = 0 :=
  LinearMap.mem_ker.1 w.property

/-- The function `t ↦ t ^ (-κ) • w t` represented by `w`. -/
private noncomputable def unweight (κ : ℝ) (w : VanishingAtZero X hT) (t : ℝ) : X :=
  t ^ (-κ) • inclₗᵢ w (projIcc 0 T hT t)

private theorem unweight_add (κ : ℝ) (w z : VanishingAtZero X hT) (t : ℝ) :
    unweight κ (w + z) t = unweight κ w t + unweight κ z t := by
  simp [unweight]

private theorem unweight_smul (κ c : ℝ) (w : VanishingAtZero X hT) (t : ℝ) :
    unweight κ (c • w) t = c • unweight κ w t := by
  simp [unweight, smul_comm c]

private theorem rpow_smul_unweight (κ : ℝ) (w : VanishingAtZero X hT) (t : Icc 0 T) :
    (t : ℝ) ^ κ • unweight κ w t = inclₗᵢ w t := by
  rw [unweight, projIcc_val]
  rcases t.property.1.eq_or_lt with h | h
  · rw [show t = ⟨0, left_mem_Icc.2 hT⟩ from Subtype.ext h.symm, inclₗᵢ_zero, smul_zero,
      smul_zero]
  · rw [smul_smul, ← Real.rpow_add h, add_neg_cancel, Real.rpow_zero, one_smul]

private theorem continuousOn_rpow_smul_unweight (κ : ℝ) (w : VanishingAtZero X hT) :
    ContinuousOn (fun t ↦ t ^ κ • unweight κ w t) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (inclₗᵢ w).continuous.congr fun t ↦ (rpow_smul_unweight κ w t).symm

private theorem norm_rpow_smul_unweight_le (κ : ℝ) (w : VanishingAtZero X hT) :
    ∀ t ∈ Icc 0 T, ‖t ^ κ • unweight κ w t‖ ≤ ‖w‖ := fun t ht ↦ by
  rw [rpow_smul_unweight κ w ⟨t, ht⟩, ← inclₗᵢ.norm_map w]
  exact (inclₗᵢ w).norm_coe_le_norm _

/-- A function in the weighted class defines an element of the Banach space. -/
private noncomputable def weight (hT : 0 ≤ T) (hκ : 0 < κ)
    (hu : ContinuousOn (fun t ↦ t ^ κ • u t) (Icc 0 T)) : VanishingAtZero X hT :=
  ⟨⟨fun t ↦ (t : ℝ) ^ κ • u t, continuousOn_iff_continuous_domRestrict.1 hu⟩,
    LinearMap.mem_ker.2 ((congrArg (· • u 0) (Real.zero_rpow hκ.ne')).trans (zero_smul ℝ _))⟩

private theorem inclₗᵢ_weight (hT : 0 ≤ T) (hκ : 0 < κ)
    (hu : ContinuousOn (fun t ↦ t ^ κ • u t) (Icc 0 T)) (t : Icc 0 T) :
    inclₗᵢ (weight hT hκ hu) t = (t : ℝ) ^ κ • u t := rfl

private theorem norm_weight_le (hT : 0 ≤ T) (hκ : 0 < κ)
    (hu : ContinuousOn (fun t ↦ t ^ κ • u t) (Icc 0 T)) {M : ℝ}
    (hM : ∀ t ∈ Icc 0 T, ‖t ^ κ • u t‖ ≤ M) : ‖weight hT hκ hu‖ ≤ M := by
  rw [← inclₗᵢ.norm_map]
  exact (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hM 0 (left_mem_Icc.2 hT)))).2 fun t ↦
    hM t t.property

/-- Elements of the Banach space are determined by their values. -/
private theorem VanishingAtZero.ext {w z : VanishingAtZero X hT}
    (h : ∀ t, inclₗᵢ w t = inclₗᵢ z t) : w = z :=
  inclₗᵢ.injective (ContinuousMap.ext h)

variable (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
  (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-(1 - κ)))

include hκ hκ' hS hSC

/-- The Duhamel term as a continuous bilinear map on the Banach space. -/
private theorem exists_duhamel_bilin (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hB : ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖) :
    ∃ D : VanishingAtZero X hT →L[ℝ] VanishingAtZero X hT →L[ℝ] VanishingAtZero X hT,
      (∀ w z, ‖D w z‖ ≤ C * beta (1 - 2 * κ) κ * K * ‖w‖ * ‖z‖) ∧
      ∀ w z (t : Icc 0 T), inclₗᵢ (D w z) t =
        (t : ℝ) ^ κ • ∫ s in 0..(t : ℝ), S (t - s) (B (unweight κ w s) (unweight κ z s)) := by
  have hcont (w z : VanishingAtZero X hT) := continuousOn_rpow_smul_integral_clm_apply_bilin
    (B := B) hκ hκ' hS hSC (continuousOn_rpow_smul_unweight κ w)
    (continuousOn_rpow_smul_unweight κ z)
  have hint (w z : VanishingAtZero X hT) (t : Icc 0 T) := intervalIntegrable_clm_apply_bilin
    (B := B) hκ hκ' hS hSC (continuousOn_rpow_smul_unweight κ w)
    (continuousOn_rpow_smul_unweight κ z) t.property
  let D : VanishingAtZero X hT →ₗ[ℝ] VanishingAtZero X hT →ₗ[ℝ] VanishingAtZero X hT :=
    LinearMap.mk₂ ℝ (fun w z ↦ weight hT hκ (hcont w z))
      (fun w₁ w₂ z ↦ VanishingAtZero.ext fun t ↦ by
        simp only [map_add, ContinuousMap.add_apply, inclₗᵢ_weight, ← smul_add, unweight_add,
          add_apply, ← intervalIntegral.integral_add (hint w₁ z t) (hint w₂ z t)])
      (fun c w z ↦ VanishingAtZero.ext fun t ↦ by
        simp only [map_smul, ContinuousMap.smul_apply, inclₗᵢ_weight, unweight_smul, smul_apply,
          intervalIntegral.integral_smul, smul_comm c])
      (fun w z₁ z₂ ↦ VanishingAtZero.ext fun t ↦ by
        simp only [map_add, ContinuousMap.add_apply, inclₗᵢ_weight, ← smul_add, unweight_add,
          ← intervalIntegral.integral_add (hint w z₁ t) (hint w z₂ t)])
      (fun c w z ↦ VanishingAtZero.ext fun t ↦ by
        simp only [map_smul, ContinuousMap.smul_apply, inclₗᵢ_weight, unweight_smul,
          intervalIntegral.integral_smul, smul_comm c])
  have hD (w z : VanishingAtZero X hT) :
      ‖D w z‖ ≤ C * beta (1 - 2 * κ) κ * K * ‖w‖ * ‖z‖ :=
    norm_weight_le hT hκ (hcont w z) fun t ht ↦
      norm_rpow_smul_integral_clm_apply_bilin_le hκ hκ' hSC hK hB ht.1
        (fun s hs ↦ norm_rpow_smul_unweight_le κ w s (Icc_subset_Icc_right ht.2 hs))
        fun s hs ↦ norm_rpow_smul_unweight_le κ z s (Icc_subset_Icc_right ht.2 hs)
  exact ⟨D.mkContinuous₂ _ hD, hD, fun w z t ↦ inclₗᵢ_weight hT hκ (hcont w z) t⟩

omit hκ' hS hSC in
private theorem incl_weight_sub_duhamel (hT : 0 ≤ T)
    (D : VanishingAtZero X hT →L[ℝ] VanishingAtZero X hT →L[ℝ] VanishingAtZero X hT)
    (hDt : ∀ w z (t : Icc 0 T), inclₗᵢ (D w z) t =
      (t : ℝ) ^ κ • ∫ s in 0..(t : ℝ), S (t - s) (B (unweight κ w s) (unweight κ z s)))
    {f F : ℝ → X} (hf : ContinuousOn (fun s ↦ s ^ κ • f s) (Icc 0 T))
    (heq : ∀ s ∈ Ioc 0 T, f s = F s + ∫ z in 0..s, S (s - z) (B (f z) (f z)))
    (s : Icc 0 T) : inclₗᵢ (weight hT hκ hf - D (weight hT hκ hf) (weight hT hκ hf)) s =
      (s : ℝ) ^ κ • F s := by
  rw [map_sub, ContinuousMap.sub_apply, inclₗᵢ_weight, hDt]
  rcases s.property.1.eq_or_lt with hzero | hpos
  · simp [← hzero, Real.zero_rpow hκ.ne']
  have he (z : ℝ) (hz : z ∈ Ioc 0 (s : ℝ)) : unweight κ (weight hT hκ hf) z = f z := by
    let a : Icc 0 T := ⟨z, hz.1.le, hz.2.trans s.property.2⟩
    exact smul_right_injective X (Real.rpow_pos_of_pos hz.1 κ).ne'
      ((rpow_smul_unweight κ (weight hT hκ hf) a).trans (inclₗᵢ_weight hT hκ hf a))
  have heI : (∫ z in 0..(s : ℝ), S (s - z)
      (B (unweight κ (weight hT hκ hf) z) (unweight κ (weight hT hκ hf) z))) =
      ∫ z in 0..(s : ℝ), S (s - z) (B (f z) (f z)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le s.property.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    simp only [he z hz]
  rw [heI, ← smul_sub, sub_eq_iff_eq_add.mpr (heq _ ⟨hpos, s.property.2⟩)]

variable [CompleteSpace X] (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖)

include hK hB

/-- **Existence for quadratic Duhamel equations with a small free term.** Let `t ^ κ • U t` be
continuous on `[0, T]` and bounded by `M`, where `‖B x y‖ ≤ K ‖x‖ ‖y‖` and
`4 C Β(1 - 2κ, κ) K M < 1`. Then
`u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` has a solution on `(0, T]` for which
`t ^ κ • u t` is continuous on `[0, T]` and bounded by `2 M`. -/
theorem exists_eq_add_integral_clm_apply_bilin
    (hU : ContinuousOn (fun t ↦ t ^ κ • U t) (Icc 0 T)) {M : ℝ}
    (hM : ∀ t ∈ Icc 0 T, ‖t ^ κ • U t‖ ≤ M)
    (hsmall : 4 * (C * beta (1 - 2 * κ) κ * K) * M < 1) :
    ∃ u : ℝ → X, ContinuousOn (fun t ↦ t ^ κ • u t) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ‖t ^ κ • u t‖ ≤ 2 * M) ∧
      ∀ t ∈ Ioc 0 T, u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, by simp [Icc_eq_empty_of_lt hT], by simp [Icc_eq_empty_of_lt hT],
      by simp [Ioc_eq_empty_of_le hT.le]⟩
  obtain ⟨D, hD, hDt⟩ := exists_duhamel_bilin hκ hκ' hS hSC hT hK hB
  have hC := nonneg_of_norm_le_rpow hSC
  have hη : 0 ≤ C * beta (1 - 2 * κ) κ * K := by
    have := (beta_pos (α := 1 - 2 * κ) (by linarith) hκ).le
    positivity
  have hUM := norm_weight_le hT hκ hU hM
  obtain ⟨w, hw, hwM, -⟩ := D.exists_add_apply_apply_eq hη hD (a := weight hT hκ hU)
    ((mul_le_mul_of_nonneg_left hUM (by positivity)).trans_lt hsmall)
  refine ⟨unweight κ w, continuousOn_rpow_smul_unweight κ w, fun t ht ↦
    (norm_rpow_smul_unweight_le κ w t ht).trans (hwM.trans (by gcongr)), fun t ht ↦ ?_⟩
  have ht' := Ioc_subset_Icc_self ht
  have h := DFunLike.congr_fun (congrArg inclₗᵢ hw) ⟨t, ht'⟩
  rw [map_add, ContinuousMap.add_apply, inclₗᵢ_weight, hDt, ← smul_add,
    ← rpow_smul_unweight κ w] at h
  exact (smul_right_injective X (Real.rpow_pos_of_pos ht.1 κ).ne' h).symm

/-- **Local existence for quadratic Duhamel equations.** Let `T > 0` and let `t ^ κ • U t` be
continuous on `[0, T]`. Then, for some `T' ∈ (0, T]`,
`u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` has a solution on `(0, T']` for which
`t ^ κ • u t` is continuous on `[0, T']`. -/
theorem exists_pos_eq_add_integral_clm_apply_bilin (hT : 0 < T)
    (hU : ContinuousOn (fun t ↦ t ^ κ • U t) (Icc 0 T)) :
    ∃ T' ∈ Ioc 0 T, ∃ u : ℝ → X, ContinuousOn (fun t ↦ t ^ κ • u t) (Icc 0 T') ∧
      ∀ t ∈ Ioc 0 T', u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)) := by
  have hlim : Tendsto (fun M : ℝ ↦ 4 * (C * beta (1 - 2 * κ) κ * K) * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.const_mul (4 * (C * beta (1 - 2 * κ) κ * K))).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  obtain ⟨M, hM, hM₀⟩ := ((hlim.eventually_lt_const one_pos).and self_mem_nhdsWithin).exists
  have hU₀ : Tendsto (fun t ↦ ‖t ^ κ • U t‖) (𝓝[Icc 0 T] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hκ.ne'] using (hU 0 (left_mem_Icc.2 hT.le)).tendsto.norm
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hU₀.eventually_le_const hM₀)
  have hT' : min T (δ / 2) ∈ Ioc 0 T := ⟨lt_min hT (half_pos hδ), min_le_left _ _⟩
  have hUM : ∀ t ∈ Icc 0 (min T (δ / 2)), ‖t ^ κ • U t‖ ≤ M := fun t ht ↦ by
    refine hsub ⟨?_, ht.1, ht.2.trans hT'.2⟩
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_right T (δ / 2))]
  obtain ⟨u, hu, -, hu'⟩ := exists_eq_add_integral_clm_apply_bilin hκ hκ' hS hSC hK hB
    (hU.mono (Icc_subset_Icc_right hT'.2)) hUM hM
  exact ⟨_, hT', u, hu, hu'⟩

end Existence

variable {V : ℝ → X} {M δ : ℝ}

/-- If two weighted solutions have norms at most `M` and `2 C Β(1 - 2κ, κ) K M ≤ 1/2`,
a bound `δ` on the weighted difference of the free terms gives the bound `2δ` on the
weighted difference of the solutions throughout the common interval. -/
theorem norm_rpow_smul_sub_le_of_eq_add_integral_clm_apply_bilin
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
    (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-(1 - κ))) (hK : 0 ≤ K)
    (hB : ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖)
    (hu : ContinuousOn (fun s ↦ s ^ κ • u s) (Icc 0 T))
    (hv : ContinuousOn (fun s ↦ s ^ κ • v s) (Icc 0 T))
    (huM : ∀ s ∈ Icc 0 T, ‖s ^ κ • u s‖ ≤ M) (hvM : ∀ s ∈ Icc 0 T, ‖s ^ κ • v s‖ ≤ M)
    (hUV : ∀ s ∈ Icc 0 T, ‖s ^ κ • (U s - V s)‖ ≤ δ)
    (hu_eq : ∀ t ∈ Ioc 0 T, u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)))
    (hv_eq : ∀ t ∈ Ioc 0 T, v t = V t + ∫ s in 0..t, S (t - s) (B (v s) (v s)))
    (hsmall : 2 * (C * beta (1 - 2 * κ) κ * K) * M ≤ 1 / 2) :
    ∀ t ∈ Icc 0 T, ‖t ^ κ • (u t - v t)‖ ≤ 2 * δ := by
  intro t ht
  have hT := ht.1.trans ht.2
  obtain ⟨D, hD, hDt⟩ := exists_duhamel_bilin hκ hκ' hS hSC hT hK hB
  have hη : 0 ≤ C * beta (1 - 2 * κ) κ * K := by
    have := nonneg_of_norm_le_rpow hSC
    have := (beta_pos (α := 1 - 2 * κ) (by linarith) hκ).le
    positivity
  let x := weight hT hκ hu
  let y := weight hT hκ hv
  have hab : ‖(x - D x x) - (y - D y y)‖ ≤ δ := by
    rw [← inclₗᵢ.norm_map]
    apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hUV t ht))).2
    intro s
    rw [map_sub, ContinuousMap.sub_apply, incl_weight_sub_duhamel hκ hT D hDt hu hu_eq,
      incl_weight_sub_duhamel hκ hT D hDt hv hv_eq, ← smul_sub]
    exact hUV s s.property
  have hcoeff : ‖D‖ * (‖x‖ + ‖y‖) ≤ 1 / 2 := calc
    _ ≤ (C * beta (1 - 2 * κ) κ * K) * (M + M) :=
      mul_le_mul (ContinuousLinearMap.opNorm_le_bound₂ D hη hD)
        (add_le_add (norm_weight_le hT hκ hu huM) (norm_weight_le hT hκ hv hvM))
        (by positivity) hη
    _ ≤ _ := by linarith
  have hcomp := (D.one_sub_mul_norm_sub_le_norm_sub
    (sub_add_cancel x _) (sub_add_cancel y _)).trans hab
  have hxy : ‖x - y‖ ≤ 2 * δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (norm_nonneg (x - y))]
  have heval := (inclₗᵢ (x - y)).norm_coe_le_norm (⟨t, ht⟩ : Icc 0 T)
  rw [inclₗᵢ.norm_map, map_sub, ContinuousMap.sub_apply, inclₗᵢ_weight, inclₗᵢ_weight,
    ← smul_sub] at heval
  exact heval.trans hxy

end TauCeti
