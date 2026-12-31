/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.PartiallyPeriodic.Energy
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.ODE.Gronwall.Forcing

/-!
# The `L²` estimate and uniqueness in partially periodic Sobolev spaces

Let `L = A⁰ ∂ₜ + Σⱼ Aʲ ∂ⱼ + B` be a linear symmetric hyperbolic operator with `A⁰ ≥ λ > 0` and
bounded `Λ`-periodic coefficients on `[t₁, t₂] × ℝⁿ`. The energy identity gives, for `s` and `t` in
`[t₁, t₂]` in either order and `W ∈ C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)`,

    ‖W(t)‖ ≤ C e^{C |t - s|} (‖W(s)‖ + |∫ₛᵗ ‖L W‖|)

in the norm of `L²_Λ`. Hence a solution of the linear Cauchy problem in this class is unique.

## Main results

* `LinearSystem.HasBoundedPeriodicCoeffs.norm_le_exp_mul`: the estimate with explicit constants.
* `LinearSystem.exists_norm_le_mul_exp`: the estimate with one constant `C`, depending only on the
  dimensions, on `λ` and on a bound for the entries of `A⁰`, `∂ₜA⁰`, `∂ⱼAʲ` and `B`.
* `LinearSystem.HasBoundedPeriodicCoeffs.eqOn_of_sobolevSource_eq`: uniqueness.

## References

* K. O. Friedrichs, *Symmetric Hyperbolic Linear Differential Equations* (1954), pp. 345–392.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space Variables*,
  Springer (1984), Chapter 2, §2.1.
-/

public section

open Matrix MeasureTheory Set
open TauCeti.PartiallyPeriodicSobolev
open scoped InnerProductSpace

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {S : LinearSystem n N} {t₁ t₂ s t : ℝ} {V W : ℝ → sobolevSpaceVec Λ 1 N}

namespace LinearSystem.HasBoundedPeriodicCoeffs

/-- The square root of the energy bounds the `L²` norm if `A⁰ ≥ lowerBound` at the time `t`. -/
theorem sqrt_mul_norm_le_sqrt_sobolevEnergy (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    {lowerBound : ℝ} (ht : t ∈ Icc t₁ t₂)
    (h : ∀ x, ∀ ξ : Fin N → ℝ, lowerBound * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ))
    (w : sobolevSpaceVec Λ 0 N) : √lowerBound * ‖w‖ ≤ √(S.sobolevEnergy t w) := by
  rcases le_total lowerBound 0 with hl | hl
  · rw [Real.sqrt_eq_zero_of_nonpos hl, zero_mul]
    exact Real.sqrt_nonneg _
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hl]
  exact hS.mul_norm_sq_le_sobolevEnergy ht h w

/-- The derivative of the energy in terms of the energy: for a source `g`,
`|⟪w, K w⟫ + 2 ⟪w, g⟫| ≤ 2 (κ / (2 λ) E + ‖g‖ √E / √λ)`. -/
private theorem abs_energyDeriv_le (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) {lowerBound κ : ℝ}
    (hl : 0 < lowerBound) (hκ0 : 0 ≤ κ) (ht : t ∈ Ioo t₁ t₂)
    (h : ∀ x, ∀ ξ : Fin N → ℝ, lowerBound * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ))
    (hκ : ∀ x, ∀ ξ : Fin N → ℝ, |ξ ⬝ᵥ (S.energyMatrix t x *ᵥ ξ)| ≤ κ * (ξ ⬝ᵥ ξ))
    (w g : sobolevSpaceVec Λ 0 N) :
    |⟪w, mulVecL (S.energyMatrix t) w⟫_ℝ + 2 * ⟪w, g⟫_ℝ| ≤
      2 * (κ / (2 * lowerBound) * S.sobolevEnergy t w +
        (√lowerBound)⁻¹ * ‖g‖ * √(S.sobolevEnergy t w)) := by
  have ht' := Ioo_subset_Icc_self ht
  have hK := abs_inner_mulVecL_self_le (hS.isMultiplier_energyMatrix ht) (.of_forall hκ) w
  have h₁ : κ * ‖w‖ ^ 2 ≤ κ / lowerBound * S.sobolevEnergy t w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by linarith [hS.mul_norm_sq_le_sobolevEnergy ht' h w]) hκ0
  have h₂ : ‖w‖ ≤ (√lowerBound)⁻¹ * √(S.sobolevEnergy t w) := by
    rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hl), mul_comm]
    exact hS.sqrt_mul_norm_le_sqrt_sobolevEnergy ht' h w
  have h₃ : |⟪w, g⟫_ℝ| ≤ (√lowerBound)⁻¹ * √(S.sobolevEnergy t w) * ‖g‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  calc _ ≤ |⟪w, mulVecL (S.energyMatrix t) w⟫_ℝ| + 2 * |⟪w, g⟫_ℝ| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_two])
    _ ≤ κ / lowerBound * S.sobolevEnergy t w +
        2 * ((√lowerBound)⁻¹ * √(S.sobolevEnergy t w) * ‖g‖) := by
      linarith [hK.trans h₁]
    _ = _ := by field_simp

/-- **The `L²` estimate** for a linear symmetric hyperbolic operator, in both directions of time.
On the slab, let `0 < lowerBound ≤ A⁰ ≤ upperBound`, let the principal coefficients be symmetric at
the interior times and let `|⟪ξ, K ξ⟫| ≤ κ |ξ|²` for the energy matrix `K`. Then, for
`s, t ∈ [t₁, t₂]` and `W ∈ C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)`,
`‖W t‖ ≤ exp (κ / (2 lowerBound) |t - s|) (√(upperBound / lowerBound) ‖W s‖ +
lowerBound⁻¹ |∫ₛᵗ ‖L W‖|)` in the norm of `L²_Λ`. -/
theorem norm_le_exp_mul (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (hW : IsSobolevCurve t₁ t₂ W)
    {lowerBound upperBound κ : ℝ} (hl : 0 < lowerBound) (hκ0 : 0 ≤ κ)
    (hsym₀ : ∀ t ∈ Ioo t₁ t₂, ∀ x, (S.A0 t x).IsSymm)
    (hsym : ∀ j, ∀ t ∈ Ioo t₁ t₂, ∀ x, (S.A j t x).IsSymm)
    (hlower : ∀ t ∈ Icc t₁ t₂, ∀ x, ∀ ξ : Fin N → ℝ,
      lowerBound * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ))
    (hupper : ∀ t ∈ Icc t₁ t₂, ∀ x, ∀ ξ : Fin N → ℝ,
      ξ ⬝ᵥ (S.A0 t x *ᵥ ξ) ≤ upperBound * (ξ ⬝ᵥ ξ))
    (hκ : ∀ t ∈ Ioo t₁ t₂, ∀ x, ∀ ξ : Fin N → ℝ,
      |ξ ⬝ᵥ (S.energyMatrix t x *ᵥ ξ)| ≤ κ * (ξ ⬝ᵥ ξ))
    (hs : s ∈ Icc t₁ t₂) (ht : t ∈ Icc t₁ t₂) :
    ‖inclusionVec N zero_le_one (W t)‖ ≤ Real.exp (κ / (2 * lowerBound) * |t - s|) *
      (√(upperBound / lowerBound) * ‖inclusionVec N zero_le_one (W s)‖ +
        lowerBound⁻¹ * |∫ r in s..t, ‖S.sobolevSource t₁ t₂ W r‖|) := by
  have hl' : 0 < √lowerBound := Real.sqrt_pos.2 hl
  have hsource := (hS.continuousOn_sobolevSource hW).norm
  have key := sqrt_le_exp_mul_add_abs_integral_of_abs_deriv_le (K := κ / (2 * lowerBound))
    (δ := fun r ↦ (√lowerBound)⁻¹ * ‖S.sobolevSource t₁ t₂ W r‖)
    (hS.continuousOn_sobolevEnergy hW.contDiffOn.continuousOn)
    (fun r hr ↦ hS.hasDerivAt_sobolevEnergy hW hr (hsym₀ r hr) fun j ↦ hsym j r hr)
    (fun r hr ↦ (by positivity : (0 : ℝ) ≤ _).trans
      (hS.mul_norm_sq_le_sobolevEnergy hr (hlower r hr) _))
    (hsource.integrableOn_Icc.const_mul _) (by positivity) (fun r _ ↦ by positivity)
    (fun r hr ↦ ?_) hs ht
  · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos (inv_pos.2 hl')] at key
    have hup : √(S.sobolevEnergy s (inclusionVec N zero_le_one (W s))) ≤
        √upperBound * ‖inclusionVec N zero_le_one (W s)‖ := by
      refine (Real.sqrt_le_sqrt (hS.sobolevEnergy_le_mul_norm_sq hs (hupper s hs) _)).trans_eq ?_
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    refine le_of_mul_le_mul_left
      ((hS.sqrt_mul_norm_le_sqrt_sobolevEnergy ht (hlower t ht) _).trans (key.trans ?_)) hl'
    have h₁ : √lowerBound * √(upperBound / lowerBound) = √upperBound := by
      rw [Real.sqrt_div' _ hl.le, mul_div_cancel₀ _ hl'.ne']
    have h₂ : √lowerBound * lowerBound⁻¹ = (√lowerBound)⁻¹ := by
      rw [← div_eq_mul_inv, Real.sqrt_div_self]
    calc _ ≤ Real.exp (κ / (2 * lowerBound) * |t - s|) *
          (√upperBound * ‖inclusionVec N zero_le_one (W s)‖ +
            (√lowerBound)⁻¹ * |∫ r in s..t, ‖S.sobolevSource t₁ t₂ W r‖|) := by gcongr
      _ = _ := by rw [← h₁, ← h₂]; ring
  · exact hS.abs_energyDeriv_le hl hκ0 hr (hlower r (Ioo_subset_Icc_self hr)) (hκ r hr) _ _

/-- **Uniqueness for the linear Cauchy problem**: two curves in
`C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)` with the same source `L V = L W` at the interior times
which agree at one time `s ∈ [t₁, t₂]` agree on `[t₁, t₂]`. -/
theorem eqOn_of_sobolevSource_eq (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) {lowerBound : ℝ}
    (hl : 0 < lowerBound) (hsym₀ : ∀ t ∈ Ioo t₁ t₂, ∀ x, (S.A0 t x).IsSymm)
    (hsym : ∀ j, ∀ t ∈ Ioo t₁ t₂, ∀ x, (S.A j t x).IsSymm)
    (hlower : ∀ t ∈ Icc t₁ t₂, ∀ x, ∀ ξ : Fin N → ℝ,
      lowerBound * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ))
    (hV : IsSobolevCurve t₁ t₂ V) (hW : IsSobolevCurve t₁ t₂ W)
    (hVW : EqOn (S.sobolevSource t₁ t₂ V) (S.sobolevSource t₁ t₂ W) (Ioo t₁ t₂))
    (hs : s ∈ Icc t₁ t₂) (h : V s = W s) : EqOn V W (Icc t₁ t₂) := by
  intro t ht
  obtain ⟨C, hC⟩ := hS.exists_bound_A0
  obtain ⟨κ, hκ0, hκ⟩ := hS.exists_abs_dotProduct_energyMatrix_le
  have key := hS.norm_le_exp_mul (hV.sub hW) hl hκ0 hsym₀ hsym hlower
    (fun t ht x ξ ↦ (le_abs_self _).trans
      (abs_dotProduct_mulVec_le_of_forall_abs_le (hC t ht x) ξ)) hκ hs ht
  have hint : ∫ r in s..t, ‖S.sobolevSource t₁ t₂ (fun t ↦ V t - W t) r‖ = 0 := by
    refine (intervalIntegral.integral_congr_uIoo fun r hr ↦ ?_).trans
      intervalIntegral.integral_zero
    have hr' : r ∈ Ioo t₁ t₂ :=
      ⟨(le_min hs.1 ht.1).trans_lt hr.1, hr.2.trans_le (max_le hs.2 ht.2)⟩
    simp only [S.sobolevSource_sub hV hW, hVW hr', sub_self, norm_zero]
  simp only [hint, h, sub_self, map_zero, norm_zero, abs_zero, mul_zero, add_zero] at key
  exact sub_eq_zero.1 (inclusionVec_injective zero_le_one
    ((norm_le_zero_iff.1 key).trans (map_zero _).symm))

end LinearSystem.HasBoundedPeriodicCoeffs

/-- **The `L²` estimate with a uniform constant**: `C` depends only on the dimensions `n` and `N`,
the lower bound of `A⁰` and a bound for the entries of `A⁰`, `∂ₜA⁰`, `∂ⱼAʲ` and `B`, not on the
operator, the periods, the time interval or the curve. The times `s` and `t` may be in either
order. -/
theorem LinearSystem.exists_norm_le_mul_exp (n N : ℕ) {lowerBound : ℝ} (hl : 0 < lowerBound)
    (bound : ℝ) :
    ∃ C > 0, ∀ (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ]
      (S : LinearSystem n N) (t₁ t₂ : ℝ), S.HasBoundedPeriodicCoeffs Λ t₁ t₂ →
      (∀ t ∈ Ioo t₁ t₂, ∀ x, (S.A0 t x).IsSymm) →
      (∀ j, ∀ t ∈ Ioo t₁ t₂, ∀ x, (S.A j t x).IsSymm) →
      (∀ t ∈ Icc t₁ t₂, ∀ x, ∀ ξ : Fin N → ℝ,
        lowerBound * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)) →
      (∀ t ∈ Icc t₁ t₂, ∀ x a b, |S.A0 t x a b| ≤ bound) →
      (∀ t ∈ Ioo t₁ t₂, ∀ x a b, |matDt S.A0 t x a b| ≤ bound) →
      (∀ j, ∀ t ∈ Ioo t₁ t₂, ∀ x a b, |matDx (S.A j) j t x a b| ≤ bound) →
      (∀ t ∈ Icc t₁ t₂, ∀ x a b, |S.B t x a b| ≤ bound) →
      ∀ W : ℝ → sobolevSpaceVec Λ 1 N, IsSobolevCurve t₁ t₂ W →
      ∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂,
        ‖inclusionVec N zero_le_one (W t)‖ ≤ C * Real.exp (C * |t - s|) *
          (‖inclusionVec N zero_le_one (W s)‖ +
            |∫ r in s..t, ‖S.sobolevSource t₁ t₂ W r‖|) := by
  set m := |bound|
  set κ : ℝ := (m + n * m + 2 * m) * N
  set c₁ := κ / (2 * lowerBound)
  set c₂ := √(m * N / lowerBound)
  have hm : bound ≤ m := le_abs_self _
  have hκ : 0 ≤ κ := by positivity
  have h₁ : 0 ≤ c₁ := by positivity
  have h₂ : 0 ≤ c₂ := Real.sqrt_nonneg _
  have h₃ : 0 < lowerBound⁻¹ := inv_pos.2 hl
  refine ⟨c₁ + c₂ + lowerBound⁻¹, by positivity, ?_⟩
  intro Λ _ S t₁ t₂ hS hsym₀ hsym hlower hA0 hA0' hA hB W hW s hs t ht
  refine (hS.norm_le_exp_mul hW hl hκ hsym₀ hsym hlower (upperBound := m * N)
    (fun t ht x ξ ↦ ?_)
    (fun t ht x ξ ↦ abs_dotProduct_energyMatrix_le (fun a b ↦ (hA0' t ht x a b).trans hm)
      (fun j a b ↦ (hA j t ht x a b).trans hm)
      (fun a b ↦ (hB t (Ioo_subset_Icc_self ht) x a b).trans hm) ξ) hs ht).trans ?_
  · refine (le_abs_self _).trans ?_
    simpa only [Fintype.card_fin] using abs_dotProduct_mulVec_le_of_forall_abs_le
      (fun a b ↦ (hA0 t ht x a b).trans hm) ξ
  · set a := ‖inclusionVec N zero_le_one (W s)‖
    set b := |∫ r in s..t, ‖S.sobolevSource t₁ t₂ W r‖|
    calc _ ≤ Real.exp ((c₁ + c₂ + lowerBound⁻¹) * |t - s|) *
          ((c₁ + c₂ + lowerBound⁻¹) * a + (c₁ + c₂ + lowerBound⁻¹) * b) := by
          gcongr
          · linarith
          · linarith
          · linarith
      _ = _ := by ring

end TauCeti.SymmetricHyperbolic
