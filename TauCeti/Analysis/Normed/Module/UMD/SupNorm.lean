/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.DirectSum
public import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.LpEquiv
import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Binary
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Upper UMD bounds for finite supremum-norm products

At a finite exponent `p ≥ 1`, common cube bounds on the coordinate spaces give a cube
bound on their supremum-norm product with loss at most `N ^ (1 / p.toReal)`, where `N`
is the number of coordinates. The estimate follows by changing the fibre norm to the
matching ℓᵖ norm and applying the direct-sum theorem. It includes the empty product and
zero coordinate spaces, and requires no completeness.

For real or complex scalar coordinates and `p > 1`, the sharp scalar Hilbert bound gives
`βₚ(ℓ∞ᴺ) ≤ N ^ (1 / p) * (max p (Real.conjExponent p) - 1)`.

The constant also grows at most logarithmically: with `M = ⌈log₂ N⌉` and
`p★ = max p (Real.conjExponent p)`, `βₚ(ℓ∞ᴺ) ≤ 200 p★ max(1, M)`. For `M ≥ 2` the identity
into `ℓᴹ` on the same coordinates has distortion at most two, the scalar constant at the
exponent `M` is `M - 1`, and the comparison of UMD constants at the exponents `M` and `p` has
a factor linear in `M`. Together with the lower estimates in
`TauCeti.Analysis.Normed.Module.UMD.NonUMD`, this determines the growth of the UMD constants of
`ℓ∞ᴺ`, and by duality of `ℓ¹ᴺ`, up to a factor depending only on `p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.2.7 and 4.2.19, pp. 283–286 and 294–296.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 ι : Type*} [NormedField 𝕜] [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Common coordinate cube bounds give a bound for the finite supremum-norm product,
with loss at most the number of coordinates to the power `1 / p.toReal`. The exponent
is finite; the index type may be empty. -/
theorem CubeBound.pi {C : ℝ≥0} (h : ∀ i, CubeBound 𝕜 (E i) p C) (hp : p ≠ ∞) :
    CubeBound 𝕜 (∀ i, E i) p (C * (Fintype.card ι : ℝ≥0) ^ (1 / p.toReal)) := by
  let T : (∀ i, E i) →ₗ[𝕜] lp E p :=
    (lpPiLpₗᵢ E 𝕜).symm.toLinearEquiv.toLinearMap.comp
      (WithLp.linearEquiv p 𝕜 (∀ i, E i)).symm.toLinearMap
  have hnorm (x : ∀ i, E i) : ‖T x‖ = ‖WithLp.toLp p x‖ := by
    simp [T]
  have hlo (x : ∀ i, E i) : ‖x‖ ≤ 1 * ‖T x‖ := by
    rw [one_mul, hnorm]
    exact PiLp.norm_ofLp_le (WithLp.toLp p x)
  have hhi (x : ∀ i, E i) :
      ‖T x‖ ≤ ((Fintype.card ι : ℝ≥0) ^ (1 / p.toReal)) * ‖x‖ := by
    rw [hnorm]
    simpa only [ENNReal.toReal_top, div_zero, sub_zero, PiLp.norm_toLp,
      NNReal.coe_rpow, NNReal.coe_natCast] using
      PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm (WithLp.toLp ∞ x)
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' le_top (fun i ↦ norm_nonneg (x i))
  simpa only [one_mul] using
    ((cubeBound_lp_iff hp).2 h).of_norm_bounds
      (A := 1) (B := (Fintype.card ι : ℝ≥0) ^ (1 / p.toReal)) T hlo hhi

/-- The optimal cube constant of a finite supremum-norm product is at most
`N ^ (1 / p.toReal)` times the largest coordinate constant, at the matching finite
exponent. Infinite coordinate constants and the empty product are included. -/
theorem beta_pi_le_card_rpow_mul (hp : p ≠ ∞) :
    beta 𝕜 (∀ i, E i) p ≤
      (Fintype.card ι : ℝ≥0∞) ^ (1 / p.toReal) * ⨆ i, beta 𝕜 (E i) p := by
  by_cases hi : IsEmpty ι
  · simp [beta_of_indiscreteTopology]
  have : Nonempty ι := not_isEmpty_iff.mp hi
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  by_cases ht : (⨆ i, beta 𝕜 (E i) p) = ∞
  · simp [ht, (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hcard) (by simp)).ne']
  have hbound : ∀ i, CubeBound 𝕜 (E i) p (⨆ i, beta 𝕜 (E i) p).toNNReal := by
    intro i
    apply cubeBound_iff_beta_le.2
    rw [ENNReal.coe_toNNReal ht]
    exact le_iSup (fun i ↦ beta 𝕜 (E i) p) i
  have hb := (CubeBound.pi hbound hp).beta_le
  simpa only [ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 ENNReal.toReal_nonneg),
    ENNReal.coe_natCast, ENNReal.coe_toNNReal ht, mul_comm] using hb

/-- The exponent-two UMD constant of a finite supremum product of inner product
spaces is at most the square root of the number of factors, even for seminorms. -/
theorem beta_pi_two_le_sqrt_card {𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] :
    beta 𝕜 (∀ i, E i) 2 ≤ ENNReal.ofReal (Real.sqrt (Fintype.card ι)) := by
  let F (i : ι) := UniformSpace.Completion (E i)
  let L (i : ι) : E i →ₗᵢ[𝕜] F i := UniformSpace.Completion.toComplₗᵢ
  let T := (LinearMap.piMap fun i ↦ (L i).toLinearMap).toLinearIsometry
    (Isometry.piMap (fun i ↦ ⇑(L i)) fun i ↦ (L i).isometry)
  refine (T.beta_le 2).trans <| (beta_pi_le_card_rpow_mul (𝕜 := 𝕜) (E := F)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).trans ?_
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.toReal_ofNat]
  exact mul_le_of_le_one_right' (iSup_le fun i ↦ by
    simpa using (cubeBound_one_at_two (𝕜 := 𝕜) (E := F i)).beta_le)

/-- The dimension-dependent upper bound for the UMD constant of a finite real or
complex scalar supremum-norm space, at every real exponent `p > 1`. -/
theorem beta_pi_scalar_le {𝕜 : Type*} [RCLike 𝕜] (ι : Type*) [Fintype ι]
    {p : ℝ} (hp : 1 < p) :
    beta 𝕜 (ι → 𝕜) (.ofReal p) ≤
      (Fintype.card ι : ℝ≥0∞) ^ (1 / p) *
        .ofReal (max p (Real.conjExponent p) - 1) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  calc
    _ ≤ (Fintype.card ι : ℝ≥0∞) ^ (1 / (ENNReal.ofReal p).toReal) *
        ⨆ _ : ι, beta 𝕜 𝕜 (.ofReal p) := beta_pi_le_card_rpow_mul ENNReal.ofReal_ne_top
    _ ≤ _ := by
      rw [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
      gcongr
      exact iSup_le fun _ ↦ beta_hilbert_le hp

/-- The factor of the exponent comparison from `m ≥ 2` to `p > 1`, applied to the bound
`2 (m - 1)` at the exponent `m`, is at most `200 p★ m`. -/
private theorem exponent_ratio_mul_le {p m : ℝ} (hp : 1 < p) (hm : 2 ≤ m) :
    8 * (3 * Real.exp 1 + 1) * (p / m + p / (p - 1) / (m / (m - 1))) * (2 * (m - 1)) ≤
      200 * max p (Real.conjExponent p) * m := by
  set ps := max p (Real.conjExponent p)
  have hps : 1 ≤ ps := le_max_of_le_left hp.le
  -- The first summand contributes at most `ps`, the second at most `ps (m - 1)`.
  have h₁ : p / m * (m - 1) ≤ ps := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [le_max_left p (Real.conjExponent p)]
  have hpc : p / (p - 1) ≤ ps := by
    rw [← Real.conjExponent]
    exact le_max_right _ _
  have h₂ : p / (p - 1) / (m / (m - 1)) * (m - 1) ≤ ps * (m - 1) := by
    have hm₁ : 1 ≤ m / (m - 1) := (one_le_div (by linarith)).mpr (by linarith)
    gcongr
    · linarith
    · exact (div_le_self (div_nonneg (by linarith) (by linarith)) hm₁).trans hpc
  have he : 8 * (3 * Real.exp 1 + 1) * 2 ≤ 200 := by nlinarith [Real.exp_one_lt_three]
  have hps' : 0 ≤ ps + ps * (m - 1) := by nlinarith
  calc _ = 8 * (3 * Real.exp 1 + 1) * 2 *
        (p / m * (m - 1) + p / (p - 1) / (m / (m - 1)) * (m - 1)) := by ring
    _ ≤ 8 * (3 * Real.exp 1 + 1) * 2 * (ps + ps * (m - 1)) := by gcongr
    _ ≤ 200 * (ps + ps * (m - 1)) := by gcongr
    _ = 200 * ps * m := by ring

/-- The logarithmic upper bound for the UMD constant of a finite real or complex scalar
supremum-norm space: with `N` coordinates and `M = ⌈log₂ N⌉`, at every real exponent
`p > 1`, `βₚ(ℓ∞ᴺ) ≤ 200 p★ max(1, M)`, where `p★ = max p (Real.conjExponent p)`.
For large `N` this improves the bound `N ^ (1 / p) (p★ - 1)` of
`TauCeti.UMD.beta_pi_scalar_le`. -/
theorem beta_pi_scalar_le_clog {𝕜 : Type*} [RCLike 𝕜] (ι : Type*) [Fintype ι]
    {p : ℝ} (hp : 1 < p) :
    beta 𝕜 (ι → 𝕜) (.ofReal p) ≤ .ofReal (200 * max p (Real.conjExponent p) *
      max 1 (Nat.clog 2 (Fintype.card ι) : ℝ)) := by
  set N := Fintype.card ι
  set M := Nat.clog 2 N
  have hNM : (N : ℝ) ≤ 2 ^ M := by exact_mod_cast Nat.le_pow_clog one_lt_two N
  rcases le_or_gt M 1 with hM | hM
  · -- At most two coordinates: the comparison with `ℓᵖ` at the matching exponent.
    refine (beta_pi_scalar_le ι hp).trans ?_
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hN : (N : ℝ) ^ (1 / p) ≤ 2 :=
      calc (N : ℝ) ^ (1 / p) ≤ 2 ^ (1 / p) := by
            gcongr
            exact hNM.trans (by exact_mod_cast Nat.pow_le_pow_right two_pos hM)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
            ((div_le_one (by linarith)).mpr hp.le)
        _ = 2 := Real.rpow_one 2
    have hps : 1 ≤ max p (Real.conjExponent p) := le_max_of_le_left hp.le
    calc _ ≤ 2 * (max p (Real.conjExponent p) - 1) := by gcongr
      _ ≤ 200 * max p (Real.conjExponent p) * 1 := by linarith
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · -- At least three coordinates: compare with `ℓᴹ`, then change the exponent from `M` to `p`.
    have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
    set m : ℝ := (M : ℝ)
    refine (beta_le_mul_exponent_ratio (𝕜 := 𝕜) (E := ι → 𝕜) hp (by linarith)).trans
      ((mul_le_mul' le_rfl (beta_pi_scalar_le ι (by linarith))).trans ?_)
    have : 0 < p - 1 := by linarith
    have : 0 < m - 1 := by linarith
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      max_eq_right (by linarith : (1 : ℝ) ≤ m)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
      (exponent_ratio_mul_le hp hm))
    -- `ℓ∞ᴺ` has distortion at most two into `ℓᴹ`, whose constant is `m - 1`.
    have hN : (N : ℝ) ^ (1 / m) ≤ 2 :=
      calc (N : ℝ) ^ (1 / m) ≤ ((2 : ℝ) ^ M) ^ (M⁻¹ : ℝ) := by
            rw [one_div]
            gcongr
        _ = 2 := Real.pow_rpow_inv_natCast zero_le_two (by omega)
    have hcm : Real.conjExponent m ≤ m := by
      rw [Real.conjExponent]
      exact div_le_self (by linarith) (by linarith)
    rw [max_eq_left hcm]
    gcongr

end TauCeti.UMD
