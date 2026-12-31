/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Landweber.Basic

/-!
# Discrepancy stopping of the Landweber iteration

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces, a step size `a`, noisy data `yᵟ`
with noise level `δ` and a factor `γ`, the *discrepancy principle* stops the Landweber iteration
at the first index `m` whose residual satisfies `‖K R_m yᵟ - yᵟ‖ ≤ γ δ`, where `R_m` is the
Landweber operator `TauCeti.landweberFilter K a m`.

For `0 < a`, `a ‖K‖² < 2` and `γ > 1` the rule is well defined and regular: whenever
`‖yᵟ - K x†‖ ≤ δ` with `δ > 0` some index meets the bound, and if `x†` is orthogonal to the kernel
of `K` the stopped reconstructions `R_{m(δ, yᵟ)} yᵟ` converge to `x†` as `δ → 0`, uniformly over
the data. The operator need not be compact or injective, and its range need not be dense.

The proof follows Kress. The residual for the exact data `K x†` at index `m` is
`‖K T^(m+1) x†‖` with `T = I - a K* K`, which tends to `0`, and the residuals for two data differ
by at most their distance; this gives the existence of a stopping index. The reconstruction
error splits as `R_m (yᵟ - K x†) - T^(m+1) x†`. At the stopping index the exact residual is at
most `(γ + 1) δ`, which forces `T^(m+1) x†` to be small, and the failed test at the preceding
index gives `(γ - 1) δ < ‖K T^m x†‖`, which with the tail form of the energy estimate bounds
`√(2 a (m + 1)) δ`, hence the propagated noise.

## Main definitions

* `TauCeti.landweberDiscrepancyIndex K a γ δ yδ`: the first index `m` with
  `‖K R_m yᵟ - yᵟ‖ ≤ γ δ`, and `0` when there is none.

## Main results

* `TauCeti.norm_map_landweberFilter_landweberDiscrepancyIndex_sub_le`,
  `TauCeti.landweberDiscrepancyIndex_le`,
  `TauCeti.lt_norm_map_landweberFilter_sub_of_lt_landweberDiscrepancyIndex`,
  `TauCeti.landweberDiscrepancyIndex_eq_zero_iff`: the stopping index meets the bound when some
  index does, it is the least such index, and it is `0` exactly when the index `0` meets the
  bound or no index does.
* `TauCeti.eventually_norm_map_landweberFilter_sub_lt`: for `0 < a` and `a ‖K‖² < 2`, if
  `‖y - K x‖ < r` for some `x`, then `‖K R_m y - y‖ < r` for all large `m`.
* `TauCeti.exists_landweber_discrepancy_tendsto`: discrepancy stopping of the Landweber
  iteration is well defined and regular.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences 82, Springer,
  2014, Theorems 15.28 and 15.29, p. 320 (for compact injective `K` with dense range).
* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Mathematics and
  Its Applications 375, Kluwer, 1996, Proposition 6.4, p. 158, and Theorem 6.5, p. 159.
* The proof is adapted from `exists_landweber_discrepancy_tendsto` and its auxiliary lemmas in
  `NASC/Regularization/LinearInverseProblems.lean` of B. Braams, `lean-NASC`,
  <https://github.com/bjbraams/lean-NASC>, stated there over `ℝ` for an injective `K` with dense
  range and for one family of data.

These sources take step sizes with `a ‖K‖² ≤ 1`. For `a ‖K‖² < 2` the same argument is used here
with the coefficient `a (2 - a ‖K‖²)` in the energy estimate and with `‖R_m‖ ≤ √(2 a (m + 1))`.
-/

public section

open ContinuousLinearMap (adjoint)
open Filter Topology

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- The **discrepancy stopping index** of the Landweber iteration: the first index `m` with
`‖K R_m yᵟ - yᵟ‖ ≤ γ δ`, where `R_m` is the Landweber operator with step size `a`. It is `0`
when no index meets the bound. -/
noncomputable def landweberDiscrepancyIndex (K : X →L[𝕜] Y) (a γ δ : ℝ) (yδ : Y) : ℕ :=
  sInf {m | ‖K (landweberFilter K a m yδ) - yδ‖ ≤ γ * δ}

variable (K : X →L[𝕜] Y)

/-- The defining formula of the discrepancy stopping index. -/
theorem landweberDiscrepancyIndex_def (a γ δ : ℝ) (yδ : Y) :
    landweberDiscrepancyIndex K a γ δ yδ =
      sInf {m | ‖K (landweberFilter K a m yδ) - yδ‖ ≤ γ * δ} :=
  (rfl)

variable {K}

/-- If some index meets the discrepancy bound, then the stopping index does. -/
theorem norm_map_landweberFilter_landweberDiscrepancyIndex_sub_le {a γ δ : ℝ} {yδ : Y}
    (h : ∃ m, ‖K (landweberFilter K a m yδ) - yδ‖ ≤ γ * δ) :
    ‖K (landweberFilter K a (landweberDiscrepancyIndex K a γ δ yδ) yδ) - yδ‖ ≤ γ * δ := by
  rw [landweberDiscrepancyIndex_def]
  exact Nat.sInf_mem (s := {m | ‖K (landweberFilter K a m yδ) - yδ‖ ≤ γ * δ}) h

/-- The stopping index is at most every index that meets the discrepancy bound. -/
theorem landweberDiscrepancyIndex_le {a γ δ : ℝ} {yδ : Y} {m : ℕ}
    (hm : ‖K (landweberFilter K a m yδ) - yδ‖ ≤ γ * δ) :
    landweberDiscrepancyIndex K a γ δ yδ ≤ m := by
  rw [landweberDiscrepancyIndex_def]
  exact Nat.sInf_le (s := {m | ‖K (landweberFilter K a m yδ) - yδ‖ ≤ γ * δ}) hm

/-- No index before the stopping index meets the discrepancy bound. -/
theorem lt_norm_map_landweberFilter_sub_of_lt_landweberDiscrepancyIndex {a γ δ : ℝ} {yδ : Y}
    {j : ℕ} (hj : j < landweberDiscrepancyIndex K a γ δ yδ) :
    γ * δ < ‖K (landweberFilter K a j yδ) - yδ‖ :=
  lt_of_not_ge fun h ↦ (landweberDiscrepancyIndex_le h).not_gt hj

/-- The stopping index is `0` exactly when the index `0` meets the discrepancy bound or no index
does. -/
theorem landweberDiscrepancyIndex_eq_zero_iff {a γ δ : ℝ} {yδ : Y} :
    landweberDiscrepancyIndex K a γ δ yδ = 0 ↔
      ‖K (landweberFilter K a 0 yδ) - yδ‖ ≤ γ * δ ∨
        ∀ m, γ * δ < ‖K (landweberFilter K a m yδ) - yδ‖ := by
  rw [landweberDiscrepancyIndex_def, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, not_le]

variable (K)

/-- **Existence of a stopping index.** For `0 < a` and `a ‖K‖² < 2`, if the data `y` satisfy
`‖y - K x‖ < r` for some `x`, then the residuals `‖K R_m y - y‖` of the Landweber iteration are
below `r` for all large `m`. -/
theorem eventually_norm_map_landweberFilter_sub_lt {a : ℝ} (ha : 0 < a)
    (haK : a * ‖K‖ ^ 2 < 2) {x : X} {y : Y} {r : ℝ} (hr : ‖y - K x‖ < r) :
    ∀ᶠ m : ℕ in atTop, ‖K (landweberFilter K a m y) - y‖ < r := by
  have hlim := ((tendsto_map_landweberStep_pow_apply K ha haK x).comp
    (tendsto_add_atTop_nat 1)).norm
  rw [norm_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (sub_pos.mpr hr)] with m hm
  have h := norm_map_landweberFilter_apply_sub_le_add K ha.le haK.le m y (K x)
  rw [map_landweberFilter_apply_map_sub, norm_neg] at h
  simp only [Function.comp_apply] at hm
  linarith

/-- The noise propagated to the stopping index is small: if `a ‖K‖² < 2`, `c > 0` and `ε > 0`,
then `√(2 a (m + 1)) δ < ε` for all small `δ > 0` and all `m` that are `0` or satisfy
`c δ < ‖K T^m x‖`, where `T = I - a K* K`. -/
private theorem exists_pos_forall_sqrt_mul_lt {a : ℝ} (haK : a * ‖K‖ ^ 2 < 2) (x : X)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ m : ℕ,
      (0 < m → c * δ < ‖K ((landweberStep K a ^ m) x)‖) →
        Real.sqrt (2 * a * (m + 1)) * δ < ε := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨1, one_pos, fun δ _ _ m _ ↦ ?_⟩
    rwa [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)), zero_mul]
  have : 0 < 2 - a * ‖K‖ ^ 2 := sub_pos.mpr haK
  -- some `‖T^N x‖²` is within `c² (2 - a ‖K‖²) ε² / 8` of the infimum of the `‖T^n x‖²`, and the
  -- tail form of the energy estimate bounds `a (2 - a ‖K‖²) j ‖K T^(j+N) x‖²`
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖(landweberStep K a ^ n) x‖ ^ 2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hmargin : 0 < c ^ 2 * (2 - a * ‖K‖ ^ 2) * ε ^ 2 / 8 := by positivity
  obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
    (⨅ n : ℕ, ‖(landweberStep K a ^ n) x‖ ^ 2) hmargin)
  have htail : ∀ j : ℕ, a * (2 - a * ‖K‖ ^ 2) * j * ‖K ((landweberStep K a ^ (j + N)) x)‖ ^ 2 <
      c ^ 2 * (2 - a * ‖K‖ ^ 2) * ε ^ 2 / 8 :=
    fun j ↦ by
      have h1 := norm_landweberStep_pow_apply_sq_add_mul_le K a x N j
      have h2 := ciInf_le hbdd (j + N)
      linarith
  refine ⟨ε / (Real.sqrt (2 * a * (2 * (N + 1) + 1)) + 1), by positivity, fun δ hδ hδ₀ m hm ↦ ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hδ₀
  by_cases hmN : 2 * (N + 1) ≤ m
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + N := ⟨m - N, by omega⟩
    have hj : ((j + N : ℕ) : ℝ) + 1 ≤ 4 * j := by exact_mod_cast (by omega)
    have hp := hm (by omega)
    have h3 : a * (2 - a * ‖K‖ ^ 2) * j * (c * δ) ^ 2 ≤
        a * (2 - a * ‖K‖ ^ 2) * j * ‖K ((landweberStep K a ^ (j + N)) x)‖ ^ 2 := by
      gcongr
    have hcq : 0 < c ^ 2 * (2 - a * ‖K‖ ^ 2) := by positivity
    have h4 : c ^ 2 * (2 - a * ‖K‖ ^ 2) * (2 * a * ((j + N : ℕ) + 1) * δ ^ 2) ≤
        c ^ 2 * (2 - a * ‖K‖ ^ 2) * (2 * a * (4 * j) * δ ^ 2) := by gcongr
    apply (sq_lt_sq₀ (by positivity) hε.le).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    apply (mul_lt_mul_iff_right₀ hcq).mp
    linarith only [htail j, h3, h4]
  · have hle : Real.sqrt (2 * a * (m + 1)) ≤ Real.sqrt (2 * a * (2 * (N + 1) + 1)) := by
      gcongr
      exact_mod_cast (by omega : m ≤ 2 * (N + 1))
    nlinarith only [hle, hδ₀, hδ]

/-- **Discrepancy stopping of the Landweber iteration.** Let `0 < a`, `a ‖K‖² < 2`, `γ > 1` and
let `x†` be orthogonal to the kernel of `K`. For every `δ > 0` and all data `yᵟ` with
`‖yᵟ - K x†‖ ≤ δ` some index `m` meets the discrepancy bound `‖K R_m yᵟ - yᵟ‖ ≤ γ δ`, and the
reconstructions at the first such index converge to `x†` as `δ → 0`, uniformly over the data. -/
theorem exists_landweber_discrepancy_tendsto {a γ : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 < 2)
    (hγ : 1 < γ) {xd : X} (hxd : xd ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    (∀ δ > 0, ∀ yδ : Y, ‖yδ - K xd‖ ≤ δ →
      ∃ m, ‖K (landweberFilter K a m yδ) - yδ‖ ≤ γ * δ) ∧
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ yδ : Y, ‖yδ - K xd‖ ≤ δ →
      ‖landweberFilter K a (landweberDiscrepancyIndex K a γ δ yδ) yδ - xd‖ < ε := by
  have hex : ∀ δ > 0, ∀ yδ : Y, ‖yδ - K xd‖ ≤ δ →
      ∃ m, ‖K (landweberFilter K a m yδ) - yδ‖ ≤ γ * δ := fun δ hδ yδ hy ↦
    ((eventually_norm_map_landweberFilter_sub_lt K ha haK
      (hy.trans_lt (lt_mul_of_one_lt_left hδ hγ))).mono fun _ h ↦ h.le).exists
  refine ⟨hex, fun ε hε ↦ ?_⟩
  obtain ⟨η, hη, hbias⟩ :=
    exists_pos_forall_norm_landweberStep_pow_apply_lt K ha haK hxd (half_pos hε)
  obtain ⟨δ₁, hδ₁, hnoise⟩ :=
    exists_pos_forall_sqrt_mul_lt K haK xd (sub_pos.mpr hγ) (half_pos hε)
  refine ⟨min δ₁ (η / (γ + 1)), by positivity, fun δ hδ hδ₀ yδ hy ↦ ?_⟩
  have hδη : (γ + 1) * δ < η := by
    rw [← lt_div_iff₀' (by positivity)]
    exact hδ₀.trans_le (min_le_right _ _)
  set m := landweberDiscrepancyIndex K a γ δ yδ with hm
  -- at the stopping index the residual for the exact data is at most `(γ + 1) δ`
  have hstop := norm_map_landweberFilter_landweberDiscrepancyIndex_sub_le (hex δ hδ yδ hy)
  have hexact := norm_map_landweberFilter_apply_sub_le_add K ha.le haK.le m (K xd) yδ
  rw [map_landweberFilter_apply_map_sub, norm_neg, norm_sub_rev (K xd) yδ] at hexact
  have hb := hbias (m + 1) (by rw [← hm] at hstop; linarith)
  -- the failed test at the preceding index
  have hprev : 0 < m → (γ - 1) * δ < ‖K ((landweberStep K a ^ m) xd)‖ := fun hpos ↦ by
    have hlt := lt_norm_map_landweberFilter_sub_of_lt_landweberDiscrepancyIndex
      (K := K) (a := a) (γ := γ) (δ := δ) (yδ := yδ) (j := m - 1) (by omega)
    have h := norm_map_landweberFilter_apply_sub_le_add K ha.le haK.le (m - 1) yδ (K xd)
    rw [map_landweberFilter_apply_map_sub, norm_neg, Nat.sub_add_cancel hpos] at h
    linarith
  have hn := hnoise δ hδ (hδ₀.trans_le (min_le_left _ _)) m hprev
  have hR : ‖landweberFilter K a m (yδ - K xd)‖ ≤ Real.sqrt (2 * a * (m + 1)) * δ :=
    ((landweberFilter K a m).le_opNorm _).trans
      (mul_le_mul (norm_landweberFilter_le_of_le_two K ha.le haK.le m) hy (norm_nonneg _)
        (Real.sqrt_nonneg _))
  calc ‖landweberFilter K a m yδ - xd‖
      = ‖landweberFilter K a m (yδ - K xd) - (landweberStep K a ^ (m + 1)) xd‖ := by
        rw [map_sub, landweberFilter_apply_map]
        congr 1
        abel
    _ ≤ ‖landweberFilter K a m (yδ - K xd)‖ + ‖(landweberStep K a ^ (m + 1)) xd‖ :=
        norm_sub_le _ _
    _ < ε := by linarith

end TauCeti
