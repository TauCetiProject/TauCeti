/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.SmoothApprox
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Peano's existence theorem

Let `E` be a finite-dimensional real normed space and `f : ℝ → E → E` a time-dependent vector
field which is merely continuous, with no Lipschitz condition. **Peano's theorem** says that the
initial value problem `α' t = f t (α t)`, `α t₀ = x₀` still has a solution near `t₀`. On a box
`[tmin, tmax] × closedBall x₀ a` on which `‖f‖ ≤ L`, a solution exists on the whole interval
`[tmin, tmax]` as soon as `L * max (tmax - t₀) (t₀ - tmin) ≤ a`, the same condition as in Mathlib's
Picard–Lindelöf theorem `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`.

Solutions need not be unique: `α' = 2 √|α|` has the solutions `0` and `t ↦ t ^ 2` on `[0, ∞)`
with `α 0 = 0`. This is the existence theorem for differential equations with continuous but not
locally Lipschitz coefficients, such as the geodesic equation of a connection whose coefficients
are only continuous. Finite dimension cannot be dropped: Dieudonné gave a continuous field on the
Banach space `c₀` with no solution through `0`.

## Main results

* `TauCeti.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn`: Peano's theorem on a
  box, with the solution staying in the ball.
* `TauCeti.exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn`: for a field continuous near
  `(t₀, x₀)`, a solution on an open interval around `t₀`.

## Implementation notes

Rather than Euler polygons, the proof reuses Mathlib's Picard–Lindelöf theorem. The field `f`,
extended to all of `ℝ × E` by retracting onto the box, is approximated uniformly by smooth fields
with the same bound (Mathlib's `Continuous.exists_contDiff_approx`). Picard–Lindelöf solves the
approximating problems; the solutions are `L`-Lipschitz with values in a compact ball, so by the
Arzelà–Ascoli theorem a subsequence converges at every time, and dominated convergence passes to
the limit in the integral equation `α t = x₀ + ∫ τ in t₀..t, f τ (α τ)`.

## References

* P. Hartman, *Ordinary Differential Equations*, 2nd ed., SIAM, 2002, Chapter II, Theorem 2.1.
* J. Dieudonné, *Deux exemples singuliers d'équations différentielles*, Acta Sci. Math. (Szeged)
  12 (1950), 38–40.
-/

public section

open Function Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous field `F` bounded by `L` on `ℝ × E` is approximated within `2 ε` by a smooth
field with the same bound, whose initial value problem has a solution on `[tmin, tmax]` by
Picard–Lindelöf. -/
private theorem exists_approx_hasDerivWithinAt {F : ℝ → E → E} {L : ℝ≥0}
    (hF : Continuous (uncurry F)) (hL : ∀ t x, ‖F t x‖ ≤ L) {tmin tmax t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc tmin tmax) (x₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → E → E, Continuous (uncurry h) ∧ (∀ t x, ‖h t x‖ ≤ L) ∧
      (∀ t x, ‖h t x - F t x‖ ≤ 2 * ε) ∧ ∃ α : ℝ → E, α t₀ = x₀ ∧
        ∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (h t (α t)) (Icc tmin tmax) t := by
  obtain ⟨g, hg, hgF, -⟩ := hF.exists_contDiff_approx 1 continuous_const fun _ ↦ hε
  have hLε : (0 : ℝ) < L + ε := by positivity
  -- Shrinking `g` by the factor `c` restores the bound `L`.
  set c : ℝ := L / (L + ε)
  have hc : c * (L + ε) = L := div_mul_cancel₀ _ hLε.ne'
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (by linarith) hLε.le
  have hgL (p : ℝ × E) : ‖g p‖ ≤ L + ε := by
    have h₁ : ‖g p‖ - ‖F p.1 p.2‖ ≤ dist (g p) (uncurry F p) := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le _ _
    linarith [hL p.1 p.2, hgF p]
  set h : ℝ → E → E := fun t x ↦ c • g (t, x)
  have hh : ContDiff ℝ 1 (uncurry h) := contDiff_const.smul hg
  have hhL (t : ℝ) (x : E) : ‖h t x‖ ≤ L := by
    rw [norm_smul, Real.norm_of_nonneg hc0, ← hc]
    exact mul_le_mul_of_nonneg_left (hgL _) hc0
  have hhF (t : ℝ) (x : E) : ‖h t x - F t x‖ ≤ 2 * ε := by
    have hsplit : h t x - F t x = (c - 1) • g (t, x) + (g (t, x) - F t x) := by
      simp only [h, sub_smul, one_smul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h₁ : dist (g (t, x)) (F t x) < ε := hgF (t, x)
    have h₂ : (1 - c) * ‖g (t, x)‖ ≤ (1 - c) * (L + ε) :=
      mul_le_mul_of_nonneg_left (hgL _) (by linarith)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), ← dist_eq_norm]
    linarith
  refine ⟨h, hh.continuous, hhL, hhF, ?_⟩
  -- Picard–Lindelöf on the ball of radius `L * max (tmax - t₀) (t₀ - tmin)`.
  set a : ℝ≥0 := (L * max (tmax - t₀) (t₀ - tmin)).toNNReal
  obtain ⟨K, hK⟩ := hh.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc tmin tmax).prod (convex_closedBall x₀ a))
    (isCompact_Icc.prod (isCompact_closedBall x₀ a))
  have hPL : IsPicardLindelof h ⟨t₀, ht₀⟩ x₀ a 0 L K :=
    { lipschitzOnWith := fun t ht ↦ by
        have := hK.comp (LipschitzWith.prodMk_left t).lipschitzOnWith fun x hx ↦ ⟨ht, hx⟩
        rw [mul_one] at this
        exact this
      continuousOn := fun x _ ↦
        (hh.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      norm_le := fun t _ x _ ↦ hhL t x
      mul_max_le := by simp [a] }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- **Peano's theorem for a globally bounded field**, in integral form: a continuous field
`F : ℝ → E → E` with `‖F‖ ≤ L` everywhere has, on every interval `[tmin, tmax]` containing `t₀`,
a continuous solution of the integral equation `α t = x₀ + ∫ τ in t₀..t, F τ (α τ)`. -/
private theorem exists_continuousOn_forall_mem_Icc_eq_picard {F : ℝ → E → E} {L : ℝ≥0}
    (hF : Continuous (uncurry F)) (hL : ∀ t x, ‖F t x‖ ≤ L) {tmin tmax t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc tmin tmax) (x₀ : E) :
    ∃ α : ℝ → E, ContinuousOn α (Icc tmin tmax) ∧
      ∀ t ∈ Icc tmin tmax, α t = ODE.picard F t₀ x₀ α t := by
  -- Solutions `α n` of fields `h n` within `2 / (n + 1)` of `F`.
  choose h hh hhL hhF α hα₀ hα using fun n : ℕ ↦
    exists_approx_hasDerivWithinAt hF hL ht₀ x₀ (Nat.one_div_pos_of_nat (n := n))
  have hαc (n : ℕ) : ContinuousOn (α n) (Icc tmin tmax) := fun t ht ↦
    (hα n t ht).continuousWithinAt
  have hlip (n : ℕ) : LipschitzOnWith L (α n) (Icc tmin tmax) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      simpa [dist_eq_norm] using (convex_Icc tmin tmax).norm_image_sub_le_of_norm_hasDerivWithin_le
        (hα n) (fun τ _ ↦ hhL n τ _) ht hs
  have hmem (n : ℕ) {t : ℝ} (ht : t ∈ Icc tmin tmax) :
      α n t ∈ closedBall x₀ (L * (tmax - tmin)) := by
    rw [mem_closedBall, ← hα₀ n]
    refine ((hlip n).dist_le_mul t ht t₀ ht₀).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  -- The Arzelà–Ascoli theorem gives a subsequence converging at every point of `[tmin, tmax]`.
  obtain ⟨φ, hφ, hcauchy⟩ := isCompact_Icc.exists_subseq_uniformCauchySeqOn_of_continuity_modulus
    (b := fun d ↦ L * d) (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (L : ℝ))
    (fun n s hs t ht ↦ (hlip n).dist_le_mul s hs t ht)
    fun δ hδ ↦ ⟨_, isCompact_closedBall x₀ (L * (tmax - tmin)),
      fun n t ht ↦ ⟨α n t, hmem n ht, by simpa using hδ.le⟩⟩
  set β : ℝ → E := fun t ↦ limUnder atTop fun n ↦ α (φ n) t
  have hβ {t : ℝ} (ht : t ∈ Icc tmin tmax) : Tendsto (fun n ↦ α (φ n) t) atTop (𝓝 (β t)) :=
    (hcauchy.cauchySeq ht).tendsto_limUnder
  have hβc : ContinuousOn β (Icc tmin tmax) :=
    (LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ le_of_tendsto' ((hβ hs).dist (hβ ht))
      fun n ↦ (hlip (φ n)).dist_le_mul s hs t ht).continuousOn
  refine ⟨β, hβc, fun t ht ↦ tendsto_nhds_unique (hβ ht) ?_⟩
  have hsub : uIcc t₀ t ⊆ Icc tmin tmax := uIcc_subset_Icc ht₀ ht
  -- Each `α n` solves its own integral equation.
  have hint (n : ℕ) : α n t = ODE.picard (h n) t₀ x₀ (α n) t := by
    rw [← hα₀ n, ODE.picard_eq_of_hasDerivAt (u := univ) (hh n).continuousOn
      (fun s hs ↦ (hα n s (hsub hs)).mono hsub) (mapsTo_univ _ _)]
  simp_rw [hint, ODE.picard_apply]
  refine tendsto_const_nhds.add (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (L : ℝ)) (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ae_of_all _ fun τ _ ↦ hhL _ _ _)
    intervalIntegrable_const (ae_of_all _ fun τ hτ ↦ ?_))
  · exact (ODE.continuousOn_comp (u := univ) (hh _).continuousOn ((hαc _).mono hsub)
      fun _ _ ↦ mem_univ _).aestronglyMeasurable measurableSet_uIcc |>.mono_set uIoc_subset_uIcc
  · -- Pointwise convergence of `h (φ n) τ (α (φ n) τ)` to `F τ (β τ)`.
    have hτ' : τ ∈ Icc tmin tmax := hsub (uIoc_subset_uIcc hτ)
    have h₁ : Tendsto (fun n ↦ F τ (α (φ n) τ)) atTop (𝓝 (F τ (β τ))) :=
      ((hF.comp (Continuous.prodMk_right τ)).tendsto _).comp (hβ hτ')
    have h₂ : Tendsto (fun n ↦ h (φ n) τ (α (φ n) τ) - F τ (α (φ n) τ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ hhF (φ n) τ _) ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul (2 : ℝ)
    simpa using h₂.add h₁

/-- **Peano's existence theorem.** Let `E` be a finite-dimensional real normed space and
`f : ℝ → E → E` continuous on `[tmin, tmax] × closedBall x₀ a`, with `‖f t x‖ ≤ L` there, and
suppose `L * max (tmax - t₀) (t₀ - tmin) ≤ a`. Then the initial value problem
`α' t = f t (α t)`, `α t₀ = x₀`, has a solution on `[tmin, tmax]` (with one-sided derivatives at
the endpoints) whose values stay in `closedBall x₀ a`. No Lipschitz condition is needed, and the
solution need not be unique. -/
theorem exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn {f : ℝ → E → E}
    {tmin tmax t₀ : ℝ} {x₀ : E} {a L : ℝ≥0} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hf : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ closedBall x₀ a))
    (hL : ∀ t ∈ Icc tmin tmax, ∀ x ∈ closedBall x₀ a, ‖f t x‖ ≤ L)
    (hmul : L * max (tmax - t₀) (t₀ - tmin) ≤ a) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc tmin tmax,
      α t ∈ closedBall x₀ a ∧ HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
  -- Extend `f` to `ℝ × E` by retracting onto the box.
  set F : ℝ → E → E := fun t x ↦ f (projIcc tmin tmax hle t) (centeredRadialRetraction x₀ a x)
  have hFmem (t : ℝ) (x : E) : ((projIcc tmin tmax hle t : ℝ), centeredRadialRetraction x₀ a x) ∈
      Icc tmin tmax ×ˢ closedBall x₀ a :=
    ⟨Subtype.prop _, centeredRadialRetraction_mem_closedBall a.coe_nonneg x⟩
  have hF : Continuous (uncurry F) :=
    hf.comp_continuous ((continuous_subtypeVal.comp continuous_projIcc).prodMap
      (lipschitzWith_centeredRadialRetraction a.coe_nonneg).continuous) fun p ↦ hFmem p.1 p.2
  have hFL (t : ℝ) (x : E) : ‖F t x‖ ≤ L := hL _ (hFmem t x).1 _ (hFmem t x).2
  obtain ⟨α, hαc, hα⟩ := exists_continuousOn_forall_mem_Icc_eq_picard hF hFL ht₀ x₀
  have hmem {t : ℝ} (ht : t ∈ Icc tmin tmax) : α t ∈ closedBall x₀ a := by
    rw [hα t ht, mem_closedBall, dist_eq_norm, ODE.picard_apply, add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hFL τ _).trans
      ((mul_le_mul_of_nonneg_left ?_ L.coe_nonneg).trans hmul)
    rw [abs_sub_le_iff]
    constructor <;> linarith [ht.1, ht.2, le_max_left (tmax - t₀) (t₀ - tmin),
      le_max_right (tmax - t₀) (t₀ - tmin)]
  refine ⟨α, by rw [hα t₀ ht₀, ODE.picard_apply₀], fun t ht ↦ ⟨hmem ht, ?_⟩⟩
  have hFf : F t (α t) = f t (α t) := by
    simp only [F, projIcc_of_mem hle ht, centeredRadialRetraction_of_mem_closedBall (hmem ht)]
  rw [← hFf]
  exact (ODE.hasDerivWithinAt_picard_Icc (u := univ) ht₀ hF.continuousOn hαc
    (fun _ _ ↦ mem_univ _) x₀ ht).congr_of_mem (fun s hs ↦ hα s hs) ht

/-- **Peano's existence theorem, local form.** If `f : ℝ → E → E` is continuous on a
neighbourhood of `(t₀, x₀)` in the finite-dimensional real normed space `E`, then the initial value
problem `α' t = f t (α t)`, `α t₀ = x₀`, has a solution on an open interval around `t₀`. -/
theorem exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    {s : Set (ℝ × E)} (hf : ContinuousOn (uncurry f) s) (hs : s ∈ 𝓝 (t₀, x₀)) :
    ∃ ε > (0 : ℝ), ∃ α : ℝ → E, α t₀ = x₀ ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt α (f t (α t)) t := by
  obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc] at hδs
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ δ)).exists_bound_of_continuousOn
    (hf.mono hδs)
  set L : ℝ≥0 := C.toNNReal
  set ε : ℝ := δ / (L + 1)
  have hε : 0 < ε := by positivity
  have hεδ : ε ≤ δ := div_le_self hδ.le (by simp)
  have hLε : L * ε ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hIcc : Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (t₀ - δ) (t₀ + δ) := Icc_subset_Icc (by linarith)
    (by linarith)
  have hball : closedBall x₀ (δ.toNNReal : ℝ) = closedBall x₀ δ := by
    rw [Real.coe_toNNReal _ hδ.le]
  obtain ⟨α, hα₀, hα⟩ := exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
    (a := δ.toNNReal) (L := L) (⟨by linarith, by linarith⟩ : t₀ ∈ Icc (t₀ - ε) (t₀ + ε))
    (hball ▸ hf.mono ((prod_mono hIcc subset_rfl).trans hδs))
    (fun t ht x hx ↦ (hC (t, x) ⟨hIcc ht, hball ▸ hx⟩).trans (Real.le_coe_toNNReal C))
    (by rw [Real.coe_toNNReal _ hδ.le]; simpa using hLε)
  exact ⟨ε, hε, α, hα₀, fun t ht ↦ (hα t (Ioo_subset_Icc_self ht)).2.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

end TauCeti
