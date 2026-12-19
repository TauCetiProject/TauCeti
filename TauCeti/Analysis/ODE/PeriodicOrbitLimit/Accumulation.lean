/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import Mathlib.Analysis.Asymptotics.Completion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Loops with square-integrable defect accumulate at periodic orbits

Let `X : ℝ → V → V` be a continuous time-dependent vector field on a real normed space,
`1`-periodic in time, and let `u : ℝ × ℝ → V` be a `C¹` map on the half-cylinder `s > a`
whose loops `t ↦ u(s, t)` are `1`-periodic and stay in a compact set. Measure how far the loop at
`s` is from solving `x' = X(t, x)` by the *defect* `∂_t u(s, t) - X(t, u(s, t))`. If the square of
its norm has finite integral over the half-cylinder `(a, ∞) × [0, 1]`, then:

* there are `s_n → ∞` along which the `L²` norm of the defect over the loop tends to `0`
  (`TauCeti.exists_tendsto_integral_norm_sq_sliceDefect`);
* along any such sequence, a subsequence of the loops `t ↦ u(s_n, t)` converges uniformly to a
  `1`-periodic solution of `x' = X(t, x)`
  (`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral`).

Together these give a periodic solution and a sequence `s_n → ∞` along which the loops converge
to it uniformly (`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_ne_top`).
The second statement holds as well for any sequence of `C¹`, `1`-periodic loops `γ_n` in `K`, not
necessarily the loops of one map, whose defects `γ_n' - X(t, γ_n)` tend to `0` in `L²`
(`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral_deriv_sub`).
The same result applies on a half-cylinder `s < a` at the negative end `s → -∞`
(`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_Iio_ne_top`) through the
reflected map `(s, t) ↦ u(-s, t)`, which has the same loops and the same squared defect
integral (`TauCeti.setLIntegral_norm_sq_sliceDefect_comp_neg_fst`).

The convergence of a subsequence of loops, and the passage of the integral equation to the limit
behind it, hold more generally for a sequence of maps `u n`, each `C¹` on its own half-cylinder
`s > a n`, with loops at times `s_n`. This is the form needed for a sequence of Floer cylinders,
whose loops are taken in the necks of the different cylinders. To locate a loop of small defect in
a window `[σ, τ]`, `TauCeti.exists_mem_Icc_integral_norm_sq_sliceDefect_lt` finds one whose squared
defect integral is below the average over the window; hence for every `ε > 0` and every late `s`
some loop at a time in `[s, s + ε]` has squared defect integral below `ε`
(`TauCeti.eventually_exists_mem_Icc_integral_norm_sq_sliceDefect_lt`), and if the squared defect
integrals over windows `[σ k, σ k + ℓ]` tend to `0`, there are loops in the windows whose `L²`
defects tend to `0` (`TauCeti.exists_mem_Icc_tendsto_integral_norm_sq_sliceDefect`).

The second statement extends periodically a statement on `[0, 1]` that needs no periodicity
(`TauCeti.exists_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral`), which is shared
with the chords at the ends of half-strips. It is an application of the Arzelà–Ascoli theorem on
`[0, 1]` with a common modulus of continuity
(`TauCeti.exists_tendstoUniformlyOn_Icc_subseq_of_modulus`): by the Cauchy–Schwarz
inequality (`TauCeti.integral_le_sqrt_mul_sqrt_integral_sq`), once the squared defect integrals
are at most `1` the paths have the common modulus of continuity `B h + √h`, where `B` bounds `X`
on the compact set (`TauCeti.dist_le_mul_add_sqrt_of_integral_norm_sq_sliceDefect_le_one`), and
the integral equation `x(t) - x(0) = ∫₀ᵗ X(τ, x(τ)) dτ` passes to the limit because the integral
of the defect tends to `0`
(`TauCeti.sub_eq_integral_of_tendsto_integral_norm_sq_sliceDefect`, which, like
`TauCeti.sub_eq_integral_add_integral_sliceDefect`, requires `V` to be complete). The periodic-orbit
theorems below do not assume completeness of `V`: their proofs apply the same argument to the
integrals after composing with the embedding of `V` into its completion
(`TauCeti.sub_eq_integral_of_tendsto_integral_norm_sq_sliceDefect_map`).

This is the step of the asymptotic analysis of Floer trajectories that produces the periodic orbit
at an end: for a solution of the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on a
cylindrical end, the defect is `J ∂_s u`, and its square integral is controlled by the energy.
No regularity beyond `C¹`, and no bound on the derivative of `u`, is assumed for these statements.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, the convergence of finite-energy Floer trajectories to periodic
  orbits.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, the chapter on Floer
  homology.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal UniformConvergence

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : ℝ → V → V} {u : ℝ × ℝ → V} {a : ℝ}


section Selection

/-- Along the loop at `s > a`, the lower integral of the squared defect over `[0, 1]` is its
integral. -/
private theorem setLIntegral_ofReal_norm_sq_sliceDefect (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hX : Continuous (uncurry X)) {s : ℝ} (hs : a < s) :
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖sliceDefect X u (s, t)‖ ^ 2) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖sliceDefect X u (s, t)‖ ^ 2) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal
      ((continuous_norm_sliceDefect_sq (isOpen_Ioi.prod isOpen_univ) hu hX
        fun t ↦ ⟨hs, mem_univ t⟩).integrableOn_Icc)
      (Eventually.of_forall fun t ↦ sq_nonneg _)]

/-- **Loops with small defect.** If the squared defect has finite integral over the half-cylinder
`(a, ∞) × [0, 1]`, then there are `s_n → ∞`, with `s_n > a`, along which the `L²` norm of the
defect over the loop at `s_n` tends to `0`. -/
theorem exists_tendsto_integral_norm_sq_sliceDefect
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hX : Continuous (uncurry X))
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    ∃ φ : ℕ → ℝ, (∀ n, a < φ n) ∧ Tendsto φ atTop atTop ∧
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (φ n, t)‖ ^ 2) atTop (𝓝 0) := by
  set f : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2)
  -- Tonelli: the integral over the half-cylinder is the iterated integral.
  have hmeas :
      AEMeasurable f ((volume.restrict (Ioi a)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (ENNReal.continuous_ofReal.comp_continuousOn
      (((continuousOn_sliceDefect (isOpen_Ioi.prod isOpen_univ) hu hX).norm.pow 2).mono
        ?_)).aemeasurable
      (measurableSet_Ioi.prod measurableSet_Icc)
    exact prod_mono le_rfl (subset_univ _)
  have hiter : ∫⁻ s in Ioi a, ∫⁻ t in Icc (0 : ℝ) 1, f (s, t) ≠ ⊤ := by
    rwa [← lintegral_prod f hmeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
  -- The inner integral is the real integral of the squared defect over the loop.
  have hinner : ∀ s, a < s → ∫⁻ t in Icc (0 : ℝ) 1, f (s, t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖sliceDefect X u (s, t)‖ ^ 2) := fun _ hs ↦
    setLIntegral_ofReal_norm_sq_sliceDefect hu hX hs
  -- For every `S` and `ε > 0` some loop beyond `S` has squared defect integral below `ε`.
  have hsel : ∀ (S ε : ℝ), 0 < ε → ∃ s, S < s ∧ a < s ∧
      ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (s, t)‖ ^ 2 < ε := by
    intro S ε hε
    by_contra! h
    refine hiter (eq_top_iff.2 ?_)
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ioi (max S a), ENNReal.ofReal ε := by
          rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (by simpa using hε)]
      _ ≤ ∫⁻ s in Ioi (max S a), ∫⁻ t in Icc (0 : ℝ) 1, f (s, t) := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
          have hs' : S < s ∧ a < s := max_lt_iff.1 hs
          rw [hinner s hs'.2]
          exact ENNReal.ofReal_le_ofReal (h s hs'.1 hs'.2)
      _ ≤ ∫⁻ s in Ioi a, ∫⁻ t in Icc (0 : ℝ) 1, f (s, t) :=
          lintegral_mono_set (Ioi_subset_Ioi (le_max_right S a))
  choose φ hφS hφa hφε using fun n : ℕ ↦ hsel n (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine ⟨φ, hφa, tendsto_atTop_mono (fun n ↦ (hφS n).le) tendsto_natCast_atTop_atTop, ?_⟩
  refine squeeze_zero (fun n ↦ intervalIntegral.integral_nonneg zero_le_one
    fun t _ ↦ sq_nonneg _) (fun n ↦ (hφε n).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- **A loop with small defect in a window.** On a window `[σ, τ]` with `a < σ ≤ τ`, if the
integral of the squared defect over `[σ, τ] × [0, 1]` is less than `r (τ - σ)`, then some loop at
a time `s ∈ [σ, τ]` has squared defect integral less than `r`: the defect of the loops is below
its average somewhere in the window. -/
theorem exists_mem_Icc_integral_norm_sq_sliceDefect_lt (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hX : Continuous (uncurry X)) {σ τ r : ℝ} (haσ : a < σ) (hστ : σ ≤ τ)
    (hlt : ∫⁻ z in Icc σ τ ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) <
      ENNReal.ofReal (r * (τ - σ))) :
    ∃ s ∈ Icc σ τ, ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (s, t)‖ ^ 2 < r := by
  set f : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2)
  by_contra! h
  refine hlt.not_ge ?_
  have hsub : Icc σ τ ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi a ×ˢ univ :=
    prod_mono (fun s hs ↦ haσ.trans_le hs.1) (subset_univ _)
  have hmeas : AEMeasurable f (volume.restrict (Icc σ τ ×ˢ Icc (0 : ℝ) 1)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (((continuousOn_sliceDefect (isOpen_Ioi.prod isOpen_univ) hu hX).norm.pow 2).mono
        hsub)).aemeasurable
      (measurableSet_Icc.prod measurableSet_Icc)
  rw [Measure.volume_eq_prod, setLIntegral_prod f (by rwa [← Measure.volume_eq_prod])]
  -- Every loop in the window has squared defect integral at least `r`, so the integral over the
  -- window is at least `r (τ - σ)`.
  rcases lt_or_ge r 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr.le (sub_nonneg.2 hστ))]
    exact bot_le
  calc ENNReal.ofReal (r * (τ - σ)) = ∫⁻ _ in Icc σ τ, ENNReal.ofReal r := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hr]
    _ ≤ ∫⁻ s in Icc σ τ, ∫⁻ t in Icc (0 : ℝ) 1, f (s, t) := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
        rw [setLIntegral_ofReal_norm_sq_sliceDefect hu hX (haσ.trans_le hs.1)]
        exact ENNReal.ofReal_le_ofReal (h s hs)

/-- **A loop with small defect near every late time.** If the squared defect has finite integral
over `(a, ∞) × [0, 1]`, then for every `ε > 0` and every large enough `s`, some loop at a time
`σ ∈ [s, s + ε]` has squared defect integral less than `ε`. -/
theorem eventually_exists_mem_Icc_integral_norm_sq_sliceDefect_lt
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hX : Continuous (uncurry X))
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∃ σ ∈ Icc s (s + ε),
      ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (σ, t)‖ ^ 2 < ε := by
  set f : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2)
  -- The integrals over the rectangles `[s, s + ε] × [0, 1]` tend to `0`.
  have htail : Tendsto (fun s ↦ ∫⁻ z in Icc s (s + ε) ×ˢ Icc (0 : ℝ) 1, f z) atTop (𝓝 0) := by
    refine tendsto_setLIntegral_of_eventually_subset hfin fun R ↦ ?_
    filter_upwards [eventually_gt_atTop a, eventually_ge_atTop R] with s has hRs
    rintro z ⟨hz₁, hz₂⟩
    exact ⟨⟨has.trans_le hz₁.1, hz₂⟩, hRs.trans (hz₁.1.trans (le_abs_self _))⟩
  filter_upwards [eventually_gt_atTop a,
    htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (mul_pos hε hε)))] with s has hs
  exact exists_mem_Icc_integral_norm_sq_sliceDefect_lt hu hX has (le_add_of_nonneg_right hε.le)
    (by rwa [add_sub_cancel_left])

/-- **Loops with small defect in windows of small defect.** Let `u k` be `C¹` on the
half-cylinders `s > a k` and fix windows `[σ k, σ k + ℓ]` with `ℓ > 0` and `a k < σ k`. If the
integrals of the squared defects of the `u k` over `[σ k, σ k + ℓ] × [0, 1]` tend to `0`, then
there are times `s k` in the windows along which the `L²` norms of the defects over the loops of
`u k` tend to `0`. -/
theorem exists_mem_Icc_tendsto_integral_norm_sq_sliceDefect {u : ℕ → ℝ × ℝ → V} {a σ : ℕ → ℝ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (haσ : ∀ k, a k < σ k)
    (hu : ∀ k, ContDiffOn ℝ 1 (u k) (Ioi (a k) ×ˢ univ)) (hX : Continuous (uncurry X))
    (hD : Tendsto (fun k ↦ ∫⁻ z in Icc (σ k) (σ k + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (‖sliceDefect X (u k) z‖ ^ 2)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℝ, (∀ k, s k ∈ Icc (σ k) (σ k + ℓ)) ∧
      Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u k) (s k, t)‖ ^ 2) atTop (𝓝 0) := by
  set D : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ z in Icc (σ k) (σ k + ℓ) ×ˢ Icc 0 1,
    ENNReal.ofReal (‖sliceDefect X (u k) z‖ ^ 2)
  -- In each window with a finite defect integral, some loop has squared defect integral at most
  -- the average over the window, up to `1 / (k + 1)`.
  have hsel (k : ℕ) : ∃ s ∈ Icc (σ k) (σ k + ℓ), D k ≠ ⊤ →
      ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u k) (s, t)‖ ^ 2 < ((D k).toReal + 1 / (k + 1)) / ℓ := by
    by_cases hk : D k = ⊤
    · exact ⟨σ k, ⟨le_rfl, le_add_of_nonneg_right hℓ.le⟩, fun h ↦ (h hk).elim⟩
    obtain ⟨s, hs, hlt⟩ := exists_mem_Icc_integral_norm_sq_sliceDefect_lt (hu k) hX (haσ k)
      (le_add_of_nonneg_right hℓ.le) (r := ((D k).toReal + 1 / (k + 1)) / ℓ) <| by
        rw [add_sub_cancel_left, div_mul_cancel₀ _ hℓ.ne']
        calc D k = ENNReal.ofReal (D k).toReal := (ENNReal.ofReal_toReal hk).symm
          _ < ENNReal.ofReal ((D k).toReal + 1 / (k + 1)) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
                (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨s, hs, fun _ ↦ hlt⟩
  choose s hs hsD using hsel
  refine ⟨s, hs, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun k ↦ intervalIntegral.integral_nonneg zero_le_one
      fun t _ ↦ sq_nonneg _)
    ((hD.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun k hk ↦ (hsD k hk.ne).le)⟩
  -- The bounds tend to `0`, since the defect integrals over the windows do.
  have hD' : Tendsto (fun k ↦ (D k).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD
    rw [ENNReal.toReal_zero] at h
    exact h
  simpa using (hD'.add tendsto_one_div_add_atTop_nhds_zero_nat).div_const ℓ

end Selection

section Modulus

/-- **A modulus of continuity for loops with small defect.** If `X` is bounded by `B` along the
loop at `s` on `[t₁, t₂]`, then
`‖u(s, t₂) - u(s, t₁)‖ ≤ B (t₂ - t₁) + √(t₂ - t₁) √(∫_{t₁}^{t₂} ‖∂_t u - X(t, u)‖²)`. -/
theorem norm_sub_le_add_sqrt_mul_sqrt_integral_sliceDefect
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hX : Continuous (uncurry X)) {s : ℝ} (hs : a < s)
    {B t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (hB : ∀ t ∈ Icc t₁ t₂, ‖X t (u (s, t))‖ ≤ B) :
    ‖u (s, t₂) - u (s, t₁)‖ ≤
      B * (t₂ - t₁) + √(t₂ - t₁) * √(∫ t in t₁..t₂, ‖sliceDefect X u (s, t)‖ ^ 2) := by
  have hd := continuous_sliceDefect_slice (isOpen_Ioi.prod isOpen_univ) hu hX
    fun t ↦ ⟨hs, mem_univ t⟩
  have hder : ∀ t, HasDerivAt (fun t ↦ u (s, t)) (X t (u (s, t)) + sliceDefect X u (s, t)) t :=
    hasDerivAt_slice_add_sliceDefect (hu.differentiableOn one_ne_zero) hs
  have hBi : IntervalIntegrable (fun t ↦ B + ‖sliceDefect X u (s, t)‖) volume t₁ t₂ :=
    (continuous_const.add hd.norm).intervalIntegrable _ _
  calc ‖u (s, t₂) - u (s, t₁)‖
      ≤ ∫ t in t₁..t₂, (B + ‖sliceDefect X u (s, t)‖) :=
        norm_sub_le_integral_of_norm_deriv_le_of_le (f := fun t ↦ u (s, t)) ht
          (continuous_slice_of_continuousOn hu.continuousOn fun t ↦ ⟨hs, mem_univ t⟩).continuousOn
          (fun t _ ↦ (hder t).differentiableAt.differentiableWithinAt)
          (Eventually.of_forall fun t htm ↦ by
            rw [(hder t).deriv]
            exact (norm_add_le _ _).trans (add_le_add (hB t (Ioo_subset_Icc_self htm)) le_rfl))
          hBi
    _ = B * (t₂ - t₁) + ∫ t in t₁..t₂, ‖sliceDefect X u (s, t)‖ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hd.norm.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ B * (t₂ - t₁) + √(t₂ - t₁) * √(∫ t in t₁..t₂, ‖sliceDefect X u (s, t)‖ ^ 2) :=
        add_le_add le_rfl (integral_le_sqrt_mul_sqrt_integral_sq ht
          ((hd.norm.pow 2).intervalIntegrable _ _))

/-- **The defect integral is controlled by its `L²` norm.** Over a subinterval `[t₁, t₂]` of
`[0, 1]`, the integral of the norm of the defect along the loop at `s > a` is at most the `L²` norm
of the defect over `[0, 1]`. -/
theorem integral_norm_sliceDefect_le_sqrt (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hX : Continuous (uncurry X)) {s : ℝ} (hs : a < s) {t₁ t₂ : ℝ} (h₀ : 0 ≤ t₁) (ht : t₁ ≤ t₂)
    (h₁ : t₂ ≤ 1) :
    ∫ t in t₁..t₂, ‖sliceDefect X u (s, t)‖ ≤
      √(∫ t in (0 : ℝ)..1, ‖sliceDefect X u (s, t)‖ ^ 2) := by
  have hd := continuous_norm_sliceDefect_sq (isOpen_Ioi.prod isOpen_univ) hu hX
    fun t ↦ ⟨hs, mem_univ t⟩
  calc ∫ t in t₁..t₂, ‖sliceDefect X u (s, t)‖
      ≤ √(t₂ - t₁) * √(∫ t in t₁..t₂, ‖sliceDefect X u (s, t)‖ ^ 2) :=
        integral_le_sqrt_mul_sqrt_integral_sq ht
          (hd.intervalIntegrable _ _)
    _ ≤ 1 * √(∫ t in (0 : ℝ)..1, ‖sliceDefect X u (s, t)‖ ^ 2) := by
        gcongr
        · exact Real.sqrt_le_one.mpr (by linarith)
        · exact intervalIntegral.integral_mono_interval h₀ ht h₁
            (Eventually.of_forall fun t ↦ sq_nonneg _) (hd.intervalIntegrable _ _)
    _ = _ := one_mul _

/-- **A common modulus of continuity for paths with small defect.** If `X` is bounded by `B`
along the path `t ↦ u(s, t)` on `[0, 1]` and the squared defect integral over `[0, 1]` is at most
`1`, then `‖u(s, t₂) - u(s, t₁)‖ ≤ B (t₂ - t₁) + √(t₂ - t₁)` for `0 ≤ t₁ ≤ t₂ ≤ 1`. -/
theorem dist_le_mul_add_sqrt_of_integral_norm_sq_sliceDefect_le_one
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hX : Continuous (uncurry X)) {s : ℝ} (hs : a < s)
    {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖X t (u (s, t))‖ ≤ B)
    (hdef : ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (s, t)‖ ^ 2 ≤ 1) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) (ht : t₁ ≤ t₂) :
    dist (u (s, t₂)) (u (s, t₁)) ≤ B * (t₂ - t₁) + √(t₂ - t₁) := by
  rw [dist_eq_norm]
  refine (norm_sub_le_add_sqrt_mul_sqrt_integral_sliceDefect hu hX hs ht
    fun t htI ↦ hB t ⟨ht₁.1.trans htI.1, htI.2.trans ht₂.2⟩).trans ?_
  have hle : ∫ t in t₁..t₂, ‖sliceDefect X u (s, t)‖ ^ 2 ≤ 1 :=
    (intervalIntegral.integral_mono_interval ht₁.1 ht ht₂.2
      (Eventually.of_forall fun t ↦ sq_nonneg _)
      ((continuous_norm_sliceDefect_sq (isOpen_Ioi.prod isOpen_univ) hu hX
        fun t ↦ ⟨hs, mem_univ t⟩).intervalIntegrable _ _)).trans hdef
  exact add_le_add le_rfl (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr hle))

/-- **Vanishing defect integrals.** Let `u i` be `C¹` on the half-cylinders `s > a i`. If the `L²`
norms of the defects along the loops of `u i` at `s_i > a i` tend to `0`, then so do the integrals
of the norms of the defects over any subinterval `[t₁, t₂]` of `[0, 1]`. The maps may be one map
`u`, with loops at varying `s_i`, or a sequence of maps such as Floer solutions. -/
theorem tendsto_integral_norm_sliceDefect_of_tendsto_integral_norm_sq {ι : Type*}
    {u : ι → ℝ × ℝ → V} {a : ι → ℝ} (hu : ∀ i, ContDiffOn ℝ 1 (u i) (Ioi (a i) ×ˢ univ))
    (hX : Continuous (uncurry X)) {l : Filter ι} {φ : ι → ℝ} (hφa : ∀ i, a i < φ i)
    (hφ : Tendsto (fun i ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u i) (φ i, t)‖ ^ 2) l (𝓝 0))
    {t₁ t₂ : ℝ} (h₀ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (h₁ : t₂ ≤ 1) :
    Tendsto (fun i ↦ ∫ t in t₁..t₂, ‖sliceDefect X (u i) (φ i, t)‖) l (𝓝 0) := by
  have hsq : Tendsto (fun i ↦
      √(∫ t in (0 : ℝ)..1, ‖sliceDefect X (u i) (φ i, t)‖ ^ 2)) l (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hφ
    rw [Real.sqrt_zero] at h
    exact h
  exact squeeze_zero (fun i ↦ intervalIntegral.integral_nonneg ht fun t _ ↦ norm_nonneg _)
    (fun i ↦ integral_norm_sliceDefect_le_sqrt (hu i) hX (hφa i) h₀ ht h₁) hsq

end Modulus

section Limit

/-- **The integral equation passes to the limit.** Let `X` be continuous and let `u i` be `C¹` on
the half-planes `s > a i`. If the paths `t ↦ u i (s_i, t)` at `s_i > a i` lie on `[0, 1]` in a
compact set `K`, converge pointwise on `[0, 1]` to `x` and the `L²` norms of their defects tend to
`0`, then `x(t) - x(0) = ∫₀ᵗ X(τ, x(τ)) dτ` for `t ∈ [0, 1]`, after applying a continuous linear
map `L` into a Banach space. No periodicity is assumed, so this serves both periodic loops and
paths on strips. When `V` is complete, `L` can be the identity; in general, take the embedding of
`V` into its completion. -/
theorem sub_eq_integral_of_tendsto_integral_norm_sq_sliceDefect_map {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (L : V →L[ℝ] W) {ι : Type*}
    {u : ι → ℝ × ℝ → V} {a : ι → ℝ} (hu : ∀ i, ContDiffOn ℝ 1 (u i) (Ioi (a i) ×ˢ univ))
    (hX : Continuous (uncurry X)) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {φ : ι → ℝ}
    (hφa : ∀ i, a i < φ i) {K : Set V} (hK : IsCompact K)
    (huK : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, u i (φ i, t) ∈ K)
    (hφ : Tendsto (fun i ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u i) (φ i, t)‖ ^ 2) l (𝓝 0))
    {x : ℝ → V} (hx : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i ↦ u i (φ i, t)) l (𝓝 (x t))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    L (x t) - L (x 0) = ∫ τ in (0 : ℝ)..t, L (X τ (x τ)) := by
  have hsub : uIcc 0 t ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht
  have hloop : ∀ i, Continuous fun τ ↦ u i (φ i, τ) := fun i ↦
    continuous_slice_of_continuousOn (hu i).continuousOn fun t ↦ ⟨hφa i, mem_univ t⟩
  -- Along the sequence, `u(s, t) - u(s, 0) = ∫₀ᵗ X(τ, u(s, τ)) dτ + ∫₀ᵗ (defect)`.
  have hsplit : ∀ i, L (u i (φ i, t)) - L (u i (φ i, 0)) =
      (∫ τ in (0 : ℝ)..t, L (X τ (u i (φ i, τ)))) +
        ∫ τ in (0 : ℝ)..t, L (sliceDefect X (u i) (φ i, τ)) :=
    fun i ↦ sub_eq_integral_add_integral_sliceDefect_map L (hu i) hX (hφa i) 0 t
  -- The first integral converges by dominated convergence.
  have hA : Tendsto (fun i ↦ ∫ τ in (0 : ℝ)..t, L (X τ (u i (φ i, τ)))) l
      (𝓝 (∫ τ in (0 : ℝ)..t, L (X τ (x τ)))) :=
    tendsto_intervalIntegral_comp_of_tendsto (Φ := L ∘ uncurry X) (y := fun i τ ↦ u i (φ i, τ))
      (L.continuous.comp hX) hK (fun i ↦ (hloop i).continuousOn)
      (fun i τ hτ ↦ huK i τ (hsub hτ)) fun τ hτ ↦ hx τ (hsub hτ)
  -- The second integral tends to `0` by the Cauchy–Schwarz inequality.
  have hD : Tendsto (fun i ↦ ∫ τ in (0 : ℝ)..t, L (sliceDefect X (u i) (φ i, τ))) l (𝓝 0) := by
    have h := (tendsto_integral_norm_sliceDefect_of_tendsto_integral_norm_sq hu hX hφa hφ le_rfl
      ht.1 ht.2).const_mul ‖L‖
    rw [mul_zero] at h
    refine squeeze_zero_norm (fun i ↦ ?_) h
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun τ _ ↦ L.le_opNorm _)
      ((continuous_const.mul (continuous_sliceDefect_slice (isOpen_Ioi.prod isOpen_univ)
        (hu i) hX fun t ↦ ⟨hφa i, mem_univ t⟩).norm).intervalIntegrable _ _)
  have hL : Tendsto (fun i ↦ L (u i (φ i, t)) - L (u i (φ i, 0))) l (𝓝 (L (x t) - L (x 0))) :=
    ((L.continuous.tendsto _).comp (hx t ht)).sub
      ((L.continuous.tendsto _).comp (hx 0 ⟨le_rfl, zero_le_one⟩))
  simp_rw [hsplit] at hL
  simpa using (tendsto_nhds_unique (hA.add hD) hL).symm

/-- **The integral equation passes to the limit.** Let `X` be continuous and let `u i` be `C¹` on
the half-planes `s > a i`, in a Banach space. If the paths `t ↦ u i (s_i, t)` at `s_i > a i` lie on
`[0, 1]` in a compact set `K`, converge pointwise on `[0, 1]` to `x` and the `L²` norms of their
defects tend to `0`, then `x(t) - x(0) = ∫₀ᵗ X(τ, x(τ)) dτ` for `t ∈ [0, 1]`. No periodicity is
assumed, so this serves both periodic loops and paths on strips. -/
theorem sub_eq_integral_of_tendsto_integral_norm_sq_sliceDefect [CompleteSpace V] {ι : Type*}
    {u : ι → ℝ × ℝ → V} {a : ι → ℝ} (hu : ∀ i, ContDiffOn ℝ 1 (u i) (Ioi (a i) ×ˢ univ))
    (hX : Continuous (uncurry X)) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {φ : ι → ℝ}
    (hφa : ∀ i, a i < φ i) {K : Set V} (hK : IsCompact K)
    (huK : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, u i (φ i, t) ∈ K)
    (hφ : Tendsto (fun i ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u i) (φ i, t)‖ ^ 2) l (𝓝 0))
    {x : ℝ → V} (hx : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i ↦ u i (φ i, t)) l (𝓝 (x t))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    x t - x 0 = ∫ τ in (0 : ℝ)..t, X τ (x τ) := by
  simpa using sub_eq_integral_of_tendsto_integral_norm_sq_sliceDefect_map
    (ContinuousLinearMap.id ℝ V) hu hX hφa hK huK hφ hx ht

/-- **Paths with small defect converge to solutions.** Let `X` be a continuous time-dependent
vector field and let `u n` be `C¹` on the half-planes `s > a n`. Let `s_n > a n` be times at which
the paths `t ↦ u n (s_n, t)`, `t ∈ [0, 1]`, lie in a compact set `K`. If the `L²` norm of the defect
`∂_t u n - X(t, u n)` over the path of `u n` at `s_n` tends to `0`, then a subsequence of the paths
converges uniformly on `[0, 1]` to a solution `x` of `x' = X(t, x)` on `[0, 1]` in `K`. This is the
common step behind the periodic orbits at the ends of half-cylinders
(`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral`) and the chords at the
ends of half-strips. -/
theorem exists_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral {u : ℕ → ℝ × ℝ → V}
    {a : ℕ → ℝ} (hu : ∀ n, ContDiffOn ℝ 1 (u n) (Ioi (a n) ×ˢ univ))
    (hX : Continuous (uncurry X)) {φ : ℕ → ℝ} (hφa : ∀ n, a n < φ n) {K : Set V}
    (hK : IsCompact K) (huK : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, u n (φ n, t) ∈ K)
    (hφ : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u n) (φ n, t)‖ ^ 2) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ x : ℝ → V, (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧
      TendstoUniformlyOn (fun n t ↦ u (ψ n) (φ (ψ n), t)) x atTop (Icc 0 1) := by
  -- A bound for `X` on `[0, 1] × K`.
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hX.continuousOn
  -- Pass to the tail of the sequence on which the squared defect integral is at most `1`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.eventually (gt_mem_nhds zero_lt_one))
  set y : ℕ → ℝ → V := fun n t ↦ u (N + n) (φ (N + n), t)
  -- The paths share the modulus of continuity `h ↦ B h + √h` on `[0, 1]`.
  have hmod : ∀ n, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ ≤ t₂ →
      dist (y n t₂) (y n t₁) ≤ B * (t₂ - t₁) + √(t₂ - t₁) := fun n _ ht₁ _ ht₂ ht ↦
    dist_le_mul_add_sqrt_of_integral_norm_sq_sliceDefect_le_one (hu _) hX (hφa (N + n))
      (fun t ht ↦ hB (t, _) ⟨ht, huK _ t ht⟩) (hN _ (Nat.le_add_right N n)).le ht₁ ht₂ ht
  have hρ : Tendsto (fun h : ℝ ↦ B * h + √h) (𝓝 0) (𝓝 0) := by
    have hb : Continuous fun h : ℝ ↦ B * h + √h :=
      (continuous_const.mul continuous_id).add Real.continuous_sqrt
    simpa using hb.tendsto 0
  obtain ⟨ψ', hψ', x, hxcont, hux'⟩ :=
    exists_tendstoUniformlyOn_Icc_subseq_of_modulus hK (fun n ↦ huK (N + n)) hρ hmod
  set ψ : ℕ → ℕ := fun n ↦ N + ψ' n
  have hψ : StrictMono ψ := fun m n h ↦ Nat.add_lt_add_left (hψ' h) N
  have hux : TendstoUniformlyOn (fun n t ↦ u (ψ n) (φ (ψ n), t)) x atTop (Icc 0 1) := hux'
  have hdef : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u (ψ n)) (φ (ψ n), t)‖ ^ 2)
      atTop (𝓝 0) :=
    hφ.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ N) hψ'.tendsto_atTop)
  -- In the completion `ι : V → V̂`, the limit solves the integral equation on `[0, 1]`, hence
  -- `(ι ∘ x)' = ι (X(t, x))` within `[0, 1]`; as `ι` is isometric, `x' = X(t, x)` within `[0, 1]`.
  set ι : V →L[ℝ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ι (x t) - ι (x 0) = ∫ τ in (0 : ℝ)..t, ι (X τ (x τ)) :=
    fun t ht ↦ sub_eq_integral_of_tendsto_integral_norm_sq_sliceDefect_map ι
      (fun n ↦ hu (ψ n)) hX (fun n ↦ hφa (ψ n)) hK (fun n ↦ huK (ψ n)) hdef
      (fun t ht ↦ hux.tendsto_at ht) ht
  have hY : ContinuousOn (fun τ ↦ ι (X τ (x τ))) (Icc 0 1) :=
    ι.continuous.comp_continuousOn (hX.comp_continuousOn (continuousOn_id.prodMk hxcont))
  refine ⟨ψ, hψ, x, fun t ht ↦ hK.isClosed.mem_of_tendsto (hux.tendsto_at ht)
    (Eventually.of_forall fun n ↦ huK (ψ n) t ht), fun t ht ↦ ?_, hux⟩
  have h : HasDerivWithinAt (fun τ ↦ ι (x τ)) (ι (X t (x t))) (Icc 0 1) t :=
    ((intervalIntegral.hasDerivWithinAt_integral hY ⟨le_rfl, zero_le_one⟩ ht).const_add
      (ι (x 0))).congr_of_mem (fun τ hτ ↦ by rw [← hint τ hτ, add_sub_cancel]) ht
  rw [hasDerivWithinAt_iff_isLittleO] at h ⊢
  rw [← Asymptotics.isLittleO_completion_left]
  simpa [ι, UniformSpace.Completion.coe_sub] using h

/-- **Loops with small defect converge to periodic orbits.** Let `X` be a continuous,
`1`-periodic time-dependent vector field and let `u n` be `C¹` on the half-cylinders `s > a n`.
Let `s_n > a n` be times at which the loops `t ↦ u n (s_n, t)` are `1`-periodic and lie in a
compact set `K`. If the `L²` norm of the defect `∂_t u n - X(t, u n)` over the loop of `u n` at
`s_n` tends to `0`, then a subsequence of the loops `t ↦ u n (s_n, t)` converges uniformly to a
`1`-periodic solution `x` of `x' = X(t, x)`. The maps may be one map `u`, as at the end of a single
half-cylinder, or a sequence of maps, as along the necks of a sequence of Floer cylinders. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral {u : ℕ → ℝ × ℝ → V}
    {a : ℕ → ℝ} (hu : ∀ n, ContDiffOn ℝ 1 (u n) (Ioi (a n) ×ˢ univ))
    (hX : Continuous (uncurry X)) (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    {φ : ℕ → ℝ} (hφa : ∀ n, a n < φ n) (hper : ∀ n, Periodic (fun t ↦ u n (φ n, t)) 1)
    {K : Set V} (hK : IsCompact K) (huK : ∀ n t, u n (φ n, t) ∈ K)
    (hφ : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u n) (φ n, t)‖ ^ 2) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧
      TendstoUniformly (fun n t ↦ u (ψ n) (φ (ψ n), t)) x atTop := by
  obtain ⟨ψ, hψ, x₀, -, hx₀, hux₀⟩ :=
    exists_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral hu hX hφa hK
      (fun n t _ ↦ huK n t) hφ
  -- The limit takes the same value at `0` and `1`, so it extends to a `1`-periodic loop `x`.
  have h₀₁ : x₀ 1 = x₀ 0 := tendsto_nhds_unique (hux₀.tendsto_at ⟨zero_le_one, le_rfl⟩)
    ((hux₀.tendsto_at ⟨le_rfl, zero_le_one⟩).congr fun n ↦ by simpa using (hper (ψ n) 0).symm)
  set x : ℝ → V := fun t ↦ x₀ (Int.fract t)
  have hxper : Periodic x 1 := fun t ↦ by simp only [x, Int.fract_add_one]
  have hxx₀ : EqOn x x₀ (Icc 0 1) := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | h1
    · simp [x, h₀₁]
    · simp [x, Int.fract_eq_self.2 ⟨ht.1, h1⟩]
  refine ⟨ψ, hψ, x, hxper, hasDerivAt_of_periodic_of_hasDerivWithinAt one_pos hxper
    (fun t ↦ by simp only [hxper t, hXper (x t) t]) 0 fun t ht ↦ ?_,
    Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc (fun n ↦ hper (ψ n)) hxper one_pos
      (hux₀.congr_right hxx₀.symm)⟩
  rw [zero_add] at ht ⊢
  rw [hxx₀ ht]
  exact (hx₀ t ht).congr hxx₀ (hxx₀ ht)

/-- **Loops with small defect converge to periodic orbits**, for a sequence of loops. Let `X` be
a continuous, `1`-periodic time-dependent vector field, and let `γ n` be `C¹`, `1`-periodic loops
in a compact set `K`. If the `L²` norm of the defect `γ n' - X(t, γ n)` over `[0, 1]` tends to
`0`, then a subsequence of the loops converges uniformly to a `1`-periodic solution `x` of
`x' = X(t, x)` with values in `K`. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral_deriv_sub
    {γ : ℕ → ℝ → V} (hγ : ∀ n, ContDiff ℝ 1 (γ n)) (hper : ∀ n, Periodic (γ n) 1)
    {K : Set V} (hK : IsCompact K) (hγK : ∀ n t, γ n t ∈ K)
    (hX : Continuous (uncurry X)) (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hγX : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖deriv (γ n) t - X t (γ n t)‖ ^ 2) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧
      (∀ t, x t ∈ K) ∧ TendstoUniformly (fun n ↦ γ (ψ n)) x atTop := by
  -- The loops are those of the maps `(s, t) ↦ γ n t`, which do not depend on `s`.
  have hdef (n : ℕ) (s t : ℝ) :
      sliceDefect X (fun w ↦ γ n w.2) (s, t) = deriv (γ n) t - X t (γ n t) :=
    sliceDefect_eq_deriv_sub
      (((hγ n).differentiable one_ne_zero t).comp (s, t) differentiableAt_snd)
  obtain ⟨ψ, hψ, x, hxper, hx, hux⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral (a := fun _ ↦ 0)
      (u := fun n w ↦ γ n w.2) (fun n ↦ ((hγ n).comp contDiff_snd).contDiffOn) hX hXper
      (φ := fun _ ↦ 1) (fun _ ↦ one_pos) hper hK hγK (by simpa only [hdef] using hγX)
  exact ⟨ψ, hψ, x, hxper, hx, fun t ↦ hK.isClosed.mem_of_tendsto (hux.tendsto_at t)
    (Eventually.of_forall fun n ↦ hγK _ t), hux⟩

/-- **Loops with square-integrable defect accumulate at periodic orbits.** Let `X` be a
continuous, `1`-periodic time-dependent vector field and let `u` be `C¹` on the half-cylinder
`s > a`, with `1`-periodic loops `t ↦ u(s, t)` in a compact set. If the squared norm of the defect
`∂_t u - X(t, u)` has finite integral over `(a, ∞) × [0, 1]`, then there are a `1`-periodic
solution `x` of `x' = X(t, x)` and `s_n → ∞`, with `s_n > a`, such that the loops
`t ↦ u(s_n, t)` converge uniformly to `x` and the `L²` norms of the defect over them tend to
`0`. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_ne_top
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    {K : Set V} (hK : IsCompact K) (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K)
    (hX : Continuous (uncurry X)) (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, a < φ n) ∧ Tendsto φ atTop atTop ∧
        TendstoUniformly (fun n t ↦ u (φ n, t)) x atTop ∧
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (φ n, t)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨φ, hφa, hφ, hdef⟩ := exists_tendsto_integral_norm_sq_sliceDefect hu hX hfin
  obtain ⟨ψ, hψ, x, hxper, hx, hux⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral (fun _ ↦ hu) hX hXper hφa
      (fun n ↦ hper _ (hφa n)) hK (fun n ↦ huK _ (hφa n)) hdef
  exact ⟨x, hxper, hx, φ ∘ ψ, fun n ↦ hφa (ψ n), hφ.comp hψ.tendsto_atTop, hux,
    hdef.comp hψ.tendsto_atTop⟩

end Limit

section NegativeEnd

/-! ### Negative end -/

/-- **Loops with square-integrable defect accumulate at periodic orbits at the negative end.** Let
`X` be a continuous, `1`-periodic time-dependent vector field and let `u` be `C¹` on the
half-cylinder `s < a`, with `1`-periodic loops `t ↦ u(s, t)` in a compact set. If the squared norm
of the defect `∂_t u - X(t, u)` has finite integral over `(-∞, a) × [0, 1]`, then there are a
`1`-periodic solution `x` of `x' = X(t, x)` and `s_n → -∞`, with `s_n < a`, such that the loops
`t ↦ u(s_n, t)` converge uniformly to `x` and the `L²` norms of the defect over them tend to
`0`. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_Iio_ne_top
    (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ)) (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    {K : Set V} (hK : IsCompact K) (huK : ∀ s, s < a → ∀ t, u (s, t) ∈ K)
    (hX : Continuous (uncurry X)) (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hfin : ∫⁻ z in Iio a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, φ n < a) ∧ Tendsto φ atTop atBot ∧
        TendstoUniformly (fun n t ↦ u (φ n, t)) x atTop ∧
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (φ n, t)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨x, hxper, hx, φ, hφa, hφ, hux, hdef⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_ne_top (contDiffOn_comp_neg_fst hu)
      (fun s hs ↦ hper (-s) (neg_lt.1 hs)) hK (fun s hs ↦ huK (-s) (neg_lt.1 hs)) hX hXper
      (by rwa [setLIntegral_norm_sq_sliceDefect_comp_neg_fst])
  refine ⟨x, hxper, hx, fun n ↦ -φ n, fun n ↦ neg_lt.2 (hφa n),
    tendsto_neg_atTop_atBot.comp hφ, hux, ?_⟩
  simpa using hdef

end NegativeEnd

end TauCeti
