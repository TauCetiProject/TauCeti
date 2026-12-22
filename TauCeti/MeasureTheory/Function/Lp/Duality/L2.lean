/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Order.CountableSup

/-!
# Norming `L^q` norms by square-integrable functions

For `h ∈ L²` and every `1 ≤ q ≤ ∞`, the `L^q` norm of `h` is the supremum of the real parts
of the `L²` pairings `⟪h, g⟫` over the `g ∈ L²` in the unit ball of `L^{q'}`, the form used to
norm mixed norms `L^p_t L^q_x`.

## Main declarations

* `MeasureTheory.Lp.exists_eLpNorm_le_one_and_lt_re_inner`: for `1 ≤ q ≤ ∞`, the `L^q` norm of
  `h ∈ L²`, finite or not, is the supremum of `re ⟪h, g⟫` over the `g ∈ L²` in the unit ball of
  `L^{q'}`.
* `TopologicalSpace.IsSeparable.exists_seq_eLpNorm_eq_iSup_ofReal_re_inner`: a countable family
  of such `g` norms every element of a separable subset of `L²` in `L^q`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace MeasureTheory

variable {α 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]

/-- Under a bound `re ⟪h, g⟫ ≤ c` on the pairings of `h ∈ L²` with the functions `g ∈ L²` of
`L^{q'}` norm at most one, every `g ∈ L²` of finite `L^{q'}` norm satisfies
`‖⟪h, g⟫‖ ≤ c ‖g‖_{q'}`: rescale `g` to norm one and rotate the pairing onto the real axis. -/
private theorem Lp.enorm_inner_le_of_forall_re_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {q' : ℝ≥0∞} (hq' : q' ≠ 0) {h : Lp E 2 μ} {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ g : Lp E 2 μ, eLpNorm g q' μ ≤ 1 → RCLike.re ⟪h, g⟫_𝕜 ≤ c) (g : Lp E 2 μ)
    (hg : eLpNorm g q' μ ≠ ∞) :
    ‖⟪h, g⟫_𝕜‖ₑ ≤ ENNReal.ofReal c * eLpNorm g q' μ := by
  set a := eLpNorm g q' μ
  rcases eq_or_ne a 0 with ha0 | ha0
  · have hg0 : g = 0 := Lp.ext ((eLpNorm_eq_zero_iff hq').1 ha0
      |>.trans (Lp.coeFn_zero E 2 μ).symm)
    simp [hg0]
  set z := ⟪h, g⟫_𝕜
  rcases eq_or_ne z 0 with hz0 | hz0
  · simp [hz0]
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha0 hg
  have : 0 < ‖z‖ := norm_pos_iff.2 hz0
  -- The rescaled and rotated test function `k • g` has norm one and pairing `‖z‖ / ‖g‖_{q'}`.
  set k : 𝕜 := ((a.toReal⁻¹ * ‖z‖⁻¹ : ℝ) : 𝕜) * (starRingEnd 𝕜) z
  have hk : ‖k‖ = a.toReal⁻¹ := by
    rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_conj, abs_of_pos (by positivity)]
    field_simp
  have hkg : eLpNorm (k • g) q' μ ≤ 1 := by
    have ha : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal hg
    rw [eLpNorm_congr_ae (Lp.coeFn_smul k g), eLpNorm_const_smul, ← ofReal_norm, hk]
    calc ENNReal.ofReal a.toReal⁻¹ * a = ENNReal.ofReal a.toReal⁻¹ * ENNReal.ofReal a.toReal := by
          rw [ha]
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hapos.ne', ENNReal.ofReal_one]
      _ ≤ 1 := le_rfl
  have hre : RCLike.re ⟪h, k • g⟫_𝕜 = ‖z‖ / a.toReal := by
    rw [inner_smul_right, mul_assoc, RCLike.conj_mul, RCLike.re_ofReal_mul]
    norm_cast
    field_simp
  have hle : ‖z‖ ≤ c * a.toReal := by
    have := H _ hkg
    rw [hre, div_le_iff₀ hapos] at this
    exact this
  calc ‖z‖ₑ = ENNReal.ofReal ‖z‖ := (ofReal_norm z).symm
    _ ≤ ENNReal.ofReal (c * a.toReal) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal c * a := by rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hg]

/-- Under the bound of `Lp.enorm_inner_le_of_forall_re_inner_le`, every bounded `g` vanishing off
a set of finite measure satisfies `‖∫ ⟪h, g⟫‖ ≤ c ‖g‖_{q'}`: such a `g` is square integrable, and
the integral is its pairing with `h` in `L²`. -/
private theorem Lp.enorm_integral_inner_le_of_forall_re_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {q' : ℝ≥0∞} (hq' : q' ≠ 0) {h : Lp E 2 μ}
    {c : ℝ} (hc : 0 ≤ c) (H : ∀ g : Lp E 2 μ, eLpNorm g q' μ ≤ 1 → RCLike.re ⟪h, g⟫_𝕜 ≤ c)
    {g : α → E} {s : Set α} (hs : μ s ≠ ∞) (hgs : ∀ x, x ∉ s → g x = 0) (hg : MemLp g ∞ μ) :
    ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ ENNReal.ofReal c * eLpNorm g q' μ := by
  have hg2 : MemLp g 2 μ := hg.mono_exponent_of_measure_support_ne_top hgs hs le_top
  have hnorm : eLpNorm (hg2.toLp g) q' μ = eLpNorm g q' μ := eLpNorm_congr_ae hg2.coeFn_toLp
  rw [← L2.inner_toLp h hg2, ← hnorm]
  exact Lp.enorm_inner_le_of_forall_re_inner_le hq' hc H _
    (hnorm ▸ (hg.mono_exponent_of_measure_support_ne_top hgs hs le_top).eLpNorm_ne_top)

/-- **Norming `L^q` norms by square-integrable functions.** Let `q` and `q'` be Hölder conjugate,
`1 ≤ q ≤ ∞`. For every `h ∈ L²`, the `L^q` norm of `h`, finite or not, is the supremum of
`re ⟪h, g⟫` over the functions `g ∈ L²` in the unit ball of `L^{q'}`: below every `c` with
`c < ‖h‖_q` there is such a `g` with `c < re ⟪h, g⟫`. The converse bound
`re ⟪h, g⟫ ≤ ‖h‖_q ‖g‖_{q'}` is Hölder's inequality (`TauCeti.enorm_integral_inner_le`). -/
theorem Lp.exists_eLpNorm_le_one_and_lt_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q'] (h : Lp E 2 μ) {c : ℝ}
    (hc : ENNReal.ofReal c < eLpNorm h q μ) :
    ∃ g : Lp E 2 μ, eLpNorm g q' μ ≤ 1 ∧ c < RCLike.re ⟪h, g⟫_𝕜 := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact ⟨0, (eLpNorm_eq_zero_of_ae_zero (Lp.coeFn_zero _ _ _)).trans_le zero_le_one,
      by simpa using hc0⟩
  by_contra! H
  refine hc.not_ge ?_
  -- `h` vanishes off a measurable set `t` on which `μ` is σ-finite: argue on `μ|_t`.
  have hfin := MemLp.aefinStronglyMeasurable (Lp.memLp h) ENNReal.ofNat_ne_top
  have ht : MeasurableSet hfin.sigmaFiniteSet := hfin.measurableSet
  have := hfin.sigmaFinite_restrict
  rw [← eLpNorm_congr_ae (indicator_ae_eq_of_restrict_compl_ae_eq_zero ht hfin.ae_eq_zero_compl),
    eLpNorm_indicator_eq_eLpNorm_restrict ht.nullMeasurableSet]
  -- Test functions for `μ|_t`, extended by zero, are test functions for `μ`.
  have hC : ∀ (g : α → E) (s : Set α), μ.restrict hfin.sigmaFiniteSet s ≠ ∞ →
      (∀ x, x ∉ s → g x = 0) → MemLp g ∞ (μ.restrict hfin.sigmaFiniteSet) →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ.restrict hfin.sigmaFiniteSet‖ₑ ≤
        ENNReal.ofReal c * eLpNorm g q' (μ.restrict hfin.sigmaFiniteSet) := by
    intro g s hs hgs hg
    have hint : ∫ x, ⟪h x, hfin.sigmaFiniteSet.indicator g x⟫_𝕜 ∂μ =
        ∫ x in hfin.sigmaFiniteSet, ⟪h x, g x⟫_𝕜 ∂μ := by
      rw [← integral_indicator ht]
      congr 1 with x
      by_cases hx : x ∈ hfin.sigmaFiniteSet <;> simp [hx]
    rw [← hint, ← eLpNorm_indicator_eq_eLpNorm_restrict ht.nullMeasurableSet]
    refine Lp.enorm_integral_inner_le_of_forall_re_inner_le hqq.symm.ne_zero hc0 H
      (s := s ∩ hfin.sigmaFiniteSet) (by rwa [Measure.restrict_apply' ht] at hs) (fun x hx ↦ ?_)
      ((memLp_indicator_iff_restrict ht.nullMeasurableSet).2 hg)
    by_cases hxt : x ∈ hfin.sigmaFiniteSet
    · rw [Set.indicator_of_mem hxt]
      exact hgs x fun hxs ↦ hx ⟨hxs, hxt⟩
    · exact Set.indicator_of_notMem hxt _
  exact (Lp.aestronglyMeasurable h).restrict.eLpNorm_le_of_forall_enorm_integral_inner_le
    (𝕜 := 𝕜) hC

end MeasureTheory

namespace TopologicalSpace.IsSeparable

variable {X 𝕜 E : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Countable norming families.** Let `q` and `q'` be Hölder conjugate. For every separable set
`S` of square-integrable functions there is a sequence `gₙ` of square-integrable functions in the
unit ball of `L^{q'}` which norms every element of `S` in `L^q`:

`‖h‖_q = supₙ re ⟪h, gₙ⟫` for every `h ∈ S`,

whether `‖h‖_q` is finite or not. -/
theorem exists_seq_eLpNorm_eq_iSup_ofReal_re_inner {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    {S : Set (Lp E 2 μ)} (hS : IsSeparable S) :
    ∃ g : ℕ → Lp E 2 μ, (∀ n, eLpNorm (g n) q' μ ≤ 1) ∧
      ∀ h ∈ S, eLpNorm h q μ = ⨆ n, ENNReal.ofReal (RCLike.re ⟪h, g n⟫_𝕜) := by
  have := hS.separableSpace
  set Γ := {g : Lp E 2 μ // eLpNorm g q' μ ≤ 1}
  -- A countable set `D` of test functions realizes the supremum over all of `Γ` on `S`.
  obtain ⟨D, hDc, hD⟩ := TauCeti.exists_countable_iSup_eq_of_continuous
    (f := fun (γ : Γ) (h : S) ↦ ENNReal.ofReal (RCLike.re ⟪(h : Lp E 2 μ), (γ : Lp E 2 μ)⟫_𝕜))
    fun γ ↦ ENNReal.continuous_ofReal.comp
      (RCLike.continuous_re.comp (continuous_subtypeVal.inner continuous_const))
  obtain ⟨g, hg⟩ := ((hDc.image Subtype.val).insert 0).exists_eq_range (Set.insert_nonempty _ _)
  have hgΓ : ∀ n, eLpNorm (g n) q' μ ≤ 1 := by
    intro n
    have hn : g n ∈ insert 0 (Subtype.val '' D) := hg ▸ Set.mem_range_self n
    rcases hn with hn | ⟨γ, -, hγ⟩
    · exact hn ▸ (eLpNorm_eq_zero_of_ae_zero (Lp.coeFn_zero _ _ _)).trans_le zero_le_one
    · exact hγ ▸ γ.property
  refine ⟨g, hgΓ, fun h hh ↦ le_antisymm ?_ (iSup_le fun n ↦ ?_)⟩
  · calc eLpNorm h q μ ≤ ⨆ γ : Γ, ENNReal.ofReal (RCLike.re ⟪h, (γ : Lp E 2 μ)⟫_𝕜) := by
          -- Below `‖h‖_q`, the pairing with some test function is larger.
          refine le_of_forall_lt fun b hb ↦ ?_
          obtain ⟨γ, hγ, hbγ⟩ := Lp.exists_eLpNorm_le_one_and_lt_re_inner (𝕜 := 𝕜) (q' := q') h
            (c := b.toReal) (by rwa [ENNReal.ofReal_toReal hb.ne_top])
          exact lt_iSup_iff.2 ⟨⟨γ, hγ⟩, (ENNReal.ofReal_toReal hb.ne_top).symm.trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hbγ)⟩
      _ = ⨆ γ ∈ D, ENNReal.ofReal (RCLike.re ⟪h, (γ : Lp E 2 μ)⟫_𝕜) := hD ⟨h, hh⟩
      _ ≤ ⨆ n, ENNReal.ofReal (RCLike.re ⟪h, g n⟫_𝕜) := by
          refine iSup₂_le fun γ hγ ↦ ?_
          obtain ⟨n, hn⟩ : (γ : Lp E 2 μ) ∈ Set.range g :=
            hg ▸ Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hγ)
          exact le_iSup_of_le n (by rw [hn])
  · -- Hölder's inequality bounds each pairing.
    calc ENNReal.ofReal (RCLike.re ⟪h, g n⟫_𝕜) ≤ ‖⟪h, g n⟫_𝕜‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (RCLike.re_le_norm _)
      _ ≤ eLpNorm h q μ * eLpNorm (g n) q' μ := by
          rw [L2.inner_def]
          exact TauCeti.enorm_integral_inner_le
      _ ≤ eLpNorm h q μ := mul_le_of_le_one_right' (hgΓ n)

end TopologicalSpace.IsSeparable
