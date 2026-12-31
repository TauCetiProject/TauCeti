/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Dominated convergence in `Lᵖ`

For a finite exponent `q`, if the functions `f n` converge to `g` almost everywhere
and the errors `‖f n - g‖ₑ` are eventually dominated by a fixed nonnegative multiple of the
enorm of a `MemLp` function, then `f n → g` in the `Lᵖ` seminorm. In particular, this applies
when truncating a function by cutoffs that are eventually `1` on every bounded set.
The dominating function's codomain only needs a topology and an extended norm.
The same holds for convergence in the space `Lp`, for classes with given representatives; in
particular, functions dominated by the norm of their almost everywhere limit converge to it there.

The file also records the reverse Fatou lemma for `Lᵖ` seminorms over sets: the `Lᵖ` seminorms of
a function over measurable sets `s n` have limit superior at most its `Lᵖ` seminorm over
`limsup s n`, the set of points lying in infinitely many `s n`.
The results on `Lᵖ` seminorms over sets only need a topology and an extended norm on the codomain.

## Main declarations

* `TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto`: the convergence `eLpNorm (f n - g) q m → 0`.
* `TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le`: the same conclusion when the
  functions themselves are eventually dominated by a fixed `ℝ≥0∞`-valued `MemLp` function.
* `TauCeti.tendsto_eLpNorm_smul_sub_of_ae_tendsto_one`: uniformly bounded scalar multipliers
  `c n` tending to `1` almost everywhere give `c n • f → f` in `Lᵖ` for `f ∈ Lᵖ`.
* `TauCeti.ae_norm_le_of_ae_tendsto`: an almost everywhere bound passes to almost everywhere
  limits.
* `TauCeti.ae_norm_sub_le_of_ae_tendsto`: functions bounded by `C` almost everywhere are within
  `C + C` of their almost everywhere limit.
* `TauCeti.tendsto_eLpNorm_sub_of_ae_norm_le`: on a finite measure space, a uniformly essentially
  bounded sequence that converges almost everywhere converges in every finite `Lᵖ` seminorm.
* `TauCeti.tendsto_eLpNorm_comp_sub_of_ae_tendsto`: on a finite measure space, composing an almost
  everywhere convergent sequence with a continuous retraction onto a bounded set `K` converges in
  every finite `Lᵖ` seminorm to the limit, if that limit takes values in `K`.
* `ContinuousLinearMap.tendsto_eLpNorm_apply_sub_apply_of_ae_tendsto`: on a finite measure, if
  bounded multipliers `Mₙ` converge almost everywhere to `M₀` and the `vₙ` are bounded in `Lᵖ`, then
  `B (Mₙ - M₀) vₙ → 0` in `L^r` for `1 / r = 1 / q + 1 / p`, `q < ∞`.
* `TauCeti.tendsto_Lp_of_ae_tendsto_of_norm_le`: for a finite exponent `p ≥ 1`, elements of
  `Lp` converge when their representatives converge almost everywhere and are dominated by a fixed
  function in `Lᵖ`.
* `TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le`: if `uₙ → u` almost everywhere with
  `‖uₙ‖ ≤ ‖u‖`, then the `Lp` classes of `uₙ` converge to any representative of `u`.
* `TauCeti.tendsto_eLpNorm_restrict_of_ae_eventually_notMem`: for a finite exponent, the `Lᵖ`
  norms of a function over sets that almost every point eventually leaves tend to zero.
* `TauCeti.tendsto_eLpNorm_restrict_Ioo`: for a finite exponent, the `Lᵖ` norm of a function on
  the unit interval `(t, t + 1)` tends to zero as `t` tends to infinity in either direction.
* `TauCeti.tendsto_eLpNorm_restrict_closedBall`: for a finite exponent and a measure vanishing on
  points, the `Lᵖ` norm of a function on the closed ball of radius `r` about a point tends to zero
  with `r`.
* `TauCeti.tendsto_eLpNorm_restrict_compl_ball`: for a finite exponent, the `Lᵖ` norm of a function
  in `Lᵖ` outside the ball of radius `r` about a point tends to zero as `r → ∞`.
* `TauCeti.limsup_eLpNorm_restrict_le`: `limsup ‖g‖_{Lᵖ(s n)} ≤ ‖g‖_{Lᵖ(limsup s n)}` for
  `p < ∞` when the `s n` lie in a set `t` with `g ∈ Lᵖ(t)`.
* `TauCeti.tendsto_eLpNorm_cutoff_smul_add_sub`: for cutoffs `ρ n` on the line with
  `|ρ n'| ≤ C (1 + |s|)⁻¹`, `ρ n g + ρ n' k → g` in `Lᵖ` when `g` and `(1 + |s|)⁻¹ k` are in `Lᵖ`,
  with the pointwise error estimate `TauCeti.norm_smul_add_smul_sub_le`.
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

/-- **Dominated convergence in `Lᵖ`.** For a finite exponent, if `f n` converges to `g` at almost
every point and `‖f n - g‖ₑ` is eventually dominated by a fixed nonnegative multiple of the enorm
of a `MemLp` function, then `f n → g` in the `Lᵖ` seminorm.
The dominating function may take values in any topological space with an extended norm.
Both the measurability of `f n` and the domination are only needed eventually along `l`, and `g`
is not assumed to be measurable: if `l ≠ ⊥`, it is the a.e. limit of a sequence `f (u k)` of
a.e. strongly measurable terms, hence a.e. strongly measurable itself, while for `l = ⊥` the
conclusion holds trivially. -/
theorem tendsto_eLpNorm_sub_of_ae_tendsto {α ι F G : Type*} [MeasurableSpace α]
    {m : Measure α} [SeminormedAddGroup F] [IsTopologicalAddGroup F]
    [TopologicalSpace G] [ENorm G]
    {l : Filter ι} [l.IsCountablyGenerated] {q : ℝ≥0∞}
    (hq : q ≠ ∞) {f : ι → α → F} {g : α → F}
    (hf : ∀ᶠ n in l, AEStronglyMeasurable (f n) m)
    {bound : α → G} (hb : MemLp bound q m)
    {C : ℝ≥0} (hbound : ∀ᶠ n in l, ∀ᵐ x ∂m, ‖f n x - g x‖ₑ ≤ C * ‖bound x‖ₑ)
    (hlim : ∀ᵐ x ∂m, Tendsto (fun n => f n x) l (𝓝 (g x))) :
    Tendsto (fun n => eLpNorm (f n - g) q m) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hg : AEStronglyMeasurable g m := by
    obtain ⟨u, hu, hum⟩ := exists_seq_forall_of_frequently hf.frequently
    exact aestronglyMeasurable_of_tendsto_ae atTop hum (hlim.mono fun x hx => hx.comp hu)
  have hfg : ∀ᶠ n in l, AEStronglyMeasurable (f n - g) m := hf.mono fun _ hn => hn.sub hg
  rcases eq_or_ne q 0 with rfl | hq0
  · exact tendsto_const_nhds.congr' (hfg.mono fun _ hn => (eLpNorm_exponent_zero hn).symm)
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  refine Tendsto.congr' (hfg.mono fun _ hn =>
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hn).symm) ?_
  have hlint : Tendsto (fun n => ∫⁻ x, ‖(f n - g) x‖ₑ ^ q.toReal ∂m) l (𝓝 0) := by
    simpa only [lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence'
      (F := fun n x => ‖(f n - g) x‖ₑ ^ q.toReal) (f := fun _ => 0)
      (fun x => ((C : ℝ≥0∞) * ‖bound x‖ₑ) ^ q.toReal)
      (hfg.mono fun _ hn => hn.eNorm.pow_const _)
      (hbound.mono fun _ hn => hn.mono fun _ hx => ENNReal.rpow_le_rpow hx hr.le)
      (by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
        rw [lintegral_const_mul' _ _ (by simp [hr.le])]
        exact ENNReal.mul_ne_top (by simp [hr.le])
          (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hq hb.eLpNorm_lt_top).ne)
      (hlim.mono fun x hx => by
        simpa [hr] using (hx.sub (tendsto_const_nhds (x := g x))).eNorm.ennrpow_const q.toReal)
  simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.2 hr)] using
    hlint.ennrpow_const (1 / q.toReal)

/-- For a finite exponent, almost everywhere convergence of functions eventually dominated
almost everywhere by a fixed `ℝ≥0∞`-valued `MemLp` function implies convergence in the `Lᵖ`
seminorm. Both measurability and domination are required only eventually along a countably
generated filter. -/
theorem tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le {α ι F : Type*} [MeasurableSpace α]
    {m : Measure α} [SeminormedAddGroup F] [IsTopologicalAddGroup F]
    {l : Filter ι} [l.IsCountablyGenerated] {q : ℝ≥0∞} (hq : q ≠ ∞)
    {f : ι → α → F} {g : α → F}
    (hf : ∀ᶠ n in l, AEStronglyMeasurable (f n) m)
    {M : α → ℝ≥0∞} (hM : MemLp M q m)
    (hle : ∀ᶠ n in l, ∀ᵐ x ∂m, ‖f n x‖ₑ ≤ M x)
    (hlim : ∀ᵐ x ∂m, Tendsto (fun n ↦ f n x) l (𝓝 (g x))) :
    Tendsto (fun n ↦ eLpNorm (f n - g) q m) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨u, hu, hum⟩ := exists_seq_forall_of_frequently hle.frequently
  have hg : ∀ᵐ x ∂m, ‖g x‖ₑ ≤ M x := by
    filter_upwards [hlim, ae_all_iff.2 hum] with x hx hux
    exact le_of_tendsto (hx.comp hu).eNorm (.of_forall hux)
  refine tendsto_eLpNorm_sub_of_ae_tendsto hq hf hM (C := 2) (hle.mono fun n hn ↦ ?_) hlim
  filter_upwards [hn, hg] with x hx hxg
  rw [eNorm_eq_self, ENNReal.coe_ofNat, two_mul]
  exact eNorm_sub_le.trans (add_le_add hx hxg)

/-- **Multipliers tending to one.** For a finite exponent `q` and `f ∈ Lᵖ`, if the scalar
functions `c n` are eventually almost everywhere strongly measurable and almost everywhere bounded
by a constant `C`, and `c n → 1` almost everywhere, then `c n • f → f` in the `Lᵖ` seminorm. The
errors `‖c n • f - f‖ₑ` are dominated by `(C + 1) ‖f‖ₑ`
(`TauCeti.eNorm_smul_sub_self_le`). -/
theorem tendsto_eLpNorm_smul_sub_of_ae_tendsto_one {α ι 𝕜 F : Type*} [MeasurableSpace α]
    {m : Measure α} [NormedField 𝕜] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {l : Filter ι} [l.IsCountablyGenerated] {q : ℝ≥0∞} (hq : q ≠ ∞) {f : α → F}
    (hf : MemLp f q m) {c : ι → α → 𝕜} (hc : ∀ᶠ n in l, AEStronglyMeasurable (c n) m) {C : ℝ}
    (hcC : ∀ᶠ n in l, ∀ᵐ x ∂m, ‖c n x‖ ≤ C) (hlim : ∀ᵐ x ∂m, Tendsto (fun n ↦ c n x) l (𝓝 1)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ c n x • f x) - f) q m) l (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_ae_tendsto hq (hc.mono fun _ hn ↦ hn.smul hf.aestronglyMeasurable)
    hf (C := C.toNNReal + 1) (hcC.mono fun _ hn ↦ hn.mono fun x hx ↦ ?_)
    (hlim.mono fun x hx ↦ by simpa only [one_smul] using hx.smul_const (f x))
  refine (eNorm_smul_sub_self_le _ _).trans (mul_le_mul_left ?_ _)
  rw [ENNReal.coe_add, ENNReal.coe_one, ← ofReal_norm]
  exact add_le_add_left (ENNReal.ofReal_le_ofReal hx) 1

/-- An almost everywhere limit of functions bounded almost everywhere by `C` is bounded almost
everywhere by `C`. -/
theorem ae_norm_le_of_ae_tendsto {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddGroup E] {M : ℕ → α → E} {M₀ : α → E} {C : ℝ}
    (hMC : ∀ n, ∀ᵐ x ∂μ, ‖M n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => M n x) atTop (𝓝 (M₀ x))) :
    ∀ᵐ x ∂μ, ‖M₀ x‖ ≤ C := by
  filter_upwards [hlim, ae_all_iff.2 hMC] with x hx hxC
  exact le_of_tendsto' hx.norm hxC

/-- Functions bounded almost everywhere by `C` lie within `C + C` of their almost everywhere
limit. -/
theorem ae_norm_sub_le_of_ae_tendsto {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddGroup E] {M : ℕ → α → E} {M₀ : α → E} {C : ℝ}
    (hMC : ∀ n, ∀ᵐ x ∂μ, ‖M n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => M n x) atTop (𝓝 (M₀ x))) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖M n x - M₀ x‖ ≤ C + C := by
  filter_upwards [hMC n, ae_norm_le_of_ae_tendsto hMC hlim] with x hx hx₀
  exact (norm_sub_le _ _).trans (add_le_add hx hx₀)

/-- On a finite measure space, a uniformly essentially bounded sequence that converges almost
everywhere converges in every finite `Lᵖ` seminorm. -/
theorem tendsto_eLpNorm_sub_of_ae_norm_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [SeminormedAddGroup E] [IsTopologicalAddGroup E]
    {M : ℕ → α → E} {M₀ : α → E} {C : ℝ} {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hM : ∀ n, AEStronglyMeasurable (M n) μ) (hMC : ∀ n, ∀ᵐ x ∂μ, ‖M n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ M n x) atTop (𝓝 (M₀ x))) :
    Tendsto (fun n ↦ eLpNorm (M n - M₀) q μ) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_ae_tendsto hq (.of_forall hM)
    (memLp_const (C + C)) (C := 1) (.of_forall fun n ↦ ?_) hlim
  filter_upwards [ae_norm_sub_le_of_ae_tendsto hMC hlim n] with x hx
  simpa using eNorm_le_iff_norm_le.2 (hx.trans (Real.le_norm_self _))

/-- **Composition with a continuous retraction converges in `Lᵖ`.** Let `π` be continuous on an
open `N ⊇ K`, map `N` into the bounded set `K`, and fix `K` pointwise. If `m k → u` almost
everywhere, with `u ∈ K` and every `m k ∈ N` almost everywhere, then `π ∘ m k → u` in `Lᵖ` for a
finite measure and `p < ∞`. -/
theorem tendsto_eLpNorm_comp_sub_of_ae_tendsto {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [SeminormedAddCommGroup F] {p : ℝ≥0∞} (hp : p ≠ ∞) {K N : Set F}
    {π : F → F} (hK : Bornology.IsBounded K) (hKN : K ⊆ N) (hN : IsOpen N) (hπc : ContinuousOn π N)
    (hπN : Set.MapsTo π N K) (hπK : ∀ y ∈ K, π y = y) {m : ℕ → α → F} {u : α → F}
    (hm : ∀ k, AEStronglyMeasurable (fun x => π (m k x)) μ) (huK : ∀ᵐ x ∂μ, u x ∈ K)
    (hmN : ∀ k, ∀ᵐ x ∂μ, m k x ∈ N)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k => m k x) atTop (𝓝 (u x))) :
    Tendsto (fun k => eLpNorm (fun x => π (m k x) - u x) p μ) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine tendsto_eLpNorm_sub_of_ae_norm_le hp (M := fun k x => π (m k x)) (M₀ := u) hm
    (fun k => (hmN k).mono fun x hx => hR _ (hπN hx)) ?_
  filter_upwards [hae, huK] with x hx hxK
  have h := ((hπc.continuousAt (hN.mem_nhds (hKN hxK))).tendsto).comp hx
  rwa [hπK _ hxK] at h

end TauCeti

namespace ContinuousLinearMap

open Filter MeasureTheory TauCeti
open scoped NNReal ENNReal Topology

/-- **Bounded multipliers converging almost everywhere, against `Lᵖ`-bounded sequences.** Let
`μ` be finite, let `B` be a bounded bilinear map, and let `q`, `p`, `r` satisfy
`1 / r = 1 / q + 1 / p` with `q` finite. If `Mₙ → M₀` almost everywhere with `‖Mₙ‖ ≤ C`, and the
`vₙ` are bounded in `Lᵖ(μ)`, then `B (Mₙ - M₀) vₙ → 0` in `L^r(μ)`.

No convergence of the `vₙ` is assumed: by dominated convergence `Mₙ - M₀ → 0` in `L^q`, and
Hölder's inequality bounds `‖B (Mₙ - M₀) vₙ‖_r` by `‖B‖ ‖Mₙ - M₀‖_q ‖vₙ‖_p`. With `r = 1`, this is
how a product of coefficients converging almost everywhere with weakly converging functions, such
as the second derivatives of solutions, passes to the limit. -/
theorem tendsto_eLpNorm_apply_sub_apply_of_ae_tendsto {α 𝕜 E F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (B : E →L[𝕜] F →L[𝕜] G) {p q r : ℝ≥0∞} [ENNReal.HolderTriple q p r]
    (hq : q ≠ ∞) {M : ℕ → α → E} {M₀ : α → E} {C : ℝ}
    (hM : ∀ n, AEStronglyMeasurable (M n) μ) (hMC : ∀ n, ∀ᵐ x ∂μ, ‖M n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => M n x) atTop (𝓝 (M₀ x))) {v : ℕ → α → F}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) {R : ℝ≥0∞} (hR : R ≠ ∞)
    (hvR : ∀ n, eLpNorm (v n) p μ ≤ R) :
    Tendsto (fun n => eLpNorm (fun x => B (M n x - M₀ x) (v n x)) r μ) atTop (𝓝 0) := by
  have hM₀ : AEStronglyMeasurable M₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hM hlim
  have hdiff := tendsto_eLpNorm_sub_of_ae_norm_le hq hM hMC hlim
  -- Hölder's inequality.
  have hbound (n : ℕ) : eLpNorm (fun x => B (M n x - M₀ x) (v n x)) r μ ≤
      ‖B‖₊ * eLpNorm (M n - M₀) q μ * R :=
    (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b => B a b) ‖B‖₊ B.continuous₂
      ((hM n).sub hM₀) (hv n) (.of_forall fun x => B.le_opNorm₂ _ _)).trans
      (mul_le_mul_right (hvR n) _)
  have hlim' : Tendsto (fun n => (‖B‖₊ : ℝ≥0∞) * eLpNorm (M n - M₀) q μ * R) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul hdiff (Or.inr ENNReal.coe_ne_top)) (Or.inr hR)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ => zero_le) hbound

end ContinuousLinearMap

namespace TauCeti

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

/-- **Dominated convergence in `Lp` for given representatives.** Let `p ≥ 1` be a finite exponent,
let `y n` and `v` be elements of `Lp` with representatives `us n` and `u`, and let `us n → u` almost
everywhere. If the `‖us n‖` are almost everywhere bounded by a fixed function in `Lᵖ`, then
`y n → v` in `Lp`. The representatives and the bound are only needed eventually along the filter. -/
theorem tendsto_Lp_of_ae_tendsto_of_norm_le {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {l : Filter ι} [l.IsCountablyGenerated] {y : ι → Lp E p μ} {us : ι → α → E}
    (hy : ∀ᶠ n in l, y n =ᵐ[μ] us n) {v : Lp E p μ} {u : α → E} (hv : v =ᵐ[μ] u)
    {bound : α → ℝ} (hb : MemLp bound p μ) (hle : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖us n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ us n x) l (𝓝 (u x))) : Tendsto y l (𝓝 v) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le hp
    (hy.mono fun n hn ↦ (Lp.aestronglyMeasurable (y n)).congr hn) hb.eNorm
    (hle.mono fun n hn ↦ hn.mono fun x hx ↦
      eNorm_le_iff_norm_le.2 (hx.trans (Real.le_norm_self _))) hlim).congr' ?_
  exact hy.mono fun n hn ↦ (eLpNorm_congr_ae (hn.sub hv)).symm

/-- **Dominated convergence in `Lp`.** For a finite exponent `p ≥ 1`, if `uₙ → u` almost
everywhere with `‖uₙ‖ ≤ ‖u‖` almost everywhere, and `v ∈ Lp` is a representative of `u`, then the
`Lp` classes of the `uₙ` converge to `v`. -/
theorem tendsto_toLp_of_ae_tendsto_of_norm_le {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {l : Filter ι} [l.IsCountablyGenerated] {us : ι → α → E} (hus : ∀ n, MemLp (us n) p μ)
    {v : Lp E p μ} {u : α → E} (hv : v =ᵐ[μ] u) (hle : ∀ n, ∀ᵐ x ∂μ, ‖us n x‖ ≤ ‖u x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => us n x) l (𝓝 (u x))) :
    Tendsto (fun n => (hus n).toLp (us n)) l (𝓝 v) :=
  tendsto_Lp_of_ae_tendsto_of_norm_le hp (.of_forall fun n ↦ (hus n).coeFn_toLp) hv
    ((Lp.memLp v).ae_eq hv).norm (.of_forall hle) hlim

/-- For `0 < q < ∞` and `g ∈ Lᵖ(μ)`, one measurable function `h` with finite integral computes
every restricted seminorm: `eLpNorm g q (μ.restrict s) = (∫⁻ x in s, h x ∂μ) ^ (1 / q.toReal)`
for each null measurable set `s`. It is a measurable minorant of `‖g‖ₑ ^ q` with the same set
integrals, so no measurability or continuity of the extended norm on the codomain is needed. -/
private theorem exists_measurable_eLpNorm_restrict_eq {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace F] [ENorm F] {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {g : α → F} (hg : MemLp g q μ) :
    ∃ h : α → ℝ≥0∞, Measurable h ∧ ∫⁻ x, h x ∂μ ≠ ∞ ∧ ∀ s, NullMeasurableSet s μ →
      eLpNorm g q (μ.restrict s) = (∫⁻ x in s, h x ∂μ) ^ (1 / q.toReal) := by
  have hfin := (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hq hg.eLpNorm_lt_top).ne
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_setLIntegral_eq_of_integrable hfin
  refine ⟨h, hm, ne_top_of_le_ne_top hfin (lintegral_mono hle), fun s hs ↦ ?_⟩
  -- `heq` only covers measurable sets, so restrict to the measurable hull `toMeasurable μ s`
  -- instead, which is almost everywhere equal to `s`.
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hg.aestronglyMeasurable.restrict,
    ← Measure.restrict_congr_set hs.toMeasurable_ae_eq, heq _ (measurableSet_toMeasurable _ _)]

/-- For a finite exponent `q`, the `Lᵖ` seminorms of `g` over sets `s i` tend to zero along `l`
when almost every point eventually lies outside the sets `s i`. The sets only need to be null
measurable eventually along `l`, and `g` may take values in any topological space with an
extended norm. -/
theorem tendsto_eLpNorm_restrict_of_ae_eventually_notMem {α ι F : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace F] [ENorm F] {l : Filter ι} [l.IsCountablyGenerated]
    {q : ℝ≥0∞} (hq : q ≠ ∞) {g : α → F} (hg : MemLp g q μ) {s : ι → Set α}
    (hs : ∀ᶠ i in l, NullMeasurableSet (s i) μ) (hout : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∉ s i) :
    Tendsto (fun i ↦ eLpNorm g q (μ.restrict (s i))) l (𝓝 0) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact tendsto_const_nhds.congr fun i ↦
      (eLpNorm_exponent_zero hg.aestronglyMeasurable.restrict).symm
  obtain ⟨h, hm, hfin, heq⟩ := exists_measurable_eLpNorm_restrict_eq hq0 hq hg
  have hlint : Tendsto (fun i ↦ ∫⁻ x, (s i).indicator h x ∂μ) l (𝓝 0) := by
    simpa only [lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence'
      (f := fun _ ↦ 0) h (hs.mono fun i hi ↦ hm.aemeasurable.indicator₀ hi)
      (.of_forall fun i ↦ .of_forall (Set.indicator_le_self _ _)) hfin
      (hout.mono fun x hx ↦ tendsto_const_nhds.congr' <|
        hx.mono fun i hi ↦ (Set.indicator_of_notMem hi _).symm)
  have hrpow := hlint.ennrpow_const (1 / q.toReal)
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 (ENNReal.toReal_pos hq0 hq))] at hrpow
  refine hrpow.congr' (hs.mono fun i hi ↦ ?_)
  dsimp only
  rw [heq _ hi, lintegral_indicator₀ hi]

/-- For a finite exponent, truncations of an `Lᵖ` function to eventually null-measurable sets
converge in `Lᵖ` if almost every point eventually belongs to the sets. -/
theorem tendsto_eLpNorm_indicator_sub_of_ae_eventually_mem {α ι F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] {l : Filter ι} [l.IsCountablyGenerated]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {g : α → F} (hg : MemLp g p μ) {s : ι → Set α}
    (hs : ∀ᶠ i in l, NullMeasurableSet (s i) μ) (hmem : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ s i) :
    Tendsto (fun i ↦ eLpNorm ((s i).indicator g - g) p μ) l (𝓝 0) := by
  refine (tendsto_eLpNorm_restrict_of_ae_eventually_notMem hp hg (s := fun i ↦ (s i)ᶜ)
    (hs.mono fun _ hi ↦ hi.compl) (by simpa only [Set.notMem_compl_iff] using hmem)).congr' ?_
  filter_upwards [hs] with i hi
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hi.compl, Set.indicator_compl, eLpNorm_sub_comm]

/-- For a finite exponent `q`, the `Lᵖ` norm of a function on the unit interval `(t, t + 1)`
tends to zero as `t` tends to infinity in either direction. -/
theorem tendsto_eLpNorm_restrict_Ioo {F : Type*} [TopologicalSpace F] [ENorm F] {μ : Measure ℝ}
    {q : ℝ≥0∞} (hq : q ≠ ∞) {g : ℝ → F} (hg : MemLp g q μ) :
    Tendsto (fun t ↦ eLpNorm g q (μ.restrict (Set.Ioo t (t + 1)))) (cocompact ℝ) (𝓝 0) :=
  tendsto_eLpNorm_restrict_of_ae_eventually_notMem hq hg
    (.of_forall fun _ ↦ measurableSet_Ioo.nullMeasurableSet)
    -- Every point `x` leaves `(t, t + 1)` once `t ∉ [x - 1, x]`.
    (.of_forall fun x ↦ Filter.mem_of_superset
      (isCompact_Icc (a := x - 1) (b := x)).compl_mem_cocompact
      fun t ht hx ↦ ht ⟨by linarith [hx.2], hx.1.le⟩)

/-- For a finite exponent `q` and a measure vanishing on points, the `Lᵖ` norm of a function on the
closed ball of radius `r` about a point tends to zero as `r → 0`: off the centre, a point leaves
the ball once `r` is below its distance to the centre. -/
theorem tendsto_eLpNorm_restrict_closedBall {α F : Type*} [MetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [NullSingletonClass μ] [TopologicalSpace F]
    [ENorm F] {q : ℝ≥0∞} (hq : q ≠ ∞) {g : α → F} (hg : MemLp g q μ) (x : α) :
    Tendsto (fun r ↦ eLpNorm g q (μ.restrict (Metric.closedBall x r))) (𝓝 0) (𝓝 0) := by
  refine tendsto_eLpNorm_restrict_of_ae_eventually_notMem hq hg
    (.of_forall fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet) ?_
  -- almost every point differs from the centre, and leaves the shrinking balls
  have hne : ∀ᵐ y ∂μ, y ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with y hy
  filter_upwards [gt_mem_nhds (dist_pos.2 hy)] with r hr
  exact fun h ↦ not_le.2 hr (Metric.mem_closedBall.1 h)

/-- For a finite exponent `q` and a function `g` in `L^q(μ)`, the `L^q` norm of `g` outside the
ball of radius `r` about a point tends to zero as `r → ∞`: every point lies in the ball once `r`
exceeds its distance to the centre. -/
theorem tendsto_eLpNorm_restrict_compl_ball {α F : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [TopologicalSpace F] [ENorm F] {q : ℝ≥0∞}
    (hq : q ≠ ∞) {g : α → F} (hg : MemLp g q μ) (x : α) :
    Tendsto (fun r ↦ eLpNorm g q (μ.restrict (Metric.ball x r)ᶜ)) atTop (𝓝 0) :=
  tendsto_eLpNorm_restrict_of_ae_eventually_notMem hq hg
    (.of_forall fun _ ↦ Metric.isOpen_ball.measurableSet.compl.nullMeasurableSet)
    (.of_forall fun y ↦ (eventually_gt_atTop (dist y x)).mono fun _ hr ↦
      Set.notMem_compl_iff.2 (Metric.mem_ball.2 hr))

/-- **The reverse Fatou lemma for `Lᵖ` seminorms over sets.** Let `p < ∞`, let the sets `s n`
be measurable and contained in `t`, and let `g ∈ Lᵖ(t)`. Then the limit superior of the `Lᵖ`
seminorms of `g` over `s n` is at most its `Lᵖ` seminorm over `limsup s n`. -/
theorem limsup_eLpNorm_restrict_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace E] [ENorm E] {g : α → E} {p : ℝ≥0∞} (hptop : p ≠ ∞) {s : ℕ → Set α}
    {t : Set α} (hg : MemLp g p (μ.restrict t))
    (hs : ∀ n, MeasurableSet (s n)) (hst : ∀ n, s n ⊆ t) :
    limsup (fun n ↦ eLpNorm g p (μ.restrict (s n))) atTop ≤
      eLpNorm g p (μ.restrict (limsup s atTop)) := by
  have hlim : limsup s atTop ⊆ t := fun x hx ↦
    (Filter.mem_limsup_iff_frequently_mem.1 hx).exists.elim fun n hn ↦ hst n hn
  rcases eq_or_ne p 0 with rfl | hp0
  · have h0 : (fun n ↦ eLpNorm g 0 (μ.restrict (s n))) = fun _ ↦ 0 :=
      funext fun n ↦ eLpNorm_exponent_zero (hg.aestronglyMeasurable.mono_set (hst n))
    simp [h0]
  obtain ⟨h, hm, hfin, heq⟩ := exists_measurable_eLpNorm_restrict_eq hp0 hptop hg
  -- Over a measurable subset of `t`, restricting `μ.restrict t` is restricting `μ`.
  have heq' {u : Set α} (hu : u ⊆ t) (hum : MeasurableSet u) :
      eLpNorm g p (μ.restrict u) = (∫⁻ x in u, h x ∂μ) ^ (1 / p.toReal) := by
    rw [← Measure.restrict_restrict_of_subset hu, heq _ hum.nullMeasurableSet]
  simp_rw [heq' (hst _) (hs _), heq' hlim (MeasurableSet.measurableSet_limsup hs)]
  have hpos : 0 ≤ 1 / p.toReal := by positivity
  have hmap := (ENNReal.monotone_rpow_of_nonneg hpos).map_limsup_of_continuousAt (F := atTop)
    (fun n ↦ ∫⁻ x in s n, h x ∂μ) ENNReal.continuous_rpow_const.continuousAt
  rw [Function.comp_def] at hmap
  rw [← hmap]
  exact ENNReal.rpow_le_rpow (limsup_setLIntegral_le hm.aemeasurable hs hst hfin) hpos

/-- **The pointwise error of a truncation.** For `|r| ≤ 1` and `|r'| ≤ C (1 + |t|)⁻¹`,
`‖r g + r' k - g‖ ≤ (2 + |C|) (‖g‖ + ‖(1 + |t|)⁻¹ k‖)`. -/
theorem norm_smul_add_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r r' C t : ℝ} (hr : |r| ≤ 1) (hr' : |r'| ≤ C * (1 + |t|)⁻¹) (g k : E) :
    ‖r • g + r' • k - g‖ ≤ (2 + |C|) * (‖g‖ + ‖(1 + |t|)⁻¹ • k‖) := by
  have ht : (0 : ℝ) < 1 + |t| := by positivity
  have hid : r • g + r' • k - g = (r - 1) • g + (r' * (1 + |t|)) • ((1 + |t|)⁻¹ • k) := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one, sub_smul, one_smul]
    abel
  have h₁ : |r - 1| ≤ 2 + |C| := by
    linarith [abs_sub r 1, abs_one (α := ℝ), abs_nonneg C]
  have h₂ : |r' * (1 + |t|)| ≤ 2 + |C| := by
    rw [abs_mul, abs_of_pos ht]
    calc |r'| * (1 + |t|) ≤ C * (1 + |t|)⁻¹ * (1 + |t|) := by gcongr
      _ = C := by field_simp
      _ ≤ 2 + |C| := by linarith [le_abs_self C]
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg g))
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg ((1 + |t|)⁻¹ • k)))).trans_eq
      (mul_add _ _ _).symm

/-- **Truncation in `Lᵖ`.** Let `q < ∞`, and let `ρ n` and `ρ' n` be almost everywhere strongly
measurable with `|ρ n| ≤ 1` and `|ρ' n s| ≤ C (1 + |s|)⁻¹`, such that at each point eventually
`ρ n s = 1` and `ρ' n s = 0`. For `g ∈ Lᵖ` and `(1 + |s|)⁻¹ k ∈ Lᵖ`, the functions
`ρ n g + ρ' n k` tend to `g` in `Lᵖ`. Typically `ρ n` are cutoffs on the line and `ρ' n` their
derivatives (`TauCeti.exists_expanding_cutoff_abs_deriv_le`), and `ρ n g + ρ' n k` is a
component of the derivative of a truncation. -/
theorem tendsto_eLpNorm_cutoff_smul_add_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {q : ℝ≥0∞} (hq : q ≠ ⊤) {C : ℝ} {ρ ρ' : ℕ → ℝ → ℝ}
    (hρm : ∀ n, AEStronglyMeasurable (ρ n) μ) (hρ'm : ∀ n, AEStronglyMeasurable (ρ' n) μ)
    (hρ : ∀ n s, |ρ n s| ≤ 1) (hρ' : ∀ n s, |ρ' n s| ≤ C * (1 + |s|)⁻¹)
    (hlim : ∀ s, ∀ᶠ n in atTop, ρ n s = 1 ∧ ρ' n s = 0) {g k : ℝ → E} (hg : MemLp g q μ)
    (hk : MemLp (fun s ↦ (1 + |s|)⁻¹ • k s) q μ) :
    Tendsto (fun n ↦ eLpNorm ((fun s ↦ ρ n s • g s + ρ' n s • k s) - g) q μ) atTop (𝓝 0) := by
  have hk_meas : AEStronglyMeasurable k μ := by
    have h : AEStronglyMeasurable (fun s ↦ (1 + |s|) • ((1 + |s|)⁻¹ • k s)) μ :=
      (by fun_prop : Continuous fun s : ℝ ↦ 1 + |s|).aestronglyMeasurable.smul
        hk.aestronglyMeasurable
    refine h.congr (ae_of_all _ fun s ↦ ?_)
    simp only [smul_smul, mul_inv_cancel₀ (show (1 : ℝ) + |s| ≠ 0 by positivity), one_smul]
  refine tendsto_eLpNorm_sub_of_ae_tendsto hq (Eventually.of_forall fun n ↦
      ((hρm n).smul hg.aestronglyMeasurable).add ((hρ'm n).smul hk_meas))
    (hg.norm.add hk.norm) (C := (2 + |C|).toNNReal)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun s ↦ ?_)
    (ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ((hlim s).mono fun n hn ↦ by
      simp [hn.1, hn.2]))
  have hb : 0 ≤ ‖g s‖ + ‖(1 + |s|)⁻¹ • k s‖ := by positivity
  calc ‖ρ n s • g s + ρ' n s • k s - g s‖ₑ
      = ENNReal.ofReal ‖ρ n s • g s + ρ' n s • k s - g s‖ :=
        (ofReal_norm (ρ n s • g s + ρ' n s • k s - g s)).symm
    _ ≤ ENNReal.ofReal ((2 + |C|) * (‖g s‖ + ‖(1 + |s|)⁻¹ • k s‖)) :=
        ENNReal.ofReal_le_ofReal (norm_smul_add_smul_sub_le (hρ n s) (hρ' n s) (g s) (k s))
    _ = (2 + |C|).toNNReal * ‖‖g s‖ + ‖(1 + |s|)⁻¹ • k s‖‖ₑ := by
        rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm (‖g s‖ + _),
          Real.norm_of_nonneg hb, ENNReal.ofNNReal_toNNReal]

end TauCeti
