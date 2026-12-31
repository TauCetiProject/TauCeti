/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Nonsplitting
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.Process.RunningMax
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.LinearLocallyFinite
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Martingales with relatively σ-integrable levels

A Banach-valued martingale on a cover is a strongly adapted process whose later levels have
relative conditional expectations on earlier levels, where they are σ-integrable. This allows
martingales in `Lᵖ` on infinite measure spaces even when the levels are outside `L¹`.

A function measurable for `⨅ i, ℱ i` and σ-integrable at every level is a constant martingale on
a cover (`TauCeti.MartingaleOnCover.const`), and strongly adapted relative conditional expectations
of one Banach-valued function that is σ-integrable at every level form a martingale on a cover
(`MeasureTheory.StronglyAdapted.martingaleOnCover_of_isRelativeCondExp`). Without strong
adaptedness, such a family has a version that is a martingale on a cover
(`TauCeti.exists_martingaleOnCover_ae_eq_of_isRelativeCondExp`); on σ-finite levels this applies to
every function in `Lᵖ`, `1 ≤ p ≤ ∞` (`MeasureTheory.MemLp.exists_martingaleOnCover_ae_eq`). On a
linear time order, a strongly `ℱ n`-measurable function `x` that is σ-integrable at the levels up to
`n`, and has relative conditional expectations at the levels before `n`, generates a martingale on a
cover that equals `x` from time `n` on
(`MeasureTheory.StronglyMeasurable.exists_martingaleOnCover_eq_of_le`).
Martingales on a cover are closed under sums,
negatives and constant scalar multiples, under restriction of the measure to an event measurable
at every time, under scaling of the measure by a finite constant, under sampling along a monotone
time map, and on a linear time order under stopping at a constant time
(`TauCeti.MartingaleOnCover.min_const`). They pull back along
measure-preserving maps to any filtration whose levels are the pulled-back levels. In particular a
martingale on a cover stays one after adjoining an independent probability factor to the
underlying space. On a σ-finite filtration the definition agrees with Mathlib's martingales for
integrable levels, and it suffices that every level lie below an integrable one
(`TauCeti.MartingaleOnCover.martingale_of_forall_exists_le_integrable`).
Restricted by the indicator of an event measurable at every time on which the levels are
integrable, a martingale on a cover becomes one of Mathlib's martingales.
For pairwise almost everywhere disjoint events, each known at its own time before `n`, the integrals
of the norm at these times over the events add up to at most the integral of the norm at time `n`
(`TauCeti.MartingaleOnCover.tsum_setLIntegral_eNorm_le`).
On discrete time orders, among strongly adapted processes whose later levels are σ-integrable at
every earlier level, adjacent differences with relative conditional mean zero characterize these
martingales. Adding an initial value to partial sums of martingale differences gives a martingale
on a cover. A martingale on a cover does not move on an earlier-level set on which the later
σ-algebra adds no sets modulo null sets
(`TauCeti.MartingaleOnCover.ae_eq_restrict_of_isNonsplitting`).

On a locally finite linear time order, summing differences over `(k, n]` gives a process
that vanishes up to time `k`. The criterion `TauCeti.martingaleOnCover_sum_Ioc_iff` tests
only the differences after `k`, even when the time order has no first element. This allows
one to construct transforms on the original filtration without reindexing at each starting
time. For an initial value held fixed up to `k`, use
`TauCeti.martingaleOnCover_add_sum_Ioc_iff`.

On a σ-finite filtration indexed by `ℤ`, a single difference `D` revealed at time `j`, with
`E[D | ℱ (j - 1)] = 0`, is a martingale on a cover (`TauCeti.martingaleOnCover_ite`), and a
martingale for the shifted filtration `k ↦ ℱ (a + k)` indexed by `ℕ` whose initial value is
measurable for the tail σ-algebra extends to a martingale on a cover that is constant up to time
`a` and after a window (`TauCeti.martingaleOnCover_extend`). In particular a martingale indexed
by `ℕ` and stopped at a time `n`, read along `Int.toNat`, is a martingale on a cover for the
filtration `j ↦ F j.toNat` (`MeasureTheory.Filtration.compToNat`,
`MeasureTheory.Martingale.martingaleOnCover_min_toNat`). The running maximum up to time `b` of a
martingale on a cover that is constant up to time `a`, with `f b ∈ Lᵖ` and `1 ≤ p`, is in `Lᵖ`
(`TauCeti.MartingaleOnCover.eLpNorm_runningMax_lt_top`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §3.1, and
  §3.6 for tensoring with an independent atomless factor.
-/

public section

open Filter MeasureTheory Order
open scoped ENNReal

namespace TauCeti

variable {Ω E ι : Type*} [Preorder ι] {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ℱ : Filtration ι m} {f g : ι → Ω → E}

/-- A strongly adapted process is a martingale on a cover if every later level is σ-integrable
with respect to each earlier level, and conditioning onto the earlier level gives its value. -/
structure MartingaleOnCover (f : ι → Ω → E) (ℱ : Filtration ι m)
    (μ : Measure Ω) : Prop where
  /-- Each level is strongly measurable for its filtration σ-algebra. -/
  stronglyAdapted : StronglyAdapted ℱ f
  /-- Later levels are integrable on a countable cover measurable at each earlier level. -/
  sigmaIntegrable ⦃i j : ι⦄ : i ≤ j → SigmaIntegrable (ℱ i) (f j) μ
  /-- Relative conditional expectation gives the earlier value. -/
  isRelativeCondExp ⦃i j : ι⦄ : i ≤ j → IsRelativeCondExp (ℱ.le i) μ (f j) (f i)

variable (E) in
/-- The zero process is a martingale on a cover. -/
theorem martingaleOnCover_zero (ℱ : Filtration ι m) (μ : Measure Ω) :
    MartingaleOnCover (0 : ι → Ω → E) ℱ μ :=
  ⟨stronglyAdapted_zero E ℱ, fun _ _ _ ↦ (integrable_zero Ω E μ).sigmaIntegrable,
    fun _ _ _ ↦ isRelativeCondExp_zero⟩

/-- A function that is strongly measurable and σ-integrable at every level is a martingale on a
cover when held constant in time. -/
theorem martingaleOnCover_const_fun {x : Ω → E} (hx : ∀ i, StronglyMeasurable[ℱ i] x)
    (hxi : ∀ i, SigmaIntegrable (ℱ i) x μ) : MartingaleOnCover (fun _ ↦ x) ℱ μ :=
  ⟨hx, fun i _ _ ↦ hxi i, fun i _ _ ↦ (hxi i).isRelativeCondExp_self (hx i).aestronglyMeasurable⟩

/-- Let `u` have values in a Banach space and be σ-integrable at every level of the filtration. A
strongly adapted process whose value at each time is a relative conditional expectation of `u` is a
martingale on a cover. -/
theorem _root_.MeasureTheory.StronglyAdapted.martingaleOnCover_of_isRelativeCondExp
    [CompleteSpace E] {u : Ω → E} (hf : StronglyAdapted ℱ f) (hσ : ∀ i, SigmaIntegrable (ℱ i) u μ)
    (hu : ∀ i, IsRelativeCondExp (ℱ.le i) μ u (f i)) : MartingaleOnCover f ℱ μ :=
  ⟨hf, fun i j hij ↦ (hu j).sigmaIntegrable_of_le (ℱ.mono hij) (hσ i),
    fun i j hij ↦ (hu j).isRelativeCondExp_of_le (hu i) (ℱ.mono hij) (hσ i)⟩

/-- **Martingale versions of generated families.** Let `u` have values in a Banach space and be
σ-integrable at every level of the filtration. If every `f i` is a relative conditional expectation
of `u` with respect to `ℱ i`, then `f` has a version `g` that is a martingale on a cover: every
`g i` agrees almost everywhere with `f i` and is again a relative conditional expectation of `u`.
No measurability of `f` is assumed, and the measure need not be σ-finite on the levels. -/
theorem exists_martingaleOnCover_ae_eq_of_isRelativeCondExp [CompleteSpace E] {u : Ω → E}
    (hσ : ∀ i, SigmaIntegrable (ℱ i) u μ) (hf : ∀ i, IsRelativeCondExp (ℱ.le i) μ u (f i)) :
    ∃ g : ι → Ω → E, MartingaleOnCover g ℱ μ ∧ (∀ i, IsRelativeCondExp (ℱ.le i) μ u (g i)) ∧
      ∀ i, f i =ᵐ[μ] g i := by
  choose g hgm hfg using fun i ↦ (hf i).exists_finStronglyMeasurable_trim_ae_eq
  have hgrel (i : ι) : IsRelativeCondExp (ℱ.le i) μ u (g i) := (hf i).congr_right (hfg i)
  exact ⟨g, StronglyAdapted.martingaleOnCover_of_isRelativeCondExp
    (fun i ↦ (hgm i).stronglyMeasurable) hσ hgrel, hgrel, hfg⟩

/-- **Martingale versions of families generated in `Lᵖ`.** Let the measure be σ-finite on every
level of a filtration `ℱ` and let `1 ≤ p ≤ ∞`. If every `f i` is a relative conditional expectation
of one and the same function `u ∈ Lᵖ` with respect to `ℱ i`, then `f` has a version `g` that is a
martingale on a cover: every `g i` agrees almost everywhere with `f i` and is again a relative
conditional expectation of `u`. No measurability of `f` is assumed. For a function `u` that is only
σ-integrable at every level, see `TauCeti.exists_martingaleOnCover_ae_eq_of_isRelativeCondExp`. -/
theorem _root_.MeasureTheory.MemLp.exists_martingaleOnCover_ae_eq [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] {p : ℝ≥0∞} {u : Ω → E} (hu : MemLp u p μ) (hp : 1 ≤ p)
    (hf : ∀ i, IsRelativeCondExp (ℱ.le i) μ u (f i)) :
    ∃ g : ι → Ω → E, MartingaleOnCover g ℱ μ ∧ (∀ i, IsRelativeCondExp (ℱ.le i) μ u (g i)) ∧
      ∀ i, f i =ᵐ[μ] g i :=
  exists_martingaleOnCover_ae_eq_of_isRelativeCondExp (fun i ↦ hu.sigmaIntegrable (ℱ.le i) hp) hf

/-- **The martingale generated by its value at time `n`.** Let `ℱ` be a filtration indexed by a
linear order and let `x` be strongly `ℱ n`-measurable, with values in a Banach space. Suppose that
`x` is σ-integrable at every level `i ≤ n` and has a relative conditional expectation at every level
`i < n`. Then there is a martingale on a cover `g`, each of whose levels is a relative conditional
expectation of `x`, with `g i = x` for every `i ≥ n`.

The relative conditional expectations exist whenever the measure is σ-finite on the levels before
`n` (`TauCeti.SigmaIntegrable.exists_isRelativeCondExp`), but this is not required. -/
theorem _root_.MeasureTheory.StronglyMeasurable.exists_martingaleOnCover_eq_of_le [CompleteSpace E]
    {κ : Type*} [LinearOrder κ] {ℱ : Filtration κ m} {n : κ} {x : Ω → E}
    (hx : StronglyMeasurable[ℱ n] x) (hσ : ∀ i ≤ n, SigmaIntegrable (ℱ i) x μ)
    (hex : ∀ i < n, ∃ f, IsRelativeCondExp (ℱ.le i) μ x f) :
    ∃ g : κ → Ω → E, MartingaleOnCover g ℱ μ ∧ (∀ i, IsRelativeCondExp (ℱ.le i) μ x (g i)) ∧
      ∀ i, n ≤ i → g i = x := by
  have hσ' (i : κ) : SigmaIntegrable (ℱ i) x μ :=
    (le_total i n).elim (hσ i) fun hni ↦ (hσ n le_rfl).mono_measurableSpace (ℱ.mono hni)
  -- Before time `n` take a strongly measurable relative conditional expectation, then `x` itself.
  have hk (i : κ) : ∃ k, StronglyMeasurable[ℱ i] k ∧ IsRelativeCondExp (ℱ.le i) μ x k ∧
      (n ≤ i → k = x) := by
    rcases lt_or_ge i n with hin | hni
    · obtain ⟨f, hf⟩ := hex i hin
      obtain ⟨k, hkm, hfk⟩ := hf.exists_finStronglyMeasurable_trim_ae_eq
      exact ⟨k, hkm.stronglyMeasurable, hf.congr_right hfk, fun h ↦ absurd h hin.not_ge⟩
    · have hxi : StronglyMeasurable[ℱ i] x := hx.mono (ℱ.mono hni)
      exact ⟨x, hxi, (hσ' i).isRelativeCondExp_self hxi.aestronglyMeasurable, fun _ ↦ rfl⟩
  choose g hgm hgrel hgx using hk
  exact ⟨g, StronglyAdapted.martingaleOnCover_of_isRelativeCondExp hgm hσ' hgrel, hgrel, hgx⟩

namespace MartingaleOnCover

/-- The difference between any two levels of a martingale on a cover is almost everywhere
strongly measurable for the ambient measure. -/
theorem aestronglyMeasurable_sub (hf : MartingaleOnCover f ℱ μ) (i j : ι) :
    AEStronglyMeasurable (f i - f j) μ :=
  ((hf.stronglyAdapted i).mono (ℱ.le i)).aestronglyMeasurable.sub
    ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable

/-- A strongly adapted version of a martingale on a cover is a martingale on a cover. -/
theorem congr (hf : MartingaleOnCover f ℱ μ) (hg : StronglyAdapted ℱ g)
    (hfg : ∀ i, f i =ᵐ[μ] g i) : MartingaleOnCover g ℱ μ :=
  ⟨hg, fun _ j hij ↦ (hf.sigmaIntegrable hij).congr (hfg j),
    fun i j hij ↦ ((hf.isRelativeCondExp hij).congr_left (hfg j)).congr_right (hfg i)⟩

/-- Negatives of martingales on a cover are martingales on a cover. -/
theorem neg (hf : MartingaleOnCover f ℱ μ) : MartingaleOnCover (-f) ℱ μ :=
  ⟨hf.stronglyAdapted.neg, fun _ _ hij ↦ (hf.sigmaIntegrable hij).neg,
    fun _ _ hij ↦ (hf.isRelativeCondExp hij).neg⟩

/-- A function that is strongly measurable for `⨅ i, ℱ i`, hence for every level of the
filtration, and σ-integrable at every level is a constant martingale on a cover. -/
theorem const {c : Ω → E} (hc : StronglyMeasurable[⨅ i, ℱ i] c)
    (hcσ : ∀ i, SigmaIntegrable (ℱ i) c μ) : MartingaleOnCover (fun _ : ι ↦ c) ℱ μ :=
  martingaleOnCover_const_fun (fun i ↦ hc.mono (iInf_le _ i)) hcσ

/-- Constant scalar multiples of martingales on a cover are martingales on a cover. -/
theorem smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (hf : MartingaleOnCover f ℱ μ) :
    MartingaleOnCover (c • f) ℱ μ :=
  ⟨fun i ↦ (hf.stronglyAdapted i).const_smul c, fun _ _ hij ↦ (hf.sigmaIntegrable hij).smul c,
    fun _ _ hij ↦ (hf.isRelativeCondExp hij).smul c⟩

/-- Restricting the measure to an event measurable at every time preserves martingales on a
cover. For a filtration indexed by `ℕ` it suffices that the event be measurable at time zero. -/
theorem restrict (hf : MartingaleOnCover f ℱ μ) {s : Set Ω} (hs : ∀ i, MeasurableSet[ℱ i] s) :
    MartingaleOnCover f ℱ (μ.restrict s) :=
  ⟨hf.stronglyAdapted, fun _ _ hij ↦ (hf.sigmaIntegrable hij).restrict s,
    fun i _ hij ↦ (hf.isRelativeCondExp hij).restrict (hs i)⟩

/-- Scaling the measure by a finite constant preserves martingales on a cover. -/
theorem smul_measure (hf : MartingaleOnCover f ℱ μ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    MartingaleOnCover f ℱ (c • μ) :=
  ⟨hf.stronglyAdapted, fun _ _ hij ↦ (hf.sigmaIntegrable hij).smul_measure hc,
    fun _ _ hij ↦ (hf.isRelativeCondExp hij).smul_measure hc⟩

/-- Sampling a martingale on a cover along a monotone time map gives a martingale on a cover for
the sampled filtration. -/
theorem comp {κ : Type*} [Preorder κ] (hf : MartingaleOnCover f ℱ μ) {τ : κ → ι}
    (hτ : Monotone τ) : MartingaleOnCover (fun k ↦ f (τ k)) (ℱ.comp hτ) μ :=
  ⟨hf.stronglyAdapted.comp hτ, fun i _ hij ↦ ℱ.comp_apply hτ i ▸ hf.sigmaIntegrable (hτ hij),
    fun i _ hij ↦ by
      convert hf.isRelativeCondExp (hτ hij) using 1
      exact ℱ.comp_apply hτ i⟩

/-- **Martingales on a cover pull back along measure-preserving maps.** If `g` carries `μ'` to
`μ` and the levels of `ℱ'` are the pullbacks `(ℱ i).comap g`, composing every level of a martingale
on a cover for `ℱ` and `μ` with `g` gives a martingale on a cover for `ℱ'` and `μ'`. For
`g = Prod.fst`, which carries `μ.prod ν` to `μ` when `ν` is a probability measure, this adjoins an
independent factor to the underlying space; `MeasureTheory.eLpNorm_comp_measurePreserving` shows
that it preserves the `Lᵖ` norm of every almost everywhere strongly measurable function of the
path. -/
theorem comp_measurePreserving (hf : MartingaleOnCover f ℱ μ) {Ω' : Type*}
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} {g : Ω' → Ω} (hg : MeasurePreserving g μ' μ)
    {ℱ' : Filtration ι m'} (hℱ' : ∀ i, ℱ' i = (ℱ i).comap g) :
    MartingaleOnCover (fun i ↦ f i ∘ g) ℱ' μ' where
  stronglyAdapted i := by
    rw [hℱ' i]
    exact (hf.stronglyAdapted i).comp_measurable (comap_measurable g)
  sigmaIntegrable i _ hij := by
    rw [hℱ' i]
    exact hg.sigmaIntegrable_comp_of_sigmaIntegrable (ℱ.le i) (hf.sigmaIntegrable hij)
  isRelativeCondExp i j hij := by
    -- The conditioning σ-algebra occurs in the type of the inclusion proof, so it is identified
    -- with the pulled-back level by `convert` rather than rewritten.
    convert hg.isRelativeCondExp_comp_of_isRelativeCondExp
      ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable (hf.isRelativeCondExp hij)
      using 2
    exact hℱ' i

/-- On a linearly ordered time set, every level is σ-integrable with respect to every level of
the filtration: for earlier levels this is part of the definition, and for later levels the level
is measurable there. -/
theorem sigmaIntegrable_of_linearOrder {κ : Type*} [LinearOrder κ] {ℱ : Filtration κ m}
    {f : κ → Ω → E} (hf : MartingaleOnCover f ℱ μ) (i j : κ) :
    SigmaIntegrable (ℱ i) (f j) μ := by
  rcases le_total i j with hij | hji
  · exact hf.sigmaIntegrable hij
  · exact (hf.sigmaIntegrable le_rfl).mono_measurableSpace (ℱ.mono hji)

/-- On a linearly ordered time set, a martingale on a cover stopped at a constant time `c`,
`n ↦ f (min n c)`, is a martingale on a cover. -/
theorem min_const {κ : Type*} [LinearOrder κ] {ℱ : Filtration κ m} {f : κ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) (c : κ) :
    MartingaleOnCover (fun n ↦ f (min n c)) ℱ μ := by
  refine ⟨fun n ↦ (hf.stronglyAdapted _).mono (ℱ.mono (min_le_left n c)),
    fun i j _ ↦ hf.sigmaIntegrable_of_linearOrder i _, fun i j hij ↦ ?_⟩
  rcases le_total i c with hic | hci
  · rw [min_eq_left hic]
    exact hf.isRelativeCondExp (le_min hij hic)
  · rw [min_eq_right hci, min_eq_right (hci.trans hij)]
    exact (hf.sigmaIntegrable_of_linearOrder i c).isRelativeCondExp_self
      ((hf.stronglyAdapted c).mono (ℱ.mono hci)).aestronglyMeasurable

end MartingaleOnCover

variable [CompleteSpace E]

namespace MartingaleOnCover

/-- Sums of martingales on a cover are martingales on a cover. -/
theorem add (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ) :
    MartingaleOnCover (f + g) ℱ μ :=
  ⟨hf.stronglyAdapted.add hg.stronglyAdapted,
    fun _ _ hij ↦ (hf.sigmaIntegrable hij).add (hg.sigmaIntegrable hij),
    fun _ _ hij ↦ (hf.isRelativeCondExp hij).add (hg.isRelativeCondExp hij)
      (hf.sigmaIntegrable hij) (hg.sigmaIntegrable hij)⟩

/-- Differences of martingales on a cover are martingales on a cover. -/
theorem sub (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ) :
    MartingaleOnCover (f - g) ℱ μ :=
  ⟨hf.stronglyAdapted.sub hg.stronglyAdapted,
    fun _ _ hij ↦ (hf.sigmaIntegrable hij).sub (hg.sigmaIntegrable hij),
    fun _ _ hij ↦ (hf.isRelativeCondExp hij).sub (hg.isRelativeCondExp hij)
      (hf.sigmaIntegrable hij) (hg.sigmaIntegrable hij)⟩

/-- At a σ-finite conditioning level, the `Lᵖ` seminorm is bounded by the seminorm at any
later level, including for `p = ∞`. -/
theorem eLpNorm_le (hf : MartingaleOnCover f ℱ μ) {i j : ι} [SigmaFinite (μ.trim (ℱ.le i))]
    (hij : i ≤ j) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f i) p μ ≤ eLpNorm (f j) p μ :=
  (hf.isRelativeCondExp hij).eLpNorm_le hp

/-- Membership in `Lᵖ` at a later level implies membership at a σ-finite earlier level. -/
theorem memLp_of_le (hf : MartingaleOnCover f ℱ μ) {i j : ι} [SigmaFinite (μ.trim (ℱ.le i))]
    (hij : i ≤ j) {p : ℝ≥0∞} (hp : 1 ≤ p) (hj : MemLp (f j) p μ) : MemLp (f i) p μ :=
  (hf.isRelativeCondExp hij).memLp hp hj

/-- On a discrete time interval, domination of jump norms propagates `Lᵖ` membership from
the initial value of the subordinate martingale. Only the terminal value of the dominating
martingale needs to belong to `Lᵖ`, with `1 ≤ p ≤ ∞`. The two target spaces may differ. -/
theorem memLp_of_dominated_succ {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [SuccOrder ι] [IsSuccArchimedean ι] [SigmaFiniteFiltration μ ℱ] {g : ι → Ω → K}
    (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ) {a b : ι} (hab : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfb : MemLp (f b) p μ) (hga : MemLp (g a) p μ)
    (hsub : ∀ j, a ≤ j → succ j ≤ b →
      ∀ᵐ ω ∂μ, ‖g (succ j) ω - g j ω‖ ≤ ‖f (succ j) ω - f j ω‖) :
    MemLp (g b) p μ := by
  have hfm (j : ι) (hj : j ≤ b) := hf.memLp_of_le hj hp hfb
  refine Succ.rec (P := fun j _ ↦ j ≤ b → MemLp (g j) p μ) (fun _ ↦ hga) ?_ hab le_rfl
  intro j haj ih hjb
  have hj : j ≤ b := (le_succ j).trans hjb
  have hd := ((hfm (succ j) hjb).sub (hfm j hj)).of_le
    (hg.aestronglyMeasurable_sub _ _) (hsub j haj hjb)
  simpa only [add_sub_cancel] using (ih hj).add hd

/-- Over every set of an earlier level, the integral of the norm is bounded by that at any later
level. -/
theorem setLIntegral_eNorm_le (hf : MartingaleOnCover f ℱ μ) {i j : ι} (hij : i ≤ j)
    {s : Set Ω} (hs : MeasurableSet[ℱ i] s) :
    ∫⁻ ω in s, ‖f i ω‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f j ω‖ₑ ∂μ :=
  (hf.isRelativeCondExp hij).setLIntegral_eNorm_le hs ((hf.sigmaIntegrable hij).restrict _)

/-- **Norm inequality on disjoint adapted events.** If `f` is a martingale on a cover, the events
`C k` are pairwise almost everywhere disjoint and each `C k` is known at a time `τ k ≤ n`, then
`∑ₖ ∫⁻_{C k} ‖f (τ k)‖ ≤ ∫⁻ ‖f n‖`. The family of events need not be countable, the levels need not
be integrable, and neither the measure nor the filtration needs to be σ-finite. -/
theorem tsum_setLIntegral_eNorm_le {κ : Type*} (hf : MartingaleOnCover f ℱ μ) {n : ι} (τ : κ → ι)
    (hτ : ∀ k, τ k ≤ n) {C : κ → Set Ω} (hC : ∀ k, MeasurableSet[ℱ (τ k)] (C k))
    (hdisj : Pairwise (Function.onFun (AEDisjoint μ) C)) :
    ∑' k, ∫⁻ ω in C k, ‖f (τ k) ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖f n ω‖ₑ ∂μ :=
  calc ∑' k, ∫⁻ ω in C k, ‖f (τ k) ω‖ₑ ∂μ
      ≤ ∑' k, ∫⁻ ω in C k, ‖f n ω‖ₑ ∂μ :=
        tsum_le_tsum fun k ↦ hf.setLIntegral_eNorm_le (hτ k) (hC k)
    _ ≤ ∫⁻ ω in ⋃ k, C k, ‖f n ω‖ₑ ∂μ := tsum_setLIntegral_le_setLIntegral_iUnion₀
        (fun k ↦ (ℱ.le _ _ (hC k)).nullMeasurableSet) hdisj _
    _ ≤ ∫⁻ ω, ‖f n ω‖ₑ ∂μ := setLIntegral_le_lintegral _ _

/-- The increment between two levels has relative conditional mean zero at the earlier level. -/
theorem isRelativeCondExp_sub (hf : MartingaleOnCover f ℱ μ) {i j : ι} (hij : i ≤ j) :
    IsRelativeCondExp (ℱ.le i) μ (f j - f i) 0 := by
  have hii := hf.isRelativeCondExp (i := i) le_rfl
  simpa only [sub_self] using
    (hf.isRelativeCondExp hij).sub hii (hf.sigmaIntegrable hij) (hf.sigmaIntegrable le_rfl)

/-- **A martingale does not move on nonsplitting sets.** If `i ≤ j` and `F` is an `ℱ i`-measurable
set on which `ℱ j` adds no sets modulo null sets, then `f j = f i` almost everywhere on `F`. -/
theorem ae_eq_restrict_of_isNonsplitting (hf : MartingaleOnCover f ℱ μ) {i j : ι} (hij : i ≤ j)
    {F : Set Ω} (hF : MeasurableSet[ℱ i] F)
    (hFs : IsNonsplitting (ℱ i) (ℱ j) μ F) : f j =ᵐ[μ.restrict F] f i :=
  (hf.isRelativeCondExp hij).ae_eq_restrict_of_isNonsplitting (hf.sigmaIntegrable hij)
    (ℱ.mono hij) (hf.stronglyAdapted j).aestronglyMeasurable hF hFs

end MartingaleOnCover

/-- Mathlib's martingales on σ-finite filtrations are martingales on a cover. -/
theorem _root_.MeasureTheory.Martingale.martingaleOnCover [SigmaFiniteFiltration μ ℱ]
    (hf : Martingale f ℱ μ) : MartingaleOnCover f ℱ μ :=
  ⟨hf.stronglyAdapted, fun _ j _ ↦ (hf.integrable j).sigmaIntegrable,
    fun _ j hij ↦ ((hf.integrable j).isRelativeCondExp_condExp).congr_right
      (hf.condExp_ae_eq hij)⟩

/-- For integrable levels on a σ-finite filtration, the cover and ordinary martingale
conditions agree. -/
theorem martingaleOnCover_iff [SigmaFiniteFiltration μ ℱ] (hf : ∀ i, Integrable (f i) μ) :
    MartingaleOnCover f ℱ μ ↔ Martingale f ℱ μ :=
  ⟨fun h ↦ ⟨h.stronglyAdapted, fun {_ j} hij ↦
      ((h.isRelativeCondExp hij).ae_eq_condExp (hf j)).symm⟩,
    Martingale.martingaleOnCover⟩

/-- On a σ-finite filtration, a martingale on a cover all of whose levels lie below an integrable
level is a martingale: the earlier levels are integrable as conditional expectations of the
later ones. -/
theorem MartingaleOnCover.martingale_of_forall_exists_le_integrable [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) (hint : ∀ i, ∃ j, i ≤ j ∧ Integrable (f j) μ) :
    Martingale f ℱ μ :=
  (martingaleOnCover_iff fun i ↦
    let ⟨_, hij, hj⟩ := hint i
    memLp_one_iff_integrable.1 <| hf.memLp_of_le hij le_rfl (memLp_one_iff_integrable.2 hj)).1 hf

/-- On an event measurable at every time on which every level is integrable, a martingale on a
cover is an ordinary martingale: on a σ-finite filtration, its restriction by the indicator of the
event is a martingale in Mathlib's sense. -/
theorem MartingaleOnCover.martingale_indicator [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) {s : Set Ω} (hs : ∀ i, MeasurableSet[ℱ i] s)
    (hint : ∀ i, IntegrableOn (f i) s μ) :
    Martingale (fun i ↦ s.indicator (f i)) ℱ μ :=
  ⟨fun i ↦ (hf.stronglyAdapted i).indicator (hs i), fun {i _} hij ↦
    ((hf.isRelativeCondExp hij).indicator_ae_eq_condExp (hs i) (hint _)).symm⟩

namespace MartingaleOnCover

/-- On a discrete time order, one-step conditioning suffices when each later level is
σ-integrable at every earlier level. This applies to the integers and their intervals. -/
theorem of_succ [SuccOrder ι] [IsSuccArchimedean ι] (hf : StronglyAdapted ℱ f)
    (hσ : ∀ i j, i ≤ j → SigmaIntegrable (ℱ i) (f j) μ)
    (hs : ∀ i, IsRelativeCondExp (ℱ.le i) μ (f (succ i)) (f i)) :
    MartingaleOnCover f ℱ μ := by
  refine ⟨hf, hσ, fun i j hij ↦ ?_⟩
  exact Succ.rec (P := fun j _ ↦ IsRelativeCondExp (ℱ.le i) μ (f j) (f i))
    ((hσ i i le_rfl).isRelativeCondExp_self (hf i).aestronglyMeasurable)
    (fun k hik hk ↦ (hs k).trans hk (ℱ.mono hik)) hij

/-- On a discrete time order, a strongly adapted and relatively σ-integrable process is a
martingale if its adjacent differences have relative conditional mean zero. -/
theorem of_succ_sub [SuccOrder ι] [IsSuccArchimedean ι] (hf : StronglyAdapted ℱ f)
    (hσ : ∀ i j, i ≤ j → SigmaIntegrable (ℱ i) (f j) μ)
    (hs : ∀ i, IsRelativeCondExp (ℱ.le i) μ (f (succ i) - f i) 0) :
    MartingaleOnCover f ℱ μ := by
  refine of_succ hf hσ fun i ↦ ?_
  have hii := (hσ i i le_rfl).isRelativeCondExp_self (hm := ℱ.le i) (hf i).aestronglyMeasurable
  simpa only [sub_add_cancel, zero_add] using
    (hs i).add hii ((hσ i (succ i) (le_succ i)).sub (hσ i i le_rfl)) (hσ i i le_rfl)

/-- On a σ-finite discrete filtration, `Lᵖ` levels for `1 ≤ p ≤ ∞` supply the relative
σ-integrability needed to test the martingale property by adjacent differences. -/
theorem of_memLp_succ_sub [SuccOrder ι] [IsSuccArchimedean ι] [SigmaFiniteFiltration μ ℱ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : StronglyAdapted ℱ f) (hLp : ∀ i, MemLp (f i) p μ)
    (hs : ∀ i, IsRelativeCondExp (ℱ.le i) μ (f (succ i) - f i) 0) :
    MartingaleOnCover f ℱ μ :=
  of_succ_sub hf (fun i j _ ↦ (hLp j).sigmaIntegrable (ℱ.le i) hp) hs

end MartingaleOnCover

/-- On a discrete time order, a process is a martingale on a cover exactly when it is strongly
adapted, each later level is σ-integrable at every earlier level, and conditioning each level
onto the previous one gives the previous value. -/
theorem martingaleOnCover_iff_succ [SuccOrder ι] [IsSuccArchimedean ι] :
    MartingaleOnCover f ℱ μ ↔ StronglyAdapted ℱ f ∧
      (∀ i j, i ≤ j → SigmaIntegrable (ℱ i) (f j) μ) ∧
      ∀ i, IsRelativeCondExp (ℱ.le i) μ (f (succ i)) (f i) :=
  ⟨fun hf ↦ ⟨hf.stronglyAdapted, fun _ _ hij ↦ hf.sigmaIntegrable hij,
    fun i ↦ hf.isRelativeCondExp (le_succ i)⟩,
    fun ⟨hf, hσ, hs⟩ ↦ MartingaleOnCover.of_succ hf hσ hs⟩

/-- On a discrete time order, a process is a martingale on a cover exactly when it is strongly
adapted, each later level is σ-integrable at every earlier level, and its adjacent differences
have relative conditional mean zero. -/
theorem martingaleOnCover_iff_succ_sub [SuccOrder ι] [IsSuccArchimedean ι] :
    MartingaleOnCover f ℱ μ ↔ StronglyAdapted ℱ f ∧
      (∀ i j, i ≤ j → SigmaIntegrable (ℱ i) (f j) μ) ∧
      ∀ i, IsRelativeCondExp (ℱ.le i) μ (f (succ i) - f i) 0 :=
  ⟨fun hf ↦ ⟨hf.stronglyAdapted, fun _ _ hij ↦ hf.sigmaIntegrable hij,
    fun i ↦ hf.isRelativeCondExp_sub (le_succ i)⟩,
    fun ⟨hf, hσ, hs⟩ ↦ MartingaleOnCover.of_succ_sub hf hσ hs⟩

section IntervalSum

open Finset

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] {ℱ : Filtration ι m}
  {k : ι} {d : ι → Ω → E}

/- Proof adapted from the earlier proof of `TauCeti.MartingaleOnCover.sum_Ioc_clm_apply_sub`:
https://github.com/TauCetiProject/TauCeti/blob/4deea3d41f597524d7b6cdd6b61674423567a762/TauCeti/Probability/Martingale/OnCover/OperatorField.lean#L80 -/
/-- The interval sums are a martingale on a cover exactly when each summand after the
starting time is strongly measurable when revealed, σ-integrable at every level and has
relative conditional mean zero at the immediately preceding level. -/
theorem martingaleOnCover_sum_Ioc_iff :
    MartingaleOnCover (fun n ω ↦ ∑ j ∈ Ioc k n, d j ω) ℱ μ ↔
      ∀ j, k < j → StronglyMeasurable[ℱ j] (d j) ∧ (∀ t, SigmaIntegrable (ℱ t) (d j) μ) ∧
        ∀ i, i ⋖ j → IsRelativeCondExp (ℱ.le i) μ (d j) 0 := by
  let := LinearLocallyFiniteOrder.succOrder ι
  let := LinearLocallyFiniteOrder.predOrder ι
  let f := fun n ω ↦ ∑ j ∈ Ioc k n, d j ω
  have jump {i j : ι} (hki : k ≤ i) (hij : i ⋖ j) : f j - f i = d j := by
    have hset : Ioc k j = insert j (Ioc k i) := by
      simpa only [succ_eq_of_covBy hij] using
        (insert_Ioc_right_eq_Ioc_succ_of_not_isMax hki hij.lt.not_isMax).symm
    funext ω
    simp [f, hset, hij.lt.not_ge]
  constructor
  · intro hf j hj
    rw [← jump (le_pred_of_lt hj) (pred_covBy_of_not_isMin hj.not_isMin)]
    refine ⟨(hf.stronglyAdapted j).sub ((hf.stronglyAdapted _).mono (ℱ.mono (pred_le j))),
      fun t ↦ (hf.sigmaIntegrable_of_linearOrder t j).sub (hf.sigmaIntegrable_of_linearOrder t _),
      fun i hij ↦ ?_⟩
    rw [pred_eq_of_covBy hij]
    exact hf.isRelativeCondExp_sub hij.le
  · intro hd
    refine MartingaleOnCover.of_succ_sub (fun n ↦ ?_) (fun t n _ ↦ ?_) fun i ↦ ?_
    · exact Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hd j (mem_Ioc.mp hj).1).1.mono (ℱ.mono (mem_Ioc.mp hj).2)
    · rw [← Finset.sum_fn]
      exact Finset.sum_induction _ (fun u ↦ SigmaIntegrable (ℱ t) u μ) (fun _ _ ↦ .add)
        (integrable_zero Ω E μ).sigmaIntegrable fun j hj ↦ (hd j (mem_Ioc.mp hj).1).2.1 t
    · by_cases hi : IsMax i
      · rw [succ_eq_iff_isMax.mpr hi, sub_self]
        exact isRelativeCondExp_zero
      rcases le_or_gt k i with hki | hik
      · have hij := covBy_succ_of_not_isMax hi
        rw [jump hki hij]
        exact (hd _ (hki.trans_lt hij.lt)).2.2 i hij
      · simp [Ioc_eq_empty_of_le (succ_le_of_lt hik), Ioc_eq_empty_of_le hik.le]

/-- An initial value can be added to the interval sums exactly when it is strongly
measurable and σ-integrable at every level and the summands satisfy the difference
criterion. -/
theorem martingaleOnCover_add_sum_Ioc_iff {u : Ω → E} :
    MartingaleOnCover (fun n ω ↦ u ω + ∑ j ∈ Ioc k n, d j ω) ℱ μ ↔
      (∀ i, StronglyMeasurable[ℱ i] u) ∧ (∀ i, SigmaIntegrable (ℱ i) u μ) ∧
      ∀ j, k < j → StronglyMeasurable[ℱ j] (d j) ∧ (∀ t, SigmaIntegrable (ℱ t) (d j) μ) ∧
        ∀ i, i ⋖ j → IsRelativeCondExp (ℱ.le i) μ (d j) 0 := by
  rw [← martingaleOnCover_sum_Ioc_iff]
  constructor
  · intro hf
    have hu : MartingaleOnCover (fun _ ↦ u) ℱ μ := by
      simpa only [Ioc_eq_empty_of_le (min_le_right _ k), sum_empty, add_zero] using hf.min_const k
    refine ⟨hu.stronglyAdapted, fun i ↦ hu.sigmaIntegrable (i := i) le_rfl, ?_⟩
    simpa only [Pi.sub_def, add_sub_cancel_left] using hf.sub hu
  · rintro ⟨hm, hσ, hd⟩
    exact (martingaleOnCover_const_fun hm hσ).add hd

end IntervalSum

/-- Adding an initial value to the partial sums of martingale differences gives a martingale
on a cover. The initial value and the differences are σ-integrable at time zero, and the first
difference is revealed at time one. -/
theorem martingaleOnCover_sum_range {ℱ : Filtration ℕ m} {u : Ω → E} {d : ℕ → Ω → E}
    (hu : StronglyMeasurable[ℱ 0] u) (huσ : SigmaIntegrable (ℱ 0) u μ)
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n)) (hdσ : ∀ n, SigmaIntegrable (ℱ 0) (d n) μ)
    (hc : ∀ n, IsRelativeCondExp (ℱ.le n) μ (d n) 0) :
    MartingaleOnCover (fun n ω ↦ u ω + ∑ k ∈ Finset.range n, d k ω) ℱ μ := by
  have shift (n : ℕ) (ω : Ω) :
      ∑ k ∈ Finset.range n, d k ω = ∑ j ∈ Finset.Ioc 0 n, d (j - 1) ω := by
    simpa only [Nat.sub_zero, zero_add, Nat.add_sub_cancel_left] using
      (Finset.sum_Ioc_eq_sum_range 0 n fun j ↦ d (j - 1) ω).symm
  simp_rw [shift]
  refine (martingaleOnCover_add_sum_Ioc_iff (d := fun j ↦ d (j - 1))).mpr
    ⟨fun i ↦ hu.mono (ℱ.mono (Nat.zero_le i)),
      fun i ↦ huσ.mono_measurableSpace (ℱ.mono (Nat.zero_le i)), fun j hj ↦ ?_⟩
  refine ⟨?_, fun t ↦ (hdσ _).mono_measurableSpace (ℱ.mono (Nat.zero_le t)), fun i hij ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact hd n
  · rw [← Nat.covBy_iff_add_one_eq.mp hij, Nat.add_sub_cancel]
    exact hc i

/-- **A single martingale difference.** For an `ℱ j`-measurable integrable `D` with
`E[D | ℱ (j - 1)] = 0`, the process indexed by `ℤ` that vanishes before time `j` and equals `D`
from time `j` on is a martingale on a cover. -/
theorem martingaleOnCover_ite {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ] {j : ℤ}
    {D : Ω → E} (hD : StronglyMeasurable[ℱ j] D) (hDi : Integrable D μ)
    (hD0 : μ[D | ℱ (j - 1)] =ᵐ[μ] 0) :
    MartingaleOnCover (fun i ↦ if j ≤ i then D else 0) ℱ μ := by
  have hint (i : ℤ) : Integrable (if j ≤ i then D else 0) μ := by
    split_ifs
    exacts [hDi, integrable_zero Ω E μ]
  have had (i : ℤ) : StronglyMeasurable[ℱ i] (if j ≤ i then D else 0) := by
    split_ifs with h
    exacts [hD.mono (ℱ.mono h), stronglyMeasurable_const]
  refine MartingaleOnCover.of_succ had (fun _ i _ ↦ (hint i).sigmaIntegrable) fun i ↦ ?_
  rw [Order.succ_eq_add_one]
  by_cases hij : i + 1 = j
  · -- The step revealing `D`: its conditional expectation given `ℱ (j - 1)` vanishes.
    subst hij
    rw [add_sub_cancel_right] at hD0
    simpa using hDi.isRelativeCondExp_condExp.congr_right hD0
  · -- Every other step leaves the process unchanged.
    have hji : j ≤ i + 1 ↔ j ≤ i := by omega
    simp only [hji]
    exact (hint i).sigmaIntegrable.isRelativeCondExp_self (had i).aestronglyMeasurable

/-- **Extending a martingale from a window.** A martingale `g` for the shifted filtration
`k ↦ ℱ (a + k)` indexed by `ℕ`, whose initial value is measurable for the tail σ-algebra
`⨅ j, ℱ j`, extends to a martingale on a cover for `ℱ` that is constant up to time `a` and from
time `a + n` on. -/
theorem martingaleOnCover_extend {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ] {a : ℤ} (n : ℕ)
    {g : ℕ → Ω → E} (hg : Martingale g (ℱ.comp (Nat.mono_cast.const_add a)) μ)
    (hg₀ : StronglyMeasurable[⨅ j, ℱ j] (g 0)) :
    MartingaleOnCover (fun j ↦ g (min (j - a).toNat n)) ℱ μ := by
  have had (j : ℤ) : StronglyMeasurable[ℱ j] (g (min (j - a).toNat n)) := by
    by_cases hj : j ≤ a
    · have h0 : (j - a).toNat = 0 := by omega
      rw [h0, Nat.zero_min]
      exact hg₀.mono (iInf_le _ j)
    · have h := hg.stronglyAdapted (min (j - a).toNat n)
      rw [Filtration.comp_apply] at h
      exact h.mono (ℱ.mono (by omega))
  refine MartingaleOnCover.of_succ had (fun _ j _ ↦ (hg.integrable _).sigmaIntegrable)
    fun i ↦ ?_
  rw [Order.succ_eq_add_one]
  by_cases hi : a ≤ i ∧ (i - a).toNat < n
  · -- Inside the window the extension takes one step of `g`.
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = a + k := ⟨(i - a).toNat, by omega⟩
    have hk : (a + k - a).toNat = k := by omega
    have hk1 : (a + k + 1 - a).toNat = k + 1 := by omega
    rw [hk] at hi
    rw [hk1, hk, min_eq_left (by omega), min_eq_left hi.2.le]
    have h := hg.condExp_ae_eq k.le_succ
    rw [Filtration.comp_apply] at h
    exact (hg.integrable (k + 1)).isRelativeCondExp_condExp.congr_right h
  · -- Outside the window the extension does not move.
    have heq : min (i + 1 - a).toNat n = min (i - a).toNat n := by omega
    rw [heq]
    exact (hg.integrable _).sigmaIntegrable.isRelativeCondExp_self (had i).aestronglyMeasurable

/-- A martingale `f` indexed by `ℕ` on a σ-finite filtration `F`, stopped at time `n` and read along
`Int.toNat`, is a martingale on a cover for the filtration `j ↦ F j.toNat`. This is the case
`a = 0` of `TauCeti.martingaleOnCover_extend`. -/
theorem _root_.MeasureTheory.Martingale.martingaleOnCover_min_toNat {F : Filtration ℕ m}
    [SigmaFiniteFiltration μ F] {f : ℕ → Ω → E} (hf : Martingale f F μ) (n : ℕ) :
    MartingaleOnCover (fun j ↦ f (min j.toNat n)) F.compToNat μ := by
  have hF : F.compToNat.comp (Nat.mono_cast.const_add 0) = F :=
    Filtration.ext <| funext fun k ↦ by simp
  have h0 : StronglyMeasurable[⨅ j, F.compToNat j] (f 0) :=
    (hf.stronglyAdapted 0).mono (by simp)
  simpa using martingaleOnCover_extend (a := 0) n (by rw [hF]; exact hf) h0

/-- The running maximum up to time `b` of a martingale on a cover indexed by `ℤ` that is almost
everywhere constant up to time `a ≤ b`, with `f b ∈ Lᵖ` and `1 ≤ p`, has finite `Lᵖ` norm. -/
theorem MartingaleOnCover.eLpNorm_runningMax_lt_top {ℱ : Filtration ℤ m}
    [SigmaFiniteFiltration μ ℱ] {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ}
    (hab : a ≤ b) (ha : ∀ j ≤ a, f j =ᵐ[μ] f a) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hfb : MemLp (f b) p μ) : eLpNorm (runningMax f b) p μ < ∞ := by
  have hsum : MemLp (fun ω ↦ ∑ j ∈ Finset.Icc a b, ‖f j ω‖) p μ :=
    memLp_finsetSum _ fun j hj ↦ (hf.memLp_of_le (Finset.mem_Icc.1 hj).2 hp hfb).norm
  refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae ?_ ?_) hsum.eLpNorm_lt_top
  · exact ((measurable_runningMax hf.stronglyAdapted b).mono (ℱ.le b) le_rfl).aestronglyMeasurable
  · filter_upwards [ae_all_iff.2 fun j ↦ eventually_imp_distrib_left.2 (ha j)] with ω hω
    have hle (k : ℤ) (hk : k ∈ Finset.Icc a b) : ‖f k ω‖ₑ ≤ ‖∑ j ∈ Finset.Icc a b, ‖f j ω‖‖ₑ := by
      rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact Finset.single_le_sum (f := fun j ↦ ‖f j ω‖) (fun _ _ ↦ norm_nonneg _) hk
    rw [eNorm_eq_self]
    refine runningMax_le_iff.2 fun j hj ↦ ?_
    rcases le_total j a with hja | hja
    · exact hω j hja ▸ hle a (Finset.left_mem_Icc.2 hab)
    · exact hle j (Finset.mem_Icc.2 ⟨hja, hj⟩)

end TauCeti
