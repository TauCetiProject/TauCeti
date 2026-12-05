/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.L1Projection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Relative σ-integrability and relative conditional expectations

Mathlib's conditional expectation `MeasureTheory.condExp` is defined for integrable functions and
a sub-σ-algebra `m` whose trimmed measure `μ.trim hm` is σ-finite. This file sets up the notions
needed to condition functions that are only integrable *locally* with respect to `m`, on a
general measure space: for instance a function in `Lᵖ(μ)` for `1 < p < ∞` on an infinite measure
space when `m` is the full σ-algebra, or a constant function when `μ.trim hm` is σ-finite.

A function `f` is *σ-integrable with respect to `m`* (`TauCeti.SigmaIntegrable m f μ`) if the
space is covered by countably many `m`-measurable sets on each of which `f` is integrable. For the
full σ-algebra this holds for every almost everywhere finitely strongly measurable function
(`MeasureTheory.AEFinStronglyMeasurable.sigmaIntegrable`), in particular for every function in
`Lᵖ(μ)` with `1 ≤ p < ∞`. More generally it holds with respect to `m` for every function that is
almost everywhere finitely strongly measurable for `μ.trim hm`
(`TauCeti.sigmaIntegrable_of_aefinStronglyMeasurable_trim`).

A function `g` is a *relative conditional expectation* of `f` with respect to `m`
(`TauCeti.IsRelativeCondExp hm μ f g`) if `g` is `μ`-almost everywhere equal to a function that
is finitely strongly measurable for `μ.trim hm`, that is, strongly `m`-measurable with σ-finite
support, and `∫_s g = ∫_s f` for every `m`-measurable set `s` on which both `f` and `g` are
integrable. No σ-finiteness of `μ.trim hm` is assumed. On every `m`-measurable set on which `f` is
integrable, so is `g` (`TauCeti.IsRelativeCondExp.integrableOn`), and their integrals agree. If
`f` is σ-integrable with respect to `m`, then:

* `g` satisfies `∫⁻_s ‖g‖ₑ ≤ ∫⁻_s ‖f‖ₑ` on every `m`-measurable set `s`
  (`TauCeti.IsRelativeCondExp.setLIntegral_eNorm_le`);
* any two relative conditional expectations of `f` agree almost everywhere
  (`TauCeti.IsRelativeCondExp.ae_eq`).

For integrable `f` and σ-finite `μ.trim hm`, Mathlib's `μ[f | m]` is a relative conditional
expectation (`MeasureTheory.Integrable.isRelativeCondExp_condExp`), so every relative conditional
expectation of `f` agrees with it almost everywhere (`TauCeti.IsRelativeCondExp.ae_eq_condExp`).

On a piece where both `f` and `g` are integrable, `g` is identified with the conditional
expectation `TauCeti.condExpL1Proj` on `L¹(μ)`, which exists for an arbitrary measure; the
global statements follow by summing over a common disjoint `m`-measurable cover.

Relative conditional expectations commute with restriction to `m`-measurable sets
(`TauCeti.IsRelativeCondExp.indicator`), are linear on σ-integrable functions
(`TauCeti.IsRelativeCondExp.add`, `TauCeti.IsRelativeCondExp.smul`), and may be tested on the
`m`-measurable subsets of the pieces of a single cover
(`TauCeti.isRelativeCondExp_iff_forall_subset_setIntegral_eq`).

If `μ.trim hm` is σ-finite, they exist for every σ-integrable `f`
(`TauCeti.SigmaIntegrable.exists_isRelativeCondExp`): on each set `A n` of a disjoint `m`-measurable
cover on which `f` is integrable, take Mathlib's conditional expectation of `(A n).indicator f`
and paste the restrictions to `A n` (`TauCeti.isRelativeCondExp_tsum_indicator_condExp`). Any two
such pastings agree almost everywhere by uniqueness. On every `m`-measurable set `s` on which `f`
is integrable, `s.indicator g` is Mathlib's `μ[s.indicator f | m]`
(`TauCeti.IsRelativeCondExp.indicator_ae_eq_condExp`). Every function in `Lᵖ(μ)`, `1 ≤ p ≤ ∞`, is
σ-integrable (`MeasureTheory.MemLp.sigmaIntegrable`), and the relative conditional expectation
contracts the `Lᵖ` seminorm (`TauCeti.IsRelativeCondExp.eLpNorm_le`), also on an infinite ambient
measure.

Without σ-finiteness a relative conditional expectation need not exist. For the σ-algebra of a
countable partition into the fibres of a map `cell`, σ-integrability means integrability on each
fibre (`TauCeti.sigmaIntegrable_comap_iff`). For such `f` a relative conditional expectation
exists exactly when `f` has integral zero on every fibre of infinite measure, and it is then the
average of `f` over each fibre (`TauCeti.isRelativeCondExp_comap_iff`).

## Main definitions

* `TauCeti.SigmaIntegrable m f μ`: `f` is integrable on each set of a countable `m`-measurable
  cover of the space.
* `TauCeti.IsRelativeCondExp hm μ f g`: `g` is a relative conditional expectation of `f` with
  respect to `m`.

## Main results

* `TauCeti.sigmaIntegrable_iff_exists_pairwise_disjoint`: the cover may be taken pairwise disjoint
  and covering the space up to a null set.
* `TauCeti.SigmaIntegrable.exists_pairwise_disjoint_integrableOn`: two σ-integrable functions
  have a common disjoint `m`-measurable cover.
* `TauCeti.IsRelativeCondExp.setLIntegral_eNorm_le`, `TauCeti.IsRelativeCondExp.integrableOn`:
  inheritance of integrability.
* `TauCeti.IsRelativeCondExp.ae_eq`: uniqueness.
* `TauCeti.SigmaIntegrable.exists_isRelativeCondExp`: existence when `μ.trim hm` is σ-finite.
* `TauCeti.IsRelativeCondExp.indicator_ae_eq_condExp`: agreement with Mathlib's conditional
  expectation on sets where `f` is integrable.
* `TauCeti.IsRelativeCondExp.add`, `TauCeti.IsRelativeCondExp.smul`: linearity.
* `TauCeti.IsRelativeCondExp.eLpNorm_le`: `Lᵖ` contraction.
* `TauCeti.isRelativeCondExp_comap_iff`: countable partitions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.6 (σ-integrability and conditional expectations on general measure spaces).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

section SigmaIntegrable

/-- A function `f` is **σ-integrable with respect to a σ-algebra `m`** if the space is covered by
countably many `m`-measurable sets on each of which `f` is integrable. -/
def SigmaIntegrable (m : MeasurableSpace α) {m0 : MeasurableSpace α} (f : α → E)
    (μ : Measure[m0] α) : Prop :=
  ∃ A : ℕ → Set α, (∀ n, MeasurableSet[m] (A n)) ∧ ⋃ n, A n = univ ∧ ∀ n, IntegrableOn f (A n) μ

variable {m m0 : MeasurableSpace α} {μ : Measure α} {f g : α → E}

theorem sigmaIntegrable_def : SigmaIntegrable m f μ ↔ ∃ A : ℕ → Set α,
    (∀ n, MeasurableSet[m] (A n)) ∧ ⋃ n, A n = univ ∧ ∀ n, IntegrableOn f (A n) μ :=
  Iff.rfl

/-- An integrable function is σ-integrable with respect to every σ-algebra. -/
theorem _root_.MeasureTheory.Integrable.sigmaIntegrable (hf : Integrable f μ) :
    SigmaIntegrable m f μ :=
  ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, iUnion_const _, fun _ ↦ hf.integrableOn⟩

/-- σ-integrability is invariant under almost everywhere equality. -/
theorem SigmaIntegrable.congr (hf : SigmaIntegrable m f μ) (hfg : f =ᵐ[μ] g) :
    SigmaIntegrable m g μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).congr_fun_ae (ae_restrict_of_ae hfg)⟩

theorem sigmaIntegrable_congr (hfg : f =ᵐ[μ] g) : SigmaIntegrable m f μ ↔ SigmaIntegrable m g μ :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- A function is σ-integrable with respect to `m` if and only if it is integrable on each set of
a pairwise disjoint sequence of `m`-measurable sets whose union has null complement. -/
theorem sigmaIntegrable_iff_exists_pairwise_disjoint :
    SigmaIntegrable m f μ ↔ ∃ A : ℕ → Set α, (∀ n, MeasurableSet[m] (A n)) ∧
      Pairwise (Disjoint on A) ∧ μ (⋃ n, A n)ᶜ = 0 ∧ ∀ n, IntegrableOn f (A n) μ := by
  refine ⟨fun ⟨A, hA, hAU, hfA⟩ ↦ ⟨disjointed A, MeasurableSet.disjointed hA,
    disjoint_disjointed A, by simp [iUnion_disjointed, hAU],
    fun n ↦ (hfA n).mono_set (disjointed_subset A n)⟩, fun ⟨A, hA, _, hA0, hfA⟩ ↦ ?_⟩
  -- The null complement of the union is `m`-measurable; add it to every set of the cover.
  exact ⟨fun n ↦ A n ∪ (⋃ k, A k)ᶜ, fun n ↦ (hA n).union (MeasurableSet.iUnion hA).compl,
    by rw [← iUnion_union, union_compl_self],
    fun n ↦ (hfA n).union (IntegrableOn.of_measure_zero hA0)⟩

/-- **Common refinement.** Two functions that are σ-integrable with respect to `m` are both
integrable on each set of a single pairwise disjoint `m`-measurable cover of the space. -/
theorem SigmaIntegrable.exists_pairwise_disjoint_integrableOn {g : α → F}
    (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) :
    ∃ C : ℕ → Set α, (∀ n, MeasurableSet[m] (C n)) ∧ Pairwise (Disjoint on C) ∧
      ⋃ n, C n = univ ∧ ∀ n, IntegrableOn f (C n) μ ∧ IntegrableOn g (C n) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  obtain ⟨B, hB, hBU, hgB⟩ := hg
  -- The intersections `A i ∩ B j`, enumerated through `Nat.unpair`, and then disjointed.
  set D : ℕ → Set α := fun n ↦ A n.unpair.1 ∩ B n.unpair.2
  have hDU : ⋃ n, D n = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hAU ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hBU ▸ mem_univ x)
    exact mem_iUnion.2 ⟨Nat.pair i j, by simp [D, hi, hj]⟩
  exact ⟨disjointed D, MeasurableSet.disjointed fun n ↦ (hA _).inter (hB _),
    disjoint_disjointed D, by rw [iUnion_disjointed, hDU], fun n ↦
      ⟨(hfA _).mono_set ((disjointed_subset D n).trans inter_subset_left),
        (hgB _).mono_set ((disjointed_subset D n).trans inter_subset_right)⟩⟩

theorem SigmaIntegrable.add (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) :
    SigmaIntegrable m (f + g) μ := by
  obtain ⟨C, hC, -, hCU, hfgC⟩ := hf.exists_pairwise_disjoint_integrableOn hg
  exact ⟨C, hC, hCU, fun n ↦ (hfgC n).1.add (hfgC n).2⟩

theorem SigmaIntegrable.neg (hf : SigmaIntegrable m f μ) : SigmaIntegrable m (-f) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).neg⟩

theorem SigmaIntegrable.sub (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) :
    SigmaIntegrable m (f - g) μ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem SigmaIntegrable.smul {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] (c : 𝕜) (hf : SigmaIntegrable m f μ) : SigmaIntegrable m (c • f) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ Integrable.smul c (hfA n)⟩

theorem SigmaIntegrable.norm (hf : SigmaIntegrable m f μ) :
    SigmaIntegrable m (fun x ↦ ‖f x‖) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).norm⟩

/-- σ-integrability passes to restrictions of the measure. -/
theorem SigmaIntegrable.restrict (hf : SigmaIntegrable m f μ) (s : Set α) :
    SigmaIntegrable m f (μ.restrict s) := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).restrict⟩

/-- A σ-integrable function is almost everywhere strongly measurable. -/
theorem SigmaIntegrable.aestronglyMeasurable (hf : SigmaIntegrable m f μ) :
    AEStronglyMeasurable f μ := by
  obtain ⟨A, -, hAU, hfA⟩ := hf
  rw [← Measure.restrict_univ (μ := μ), ← hAU]
  exact aestronglyMeasurable_iUnion_iff.2 fun n ↦ (hfA n).aestronglyMeasurable

/-- A function that is almost everywhere finitely strongly measurable for the trimmed measure
`μ.trim hm`, that is, equal outside an `m`-measurable `μ`-null set (i.e. `μ.trim hm`-a.e.) to a
strongly `m`-measurable function supported on a countable union of `m`-measurable sets of finite
measure, is σ-integrable with respect to `m`. -/
theorem sigmaIntegrable_of_aefinStronglyMeasurable_trim (hm : m ≤ m0)
    (hf : AEFinStronglyMeasurable f (μ.trim hm)) : SigmaIntegrable m f μ := by
  -- `letI := m` makes instance synthesis use `m`, the σ-algebra of the trimmed measure, not `m0`.
  obtain ⟨D, hD, -, hf0, hfD⟩ := letI := m; hf.exists_pairwise_disjoint_integrableOn
  have hDc : MeasurableSet[m] (⋃ n, D n)ᶜ := (MeasurableSet.iUnion hD).compl
  -- `f` vanishes almost everywhere off `⋃ n, D n`; add that set to every `D n`.
  refine ⟨fun n ↦ D n ∪ (⋃ k, D k)ᶜ, fun n ↦ (hD n).union hDc,
    by rw [← iUnion_union, union_compl_self], fun n ↦ IntegrableOn.union ?_ ?_⟩
  · have := hfD n
    rw [IntegrableOn, restrict_trim hm μ (hD n)] at this
    exact integrable_of_integrable_trim hm this
  · rw [restrict_trim hm μ hDc] at hf0
    exact integrableOn_zero.congr_fun_ae (ae_eq_of_ae_eq_trim hf0).symm

/-- An almost everywhere finitely strongly measurable function, such as a function in `Lᵖ` for
`1 ≤ p < ∞`, is σ-integrable with respect to the full σ-algebra. The measure is arbitrary. -/
theorem _root_.MeasureTheory.AEFinStronglyMeasurable.sigmaIntegrable
    (hf : AEFinStronglyMeasurable f μ) : SigmaIntegrable m0 f μ :=
  sigmaIntegrable_of_aefinStronglyMeasurable_trim le_rfl (by rwa [trim_eq_self])

/-- If the trimmed measure `μ.trim hm` is σ-finite, then every function in `Lᵖ(μ)` with
`1 ≤ p ≤ ∞` is σ-integrable with respect to `m`: it is integrable on each of the spanning sets of
`μ.trim hm`, which have finite measure. -/
theorem _root_.MeasureTheory.MemLp.sigmaIntegrable (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) : SigmaIntegrable m f μ := by
  refine ⟨spanningSets (μ.trim hm), measurableSet_spanningSets _, iUnion_spanningSets _,
    fun n ↦ ?_⟩
  have : IsFiniteMeasure (μ.restrict (spanningSets (μ.trim hm) n)) := by
    rw [isFiniteMeasure_restrict, ← trim_measurableSet_eq hm (measurableSet_spanningSets _ n)]
    exact (measure_spanningSets_lt_top _ n).ne
  exact (hf.restrict _).integrable hp

end SigmaIntegrable

section IsRelativeCondExp

variable [NormedSpace ℝ E] {m m0 : MeasurableSpace α}

/-- A function `g` is a **relative conditional expectation** of `f` with respect to a
sub-σ-algebra `m` if `g` is `μ`-almost everywhere equal to a strongly `m`-measurable function
supported on a countable union of `m`-measurable sets of finite measure, and `∫_s g = ∫_s f` for
every `m`-measurable set `s` on which both `f` and `g` are integrable. The trimmed measure need not
be σ-finite, and `f` need not be integrable. -/
structure IsRelativeCondExp (hm : m ≤ m0) (μ : Measure α) (f g : α → E) : Prop where
  /-- The candidate is `μ`-a.e. equal to a strongly `m`-measurable function with σ-finite support
  for the trimmed measure. -/
  exists_finStronglyMeasurable_trim_ae_eq :
    ∃ g₀ : α → E, FinStronglyMeasurable g₀ (μ.trim hm) ∧ g =ᵐ[μ] g₀
  /-- The candidate has the same integral as `f` over every `m`-measurable set on which both are
  integrable. -/
  setIntegral_eq ⦃s : Set α⦄ : MeasurableSet[m] s → IntegrableOn f s μ → IntegrableOn g s μ →
    ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ

variable {hm : m ≤ m0} {μ : Measure α} {f f' g g' : α → E}

/-- A function that is almost everywhere finitely strongly measurable for the trimmed measure
`μ.trim hm` is its own relative conditional expectation. -/
theorem _root_.MeasureTheory.AEFinStronglyMeasurable.isRelativeCondExp_self
    (hf : AEFinStronglyMeasurable f (μ.trim hm)) :
    IsRelativeCondExp hm μ f f :=
  ⟨⟨hf.mk f, hf.finStronglyMeasurable_mk, ae_eq_of_ae_eq_trim hf.ae_eq_mk⟩, fun _ _ _ _ ↦ rfl⟩

/-- For an integrable function and a σ-algebra on which the trimmed measure is σ-finite, Mathlib's
conditional expectation is a relative conditional expectation. -/
theorem _root_.MeasureTheory.Integrable.isRelativeCondExp_condExp [CompleteSpace E]
    [SigmaFinite (μ.trim hm)] (hf : Integrable f μ) : IsRelativeCondExp hm μ f (μ[f | m]) :=
  ⟨⟨_, stronglyMeasurable_condExp.finStronglyMeasurable _, .rfl⟩,
    fun _ hs _ _ ↦ setIntegral_condExp hm hf hs⟩

namespace IsRelativeCondExp

/-- A relative conditional expectation is almost everywhere equal to a strongly `m`-measurable
function. -/
theorem aestronglyMeasurable (h : IsRelativeCondExp hm μ f g) : AEStronglyMeasurable[m] g μ :=
  have ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  ⟨g₀, hg₀.stronglyMeasurable, hgg₀⟩

/-- A relative conditional expectation is σ-integrable with respect to `m`. -/
theorem sigmaIntegrable (h : IsRelativeCondExp hm μ f g) : SigmaIntegrable m g μ :=
  have ⟨_, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  (sigmaIntegrable_of_aefinStronglyMeasurable_trim hm hg₀.aefinStronglyMeasurable).congr hgg₀.symm

/-- Relative conditional expectations are unchanged when `f` is changed on a null set. -/
theorem congr_left (h : IsRelativeCondExp hm μ f g) (hff' : f =ᵐ[μ] f') :
    IsRelativeCondExp hm μ f' g :=
  ⟨h.exists_finStronglyMeasurable_trim_ae_eq, fun s hs hf's hgs ↦ by
    rw [h.setIntegral_eq hs (hf's.congr_fun_ae (ae_restrict_of_ae hff'.symm)) hgs,
      integral_congr_ae (ae_restrict_of_ae hff')]⟩

/-- A relative conditional expectation may be changed on a null set. -/
theorem congr_right (h : IsRelativeCondExp hm μ f g) (hgg' : g =ᵐ[μ] g') :
    IsRelativeCondExp hm μ f g' :=
  have ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  ⟨⟨g₀, hg₀, hgg'.symm.trans hgg₀⟩, fun s hs hfs hg's ↦ by
    rw [← h.setIntegral_eq hs hfs (hg's.congr_fun_ae (ae_restrict_of_ae hgg'.symm)),
      integral_congr_ae (ae_restrict_of_ae hgg')]⟩

/-- Restricting to an `m`-measurable set commutes with relative conditional expectations: if `g`
is a relative conditional expectation of `f`, then `s.indicator g` is one of `s.indicator f`. -/
theorem indicator (h : IsRelativeCondExp hm μ f g) {s : Set α} (hs : MeasurableSet[m] s) :
    IsRelativeCondExp hm μ (s.indicator f) (s.indicator g) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨s.indicator g₀, hg₀.indicator hs, hgg₀.mono fun x hx ↦ by simp only [Set.indicator, hx]⟩,
    fun t ht hft hgt ↦ ?_⟩
  rw [integrableOn_indicator_iff (hm s hs).nullMeasurableSet, inter_comm] at hft hgt
  rw [setIntegral_indicator (hm s hs), setIntegral_indicator (hm s hs)]
  exact h.setIntegral_eq (ht.inter hs) hft hgt

/-- The negative of a relative conditional expectation of `f` is one of `-f`. -/
theorem neg (h : IsRelativeCondExp hm μ f g) : IsRelativeCondExp hm μ (-f) (-g) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨-g₀, hg₀.neg, hgg₀.neg⟩, fun s hs hfs hgs ↦ ?_⟩
  simp only [Pi.neg_apply, integral_neg,
    h.setIntegral_eq hs (by simpa using hfs.neg) (by simpa using hgs.neg)]

/-- A scalar multiple of a relative conditional expectation of `f` is one of the same multiple
of `f`. -/
theorem smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (h : IsRelativeCondExp hm μ f g) :
    IsRelativeCondExp hm μ (c • f) (c • g) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨c • g₀, hg₀.const_smul c, hgg₀.const_smul c⟩, fun s hs hfs hgs ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [IntegrableOn, integrable_smul_iff hc] at hfs hgs
  simp only [Pi.smul_apply, integral_smul, h.setIntegral_eq hs hfs hgs]

end IsRelativeCondExp

/-- The zero function is its own relative conditional expectation. -/
@[simp]
theorem isRelativeCondExp_zero : IsRelativeCondExp hm μ (0 : α → E) 0 :=
  ⟨⟨0, finStronglyMeasurable_zero, .rfl⟩, fun _ _ _ _ ↦ rfl⟩

/-- **Testing on a cover.** Let `g` be `μ`-a.e. equal to a function that is finitely strongly
measurable for `μ.trim hm`, and let `A n` be `m`-measurable sets covering the space on each of
which `f` and `g` are integrable. Then `g` is a relative conditional expectation of `f` if and only
if `∫_s g = ∫_s f` for every `m`-measurable subset `s` of some `A n`. -/
theorem isRelativeCondExp_iff_forall_subset_setIntegral_eq
    (hg : ∃ g₀ : α → E, FinStronglyMeasurable g₀ (μ.trim hm) ∧ g =ᵐ[μ] g₀)
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet[m] (A n)) (hAU : ⋃ n, A n = univ)
    (hfA : ∀ n, IntegrableOn f (A n) μ) (hgA : ∀ n, IntegrableOn g (A n) μ) :
    IsRelativeCondExp hm μ f g ↔ ∀ n ⦃s : Set α⦄, MeasurableSet[m] s → s ⊆ A n →
      ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ := by
  refine ⟨fun h n s hs hsA ↦ h.setIntegral_eq hs ((hfA n).mono_set hsA) ((hgA n).mono_set hsA),
    fun H ↦ ⟨hg, fun s hs hfs hgs ↦ ?_⟩⟩
  -- Split `s` along the disjointed cover; each piece lies in some `A n`.
  have hD : ∀ n, MeasurableSet[m] (disjointed A n) := MeasurableSet.disjointed hA
  have hsD : s = ⋃ n, s ∩ disjointed A n := by
    rw [← inter_iUnion, iUnion_disjointed, hAU, inter_univ]
  have hsplit (u : α → E) (hu : IntegrableOn u s μ) :
      ∫ x in s, u x ∂μ = ∑' n, ∫ x in s ∩ disjointed A n, u x ∂μ := by
    conv_lhs => rw [hsD]
    exact integral_iUnion (fun n ↦ hm _ (hs.inter (hD n)))
      ((disjoint_disjointed A).mono fun _ _ hij ↦ hij.mono inter_subset_right inter_subset_right)
      (hsD ▸ hu)
  rw [hsplit g hgs, hsplit f hfs]
  exact tsum_congr fun n ↦
    H n (hs.inter (hD n)) (inter_subset_right.trans (disjointed_subset A n))

namespace IsRelativeCondExp

variable [CompleteSpace E]

/-- On an `m`-measurable set `s` on which `f` and `g` are both integrable, the restriction of `g`
to `s` is the conditional expectation on `L¹(μ)` of the restriction of `f` to `s`. -/
private theorem toL1_indicator_eq_condExpL1Proj (h : IsRelativeCondExp hm μ f g) {s : Set α}
    (hs : MeasurableSet[m] s) (hfs : IntegrableOn f s μ) (hgs : IntegrableOn g s μ) :
    (hgs.integrable_indicator (hm s hs)).toL1 _ =
      condExpL1Proj E hm μ ((hfs.integrable_indicator (hm s hs)).toL1 _) := by
  -- The restriction of an a.e. `m`-measurable function to an `m`-measurable set.
  have hgm : AEStronglyMeasurable[m] (s.indicator g) μ :=
    ⟨s.indicator (h.aestronglyMeasurable.mk g),
      h.aestronglyMeasurable.stronglyMeasurable_mk.indicator hs,
      h.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by simp only [Set.indicator, hx]⟩
  refine (condExpL1Proj_eq_iff.2 ⟨hgm.congr (Integrable.coeFn_toL1 _).symm,
    fun t ht _ ↦ ?_⟩).symm
  rw [integral_congr_ae (ae_restrict_of_ae (Integrable.coeFn_toL1 _)),
    integral_congr_ae (ae_restrict_of_ae (Integrable.coeFn_toL1 _)),
    setIntegral_indicator (hm s hs), setIntegral_indicator (hm s hs)]
  exact h.setIntegral_eq (ht.inter hs) (hfs.mono_set inter_subset_right)
    (hgs.mono_set inter_subset_right)

/-- **Inheritance of integrability, quantitatively.** Let `s` be an `m`-measurable set such that
`f` is σ-integrable with respect to `m` for the restriction of `μ` to `s`; for instance `f` is
σ-integrable (`TauCeti.SigmaIntegrable.restrict`) or integrable on `s`. Then a relative
conditional expectation `g` of `f` satisfies `∫⁻_s ‖g‖ₑ ≤ ∫⁻_s ‖f‖ₑ`. -/
theorem setLIntegral_eNorm_le (h : IsRelativeCondExp hm μ f g) {s : Set α}
    (hs : MeasurableSet[m] s) (hf : SigmaIntegrable m f (μ.restrict s)) :
    ∫⁻ x in s, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
  obtain ⟨C, hC, hCd, hCU, hfgC⟩ :=
    hf.exists_pairwise_disjoint_integrableOn (h.sigmaIntegrable.restrict s)
  -- The bound on each piece `C n ∩ s`, where both functions are integrable, is the contractivity
  -- of the conditional expectation on `L¹(μ)`.
  have hpiece : ∀ n, ∫⁻ x in C n ∩ s, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in C n ∩ s, ‖f x‖ₑ ∂μ := fun n ↦ by
    have hCs := (hC n).inter hs
    have hfC : IntegrableOn f (C n ∩ s) μ := by
      rw [IntegrableOn, ← Measure.restrict_restrict (hm _ (hC n))]
      exact (hfgC n).1
    have hgC : IntegrableOn g (C n ∩ s) μ := by
      rw [IntegrableOn, ← Measure.restrict_restrict (hm _ (hC n))]
      exact (hfgC n).2
    have hle := norm_condExpL1Proj_apply_le (hm := hm)
      ((hfC.integrable_indicator (hm _ hCs)).toL1 _)
    rw [← h.toL1_indicator_eq_condExpL1Proj hCs hfC hgC] at hle
    have hle' := ENNReal.ofReal_le_ofReal hle
    rw [ofReal_norm, ofReal_norm, Integrable.eNorm_toL1, Integrable.eNorm_toL1] at hle'
    simpa only [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator (hm _ hCs)] using hle'
  have hd : Pairwise (Disjoint on fun n ↦ C n ∩ s) :=
    hCd.mono fun _ _ hij ↦ hij.mono inter_subset_left inter_subset_left
  rw [← univ_inter s, ← hCU, iUnion_inter, lintegral_iUnion (fun n ↦ hm _ ((hC n).inter hs)) hd,
    lintegral_iUnion (fun n ↦ hm _ ((hC n).inter hs)) hd]
  exact tsum_le_tsum hpiece

/-- **Inheritance of integrability.** A relative conditional expectation of `f` is integrable on
every `m`-measurable set on which `f` is integrable. -/
theorem integrableOn (h : IsRelativeCondExp hm μ f g) {s : Set α} (hs : MeasurableSet[m] s)
    (hfs : IntegrableOn f s μ) : IntegrableOn g s μ :=
  ⟨(h.aestronglyMeasurable.mono hm).restrict,
    (h.setLIntegral_eNorm_le hs hfs.sigmaIntegrable).trans_lt hfs.hasFiniteIntegral⟩

/-- A relative conditional expectation of an integrable function is integrable. -/
theorem integrable (h : IsRelativeCondExp hm μ f g) (hf : Integrable f μ) : Integrable g μ := by
  simpa only [integrableOn_univ] using h.integrableOn MeasurableSet.univ hf.integrableOn

/-- A relative conditional expectation of `f` has the same integral as `f` over every
`m`-measurable set on which `f` is integrable. -/
theorem setIntegral_eq_of_integrableOn (h : IsRelativeCondExp hm μ f g) {s : Set α}
    (hs : MeasurableSet[m] s) (hfs : IntegrableOn f s μ) :
    ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ :=
  h.setIntegral_eq hs hfs (h.integrableOn hs hfs)

/-- **Uniqueness of relative conditional expectations.** If `f` is σ-integrable with respect to
`m`, then any two relative conditional expectations of `f` agree almost everywhere. -/
theorem ae_eq (h : IsRelativeCondExp hm μ f g) (h' : IsRelativeCondExp hm μ f g')
    (hf : SigmaIntegrable m f μ) : g =ᵐ[μ] g' := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  -- On each set `A n` both candidates are integrable, and their restrictions to `A n` are the
  -- conditional expectation on `L¹(μ)` of the restriction of `f`.
  have hpiece : ∀ n, g =ᵐ[μ.restrict (A n)] g' := fun n ↦ by
    have he := (h.toL1_indicator_eq_condExpL1Proj (hA n) (hfA n)
      (h.integrableOn (hA n) (hfA n))).trans
      (h'.toL1_indicator_eq_condExpL1Proj (hA n) (hfA n) (h'.integrableOn (hA n) (hfA n))).symm
    rw [Integrable.toL1_eq_toL1_iff] at he
    exact (ae_eq_restrict_iff_indicator_ae_eq (hm _ (hA n))).2 he
  rw [← Measure.restrict_univ (μ := μ), ← hAU]
  exact (ae_restrict_iUnion_iff _ _).2 hpiece

/-- For an integrable function and a σ-algebra on which the trimmed measure is σ-finite, every
relative conditional expectation agrees almost everywhere with Mathlib's conditional
expectation. -/
theorem ae_eq_condExp [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    (hf : Integrable f μ) : g =ᵐ[μ] μ[f | m] :=
  h.ae_eq hf.isRelativeCondExp_condExp hf.sigmaIntegrable

/-- On an `m`-measurable set `s` on which `f` is integrable, the restriction of a relative
conditional expectation of `f` to `s` is Mathlib's conditional expectation of the restriction of
`f` to `s`. -/
theorem indicator_ae_eq_condExp [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    {s : Set α} (hs : MeasurableSet[m] s) (hfs : IntegrableOn f s μ) :
    s.indicator g =ᵐ[μ] μ[s.indicator f | m] :=
  (h.indicator hs).ae_eq_condExp (hfs.integrable_indicator (hm s hs))

/-- **Additivity.** For `f` and `f'` σ-integrable with respect to `m`, the sum of relative
conditional expectations of `f` and `f'` is a relative conditional expectation of `f + f'`. The
sets on which `f + f'` is integrable need not make `f` or `f'` integrable. -/
theorem add (h : IsRelativeCondExp hm μ f g) (h' : IsRelativeCondExp hm μ f' g')
    (hf : SigmaIntegrable m f μ) (hf' : SigmaIntegrable m f' μ) :
    IsRelativeCondExp hm μ (f + f') (g + g') := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  obtain ⟨g₀', hg₀', hgg₀'⟩ := h'.exists_finStronglyMeasurable_trim_ae_eq
  obtain ⟨C, hC, -, hCU, hfC⟩ := hf.exists_pairwise_disjoint_integrableOn hf'
  have hgC n := h.integrableOn (hC n) (hfC n).1
  have hg'C n := h'.integrableOn (hC n) (hfC n).2
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    ⟨g₀ + g₀', hg₀.add hg₀', hgg₀.add hgg₀'⟩ hC hCU (fun n ↦ (hfC n).1.add (hfC n).2)
    fun n ↦ (hgC n).add (hg'C n)).2 fun n s hs hsC ↦ ?_
  simp only [Pi.add_apply]
  rw [integral_add ((hgC n).mono_set hsC) ((hg'C n).mono_set hsC),
    integral_add ((hfC n).1.mono_set hsC) ((hfC n).2.mono_set hsC),
    h.setIntegral_eq_of_integrableOn hs ((hfC n).1.mono_set hsC),
    h'.setIntegral_eq_of_integrableOn hs ((hfC n).2.mono_set hsC)]

/-- For `f` and `f'` σ-integrable with respect to `m`, the difference of relative conditional
expectations of `f` and `f'` is a relative conditional expectation of `f - f'`. -/
theorem sub (h : IsRelativeCondExp hm μ f g) (h' : IsRelativeCondExp hm μ f' g')
    (hf : SigmaIntegrable m f μ) (hf' : SigmaIntegrable m f' μ) :
    IsRelativeCondExp hm μ (f - f') (g - g') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg hf hf'.neg

/-- **`Lᵖ` contraction.** If the trimmed measure is σ-finite and `1 ≤ p ≤ ∞`, a relative
conditional expectation of `f` has `Lᵖ` seminorm at most that of `f`. The ambient measure may be
infinite, and `f` need not be integrable. -/
theorem eLpNorm_le [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsRelativeCondExp hm μ f g) : eLpNorm g p μ ≤ eLpNorm f p μ := by
  rcases eq_top_or_lt_top (eLpNorm f p μ) with hfp | hfp
  · simp [hfp]
  obtain ⟨A, hA, hAU, hfA⟩ := MemLp.sigmaIntegrable hm hp (memLp_iff.2 hfp)
  -- On each piece of a disjoint cover on which `f` is integrable, `g` is Mathlib's conditional
  -- expectation of the restriction of `f`, which contracts `Lᵖ`.
  have hD : ∀ n, MeasurableSet[m] (disjointed A n) := MeasurableSet.disjointed hA
  have hpiece (n : ℕ) : eLpNorm g p (μ.restrict (disjointed A n)) ≤
      1 * eLpNorm f p (μ.restrict (disjointed A n)) := by
    rw [one_mul, ← eLpNorm_indicator_eq_eLpNorm_restrict (hm _ (hD n)).nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (hm _ (hD n)).nullMeasurableSet,
      eLpNorm_congr_ae (h.indicator_ae_eq_condExp (hD n)
        ((hfA n).mono_set (disjointed_subset A n)))]
    exact eLpNorm_condExp_le_eLpNorm _ hp
  have hsum : Measure.sum (fun n ↦ μ.restrict (disjointed A n)) = μ := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed A) fun n ↦ hm _ (hD n),
      iUnion_disjointed, hAU, Measure.restrict_univ]
  simpa only [hsum, one_mul] using eLpNorm_sum_measure_le_mul_of_forall_le _ hpiece

/-- If the trimmed measure is σ-finite and `1 ≤ p ≤ ∞`, a relative conditional expectation of a
function in `Lᵖ` is in `Lᵖ`. -/
theorem memLp [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} (hp : 1 ≤ p) (h : IsRelativeCondExp hm μ f g)
    (hf : MemLp f p μ) : MemLp g p μ :=
  memLp_iff.2 ((h.eLpNorm_le hp).trans_lt (memLp_iff.1 hf))

end IsRelativeCondExp

/-- **Existence by gluing.** Let `A n` be pairwise disjoint `m`-measurable sets covering the space,
on each of which `f` is integrable, and let `μ.trim hm` be σ-finite. Pasting together the
restrictions to `A n` of Mathlib's conditional expectations of `(A n).indicator f` gives a relative
conditional expectation of `f`. -/
theorem isRelativeCondExp_tsum_indicator_condExp [CompleteSpace E] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)]
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet[m] (A n)) (hAd : Pairwise (Disjoint on A))
    (hAU : ⋃ n, A n = univ) (hfA : ∀ n, IntegrableOn f (A n) μ) :
    IsRelativeCondExp hm μ f fun x ↦ ∑' n, (A n).indicator (μ[(A n).indicator f | m]) x := by
  set G : α → E := fun x ↦ ∑' n, (A n).indicator (μ[(A n).indicator f | m]) x
  have hGA (n : ℕ) : EqOn G (μ[(A n).indicator f | m]) (A n) := fun _ hx ↦
    hAd.tsum_indicator_apply_of_mem _ hx
  -- `G` is the pointwise limit of the strongly `m`-measurable partial sums.
  have hGm : StronglyMeasurable[m] G :=
    stronglyMeasurable_of_tendsto (f := fun N x ↦
        ∑ n ∈ Finset.range N, (A n).indicator (μ[(A n).indicator f | m]) x) atTop
      (fun N ↦ Finset.stronglyMeasurable_fun_sum _ fun n _ ↦
        stronglyMeasurable_condExp.indicator (hA n))
      (tendsto_pi_nhds.2 fun x ↦ (hAd.hasSum_indicator_apply _ x).tendsto_sum_nat)
  have hGint (n : ℕ) : IntegrableOn G (A n) μ :=
    integrable_condExp.integrableOn.congr_fun (hGA n).symm (hm _ (hA n))
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    ⟨G, hGm.finStronglyMeasurable _, .rfl⟩ hA hAU hfA hGint).2 fun n s hs hsA ↦ ?_
  rw [setIntegral_congr_fun (hm _ hs) ((hGA n).mono hsA),
    setIntegral_condExp hm ((hfA n).integrable_indicator (hm _ (hA n))) hs]
  exact setIntegral_congr_fun (hm _ hs) fun x hx ↦ indicator_of_mem (hsA hx) f

/-- **Existence of relative conditional expectations.** If the trimmed measure `μ.trim hm` is
σ-finite, then every function that is σ-integrable with respect to `m` has a relative conditional
expectation. -/
theorem SigmaIntegrable.exists_isRelativeCondExp [CompleteSpace E] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] (hf : SigmaIntegrable m f μ) : ∃ g, IsRelativeCondExp hm μ f g := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨_, isRelativeCondExp_tsum_indicator_condExp hm (MeasurableSet.disjointed hA)
    (disjoint_disjointed A) (by rw [iUnion_disjointed, hAU])
    fun n ↦ (hfA n).mono_set (disjointed_subset A n)⟩

section Partition

variable [CompleteSpace E] {ι : Type*} [Countable ι] {cell : α → ι}

omit [NormedSpace ℝ E] [CompleteSpace E] [Countable ι] in
/-- For the σ-algebra of a countable partition into the fibres of `cell`, a function that is
finitely strongly measurable for the trimmed measure vanishes almost everywhere on every fibre of
infinite measure: such a fibre is an atom of the σ-algebra. -/
private theorem ae_eq_zero_restrict_fiber_of_measure_eq_top
    (hm : MeasurableSpace.comap cell ⊤ ≤ m0) {g₀ : α → E}
    (hg₀ : FinStronglyMeasurable g₀ (μ.trim hm)) {i : ι} (hi : μ (cell ⁻¹' {i}) = ∞) :
    g₀ =ᵐ[μ.restrict (cell ⁻¹' {i})] 0 := by
  have hA : MeasurableSet[MeasurableSpace.comap cell ⊤] (cell ⁻¹' {i}) := ⟨{i}, trivial, rfl⟩
  have h0 : g₀ =ᵐ[(μ.trim hm).restrict (cell ⁻¹' {i})] 0 := by
    let := MeasurableSpace.comap cell ⊤
    refine hg₀.aefinStronglyMeasurable.ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top hA
      fun t ht htm ↦ ?_
    obtain ⟨S, -, rfl⟩ := id htm
    by_cases hiS : i ∈ S
    · -- The measurable set `t` contains the whole fibre.
      refine Or.inr ?_
      rw [trim_measurableSet_eq hm htm, subset_antisymm ht fun x hx ↦ by simp_all]
      exact hi
    · refine Or.inl (measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := μ.trim hm)))
      exact hiS ((mem_singleton_iff.1 (ht hx)) ▸ hx)
  rw [restrict_trim hm μ hA] at h0
  exact ae_eq_of_ae_eq_trim h0

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- For the σ-algebra of a countable partition into the fibres of `cell`, a function is σ-integrable
exactly when it is integrable on each fibre. -/
theorem sigmaIntegrable_comap_iff :
    SigmaIntegrable (MeasurableSpace.comap cell ⊤) f μ ↔ ∀ i, IntegrableOn f (cell ⁻¹' {i}) μ := by
  refine ⟨fun ⟨A, hA, hAU, hfA⟩ i ↦ ?_, fun hf ↦ ?_⟩
  · -- A cover set meeting a fibre is a union of fibres, so it contains the whole fibre.
    rcases (cell ⁻¹' {i}).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he]
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU ▸ mem_univ x)
    obtain ⟨S, -, hS⟩ := hA n
    refine (hfA n).mono_set fun y hy ↦ ?_
    rw [← hS] at hn ⊢
    rwa [mem_preimage, (mem_singleton_iff.1 hy).trans (mem_singleton_iff.1 hx).symm]
  · -- Enumerate the fibres through an injection `ι → ℕ`.
    obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
    refine ⟨fun n ↦ cell ⁻¹' (e ⁻¹' {n}), fun n ↦ ⟨_, trivial, rfl⟩,
      eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨e (cell x), rfl⟩, fun n ↦ ?_⟩
    rcases (subsingleton_singleton (a := n)).preimage he |>.eq_empty_or_singleton with h | ⟨i, h⟩
    · simp [h]
    · simpa only [h] using hf i

omit [CompleteSpace E] in
/-- The average of `f` over the fibre of each point is finitely strongly measurable for the
trimmed measure on the σ-algebra of the fibres of `cell`: it is constant on each fibre and
vanishes on the fibres of infinite measure. -/
private theorem finStronglyMeasurable_setAverage_fiber (hm : MeasurableSpace.comap cell ⊤ ≤ m0) :
    FinStronglyMeasurable (fun x ↦ ⨍ y in cell ⁻¹' {cell x}, f y ∂μ) (μ.trim hm) := by
  set F : ι → E := fun i ↦ ⨍ y in cell ⁻¹' {i}, f y ∂μ
  have hA (i : ι) : MeasurableSet[MeasurableSpace.comap cell ⊤] (cell ⁻¹' {i}) :=
    ⟨{i}, trivial, rfl⟩
  have hFm : StronglyMeasurable[MeasurableSpace.comap cell ⊤] fun x ↦ F (cell x) :=
    letI : MeasurableSpace ι := ⊤
    haveI : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
    (StronglyMeasurable.of_discrete (f := F)).comp_measurable (comap_measurable cell)
  -- The trimmed measure is σ-finite on the union `T` of the fibres of finite measure.
  set T := cell ⁻¹' {i | μ (cell ⁻¹' {i}) ≠ ∞}
  have hσ : SigmaFinite ((μ.trim hm).restrict T) := by
    refine Measure.sigmaFinite_of_countable (countable_range fun i ↦ cell ⁻¹' {i}) ?_
      (by rw [sUnion_range]; ext; simp)
    rintro _ ⟨i, rfl⟩
    rw [Measure.restrict_apply (hA i)]
    by_cases hi : μ (cell ⁻¹' {i}) = ∞
    · rw [show cell ⁻¹' {i} ∩ T = ∅ from eq_empty_of_forall_notMem fun x ⟨hxi, hxT⟩ ↦
        hxT ((mem_singleton_iff.1 hxi).symm ▸ hi)]
      simp
    · exact (measure_mono inter_subset_left).trans_lt
        ((trim_measurableSet_eq hm (hA i)).trans_lt (lt_top_iff_ne_top.2 hi))
  exact hFm.finStronglyMeasurable_of_set_sigmaFinite ⟨_, trivial, rfl⟩
    (fun x hx ↦ by simp_all [T, F, setAverage_eq, measureReal_def]) hσ

/-- The average of `f` over the fibre of each point is a relative conditional expectation of `f`
for the σ-algebra of the fibres of `cell`, if `f` has integral zero on every fibre of infinite
measure. -/
private theorem isRelativeCondExp_setAverage_fiber (hm : MeasurableSpace.comap cell ⊤ ≤ m0)
    (hzero : ∀ i, μ (cell ⁻¹' {i}) = ∞ → ∫ x in cell ⁻¹' {i}, f x ∂μ = 0) :
    IsRelativeCondExp hm μ f fun x ↦ ⨍ y in cell ⁻¹' {cell x}, f y ∂μ := by
  set F : ι → E := fun i ↦ ⨍ y in cell ⁻¹' {i}, f y ∂μ
  have hA (i : ι) : MeasurableSet[MeasurableSpace.comap cell ⊤] (cell ⁻¹' {i}) :=
    ⟨{i}, trivial, rfl⟩
  have hAU : ⋃ i, cell ⁻¹' {i} = univ := by ext; simp
  have hF (i : ι) (hi : μ (cell ⁻¹' {i}) = ∞) : F i = 0 := by
    simp [F, setAverage_eq, measureReal_def, hi]
  refine ⟨⟨_, finStronglyMeasurable_setAverage_fiber hm, .rfl⟩, fun s hs hfs hFs ↦ ?_⟩
  obtain ⟨S, -, rfl⟩ := id hs
  -- Split the integrals over `cell ⁻¹' S` along the fibres.
  have hsplit (u : α → E) (hu : IntegrableOn u (cell ⁻¹' S) μ) :
      ∫ x in cell ⁻¹' S, u x ∂μ = ∑' i, ∫ x in cell ⁻¹' S ∩ cell ⁻¹' {i}, u x ∂μ := by
    have hSU : cell ⁻¹' S = ⋃ i, cell ⁻¹' S ∩ cell ⁻¹' {i} := by
      rw [← inter_iUnion, hAU, inter_univ]
    conv_lhs => rw [hSU]
    exact integral_iUnion (fun i ↦ hm _ (hs.inter (hA i)))
      (fun i j hij ↦ ((disjoint_singleton.2 hij).preimage cell).mono inter_subset_right
        inter_subset_right) (hSU ▸ hu)
  rw [hsplit _ hFs, hsplit f hfs]
  refine tsum_congr fun i ↦ ?_
  by_cases hiS : i ∈ S
  · rw [inter_eq_right.2 fun x hx ↦ by simp_all, setIntegral_congr_fun (hm _ (hA i))
      (fun x hx ↦ by simp_all : EqOn (fun x ↦ F (cell x)) (fun _ ↦ F i) _), setIntegral_const]
    -- The average over a fibre, times its measure, is the integral over it.
    rcases eq_or_ne (μ (cell ⁻¹' {i})) ∞ with hi | hi
    · rw [hF i hi, smul_zero, hzero i hi]
    · exact measure_smul_setAverage f hi
  · have hsub : cell ⁻¹' S ∩ cell ⁻¹' {i} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hxS, hxi⟩ ↦ hiS (mem_singleton_iff.1 hxi ▸ hxS)
    simp [hsub]

/-- **Relative conditional expectations for a countable partition.** Let the sub-σ-algebra be
generated by the countable partition of the space into the fibres of `cell`, and let `f` be
integrable on each fibre. Then `f` has a relative conditional expectation `g` exactly when `f` has
integral zero on every fibre of infinite measure, and then `g` is almost everywhere the average of
`f` over the fibre of each point. This average is zero on the fibres of infinite measure. -/
theorem isRelativeCondExp_comap_iff (hm : MeasurableSpace.comap cell ⊤ ≤ m0)
    (hf : ∀ i, IntegrableOn f (cell ⁻¹' {i}) μ) :
    IsRelativeCondExp hm μ f g ↔
      (∀ i, μ (cell ⁻¹' {i}) = ∞ → ∫ x in cell ⁻¹' {i}, f x ∂μ = 0) ∧
        g =ᵐ[μ] fun x ↦ ⨍ y in cell ⁻¹' {cell x}, f y ∂μ := by
  refine ⟨fun h ↦ ?_, fun ⟨hzero, hgF⟩ ↦
    (isRelativeCondExp_setAverage_fiber hm hzero).congr_right hgF.symm⟩
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  -- On a fibre of infinite measure `g` vanishes, so the integral of `f` over it is zero.
  have hzero (i : ι) (hi : μ (cell ⁻¹' {i}) = ∞) : ∫ x in cell ⁻¹' {i}, f x ∂μ = 0 := by
    rw [← h.setIntegral_eq_of_integrableOn ⟨{i}, trivial, rfl⟩ (hf i),
      integral_congr_ae ((hgg₀.filter_mono ae_restrict_le).trans
        (ae_eq_zero_restrict_fiber_of_measure_eq_top hm hg₀ hi)), Pi.zero_def, integral_zero]
  exact ⟨hzero, h.ae_eq (isRelativeCondExp_setAverage_fiber hm hzero)
    (sigmaIntegrable_comap_iff.2 hf)⟩

end Partition

end IsRelativeCondExp

end TauCeti
