/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.BiUnion
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Submartingales with relatively σ-integrable levels

A submartingale on a cover is a strongly adapted process `u` with values in an ordered Banach space
whose later levels are σ-integrable at every earlier level and satisfy `u i ≤ E[u j | ℱ i]` almost
everywhere for `i ≤ j`, where the right side is a relative conditional expectation
(`TauCeti.IsRelativeCondExp`). The levels need not be integrable; on an infinite measure space they
may for instance lie in `Lᵖ` for some `p > 1` only. For integrable levels on a σ-finite filtration
this is Mathlib's `MeasureTheory.Submartingale` (`TauCeti.submartingaleOnCover_iff`).

Martingales on a cover are submartingales on a cover, and so are the norms of Banach-valued
martingales on a cover over a σ-finite filtration (`TauCeti.MartingaleOnCover.norm`).

## Tests on set integrals

For a submartingale on a cover and `i ≤ j`, `∫_s u i ≤ ∫_s u j` for every `ℱ i`-measurable set `s`
on which both levels are integrable; here the values may lie in any ordered Banach space whose
positive cone is closed. For a real submartingale on a cover, also `∫⁻_s (u i)⁺ ≤ ∫⁻_s (u j)⁺` for
every `ℱ i`-measurable set `s`. On a σ-finite filtration each of these conditions characterizes the
submartingales on a cover among the strongly adapted real processes whose later levels are
σ-integrable at every earlier level, the second one when the levels are nonnegative. So for such
nonnegative processes the submartingale condition is the hypothesis on set integrals in Doob's
maximal inequalities for processes with values in `[0, ∞]`
(`TauCeti.eLpNorm_iSup_withDensity_le`).

## Main definitions

* `TauCeti.SubmartingaleOnCover u ℱ μ`: `u` is a submartingale on a cover.

## Main results

* `TauCeti.SubmartingaleOnCover.ae_le`: `u i` lies below every relative conditional expectation of
  `u j` at the level `i ≤ j`.
* `TauCeti.SubmartingaleOnCover.finStronglyMeasurable`: each level has σ-finite support in the
  σ-algebra of its time, also when the filtration is not σ-finite.
* `TauCeti.submartingaleOnCover_iff`: agreement with Mathlib's submartingales for integrable
  levels.
* `TauCeti.MartingaleOnCover.norm`: the norm of a martingale on a cover.
* `TauCeti.SubmartingaleOnCover.setIntegral_le`,
  `TauCeti.SubmartingaleOnCover.setLIntegral_ofReal_le`: set integrals, and set integrals of
  positive parts, increase in time.
* `TauCeti.SubmartingaleOnCover.tsum_setLIntegral_ofReal_le`: the submartingale inequality for
  positive parts summed over almost everywhere disjoint events, each known at its own time before
  `n`.
* `TauCeti.SubmartingaleOnCover.sum_setIntegral_le_integral`: the same for the integrals of the
  levels over finitely many events, for values in an ordered Banach space whose positive cone is
  closed, when the level at time `n` is integrable and nonnegative.
* `MeasureTheory.StronglyAdapted.submartingaleOnCover_iff_setIntegral_le`,
  `MeasureTheory.StronglyAdapted.submartingaleOnCover_iff_setLIntegral_ofReal_le`: the
  characterizations by set integrals.
* `TauCeti.SubmartingaleOnCover.sup`, `TauCeti.SubmartingaleOnCover.pos`: the supremum of two
  submartingales on a cover with values in a Banach lattice, and the positive part of one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Sections 3.1 and 3.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω E ι : Type*} [Preorder ι] {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ι m}

/-- A process is a **submartingale on a cover** if it is strongly adapted, each later level is
σ-integrable at every earlier level, and for `i ≤ j` the level `u i` lies almost everywhere below a
relative conditional expectation of `u j` with respect to `ℱ i`. The levels need not be
integrable. -/
structure SubmartingaleOnCover [LE E] (u : ι → Ω → E) (ℱ : Filtration ι m) (μ : Measure Ω) :
    Prop where
  /-- The process is strongly adapted. -/
  stronglyAdapted : StronglyAdapted ℱ u
  /-- Each later level is σ-integrable at every earlier level. -/
  sigmaIntegrable ⦃i j : ι⦄ : i ≤ j → SigmaIntegrable (ℱ i) (u j) μ
  /-- Each earlier level lies below a relative conditional expectation of every later one. -/
  exists_isRelativeCondExp_ae_ge ⦃i j : ι⦄ : i ≤ j →
    ∃ g, IsRelativeCondExp (ℱ.le i) μ (u j) g ∧ u i ≤ᵐ[μ] g

/-- A martingale on a cover is a submartingale on a cover. -/
theorem MartingaleOnCover.submartingaleOnCover [Preorder E] {f : ι → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) : SubmartingaleOnCover f ℱ μ :=
  ⟨hf.stronglyAdapted, hf.sigmaIntegrable, fun i _ hij ↦ ⟨f i, hf.isRelativeCondExp hij, .rfl⟩⟩

namespace SubmartingaleOnCover

/-- Each level of a submartingale on a cover is finitely strongly measurable for the restriction of
the measure to the σ-algebra of its time: it has σ-finite support there. The filtration need not be
σ-finite. -/
theorem finStronglyMeasurable [LE E] {u : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ) (i : ι) :
    FinStronglyMeasurable (u i) (μ.trim (ℱ.le i)) :=
  (hu.sigmaIntegrable le_rfl).finStronglyMeasurable_trim (ℱ.le i) (hu.stronglyAdapted i)

/-- A strongly adapted version of a submartingale on a cover is a submartingale on a cover. -/
theorem congr [LE E] {u v : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ)
    (hv : StronglyAdapted ℱ v) (huv : ∀ i, u i =ᵐ[μ] v i) : SubmartingaleOnCover v ℱ μ := by
  refine ⟨hv, fun _ j hij ↦ (hu.sigmaIntegrable hij).congr (huv j), fun i j hij ↦ ?_⟩
  obtain ⟨g, hg, hug⟩ := hu.exists_isRelativeCondExp_ae_ge hij
  exact ⟨g, hg.congr_left (huv j), hug.congr (huv i) .rfl⟩

/-- Restricting the measure to an event measurable at every time preserves submartingales on a
cover. For a filtration indexed by `ℕ` it suffices that the event be measurable at time zero. -/
theorem restrict [LE E] {u : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ) {s : Set Ω}
    (hs : ∀ i, MeasurableSet[ℱ i] s) : SubmartingaleOnCover u ℱ (μ.restrict s) := by
  refine ⟨hu.stronglyAdapted, fun _ _ hij ↦ (hu.sigmaIntegrable hij).restrict s, fun i j hij ↦ ?_⟩
  obtain ⟨g, hg, hug⟩ := hu.exists_isRelativeCondExp_ae_ge hij
  exact ⟨g, hg.restrict (hs i), ae_restrict_of_ae hug⟩

/-- Sampling a submartingale on a cover along a monotone time map gives a submartingale on a cover
for the sampled filtration. -/
theorem comp [LE E] {κ : Type*} [Preorder κ] {u : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ)
    {τ : κ → ι} (hτ : Monotone τ) :
    SubmartingaleOnCover (fun k ↦ u (τ k)) (ℱ.comp hτ) μ := by
  refine ⟨hu.stronglyAdapted.comp hτ,
    fun i _ hij ↦ ℱ.comp_apply hτ i ▸ hu.sigmaIntegrable (hτ hij), fun i j hij ↦ ?_⟩
  obtain ⟨g, hg, hug⟩ := hu.exists_isRelativeCondExp_ae_ge (hτ hij)
  refine ⟨g, ?_, hug⟩
  convert hg using 1
  exact ℱ.comp_apply hτ i

variable [CompleteSpace E]

/-- For `i ≤ j`, the level `u i` of a submartingale on a cover lies almost everywhere below every
relative conditional expectation of `u j` with respect to `ℱ i`. -/
theorem ae_le [LE E] {u : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ) {i j : ι} (hij : i ≤ j)
    {g : Ω → E} (hg : IsRelativeCondExp (ℱ.le i) μ (u j) g) : u i ≤ᵐ[μ] g := by
  obtain ⟨g', hg', hug'⟩ := hu.exists_isRelativeCondExp_ae_ge hij
  exact hug'.congr .rfl (hg'.ae_eq hg (hu.sigmaIntegrable hij))

/-- At two times `i ≤ j ≤ i` of a preorder the levels of a submartingale on a cover agree almost
everywhere. -/
theorem ae_eq_of_le_of_ge [PartialOrder E] {u : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ)
    {i j : ι} (hij : i ≤ j) (hji : j ≤ i) : u i =ᵐ[μ] u j := by
  have h {i j : ι} (hij : i ≤ j) (hji : j ≤ i) : u i ≤ᵐ[μ] u j :=
    hu.ae_le hij ((hu.sigmaIntegrable hij).isRelativeCondExp_self
      (hu.stronglyAdapted.stronglyMeasurable_le hji).aestronglyMeasurable)
  exact (h hij hji).antisymm (h hji hij)

/-- Sums of submartingales on a cover are submartingales on a cover. -/
theorem add [Preorder E] [AddLeftMono E] {u v : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ)
    (hv : SubmartingaleOnCover v ℱ μ) : SubmartingaleOnCover (u + v) ℱ μ := by
  refine ⟨hu.stronglyAdapted.add hv.stronglyAdapted,
    fun _ _ hij ↦ (hu.sigmaIntegrable hij).add (hv.sigmaIntegrable hij), fun i j hij ↦ ?_⟩
  obtain ⟨g, hg, hug⟩ := hu.exists_isRelativeCondExp_ae_ge hij
  obtain ⟨k, hk, hvk⟩ := hv.exists_isRelativeCondExp_ae_ge hij
  exact ⟨g + k, hg.add hk (hu.sigmaIntegrable hij) (hv.sigmaIntegrable hij), hug.add_le_add hvk⟩

/-- For `i ≤ j`, the integral of a submartingale on a cover over an `ℱ i`-measurable set on which
both levels are integrable does not decrease from time `i` to time `j`. The converse for real
processes on a σ-finite filtration is
`MeasureTheory.StronglyAdapted.submartingaleOnCover_iff_setIntegral_le`. -/
theorem setIntegral_le [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [ClosedIciTopology E] {u : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ) {i j : ι} (hij : i ≤ j)
    {s : Set Ω} (hs : MeasurableSet[ℱ i] s) (hi : IntegrableOn (u i) s μ)
    (hj : IntegrableOn (u j) s μ) : ∫ ω in s, u i ω ∂μ ≤ ∫ ω in s, u j ω ∂μ := by
  obtain ⟨g, hg, hug⟩ := hu.exists_isRelativeCondExp_ae_ge hij
  rw [← hg.setIntegral_eq_of_integrableOn hs hj]
  exact setIntegral_mono_ae hi (hg.integrableOn hs hj) hug

/-- **Submartingale inequality on finitely many disjoint adapted events.** Let `u` be a
submartingale on a cover with values in an ordered Banach space whose positive cone is closed, and
let the level `u n` be integrable and almost everywhere nonnegative. If the events `C k`, `k ∈ s`,
are pairwise almost everywhere disjoint and each `C k` is known at a time `τ k ≤ n`, then
`∑_{k ∈ s} ∫_{C k} u (τ k) ≤ ∫ u n`. The earlier levels need not be integrable: an integral over an
event on which `u (τ k)` is not integrable is zero by convention. -/
theorem sum_setIntegral_le_integral [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [ClosedIciTopology E] {κ : Type*} {u : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ) {n : ι}
    (hn : Integrable (u n) μ) (h0 : 0 ≤ᵐ[μ] u n) (s : Finset κ) (τ : κ → ι)
    (hτ : ∀ k ∈ s, τ k ≤ n) {C : κ → Set Ω} (hC : ∀ k ∈ s, MeasurableSet[ℱ (τ k)] (C k))
    (hdisj : (s : Set κ).Pairwise (Function.onFun (AEDisjoint μ) C)) :
    ∑ k ∈ s, ∫ ω in C k, u (τ k) ω ∂μ ≤ ∫ ω, u n ω ∂μ := by
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans <| hn.sum_setIntegral_le_integral h0 s
    (fun k hk ↦ (ℱ.le _ _ (hC k hk)).nullMeasurableSet) hdisj
  by_cases hi : IntegrableOn (u (τ k)) (C k) μ
  · exact hu.setIntegral_le (hτ k hk) (hC k hk) hi hn.integrableOn
  · rw [integral_undef hi]
    exact integral_nonneg_of_ae (ae_restrict_of_ae h0)

/-- On a σ-finite filtration, the pointwise supremum of two submartingales on a cover with values in
a Banach lattice is a submartingale on a cover. -/
protected theorem sup [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [SigmaFiniteFiltration μ ℱ] {u v : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ)
    (hv : SubmartingaleOnCover v ℱ μ) : SubmartingaleOnCover (u ⊔ v) ℱ μ := by
  have hσ ⦃i j : ι⦄ (hij : i ≤ j) : SigmaIntegrable (ℱ i) (u j ⊔ v j) μ := by
    obtain ⟨C, hC, -, hCU, hint⟩ :=
      (hu.sigmaIntegrable hij).exists_pairwise_disjoint_integrableOn (hv.sigmaIntegrable hij)
    exact sigmaIntegrable_def.2 ⟨C, hC, hCU, fun n ↦ (hint n).1.sup (hint n).2⟩
  refine ⟨fun i ↦ continuous_sup.comp_stronglyMeasurable
    ((hu.stronglyAdapted i).prodMk (hv.stronglyAdapted i)), hσ, fun i j hij ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hσ hij).exists_isRelativeCondExp (ℱ.le i)
  obtain ⟨g, hg, hug⟩ := hu.exists_isRelativeCondExp_ae_ge hij
  obtain ⟨h, hh, hvh⟩ := hv.exists_isRelativeCondExp_ae_ge hij
  exact ⟨k, hk, (hug.trans (hg.ae_le hk (hu.sigmaIntegrable hij) (hσ hij)
    (ae_of_all _ fun _ ↦ le_sup_left))).sup_le (hvh.trans (hh.ae_le hk (hv.sigmaIntegrable hij)
      (hσ hij) (ae_of_all _ fun _ ↦ le_sup_right)))⟩

/-- On a σ-finite filtration, the positive part of a submartingale on a cover with values in a
Banach lattice is a submartingale on a cover. The filtration must be σ-finite: if an integrable real
`f` that is not almost everywhere zero has integral zero on a space of infinite measure, then `0, f`
is a martingale on a cover for the trivial σ-algebra followed by the full one, but `f⁺` has no
relative conditional expectation for the trivial σ-algebra. -/
protected theorem pos [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [SigmaFiniteFiltration μ ℱ] {u : ι → Ω → E} (hu : SubmartingaleOnCover u ℱ μ) :
    SubmartingaleOnCover (u⁺) ℱ μ :=
  hu.sup (martingaleOnCover_zero E ℱ μ).submartingaleOnCover

end SubmartingaleOnCover

section Integrable

variable [CompleteSpace E]

/-- Mathlib's submartingales on σ-finite filtrations are submartingales on a cover. -/
theorem _root_.MeasureTheory.Submartingale.submartingaleOnCover [LE E]
    [SigmaFiniteFiltration μ ℱ] {u : ι → Ω → E} (hu : Submartingale u ℱ μ) :
    SubmartingaleOnCover u ℱ μ :=
  ⟨hu.stronglyAdapted, fun _ j _ ↦ (hu.integrable j).sigmaIntegrable,
    fun _ j hij ↦ ⟨_, (hu.integrable j).isRelativeCondExp_condExp, hu.ae_le_condExp hij⟩⟩

/-- For integrable levels on a σ-finite filtration, the submartingales on a cover are Mathlib's
submartingales. -/
theorem submartingaleOnCover_iff [LE E] [SigmaFiniteFiltration μ ℱ] {u : ι → Ω → E}
    (hu : ∀ i, Integrable (u i) μ) : SubmartingaleOnCover u ℱ μ ↔ Submartingale u ℱ μ :=
  ⟨fun h ↦ ⟨h.stronglyAdapted, fun {_ j} hij ↦ h.ae_le hij (hu j).isRelativeCondExp_condExp, hu⟩,
    Submartingale.submartingaleOnCover⟩

/-- On a σ-finite filtration, the norm of a Banach-valued martingale on a cover is a submartingale
on a cover. -/
theorem MartingaleOnCover.norm [SigmaFiniteFiltration μ ℱ] {f : ι → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) : SubmartingaleOnCover (fun i ω ↦ ‖f i ω‖) ℱ μ := by
  refine ⟨hf.stronglyAdapted.norm, fun _ _ hij ↦ (hf.sigmaIntegrable hij).norm,
    fun i j hij ↦ ?_⟩
  obtain ⟨k, hk⟩ := SigmaIntegrable.exists_isRelativeCondExp (E := ℝ) (ℱ.le i)
    (hf.sigmaIntegrable hij).norm
  exact ⟨k, hk, (hf.isRelativeCondExp hij).ae_norm_le hk (hf.sigmaIntegrable hij)⟩

end Integrable

/-! ### Set integrals of real submartingales -/

section Real

variable {u : ι → Ω → ℝ}

namespace SubmartingaleOnCover

/-- The positive part of each level of a real submartingale on a cover is finitely strongly
measurable for the restriction of the measure to the σ-algebra of its time. -/
theorem finStronglyMeasurable_ofReal (hu : SubmartingaleOnCover u ℱ μ) (i : ι) :
    FinStronglyMeasurable (fun ω ↦ ENNReal.ofReal (u i ω)) (μ.trim (ℱ.le i)) :=
  ENNReal.continuous_ofReal.comp_finStronglyMeasurable (hu.finStronglyMeasurable i)
    ENNReal.ofReal_zero

/-- **Positive parts in set integrals.** For `i ≤ j`, the nonnegative integral of the positive part
of a real submartingale on a cover over an `ℱ i`-measurable set does not decrease from time `i` to
time `j`. Neither the levels nor their positive parts need be integrable on the set. -/
theorem setLIntegral_ofReal_le (hu : SubmartingaleOnCover u ℱ μ) {i j : ι} (hij : i ≤ j)
    {s : Set Ω} (hs : MeasurableSet[ℱ i] s) :
    ∫⁻ ω in s, ENNReal.ofReal (u i ω) ∂μ ≤ ∫⁻ ω in s, ENNReal.ofReal (u j ω) ∂μ := by
  obtain ⟨C, hC, hCd, hCU, hint⟩ :=
    (hu.sigmaIntegrable (le_refl i)).exists_pairwise_disjoint_integrableOn (hu.sigmaIntegrable hij)
  -- Only the set `P` where `u i` is positive contributes on the left; it is `ℱ i`-measurable.
  set P : Set Ω := {ω | 0 < u i ω}
  have hpos : ∀ ω ∈ P, 0 < u i ω := fun _ h ↦ h
  have hP : MeasurableSet[ℱ i] P :=
    measurableSet_lt measurable_const (hu.stronglyAdapted i).measurable
  have hsupp : (fun ω ↦ ENNReal.ofReal (u i ω)).support ⊆ P := fun ω hω ↦ by simpa [P] using hω
  have hm (n : ℕ) : MeasurableSet[ℱ i] (P ∩ s ∩ C n) := (hP.inter hs).inter (hC n)
  have hsplit (F : Ω → ℝ≥0∞) :
      ∫⁻ ω in P ∩ s, F ω ∂μ = ∑' n, ∫⁻ ω in P ∩ s ∩ C n, F ω ∂μ := by
    rw [← lintegral_iUnion (fun n ↦ ℱ.le i _ (hm n))
      (pairwise_disjoint_mono hCd fun _ ↦ inter_subset_right), ← inter_iUnion, hCU, inter_univ]
  have hpiece (n : ℕ) : ∫⁻ ω in P ∩ s ∩ C n, ENNReal.ofReal (u i ω) ∂μ ≤
      ∫⁻ ω in P ∩ s ∩ C n, ENNReal.ofReal (u j ω) ∂μ := by
    have hi := (hint n).1.mono_set (inter_subset_right (s := P ∩ s))
    have hj := (hint n).2.mono_set (inter_subset_right (s := P ∩ s))
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem (ℱ.le i _ (hm n))
      fun ω hω ↦ (hpos ω hω.1.1).le)]
    exact (ENNReal.ofReal_le_ofReal (hu.setIntegral_le hij (hm n) hi hj)).trans
      TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
  calc ∫⁻ ω in s, ENNReal.ofReal (u i ω) ∂μ
      = ∫⁻ ω in P ∩ s, ENNReal.ofReal (u i ω) ∂μ := by
        rw [← setLIntegral_eq_of_support_subset hsupp, Measure.restrict_restrict (ℱ.le i _ hP)]
    _ ≤ ∫⁻ ω in P ∩ s, ENNReal.ofReal (u j ω) ∂μ := by
        rw [hsplit, hsplit]
        exact tsum_le_tsum hpiece
    _ ≤ ∫⁻ ω in s, ENNReal.ofReal (u j ω) ∂μ := lintegral_mono_set inter_subset_right

/-- **Submartingale inequality on disjoint adapted events**, for positive parts:
if `u` is a real submartingale on a cover, the events `C k` are pairwise almost everywhere disjoint
and each `C k` is known at a time `τ k ≤ n`, then `∑ₖ ∫⁻_{C k} (u (τ k))⁺ ≤ ∫⁻ (u n)⁺`. The family
of events need not be countable, the levels need not be integrable, and neither the measure nor the
filtration needs to be σ-finite. -/
theorem tsum_setLIntegral_ofReal_le {κ : Type*} (hu : SubmartingaleOnCover u ℱ μ) {n : ι}
    (τ : κ → ι) (hτ : ∀ k, τ k ≤ n) {C : κ → Set Ω}
    (hC : ∀ k, MeasurableSet[ℱ (τ k)] (C k))
    (hdisj : Pairwise (Function.onFun (AEDisjoint μ) C)) :
    ∑' k, ∫⁻ ω in C k, ENNReal.ofReal (u (τ k) ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (u n ω) ∂μ :=
  calc ∑' k, ∫⁻ ω in C k, ENNReal.ofReal (u (τ k) ω) ∂μ
      ≤ ∑' k, ∫⁻ ω in C k, ENNReal.ofReal (u n ω) ∂μ :=
        tsum_le_tsum fun k ↦ hu.setLIntegral_ofReal_le (hτ k) (hC k)
    _ ≤ ∫⁻ ω in ⋃ k, C k, ENNReal.ofReal (u n ω) ∂μ := tsum_setLIntegral_le_setLIntegral_iUnion₀
        (fun k ↦ (ℱ.le _ _ (hC k)).nullMeasurableSet) hdisj _
    _ ≤ ∫⁻ ω, ENNReal.ofReal (u n ω) ∂μ := setLIntegral_le_lintegral _ _

/-- **Norms of a submartingale in set integrals.** For `i ≤ j`, the nonnegative integral of the norm
of a real submartingale on a cover over an `ℱ i`-measurable set does not decrease from time `i` to
time `j`, provided that `u i` is nonnegative almost everywhere on the set when `i < j`. -/
theorem setLIntegral_eNorm_le (hu : SubmartingaleOnCover u ℱ μ) {i j : ι} (hij : i ≤ j)
    {s : Set Ω} (h0 : i < j → 0 ≤ᵐ[μ.restrict s] u i) (hs : MeasurableSet[ℱ i] s) :
    ∫⁻ ω in s, ‖u i ω‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖u j ω‖ₑ ∂μ := by
  by_cases hji : j ≤ i
  · exact (lintegral_congr_ae
      ((hu.ae_eq_of_le_of_ge hij hji).restrict.fun_comp fun x ↦ ‖x‖ₑ)).le
  · rw [lintegral_eNorm_of_ae_nonneg (h0 (lt_of_le_not_ge hij hji))]
    exact (hu.setLIntegral_ofReal_le hij hs).trans (lintegral_ofReal_le_lintegral_eNorm (u j))

end SubmartingaleOnCover

variable [SigmaFiniteFiltration μ ℱ]

/-- **Characterization by set integrals.** On a σ-finite filtration, a strongly adapted real process
whose later levels are σ-integrable at every earlier level is a submartingale on a cover if and only
if, for `i ≤ j`, `∫_s u i ≤ ∫_s u j` for every `ℱ i`-measurable set `s` on which both levels are
integrable. -/
theorem _root_.MeasureTheory.StronglyAdapted.submartingaleOnCover_iff_setIntegral_le
    (hu : StronglyAdapted ℱ u) (hσ : ∀ i j, i ≤ j → SigmaIntegrable (ℱ i) (u j) μ) :
    SubmartingaleOnCover u ℱ μ ↔ ∀ i j, i ≤ j → ∀ s, MeasurableSet[ℱ i] s →
      IntegrableOn (u i) s μ → IntegrableOn (u j) s μ →
        ∫ ω in s, u i ω ∂μ ≤ ∫ ω in s, u j ω ∂μ := by
  refine ⟨fun h _ _ hij _ hs ↦ h.setIntegral_le hij hs, fun h ↦ ⟨hu, hσ, fun i j hij ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := (hσ i j hij).exists_isRelativeCondExp (ℱ.le i)
  obtain ⟨C, hC, -, hCU, hint⟩ :=
    (hσ i i le_rfl).exists_pairwise_disjoint_integrableOn (hσ i j hij)
  refine ⟨g, hg, ae_le_of_forall_subset_setIntegral_le (ℱ.le i) (hu i).aestronglyMeasurable
    hg.aestronglyMeasurable hC hCU (fun n ↦ (hint n).1)
    (fun n ↦ hg.integrableOn (hC n) (hint n).2) fun n s hs hsC ↦ ?_⟩
  rw [hg.setIntegral_eq_of_integrableOn hs ((hint n).2.mono_set hsC)]
  exact h i j hij s hs ((hint n).1.mono_set hsC) ((hint n).2.mono_set hsC)

/-- **Nonnegative submartingales as dominated processes.** On a σ-finite filtration, let `u` be a
strongly adapted, almost everywhere nonnegative real process whose later levels are σ-integrable at
every earlier level. Then `u` is a submartingale on a cover if and only if, for `i ≤ j`,
`∫⁻_s u i ≤ ∫⁻_s u j` for every `ℱ i`-measurable set `s`. -/
theorem _root_.MeasureTheory.StronglyAdapted.submartingaleOnCover_iff_setLIntegral_ofReal_le
    (hu : StronglyAdapted ℱ u) (hσ : ∀ i j, i ≤ j → SigmaIntegrable (ℱ i) (u j) μ)
    (h0 : ∀ i, 0 ≤ᵐ[μ] u i) :
    SubmartingaleOnCover u ℱ μ ↔ ∀ i j, i ≤ j → ∀ s, MeasurableSet[ℱ i] s →
      ∫⁻ ω in s, ENNReal.ofReal (u i ω) ∂μ ≤ ∫⁻ ω in s, ENNReal.ofReal (u j ω) ∂μ := by
  refine ⟨fun h _ _ hij _ hs ↦ h.setLIntegral_ofReal_le hij hs, fun h ↦
    (hu.submartingaleOnCover_iff_setIntegral_le hσ).2 fun i j hij s hs hi hj ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (ae_restrict_of_ae (h0 j))),
    ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_ae (h0 i)),
    ofReal_integral_eq_lintegral_ofReal hj (ae_restrict_of_ae (h0 j))]
  exact h i j hij s hs

end Real

end TauCeti
