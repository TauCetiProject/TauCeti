/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Pseudo.Prod
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Compact

/-!
# Bubbling sets on countable unions of windows

Compactness theorems for pseudoholomorphic curves and Floer solutions are first proved on a
single window: a sequence of solutions with uniformly bounded energy has a subsequence that
converges locally uniformly off a finite set `Z` of *bubbling points*, at each of which a fixed
quantum `δ > 0` of energy concentrates. This file assembles such statements over a countable
family of open windows `Uᵢ` into one statement on their union, which is how compactness on a
noncompact domain, such as a surface with cylindrical ends, follows from compactness on compact
pieces of it.

Let `Fₙ : X → α` be a sequence of maps and `μₙ` a sequence of measures on `X` (the energy
measures of the maps) with `μₙ (⋃ᵢ Uᵢ) ≤ E < ∞`. Suppose that for every window `Uᵢ`, every
subsequence of `Fₙ` has a further subsequence and a set `Zᵢ` such that

* at every point `z ∈ Zᵢ` the energy `δ` concentrates: every neighbourhood `N` of `z` eventually
  has `μ N ≥ δ` along the subsequence;
* the subsequence converges locally uniformly on `Uᵢ \ Zᵢ`.

Then a single subsequence of `Fₙ` converges locally uniformly on `(⋃ᵢ Uᵢ) \ Z` for a finite set
`Z` with `#Z * δ ≤ E`, and the energy `δ` concentrates at every point of `Z`
(`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion`). If moreover functions
`Gₙ`, such as the energy densities of the maps, are eventually bounded above near every point of
`Uᵢ \ Zᵢ` along the subsequences of the windows, then they are eventually bounded above near
every point of `(⋃ᵢ Uᵢ) \ Z` along the single subsequence
(`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le`).

For energy densities `gₙ ≥ 0` on `S = ⋃ᵢ Uᵢ` with `∫_S gₙ ≤ E`, the measures are those of density
`gₙ` on `S`, and energy concentrates at `z` when every ball about `z` eventually carries
`∫ g ≥ δ` within the window
(`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_setIntegral_le`). For maps
`uₙ` into a compact space `M`, such as a closed manifold, read through a continuous injection
`e : M → α`, the limit is read back in `M`
(`TauCeti.exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le`).

The subsequence is the diagonal of the subsequences chosen successively on the windows. Energy
concentration and locally uniform convergence along a filter pass to finer filters, so the diagonal
has the properties of every window (`TauCeti.extraction_forall_of_antitone`). The bubbling
set `Z` is the union of the bubbling sets of the windows. Distinct bubbling points have disjoint
neighbourhoods, each of which eventually carries energy at least `δ`, so every finite subset of
`Z` has at most `E / δ` points (`TauCeti.card_mul_le_of_forall_eventually_le_measure`). Hence `Z`
is finite with `#Z * δ ≤ E` (`Set.finite_of_forall_finset_card_mul_le`), even though the sets
`Zᵢ` are not assumed to be finite. The limits on the windows glue to a limit on `(⋃ᵢ Uᵢ) \ Z`
(`TauCeti.exists_tendstoLocallyUniformlyOn_iUnion_sdiff`). The uniform quantum `δ` is essential:
the thresholds of infinitely many windows need not be bounded below otherwise.

Without a uniform quantum, on open windows `Oⱼ` exhausting a set `Ω`, with finite bubbling sets
`Zⱼ` and thresholds `δⱼ > 0` depending on the window, the points of `Ω` lying in no regular part
`Oⱼ \ Zⱼ` still form a set meeting every compact subset of `Ω` in finitely many points, each
carrying a positive amount of energy, and bounds on the compact subsets of the regular parts give
bounds on the compact subsets of their union
(`TauCeti.exists_bubblingSet_of_forall_window`).

On the cylinder `ℝ × ℝ / ℤ (0, 1)`, written as maps on `ℝ × ℝ` of period one in the second
variable, the energy over the whole plane is infinite, but the energy over the strip
`ℝ × [0, 1)` is finite. Take as windows the open unit discs about the integer points `(m, n)`,
which cover the plane. If on each window every subsequence has a further subsequence converging
off a finite set at whose points the energy `δ` concentrates, with some functions `gₖ` bounded on
the compact subsets of the regular part, then a single subsequence converges off the translates
`Z + (0, n)` of a finite set `Z` in the strip, with `#Z * δ ≤ 2E`, and the `gₖ` are bounded on
every compact set disjoint from these translates
(`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic`). Here concentration is
periodic in the second variable, so the bubbling points are determined by those in the strip.
The factor `2` comes from counting the concentration points in the strip against the energy of
the two adjacent periods about them
(`TauCeti.card_mul_le_two_mul_of_forall_eventually_le_setIntegral_ball_of_periodic`).

These translates lie in a band `|s| ≤ a` (`TauCeti.exists_forall_lt_abs_fst_notMem`), so two
limits of the same maps off them agree on the vertical lines far out along either end
(`TauCeti.eventually_forall_eq_of_forall_fract_snd_notMem`); a loop pinned by every limit of maps
far out along an end is therefore the end loop of their limit off these translates
(`TauCeti.eq_of_forall_fract_snd_notMem_tendsto` and
`TauCeti.eq_comp_neg_of_forall_fract_snd_notMem_tendsto`). Their complement
`{y | (y.1, fract y.2) ∉ Z}` is open (`TauCeti.isOpen_setOf_fract_snd_notMem`) and codiscrete
(`TauCeti.setOf_fract_snd_notMem_mem_codiscrete`). If the
densities `fₖ` converge locally uniformly on this complement to a function `f` of period one,
then no energy is created in the limit: `f` is integrable over the strip, and along a subsequence
every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the integrals of `fₖ` over small discs
about `z` minus the integral of `f` over the punctured disc, with `∫_{ℝ × [0, 1)} f + ∑ m z ≤ E`
(`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic`).
This is the energy accounting of
`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration`
on the open band `ℝ × (a, a + 1)`, for an `a ∈ (-1, 0)` such that no point of `Z` has second
coordinate `a + 1`: it contains exactly one translate of each point of `Z`, and carries the
integrals of the strip.

## Main results

* `TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion`: convergence off finitely
  many bubbling points on a countable union of windows.
* `TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le`: the same, with local
  bounds off the bubbling points.
* `TauCeti.exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le`:
  the same for energy densities, with the limit read back in a compact space.
* `TauCeti.exists_bubblingSet_of_forall_window`: the bubbling set of an exhaustion by windows with
  thresholds depending on the window.
* `TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic`: convergence off
  finitely many bubbling points on the cylinder, from windows about the integer points.
* `TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic`:
  the energy of the limit and of the bubbling points on the cylinder.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6,
  on bubbling off finitely many points and the exhaustion of a noncompact domain by compact sets.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- **The bubbling set of an exhaustion by windows.** Let open windows `Oⱼ`, directed under
inclusion, cover `Ω`, and let `Zⱼ` be finite sets. Let the densities `fᵢ` be nonnegative and
integrable on measurable sets `Uᵢ`, each window eventually lying in `Uᵢ` along `l`. Suppose that
along `l`, every ball about a point of `Zⱼ` eventually carries `∫ fᵢ ≥ δⱼ > 0` within `Oⱼ`, and the
functions `gᵢ` are eventually bounded above on every compact subset of `Oⱼ \ Zⱼ`. Then the set
`Z ⊆ Ω` of points lying in no regular part `Oⱼ \ Zⱼ` meets every compact subset of `Ω` in a finite
set, every ball about a point of `Z` eventually carries `∫ fᵢ ≥ δ` within `Uᵢ` for some `δ > 0`, and
the `gᵢ` are eventually bounded above on every compact subset of `Ω \ Z = ⋃ⱼ (Oⱼ \ Zⱼ)`. -/
theorem exists_bubblingSet_of_forall_window {X κ ι β : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [Preorder β] [IsDirected β (· ≤ ·)] [Nonempty β] {Ω : Set X} {O : κ → Set X}
    (hO : ∀ j, IsOpen (O j)) (hOd : Directed (· ⊆ ·) O) (hOΩ : ⋃ j, O j = Ω)
    {Zw : κ → Finset X} {l : Filter ι} {U : ι → Set X} {f : ι → X → ℝ} {g : ι → X → β}
    {δ : κ → ℝ} (hU : ∀ i, MeasurableSet (U i)) (hint : ∀ i, IntegrableOn (f i) (U i) μ)
    (hf0 : ∀ i, ∀ y ∈ U i, 0 ≤ f i y) (hOU : ∀ j, ∀ᶠ i in l, O j ⊆ U i) (hδ : ∀ j, 0 < δ j)
    (hconc : ∀ j, ∀ z ∈ Zw j, ∀ ε > 0, ∀ᶠ i in l, δ j ≤ ∫ y in Metric.ball z ε ∩ O j, f i y ∂μ)
    (hbd : ∀ j C, IsCompact C → C ⊆ O j \ ↑(Zw j) → ∃ A, ∀ᶠ i in l, ∀ y ∈ C, g i y ≤ A) :
    ∃ Z ⊆ Ω, Ω \ Z = ⋃ j, O j \ ↑(Zw j) ∧ (∀ C, IsCompact C → C ⊆ Ω → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ i in l, δ ≤ ∫ y in Metric.ball z ε ∩ U i, f i y ∂μ) ∧
      ∀ C, IsCompact C → C ⊆ Ω \ Z → ∃ A, ∀ᶠ i in l, ∀ y ∈ C, g i y ≤ A := by
  have hΩZ : Ω \ (Ω \ ⋃ j, O j \ ↑(Zw j)) = ⋃ j, O j \ ↑(Zw j) :=
    sdiff_sdiff_cancel_left (iUnion_subset fun j ↦ sdiff_subset.trans (hOΩ ▸ subset_iUnion O j))
  refine ⟨_, sdiff_subset, hΩZ, fun C hC hCΩ ↦ ?_, fun z hz ↦ ?_, fun C hC hCZ ↦ ?_⟩
  · -- A compact set lies in some window `O m`, so it only meets the bubbling points of `O m`.
    cases isEmpty_or_nonempty κ
    · exact finite_empty.subset fun y hy ↦ by simpa [← hOΩ] using hCΩ hy.2
    obtain ⟨m, hm⟩ := hC.elim_directed_cover O hO (hOΩ ▸ hCΩ) hOd
    exact (Zw m).finite_toSet.subset fun y hy ↦
      by_contra fun hyZ ↦ hy.1.2 (mem_iUnion.2 ⟨m, hm hy.2, hyZ⟩)
  · -- Energy concentrates at `z` on a window containing it, which eventually lies in `U i`.
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hOΩ.symm ▸ hz.1 : z ∈ ⋃ j, O j)
    have hzZ : z ∈ Zw j := by_contra fun h ↦ hz.2 (mem_iUnion.2 ⟨j, hj, h⟩)
    refine ⟨δ j, hδ j, fun ε hε ↦ ?_⟩
    filter_upwards [hconc j z hzZ ε hε, hOU j] with i hi hOU
    exact hi.trans (setIntegral_mono_set ((hint i).mono_set inter_subset_right)
      (ae_restrict_of_forall_mem (measurableSet_ball.inter (hU i)) fun y hy ↦
        hf0 i y hy.2)
      (inter_subset_inter_right _ hOU).eventuallySubset)
  · -- Bounds on compact neighbourhoods of the points of `C`, from their windows, cover `C`.
    refine hC.exists_eventually_forall_le_of_forall fun y hy ↦ ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hΩZ ▸ hCZ hy)
    obtain ⟨s, hs, hsG, hsc⟩ :=
      local_compact_nhds (((hO j).sdiff (Zw j).finite_toSet.isClosed).mem_nhds hj)
    exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, hbd j s hsc hsG⟩

section Windows

variable {X α : Type*} [TopologicalSpace X] [UniformSpace α] [MeasurableSpace X]

/-- **Convergence off finitely many bubbling points on a countable union of windows, with local
bounds.** Let `Uᵢ` be countably many open sets, `Fₙ : X → α` maps, `Gₙ : X → ℝ` functions (the
energy densities of the maps) and `μₙ` measures on `X` with `μₙ (⋃ᵢ Uᵢ) ≤ E < ∞`, and let `δ > 0`.
Suppose that for every window `Uᵢ` and every subsequence `ψ`, there are a further subsequence
`ψ ∘ φ`, a set `Zᵢ` and a map `vᵢ` such that every neighbourhood of a point of `Zᵢ` eventually
carries `μ`-energy at least `δ` along `ψ ∘ φ`, the functions `G ∘ ψ ∘ φ` are eventually bounded
above near every point of `Uᵢ \ Zᵢ`, and `F ∘ ψ ∘ φ → vᵢ` locally uniformly on `Uᵢ \ Zᵢ`. Then
there are a subsequence `φ`, a finite set `Z ⊆ ⋃ᵢ Uᵢ` with `#Z * δ ≤ E` and a map `v` such that
every neighbourhood of a point of `Z` eventually carries energy at least `δ` along `φ`, the
functions `G ∘ φ` are eventually bounded above near every point of `(⋃ᵢ Uᵢ) \ Z`, and
`F ∘ φ → v` locally uniformly on `(⋃ᵢ Uᵢ) \ Z`. -/
theorem exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le [T2Space X]
    [OpensMeasurableSpace X] [T2Space α] {ι : Type*} [Countable ι] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) {F : ℕ → X → α} {G : ℕ → X → ℝ} {μ : ℕ → Measure X}
    {δ E : ℝ≥0∞} (hδ : δ ≠ 0) (hE : E ≠ ∞) (hμ : ∀ n, μ n (⋃ i, U i) ≤ E)
    (h : ∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set X,
      (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, δ ≤ μ (ψ (φ n)) N) ∧
      (∀ y ∈ U i \ Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, G (ψ (φ n)) x ≤ A) ∧
      ∃ v : X → α, TendstoLocallyUniformlyOn (fun n ↦ F (ψ (φ n))) v atTop (U i \ Z)) :
    ∃ (φ : ℕ → ℕ) (Z : Finset X) (v : X → α), StrictMono φ ∧ ↑Z ⊆ ⋃ i, U i ∧
      Z.card * δ ≤ E ∧ (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, δ ≤ μ (φ n) N) ∧
      (∀ y ∈ (⋃ i, U i) \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, G (φ n) x ≤ A) ∧
      TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) v atTop ((⋃ i, U i) \ ↑Z) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨id, ∅, F 0, strictMono_id, by simp, by simp, by simp, fun _ hy ↦ by simp at hy,
      fun _ _ _ hx ↦ by simp at hx⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  -- The property of the filter of a subsequence on the window `U (e m)`; it passes to finer
  -- filters.
  let P : ℕ → Filter ℕ → Prop := fun m l ↦ ∃ Z : Set X,
    (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in l, δ ≤ μ n N) ∧
    (∀ y ∈ U (e m) \ Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in l, ∀ x ∈ N, G n x ≤ A) ∧
    ∃ v : X → α, TendstoLocallyUniformlyOn F v l (U (e m) \ Z)
  obtain ⟨D, hD, hDP⟩ := extraction_forall_of_antitone (P := P)
    (fun _ _ _ hl hP ↦ by
      obtain ⟨Z, hconc, hbd, v, hv⟩ := hP
      exact ⟨Z, fun z hz N hN ↦ (hconc z hz N hN).filter_mono hl,
        fun y hy ↦ (hbd y hy).imp fun _ ⟨hN, A, hA⟩ ↦ ⟨hN, A, hA.filter_mono hl⟩, v,
        hv.comp_tendsto (tendsto_id'.2 hl)⟩) fun m ψ hψ ↦ by
    obtain ⟨φ, hφ, Z, hconc, hbd, v, hv⟩ := h (e m) hψ
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ eventually_map.2 (hconc z hz N hN),
      fun y hy ↦ (hbd y hy).imp fun _ ⟨hN, A, hA⟩ ↦ ⟨hN, A, eventually_map.2 hA⟩, v,
      tendstoLocallyUniformlyOn_map_iff.2 hv⟩
  -- Along the diagonal, energy concentrates at the bubbling points of every window, the
  -- functions `G` are bounded near the other points of every window, and the diagonal converges
  -- on every window off its bubbling points.
  choose Zw hconcD hbdD vw hvD using hDP
  -- The bubbling set is the union of the bubbling sets of the windows, inside the windows.
  set Z : Set X := ⋃ m, Zw m ∩ U (e m)
  have hZW : Z ⊆ ⋃ i, U i :=
    iUnion_subset fun m ↦ inter_subset_right.trans (subset_iUnion U (e m))
  have hZconc (z : X) (hz : z ∈ Z) (N : Set X) (hN : N ∈ 𝓝 z) : ∀ᶠ n in atTop, δ ≤ μ (D n) N := by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hz
    exact eventually_map.1 (hconcD m z hm.1 N hN)
  -- Every finite subset of `Z` has at most `E / δ` points, so `Z` is finite.
  have hcard (T : Finset X) (hT : ↑T ⊆ Z) : T.card * δ ≤ E :=
    card_mul_le_of_forall_eventually_le_measure (l := atTop) (isOpen_iUnion hU)
      (fun n ↦ hμ (D n)) (hT.trans hZW) fun z hz ↦ hZconc z (hT hz)
  have hZf : Z.Finite := Set.finite_of_forall_finset_card_mul_le hδ hE hcard
  obtain ⟨v, hv⟩ := exists_tendstoLocallyUniformlyOn_iUnion_sdiff (fun m ↦ hU (e m))
    hZf.toFinset.finite_toSet.isClosed
    (fun m x hx ↦ by rw [hZf.coe_toFinset]; exact mem_iUnion_of_mem m hx)
    fun m ↦ tendstoLocallyUniformlyOn_map_iff.1 (hvD m)
  rw [he.iUnion_comp U] at hv
  refine ⟨D, hZf.toFinset, v, hD, by simpa using hZW, hcard _ (by simp),
    fun z hz N hN ↦ hZconc z (by simpa using hz) N hN, fun y hy ↦ ?_, hv⟩
  -- A point off `Z` lies in a window off its bubbling set, where the bound holds.
  rw [hZf.coe_toFinset] at hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy.1
  obtain ⟨m, rfl⟩ := he i
  obtain ⟨N, hN, A, hA⟩ := hbdD m y ⟨hi, fun hyZ ↦ hy.2 (mem_iUnion.2 ⟨m, hyZ, hi⟩)⟩
  exact ⟨N, hN, A, eventually_map.1 hA⟩

/-- **Convergence off finitely many bubbling points on a countable union of windows.** Let
`Uᵢ` be countably many open sets, `Fₙ : X → α` maps and `μₙ` measures on `X` with
`μₙ (⋃ᵢ Uᵢ) ≤ E < ∞`, and let `δ > 0`. Suppose that for every window `Uᵢ` and every subsequence
`ψ`, there are a further subsequence `ψ ∘ φ`, a set `Zᵢ` and a map `vᵢ` such that every
neighbourhood of a point of `Zᵢ` eventually carries `μ`-energy at least `δ` along `ψ ∘ φ`, and
`F ∘ ψ ∘ φ → vᵢ` locally uniformly on `Uᵢ \ Zᵢ`. Then there are a subsequence `φ`, a finite set
`Z ⊆ ⋃ᵢ Uᵢ` with `#Z * δ ≤ E` and a map `v` such that every neighbourhood of a point of `Z`
eventually carries energy at least `δ` along `φ`, and `F ∘ φ → v` locally uniformly on
`(⋃ᵢ Uᵢ) \ Z`. This is the case `G = 0` of
`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le`. -/
theorem exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion [T2Space X]
    [OpensMeasurableSpace X] [T2Space α] {ι : Type*} [Countable ι] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) {F : ℕ → X → α} {μ : ℕ → Measure X} {δ E : ℝ≥0∞} (hδ : δ ≠ 0)
    (hE : E ≠ ∞) (hμ : ∀ n, μ n (⋃ i, U i) ≤ E)
    (h : ∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set X,
      (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, δ ≤ μ (ψ (φ n)) N) ∧
      ∃ v : X → α, TendstoLocallyUniformlyOn (fun n ↦ F (ψ (φ n))) v atTop (U i \ Z)) :
    ∃ (φ : ℕ → ℕ) (Z : Finset X) (v : X → α), StrictMono φ ∧ ↑Z ⊆ ⋃ i, U i ∧
      Z.card * δ ≤ E ∧ (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, δ ≤ μ (φ n) N) ∧
      TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) v atTop ((⋃ i, U i) \ ↑Z) := by
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, -, hv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le (G := 0) hU hδ hE hμ
      fun i ψ hψ ↦ (h i hψ).imp fun _ ⟨hφ, Z, hconc, hv⟩ ↦
        ⟨hφ, Z, hconc, fun _ _ ↦ ⟨univ, univ_mem, 0, .of_forall fun _ _ _ ↦ le_rfl⟩, hv⟩
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hv⟩

end Windows

section Densities

open Metric

variable {X α : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [UniformSpace α] [T2Space α]

/-- **Convergence off finitely many bubbling points on a countable union of windows, for energy
densities.** Let `Uᵢ` be countably many open sets with union `S`, `Fₙ : X → α` maps and `gₙ ≥ 0`
densities on `S` with `∫_S gₙ ≤ E`, and let `δ > 0`. Suppose that for every window `Uᵢ` and every
subsequence `ψ`, there are a further subsequence `ψ ∘ φ`, a set `Zᵢ` and a map `vᵢ` such that
along `ψ ∘ φ` every ball about a point of `Zᵢ` eventually carries `∫ g ≥ δ` within `Uᵢ`, the
densities are eventually bounded above near every point of `Uᵢ \ Zᵢ`, and `F → vᵢ` locally
uniformly on `Uᵢ \ Zᵢ`. Then there are a subsequence `φ`, a finite set `Z ⊆ S` with `#Z * δ ≤ E`
and a map `v` such that along `φ` every ball about a point of `Z` eventually carries `∫ g ≥ δ`
within `S`, the densities are eventually bounded above near every point of `S \ Z`, and `F → v`
locally uniformly on `S \ Z`. This is
`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le` for the measures of
densities `gₙ` on `S`. -/
theorem exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_setIntegral_le
    {ι : Type*} [Countable ι] {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) {S : Set X}
    (hUS : ⋃ i, U i = S) {F : ℕ → X → α} {g : ℕ → X → ℝ} {δ E : ℝ} (hδ : 0 < δ)
    (hg0 : ∀ n, ∀ z ∈ S, 0 ≤ g n z) (hint : ∀ n, IntegrableOn (g n) S μ)
    (hE : ∀ n, ∫ z in S, g n z ∂μ ≤ E)
    (h : ∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set X,
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ U i, g (ψ (φ n)) y ∂μ) ∧
      (∀ y ∈ U i \ Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, g (ψ (φ n)) x ≤ A) ∧
      ∃ v : X → α, TendstoLocallyUniformlyOn (fun n ↦ F (ψ (φ n))) v atTop (U i \ Z)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Z : Finset X) (v : X → α), ↑Z ⊆ S ∧ Z.card * δ ≤ E ∧
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ S, g (φ n) y ∂μ) ∧
      (∀ y ∈ S \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, g (φ n) x ≤ A) ∧
      TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) v atTop (S \ ↑Z) := by
  have hS : MeasurableSet S := (hUS ▸ isOpen_iUnion hU : IsOpen S).measurableSet
  have hE0 : 0 ≤ E := (setIntegral_nonneg hS (hg0 0)).trans (hE 0)
  -- The diagonal argument for the measures of densities `gₙ` on `S`.
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le hU (F := F) (G := g)
      (μ := fun n ↦ (μ.restrict S).withDensity fun y ↦ ENNReal.ofReal (g n y))
      (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
      (fun n ↦ (measure_mono (subset_univ _)).trans (by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_restrict_of_forall_mem hS (hg0 n))]
        exact ENNReal.ofReal_le_ofReal (hE n))) fun i ψ hψ ↦ by
      obtain ⟨φ, hφ, Z, hconc, hbd, v, hv⟩ := h i hψ
      exact ⟨φ, hφ, Z, fun z hz ↦
        eventually_ofReal_le_withDensity_of_forall_eventually_le_setIntegral_ball
          (hU i).measurableSet (hUS ▸ subset_iUnion U i) (hconc z hz), hbd, v, hv⟩
  rw [hUS] at hZ hbd hv
  refine ⟨φ, hφ, Z, v, hZ, (ENNReal.natCast_mul_ofReal_le_ofReal_iff hE0).1 hcard,
    fun z hz ε hε ↦ ?_, hbd, hv⟩
  -- The energy measure of a ball is the energy over its part in `S`.
  filter_upwards [hconc z hz _ (ball_mem_nhds z hε)] with n hn
  exact TauCeti.MeasureTheory.le_setIntegral_of_ofReal_le_withDensity measurableSet_ball hS
    ((hint _).mono_set inter_subset_right) (fun y hy ↦ hg0 _ y hy.2) hn

/-- **Convergence off finitely many bubbling points on a countable union of windows, read back in
a compact space.** As
`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_setIntegral_le`, for maps
`uₙ` continuous on `S` with values in a compact space `M`, read through a continuous injection
`e : M → α` on the windows. The limit is read back in `M`: it is continuous on `S \ Z`, and the
maps converge to it locally uniformly after applying `e` and pointwise in `M`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le
    {M : Type*} [TopologicalSpace M] [CompactSpace M] {ι : Type*} [Countable ι]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) {S : Set X} (hUS : ⋃ i, U i = S)
    {u : ℕ → X → M} {e : M → α} (he : Continuous e) (he_inj : Function.Injective e)
    (hu : ∀ n, ContinuousOn (u n) S) {g : ℕ → X → ℝ} {δ E : ℝ} (hδ : 0 < δ)
    (hg0 : ∀ n, ∀ z ∈ S, 0 ≤ g n z) (hint : ∀ n, IntegrableOn (g n) S μ)
    (hE : ∀ n, ∫ z in S, g n z ∂μ ≤ E)
    (h : ∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set X,
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ U i, g (ψ (φ n)) y ∂μ) ∧
      (∀ y ∈ U i \ Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, g (ψ (φ n)) x ≤ A) ∧
      ∃ v : X → α, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (ψ (φ n))) v atTop (U i \ Z)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Z : Finset X) (v : X → M), ↑Z ⊆ S ∧ Z.card * δ ≤ E ∧
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ S, g (φ n) y ∂μ) ∧
      (∀ y ∈ S \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, g (φ n) x ≤ A) ∧
      ContinuousOn v (S \ ↑Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (S \ ↑Z) ∧
      ∀ z ∈ S \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨φ, hφ, Z, w, hZ, hcard, hconc, hbd, hconv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_setIntegral_le hU hUS
      (F := fun n ↦ e ∘ u n) hδ hg0 hint hE h
  obtain ⟨v, hv, hev, hpt⟩ := hconv.exists_tendsto_of_comp he he_inj
    (.of_forall fun n ↦ (he.comp_continuousOn (hu (φ n))).mono sdiff_subset)
  exact ⟨φ, hφ, Z, v, hZ, hcard, hconc, hbd, hv, hev, hpt⟩

end Densities

section Periodic

open Metric

variable {α : Type*} [UniformSpace α]

/-- The diagonal step of `exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic`: if on
the unit disc about every integer point `c = (m, n)` every subsequence has a further subsequence
with the conclusions of a window, then one subsequence `φ` has these conclusions eventually along
`φ` on every such disc. -/
private theorem exists_subseq_forall_ball_add_int {F : ℕ → ℝ × ℝ → α} {f g : ℕ → ℝ × ℝ → ℝ}
    {δ : ℝ}
    (hwin : ∀ (m : ℤ × ℤ) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → α),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball (z + ((m.1 : ℝ), (m.2 : ℝ))) ε, f (ψ (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ (· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z) →
          ∃ M, ∀ n, ∀ y ∈ C, g (ψ (φ n)) y ≤ M) ∧
        TendstoLocallyUniformlyOn (fun n ↦ F (ψ (φ n))) v atTop
          ((· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℤ × ℤ, ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → α),
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in map φ atTop,
        δ ≤ ∫ y in ball (z + ((m.1 : ℝ), (m.2 : ℝ))) ε, f k y) ∧
      (∀ C, IsCompact C → C ⊆ (· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z) →
        ∃ M, ∀ᶠ k in map φ atTop, ∀ y ∈ C, g k y ≤ M) ∧
      TendstoLocallyUniformlyOn F v (map φ atTop)
        ((· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z)) := by
  -- These properties pass to finer filters. Enumerate the windows.
  set e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  let P : ℕ → Filter ℕ → Prop := fun j l ↦ ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → α),
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in l,
        δ ≤ ∫ y in ball (z + (((e j).1 : ℝ), ((e j).2 : ℝ))) ε, f k y) ∧
      (∀ C, IsCompact C → C ⊆ (· - (((e j).1 : ℝ), ((e j).2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z) →
        ∃ M, ∀ᶠ k in l, ∀ y ∈ C, g k y ≤ M) ∧
      TendstoLocallyUniformlyOn F v l ((· - (((e j).1 : ℝ), ((e j).2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z))
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_antitone (P := P)
    (fun j _ _ hl ⟨Z, v, hconc, hbd, hlim⟩ ↦ ⟨Z, v,
      fun z hz ε hε ↦ (hconc z hz ε hε).filter_mono hl,
      fun C hC hCZ ↦ (hbd C hC hCZ).imp fun _ hM ↦ hM.filter_mono hl,
      hlim.comp_tendsto (tendsto_id'.2 hl)⟩) fun j ψ hψ ↦ by
      obtain ⟨φ, hφ, Z, v, hconc, hbd, hlim⟩ := hwin (e j) hψ
      exact ⟨φ, hφ, Z, v, fun z hz ε hε ↦ eventually_map.2 (hconc z hz ε hε),
        fun C hC hCZ ↦ (hbd C hC hCZ).imp fun _ hM ↦ eventually_map.2 (Eventually.of_forall hM),
        tendstoLocallyUniformlyOn_map_iff.2 hlim⟩
  refine ⟨φ, hφ, fun m ↦ ?_⟩
  simpa only [P, Equiv.apply_symm_apply] using hP (e.symm m)

/-- **Convergence off finitely many bubbling points on the cylinder.** Let `Fₖ : ℝ × ℝ → α` and
nonnegative densities `fₖ` be of period one in the second variable, with `fₖ` integrable over the
strip `ℝ × [0, 1)` and `∫_{ℝ × [0, 1)} fₖ ≤ E`, and let `gₖ` be continuous. Let `δ > 0`, and
suppose that for the unit disc about every integer point `c = (m, n)` and every subsequence `ψ`
there are a further subsequence `ψ ∘ φ`, a finite set `Zc` in the unit disc and a map `vc` such
that, along `ψ ∘ φ`, every disc about a point of `Zc + c` eventually carries `∫ f ≥ δ`, the
`gₖ` are bounded on every compact subset of the disc off `Zc + c`, and `Fₖ → vc` locally
uniformly on the disc off `Zc + c`.

Then there are a subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ 2E`, and a map `v`
of period one in the second variable such that, along `φ`, every disc about a point of `Z`
eventually carries `∫ f ≥ δ`, the `gₖ` are bounded on every compact set disjoint from the
translates `Z + (0, n)`, and `Fₖ → v` locally uniformly off these translates. -/
theorem exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic [T2Space α] [Nonempty α]
    {F : ℕ → ℝ × ℝ → α} {f g : ℕ → ℝ × ℝ → ℝ} {δ E : ℝ} (hδ : 0 < δ)
    (hf0 : ∀ k y, 0 ≤ f k y) (hf : ∀ k s t, f k (s, t + 1) = f k (s, t))
    (hint : ∀ k, IntegrableOn (f k) (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ y in univ ×ˢ Ico 0 1, f k y ≤ E) (hF : ∀ k s t, F k (s, t + 1) = F k (s, t))
    (hg : ∀ k, Continuous (g k))
    (hwin : ∀ (m : ℤ × ℤ) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → α),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball (z + ((m.1 : ℝ), (m.2 : ℝ))) ε, f (ψ (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ (· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z) →
          ∃ M, ∀ n, ∀ y ∈ C, g (ψ (φ n)) y ≤ M) ∧
        TendstoLocallyUniformlyOn (fun n ↦ F (ψ (φ n))) v atTop
          ((· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z))) :
    ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → α), StrictMono φ ∧
      (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ 2 * E ∧
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, f (φ n) y) ∧
      (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
        ∃ M, ∀ n, ∀ y ∈ C, g (φ n) y ≤ M) ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) v atTop
        {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := by
  obtain ⟨φ, hφ, hP⟩ := exists_subseq_forall_ball_add_int hwin
  choose Z v hconc hbd hlim using hP
  set l : Filter ℕ := map φ atTop
  set c : ℤ × ℤ → ℝ × ℝ := fun m ↦ ((m.1 : ℝ), (m.2 : ℝ))
  have hk (k : ℕ) : IntegrableOn (f k) (univ ×ˢ Ico 0 (0 + 1)) := by simpa using hint k
  have hEk (k : ℕ) : ∫ z in univ ×ˢ Ico 0 (0 + 1), f k z ≤ E := by simpa using hE k
  have hS : (univ ×ˢ Ico 0 1 : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 (0 + 1) := by rw [zero_add]
  -- The bubbling points of all windows, and the good parts of the windows, in the plane.
  set Zall : Set (ℝ × ℝ) := ⋃ m, (· + c m) '' (Z m : Set (ℝ × ℝ))
  set G : ℤ × ℤ → Set (ℝ × ℝ) := fun m ↦ (· - c m) ⁻¹' (ball 0 1 \ ↑(Z m))
  -- The points at which energy at least `δ` concentrates; finitely many lie in the strip.
  set Zc : Set (ℝ × ℝ) := {y | ∀ ε > 0, ∀ᶠ k in l, δ ≤ ∫ y' in ball y ε, f k y'}
  have hfin : (Zc ∩ univ ×ˢ Ico 0 1).Finite :=
    finite_of_forall_eventually_le_setIntegral_ball_of_periodic (μ := volume) (l := l) hδ hf0
      hf hk hEk (inter_subset_right.trans hS) fun z hz ↦ hz.1
  -- Each bubbling point is a translate of one of them, since concentration is periodic in `t`.
  have hgood : {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ hfin.toFinset} ⊆ Zallᶜ := by
    intro y hy hyZ
    obtain ⟨m, z, hz, rfl⟩ := mem_iUnion.1 hyZ
    have h := forall_eventually_le_setIntegral_ball_toIcoMod_of_periodic (μ := volume) (a := 0)
      zero_lt_one hf (hconc m z hz)
    rw [toIcoMod_zero_one] at h
    exact hy (hfin.mem_toFinset.2 ⟨h, mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩)
  -- The good parts of the windows are open and cover the complement of `Zall`: the integer point
  -- nearest to `y` is at distance at most `1 / 2`.
  have hGopen (m : ℤ × ℤ) : IsOpen (G m) :=
    (isOpen_ball.sdiff (Z m).finite_toSet.isClosed).preimage (continuous_sub_right _)
  have hcover (y : ℝ × ℝ) (hy : y ∉ Zall) : ∃ m, y ∈ G m := by
    have hm : y - c (round y.1, round y.2) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact (Prod.dist_round_le y).trans_lt (by norm_num)
    exact ⟨_, hm, fun hZ ↦ hy (mem_iUnion.2 ⟨_, _, hZ, sub_add_cancel _ _⟩)⟩
  refine ⟨φ, hfin.toFinset, fun y ↦ limUnder l fun k ↦ F k y, hφ,
    fun z hz ↦ (hfin.mem_toFinset.1 hz).2, ?_,
    fun z hz ε hε ↦ eventually_map.1 ((hfin.mem_toFinset.1 hz).1 ε hε), fun C hC hCZ ↦ ?_,
    fun s t ↦ by simp only [hF], ?_⟩
  · exact card_mul_le_two_mul_of_forall_eventually_le_setIntegral_ball_of_periodic
      (μ := volume) (l := l) hf0 hf hk hEk (fun z hz ↦ hS (hfin.mem_toFinset.1 hz).2)
      fun z hz ↦ (hfin.mem_toFinset.1 hz).1
  · -- Each point of `C` has a closed disc in the good part of some window, on which the
    -- functions `g` are eventually bounded.
    refine hC.exists_forall_le_of_eventually_nhds (fun n ↦ (hg (φ n)).continuousOn)
      fun x hx ↦ ?_
    obtain ⟨m, hm⟩ := hcover x (hgood (hCZ hx))
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 ((hGopen m).mem_nhds hm)
    obtain ⟨M, hM⟩ := hbd m _ (isCompact_closedBall _ _) hsub
    exact ⟨closedBall x r, closedBall_mem_nhds x hr, M, eventually_map.1 hM⟩
  · -- The limits of the windows glue to the pointwise limit, off the translates of `Z`.
    exact ((tendstoLocallyUniformlyOn_iUnion_limUnder hGopen hlim).mono fun y hy ↦
      mem_iUnion.2 (hcover y (hgood hy))).comp_tendsto tendsto_map

/-- The complement `{y | (y.1, fract y.2) ∉ Z}` of the translates `Z + (0, n)` of a finite set `Z`
is open. -/
theorem isOpen_setOf_fract_snd_notMem (Z : Finset (ℝ × ℝ)) :
    IsOpen {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := by
  -- The points with `(y.1, fract y.2) = z` lie on a vertical line and differ from `z` by integers
  -- in the second variable.
  have hz (z : ℝ × ℝ) : IsClosed {y : ℝ × ℝ | (y.1, Int.fract y.2) = z} := by
    by_cases hz : z.2 ∈ Ico 0 1
    · have h : {y : ℝ × ℝ | (y.1, Int.fract y.2) = z} =
          (fun y : ℝ × ℝ ↦ (y.1, y.2 - z.2)) ⁻¹' ({z.1} ×ˢ range ((↑) : ℤ → ℝ)) := by
        ext y
        simp only [mem_ofPred_eq, Prod.ext_iff, Int.fract_eq_iff, hz.1, hz.2, true_and,
          mem_preimage, mem_prod, mem_singleton_iff, mem_range]
        exact and_congr_right fun _ ↦ exists_congr fun _ ↦ eq_comm
      rw [h]
      exact (isClosed_singleton.prod Real.isClosed_range_intCast).preimage (by fun_prop)
    · -- `fract` takes values in `[0, 1)`, so no point is sent to `z`.
      have h : {y : ℝ × ℝ | (y.1, Int.fract y.2) = z} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun y hy ↦ hz <| by
          rw [← (hy : (y.1, Int.fract y.2) = z)]
          exact ⟨Int.fract_nonneg y.2, Int.fract_lt_one y.2⟩
      rw [h]
      exact isClosed_empty
  have h : {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} =
      ⋂ z ∈ Z, {y : ℝ × ℝ | (y.1, Int.fract y.2) = z}ᶜ := by
    ext y
    simp
  rw [h]
  exact isOpen_biInter_finset fun z _ ↦ (hz z).isOpen_compl

/-- The translates `Z + (0, n)` of a finite set `Z` have no accumulation point: their complement
`{y | (y.1, fract y.2) ∉ Z}` is codiscrete. -/
theorem setOf_fract_snd_notMem_mem_codiscrete (Z : Finset (ℝ × ℝ)) :
    {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∈ codiscrete (ℝ × ℝ) := by
  rw [mem_codiscrete]
  refine fun x ↦ disjoint_principal_right.2 ?_
  rw [compl_compl]
  -- Near `x`, no point `y ≠ x` has the reduction `p = (x.1, fract x.2)` of `x`, and by openness
  -- none has a reduction in `Z` other than `p`.
  have hx : x ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z.erase (x.1, Int.fract x.2)} := by simp
  filter_upwards [nhdsWithin_le_nhds ((isOpen_setOf_fract_snd_notMem _).mem_nhds hx),
    nhdsWithin_le_nhds (ball_mem_nhds x one_pos), self_mem_nhdsWithin] with y hy hyx hne hyZ
  refine hy (Finset.mem_erase.2 ⟨fun h ↦ hne ?_, hyZ⟩)
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h₂
  have hlt : |y.2 - x.2| < 1 := (le_max_right _ _).trans_lt (mem_ball.1 hyx)
  rw [hn, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hlt
  exact Prod.ext h₁ (sub_eq_zero.1 (by rw [hn, hlt, Int.cast_zero]))

/-- The translates `Z + (0, n)` of a finite set `Z` lie in a band `|s| ≤ a` of the strip: off it,
`y` is not a translate of a point of `Z`. -/
theorem exists_forall_lt_abs_fst_notMem (Z : Finset (ℝ × ℝ)) :
    ∃ a, ∀ y : ℝ × ℝ, a < |y.1| → (y.1, Int.fract y.2) ∉ Z :=
  ⟨∑ z ∈ Z, |z.1|, fun y hy hyZ ↦ hy.not_ge (Finset.single_le_sum (f := fun z : ℝ × ℝ ↦ |z.1|)
    (a := (y.1, Int.fract y.2)) (fun _ _ ↦ abs_nonneg _) hyZ)⟩

/-- The point reflection `y ↦ -y` carries the complement of the translates of the reflected set
`Z' = {(-s, fract (-t)) | (s, t) ∈ Z}` into the complement of the translates `Z + (0, n)` of `Z`:
the reflection maps translates of points of `Z'` to translates of points of `Z`. -/
theorem neg_mem_setOf_fract_snd_notMem {Z : Finset (ℝ × ℝ)} {y : ℝ × ℝ}
    (hy : y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z.image fun z ↦ (-z.1, Int.fract (-z.2))}) :
    -y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := fun h ↦ hy <| Finset.mem_image.2
  ⟨_, h, by
    -- `fract (-fract (-t)) = fract (-(-t)) = fract t`.
    have ht := Int.fract_sub_fract (0 : ℝ) (-y.2)
    rw [zero_sub, zero_sub, neg_neg] at ht
    simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, ht]⟩

/-- If maps `wₙ` converge to `v` at every point off the translates `Z + (0, n)` of a finite set
`Z`, then eventually along any filter `l'` on `ℝ` that eventually avoids each point, such as `atTop`
or `atBot`, they converge to `v` at `(s, 0)`. -/
theorem eventually_tendsto_of_forall_fract_snd_notMem {X ι : Type*} [TopologicalSpace X]
    {l : Filter ι} {w : ι → ℝ × ℝ → X} {v : ℝ × ℝ → X} {Z : Finset (ℝ × ℝ)}
    (h : ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}, Tendsto (fun n ↦ w n z) l (𝓝 (v z)))
    {l' : Filter ℝ} (hl' : ∀ a, ∀ᶠ s in l', s ≠ a) :
    ∀ᶠ s in l', Tendsto (fun n ↦ w n (s, 0)) l (𝓝 (v (s, 0))) := by
  filter_upwards [(Finset.eventually_all Z).2 fun z _ ↦ hl' z.1] with s hs
  exact h _ fun hz ↦ hs _ hz rfl

/-- Two limits `v` and `v'` in a Hausdorff space of the same maps `wₙ`, at every point off the
translates `Z + (0, n)` and `Z' + (0, n)` of two finite sets, agree on every circle `{s} × ℝ`,
eventually along any filter `l'` on `ℝ` that eventually avoids each point, such as `atTop` or
`atBot`. -/
theorem eventually_forall_eq_of_forall_fract_snd_notMem {X ι : Type*} [TopologicalSpace X]
    [T2Space X] {l : Filter ι} [l.NeBot] {w : ι → ℝ × ℝ → X} {v v' : ℝ × ℝ → X}
    {Z Z' : Finset (ℝ × ℝ)}
    (h : ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}, Tendsto (fun n ↦ w n z) l (𝓝 (v z)))
    (h' : ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'}, Tendsto (fun n ↦ w n z) l (𝓝 (v' z)))
    {l' : Filter ℝ} (hl' : ∀ a, ∀ᶠ s in l', s ≠ a) :
    ∀ᶠ s in l', ∀ t, v' (s, t) = v (s, t) := by
  filter_upwards [(Finset.eventually_all (Z ∪ Z')).2 fun z _ ↦ hl' z.1] with s hs t
  exact tendsto_nhds_unique (h' _ fun hz ↦ hs _ (Finset.mem_union_right _ hz) rfl)
    (h _ fun hz ↦ hs _ (Finset.mem_union_left _ hz) rfl)

/-- **A loop pinned by every limit far out along the end is the end loop of a limit.** Let a loop
`γ₀` be pinned by every map `g` approximated by the `wₙ` at `t = 0` far out along `s → ∞`,
measured through `e`: `γ₀ = x` whenever `x` satisfies `P` and the loops of `g` converge at `t = 0`
to `x 0` through `e`. If the `wₙ` converge pointwise to `v` off the translates `Z + (0, n)` of a
finite set `Z`, and the loops of `v` converge at `t = 0` to `y 0` as `s → ∞`, with `P y`, then
`γ₀ = y`. -/
theorem eq_of_forall_fract_snd_notMem_tendsto {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] {e : X → F} (he : Continuous e) {P : (ℝ → X) → Prop} {γ₀ y : ℝ → X}
    {w : ℕ → ℝ × ℝ → X} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → X}
    (hbase : ∀ ⦃g : ℝ × ℝ → X⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (w n (s, 0))) atTop (𝓝 (e (g (s, 0))))) →
      ∀ ⦃x : ℝ → X⦄, P x → Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ₀ = x)
    (hw : ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}, Tendsto (fun n ↦ w n z) atTop (𝓝 (v z)))
    (hy : P y) (hvy : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (y 0))) : γ₀ = y :=
  hbase ((eventually_tendsto_of_forall_fract_snd_notMem hw fun _ ↦ eventually_ne_atTop _).mono
    fun _ h ↦ (he.tendsto _).comp h) hy ((he.tendsto _).comp hvy)

/-- **A loop pinned by every limit far out along the reflected end is the reversed end loop of a
limit.** The form of `eq_of_forall_fract_snd_notMem_tendsto` for the end `s → -∞` read in the
reflected coordinates `w ↦ -w`: if `γ₀` is pinned by every map approximated by the reflected maps
`w ↦ wₙ(-w)` far out along `s → ∞`, the loops of the limit `v` converge at `t = 0` to `y 0` as
`s → -∞`, and the reversed loop `t ↦ y (-t)` satisfies `P`, then `γ₀ = fun t ↦ y (-t)`. -/
theorem eq_comp_neg_of_forall_fract_snd_notMem_tendsto {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] {e : X → F} (he : Continuous e) {P : (ℝ → X) → Prop} {γ₀ y : ℝ → X}
    {w : ℕ → ℝ × ℝ → X} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → X}
    (hbase : ∀ ⦃g : ℝ × ℝ → X⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (w n (-(s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
      ∀ ⦃x : ℝ → X⦄, P x → Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ₀ = x)
    (hw : ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}, Tendsto (fun n ↦ w n z) atTop (𝓝 (v z)))
    (hy : P fun t ↦ y (-t)) (hvy : Tendsto (fun s ↦ v (s, 0)) atBot (𝓝 (y 0))) :
    γ₀ = fun t ↦ y (-t) :=
  hbase (g := fun w ↦ v (-w))
    ((tendsto_neg_atTop_atBot.eventually
      ((eventually_tendsto_of_forall_fract_snd_notMem hw fun _ ↦ eventually_ne_atBot _).mono
        fun _ h ↦ (he.tendsto _).comp h)).mono fun s hs ↦ by
      simpa only [Prod.neg_mk, neg_zero, Function.comp_def] using hs) hy
    (by simpa only [Prod.neg_mk, neg_zero, Function.comp_def] using
      (he.tendsto _).comp (hvy.comp tendsto_neg_atTop_atBot))

/-- A band `ℝ × (a, a + 1)` with `a ∈ (-1, 0)`, and a translate `τ z = z + (0, n)` of every point
`z` of a finite set `Z` in the strip `ℝ × [0, 1)` into it, such that the translates of `Z` in the
band are the points `τ z`. -/
private lemma exists_Ioo_translate_of_subset_strip {Z : Finset (ℝ × ℝ)}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) :
    ∃ a ∈ Ioo (-1 : ℝ) 0, ∃ τ : ℝ × ℝ → ℝ × ℝ,
      (∀ z ∈ Z, τ z ∈ univ ×ˢ Ioo a (a + 1)) ∧ InjOn τ Z ∧
      (∀ z ∈ Z, τ z = z ∨ τ z = (z.1, z.2 + -1)) ∧
      ∀ y ∈ univ ×ˢ Ioo a (a + 1), (y.1, Int.fract y.2) ∈ Z → y ∈ τ '' Z := by
  -- Choose `a` with `a + 1` not the second coordinate of a point of `Z`, and move the points of
  -- `Z` above `a + 1` down by one period.
  obtain ⟨a, ⟨ha₁, ha₂⟩, haZ⟩ :=
    (Ioo_infinite (show (-1 : ℝ) < 0 by norm_num)).exists_notMem_finset (Z.image (·.2 - 1))
  have hZa (z : ℝ × ℝ) (hz : z ∈ Z) : z.2 ≠ a + 1 := fun h ↦
    haZ (Finset.mem_image.2 ⟨z, hz, by linarith⟩)
  refine ⟨a, ⟨ha₁, ha₂⟩, fun z ↦ if z.2 < a + 1 then z else (z.1, z.2 + -1), fun z hz ↦ ?_,
    fun z hz z' hz' h ↦ ?_, fun z _ ↦ ?_, fun y hy hyZ ↦ ?_⟩
  · obtain ⟨-, hz₀, hz₁⟩ := hZ hz
    dsimp only
    split_ifs with h
    · exact ⟨mem_univ _, by linarith, h⟩
    · have := lt_of_le_of_ne (not_lt.1 h) (hZa z hz).symm
      exact ⟨mem_univ _, by linarith, by linarith⟩
  · obtain ⟨-, hz₀, hz₁⟩ := hZ hz
    obtain ⟨-, hz₀', hz₁'⟩ := hZ hz'
    dsimp only at h
    split_ifs at h <;> simp only [Prod.ext_iff] at h ⊢ <;> exact ⟨h.1, by linarith [h.2]⟩
  · dsimp only
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  · -- The second coordinate of `y` is `fract y.2`, or `fract y.2 - 1` when `y.2 < 0`.
    obtain ⟨-, hy₁, hy₂⟩ := hy
    refine ⟨_, hyZ, ?_⟩
    rcases le_or_gt 0 y.2 with h | h
    · have hf : Int.fract y.2 = y.2 := Int.fract_eq_iff.2 ⟨h, by linarith, 0, by simp⟩
      simp [hf, hy₂]
    · have hf : Int.fract y.2 = y.2 + 1 :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by push_cast; ring⟩
      simp [hf, not_lt.2 hy₁.le]

/-- A function of period one in the second variable has the same integral over balls about `z`
and about `(z.1, z.2 + -1)`. -/
private lemma setIntegral_ball_eq_of_or {g : ℝ × ℝ → ℝ} (hg : ∀ s t, g (s, t + 1) = g (s, t))
    {z w : ℝ × ℝ} (hw : w = z ∨ w = (z.1, z.2 + -1)) (r : ℝ) :
    ∫ y in ball w r, g y = ∫ y in ball z r, g y := by
  rcases hw with rfl | rfl
  · rfl
  · exact setIntegral_ball_add_of_periodic (μ := volume) (fun s t ↦ by
      simpa only [neg_add_cancel_right] using (hg s (t + -1)).symm) z.1 z.2 r

/-- **The energy of the limit and of the bubbling points on the cylinder.** Let `eₖ ≥ 0` and `f`
be of period one in the second variable, with `eₖ` integrable over the strip `ℝ × [0, 1)` and
`∫_{ℝ × [0, 1)} eₖ ≤ E`. Let `Z` be a finite set in the strip, at whose points energy at least `δ`
concentrates, and suppose that `eₖ → f` locally uniformly off the translates `Z + (0, n)`. Then `f`
is integrable over the strip, and along a subsequence `ψ` every point `z ∈ Z` carries a mass
`m z ≥ δ`: for every small `ε > 0` the integral of `e_{ψ n}` over the disc `B_ε(z)` converges to
`m z` plus the integral of `f` over the punctured disc. The integral of `f` over the strip and the
masses together are at most `E`, so nothing is created in the limit. -/
theorem exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic
    {e : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {Z : Finset (ℝ × ℝ)} {δ E : ℝ}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (he0 : ∀ k y, 0 ≤ e k y)
    (he : ∀ k s t, e k (s, t + 1) = e k (s, t)) (hf : ∀ s t, f (s, t + 1) = f (s, t))
    (hint : ∀ k, IntegrableOn (e k) (univ ×ˢ Ico 0 1)) (hE : ∀ k, ∫ y in univ ×ˢ Ico 0 1, e k y ≤ E)
    (hlim : TendstoLocallyUniformlyOn e f atTop {y | (y.1, Int.fract y.2) ∉ Z})
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop, δ ≤ ∫ y in ball z ε, e k y) :
    ∃ (ψ : ℕ → ℕ) (m : ℝ × ℝ → ℝ), StrictMono ψ ∧ IntegrableOn f (univ ×ˢ Ico 0 1) ∧
      (∀ z ∈ Z, δ ≤ m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, e (ψ n) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, f y))) ∧
      (∫ y in univ ×ˢ Ico 0 1, f y) + ∑ z ∈ Z, m z ≤ E := by
  -- Account for the energy on an open band `Ω = ℝ × (a, a + 1)` containing a translate `τ z` of
  -- every point of `Z`; the band and the strip carry the same integrals.
  obtain ⟨a, -, τ, hτΩ, hτinj, hτ, hτZ⟩ := exists_Ioo_translate_of_subset_strip hZ
  have : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  set Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo a (a + 1)
  have hΩ : Ω =ᵐ[volume] univ ×ˢ Ico a (a + 1) := Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ico
  have hband {g : ℝ × ℝ → ℝ} (hg : ∀ s t, g (s, t + 1) = g (s, t)) :
      (IntegrableOn g Ω ↔ IntegrableOn g (univ ×ˢ Ico 0 1)) ∧
        ∫ y in Ω, g y = ∫ y in univ ×ˢ Ico 0 1, g y :=
    ⟨(integrableOn_congr_set_ae hΩ).trans (integrableOn_prod_Ico_iff_of_periodic (μ := volume)
      one_pos hg a), (setIntegral_congr_set hΩ).trans (setIntegral_prod_Ico_eq_of_periodic
        (μ := volume) one_pos .univ hg a)⟩
  have hnull : ((Z.image τ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) =ᵐ[volume] (∅ : Set (ℝ × ℝ)) :=
    ae_eq_empty.2 ((Z.image τ).finite_toSet.measure_zero _)
  obtain ⟨ψ, m, hψ, hfint, -, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration
      (μ := volume) (isOpen_univ.prod isOpen_Ioo) (Z := Z.image τ) (E := E) (δ := δ)
      (by rw [Finset.coe_image]; exact image_subset_iff.2 hτΩ) (fun k y _ ↦ he0 k y)
      (fun k ↦ (hband (he k)).1.2 (hint k))
      (fun k ↦ (hband (he k)).2.trans_le (hE k))
      (hlim.mono fun y ⟨hyΩ, hyZ⟩ hy ↦ hyZ (by rw [Finset.coe_image]; exact hτZ y hyΩ hy))
      (by
        simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro z hz ε hε
        obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 (isOpen_univ.prod isOpen_Ioo) _ (hτΩ z hz)
        filter_upwards [hconc z hz (min ε r) (lt_min hε hr)] with k hk
        rw [← setIntegral_ball_eq_of_or (he k) (hτ z hz)] at hk
        exact hk.trans (setIntegral_mono_set (((hband (he k)).1.2 (hint k)).mono_set
          inter_subset_right) (Eventually.of_forall fun y ↦ he0 k y)
          (subset_inter (ball_subset_ball (min_le_left _ _))
            ((ball_subset_ball (min_le_right _ _)).trans hrΩ)).eventuallySubset))
  have hfΩ : IntegrableOn f Ω := hfint.congr_set_ae (sdiff_null_ae_eq_self
    (ae_eq_empty.1 hnull)).symm
  have hpunct (z : ℝ × ℝ) (ε : ℝ) : ∫ y in ball z ε \ {z}, f y = ∫ y in ball z ε, f y :=
    setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton z))
  refine ⟨ψ, fun z ↦ m (τ z), hψ, (hband hf).1.1 hfΩ,
    fun z hz ↦ hδm _ (Finset.mem_image_of_mem τ hz),
    fun z hz ↦ ?_, ?_⟩
  · filter_upwards [hm _ (Finset.mem_image_of_mem τ hz)] with ε hε
    simpa only [setIntegral_ball_eq_of_or (he _) (hτ z hz), hpunct,
      setIntegral_ball_eq_of_or hf (hτ z hz)] using hε
  · rw [← (hband hf).2, ← setIntegral_congr_set (sdiff_null_ae_eq_self (ae_eq_empty.1 hnull)),
      ← Finset.sum_image hτinj]
    exact hmE

end Periodic

end TauCeti
