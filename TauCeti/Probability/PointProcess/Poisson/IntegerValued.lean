/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.RandomMeasure.AeEq
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Poisson random measures have integer-valued realizations

A Poisson count on any fixed finite-intensity set is almost surely a natural number.
On a countably generated measurable space, these individual assertions imply that the
whole random measure is almost surely integer-valued, and allow setwise almost-everywhere
equality with a sigma-finite-intensity Poisson random measure to be upgraded to
almost-everywhere equality of measures. The exceptional event is independent
of the tested measurable set. A countable generating π-system and a finite-intensity cover
allow the finite-measure integrality and extensionality criteria to be applied on each piece.
Without countable generation, the count on one random measurable set is still almost surely a
natural number or infinite.

Sigma-finite intensity also implies sigma-finiteness of almost every realization, without
any countable-generation assumption. On a Lindelöf space, a locally finite intensity implies
almost-sure local finiteness, even if open sets are not measurable. On a locally compact
sigma-compact Hausdorff space with measurable open sets and a countably generated σ-algebra,
the atoms of almost every realization then form a closed discrete set, as in a locally finite
point configuration. These statements justify passing from the independent-count definition to
point-measure realizations; they do not assert simplicity, since atomic intensities allow multiple
occurrences.

Likewise the sum over a Poisson random measure of a natural-number-valued function that is nonzero
only on a set of finite intensity is almost surely a natural number, on any location space.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Chapters 2–3 (integer-valued realizations of Poisson random measures).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- A Poisson random measure with sigma-finite intensity is almost surely sigma-finite.
No topology or countable-generation assumption on the location space is required. -/
theorem IsPoissonRandomMeasure.ae_sigmaFinite (h : IsPoissonRandomMeasure P N Λ)
    [SigmaFinite Λ] : ∀ᵐ ω ∂P, SigmaFinite (N ω) := by
  have hfinite (n : ℕ) : ∀ᵐ ω ∂P, N ω (spanningSets Λ n) < ∞ :=
    h.ae_lt_top (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n)
  filter_upwards [ae_all_iff.2 hfinite] with ω hω
  exact ⟨⟨⟨spanningSets Λ, fun _ => mem_univ _, hω, iUnion_spanningSets Λ⟩⟩⟩

/-- A Poisson random measure with sigma-finite intensity is almost surely finite on each spanning
set of its intensity. No topology or countable-generation assumption on the location space is
required. -/
theorem IsPoissonRandomMeasure.ae_ne_top_spanningSets [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) (n : ℕ) :
    ∀ᵐ ω ∂P, N ω (spanningSets Λ n) ≠ ∞ :=
  (h.ae_lt_top (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n)).mono
    fun _ ↦ ne_of_lt

/-- On a countably generated measurable space, restricting a Poisson random measure to a
finite-intensity measurable set gives almost surely integer-valued realizations, without any
global σ-finiteness assumption on the intensity. -/
theorem IsPoissonRandomMeasure.ae_isIntegerValued_restrict [MeasurableSpace.CountablyGenerated X]
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    ∀ᵐ ω ∂P, ((N ω).restrict A).IsIntegerValued := by
  exact Measure.ae_isIntegerValued_restrict_of_forall fun B hB ↦
    h.ae_exists_eq_natCast (hB.inter hA) ((measure_mono inter_subset_right).trans_lt hfin)

/-- The sum of a natural-number-valued function over a Poisson random measure is almost surely a
natural number, if the function is nonzero only on a set of finite intensity: almost surely only
finitely many points contribute. The location space is an arbitrary measurable space. -/
theorem IsPoissonRandomMeasure.ae_exists_lintegral_eq_natCast (h : IsPoissonRandomMeasure P N Λ)
    {g : X → ℝ≥0∞} (hg : AEMeasurable g Λ) (hnat : ∀ᵐ x ∂Λ, ∃ n : ℕ, g x = n)
    (hfin : Λ {x | g x ≠ 0} ≠ ∞) : ∀ᵐ ω ∂P, ∃ n : ℕ, ∫⁻ x, g x ∂N ω = n := by
  -- Replace `g` by a measurable function `k` with values in `ℕ`.
  let k : X → ℕ := fun x ↦ ⌊(hg.mk g x).toNNReal⌋₊
  have hk : Measurable k := hg.measurable_mk.ennreal_toNNReal.nat_floor
  have hgk : ∀ᵐ x ∂Λ, g x = k x := by
    filter_upwards [hnat, hg.ae_eq_mk] with x ⟨n, hn⟩ hx
    simp [k, ← hx, hn]
  -- The image of `N` under `k` is a Poisson random measure on `ℕ`, of finite intensity off `0`.
  have hA : (Λ.map k) {0}ᶜ < ∞ := by
    rw [Measure.map_apply hk (measurableSet_singleton 0).compl, lt_top_iff_ne_top]
    refine ne_top_of_le_ne_top hfin (measure_mono_ae ?_)
    filter_upwards [hgk] with x hx hkx
    simpa [hx] using hkx
  filter_upwards [h.ae_eq_zero hgk, (h.map hk).ae_lt_top (measurableSet_singleton 0).compl hA,
    (h.map hk).ae_isIntegerValued_restrict (measurableSet_singleton 0).compl hA] with ω hω hlt hint
  have : IsFiniteMeasure (((N ω).map k).restrict {0}ᶜ) := isFiniteMeasure_restrict.2 hlt.ne
  obtain ⟨n, hn⟩ := hint.exists_lintegral_eq_natCast (g := fun n : ℕ ↦ (n : ℝ≥0∞))
    (ae_of_all _ fun n ↦ ⟨n, rfl⟩) (measure_ne_top _ _)
  refine ⟨n, ?_⟩
  rw [lintegral_congr_ae hω, ← hn, setLIntegral_eq_of_support_subset (by simp),
    lintegral_map (by fun_prop) hk]

/-- On a countably generated measurable space, a Poisson random measure with sigma-finite
intensity is almost surely integer-valued, simultaneously on all measurable sets. -/
theorem IsPoissonRandomMeasure.ae_isIntegerValued (h : IsPoissonRandomMeasure P N Λ)
    [MeasurableSpace.CountablyGenerated X] [SigmaFinite Λ] :
    ∀ᵐ ω ∂P, (N ω).IsIntegerValued := by
  have hpiece (n : ℕ) :=
    h.ae_isIntegerValued_restrict (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n)
  filter_upwards [ae_all_iff.2 hpiece] with ω hω
  exact Measure.isIntegerValued_of_restrict (iUnion_spanningSets Λ) hω

/-- A Poisson random measure with σ-finite intensity almost surely gives a random measurable set,
the section of a measurable set `C ⊆ Ω × X`, a mass which is a natural number or infinite. The null
event depends on `C`. In contrast to
`TauCeti.Probability.IsPoissonRandomMeasure.ae_isIntegerValued`, the space `X` need not be countably
generated. -/
theorem IsPoissonRandomMeasure.ae_exists_apply_prodMk_preimage_eq_natCast [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {C : Set (Ω × X)} (hC : MeasurableSet C) :
    ∀ᵐ ω ∂P, N ω (Prod.mk ω ⁻¹' C) < ∞ → ∃ n : ℕ, N ω (Prod.mk ω ⁻¹' C) = n := by
  -- `C` is the preimage of `{p | g p}` under `Prod.map q r`, with values in the Cantor space.
  obtain ⟨q, r, g, -, hr, hg, hqr⟩ := hC.mem.exists_eq_measurable_comp_prodMap
  have hsec (ω : Ω) : Prod.mk ω ⁻¹' C = r ⁻¹' (Prod.mk (q ω) ⁻¹' {p | g p}) := by
    ext x
    exact (congr_fun hqr (ω, x)).to_iff
  -- So the image under `r` of the restriction of `N` to a set of finite intensity, a Poisson random
  -- measure on the Cantor space, gives the claim there.
  have key {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
      ∀ᵐ ω ∂P, ∃ n : ℕ, (N ω).restrict A (Prod.mk ω ⁻¹' C) = n := by
    have : IsFiniteMeasure (Λ.restrict A) := isFiniteMeasure_restrict.2 hfin.ne
    filter_upwards [((h.restrict hA).map hr).ae_isIntegerValued, h.ae_lt_top hA hfin] with ω hω hlt
    have hD : MeasurableSet (Prod.mk (q ω) ⁻¹' {p | g p}) := measurable_prodMk_left hg.setOf
    rw [hsec, ← Measure.map_apply hr hD]
    refine hω.exists_eq_natCast hD ?_
    rw [Measure.map_apply hr hD]
    exact (measure_mono (subset_univ _)).trans_lt (by simpa using hlt)
  -- Cut `X` into countably many pieces of finite intensity.
  let D := disjointed (spanningSets Λ)
  have hD (k : ℕ) : MeasurableSet (D k) := .disjointed (measurableSet_spanningSets Λ) k
  filter_upwards [ae_all_iff.2 fun k ↦ key (hD k) ((measure_mono (disjointed_subset _ k)).trans_lt
    (measure_spanningSets_lt_top Λ k))] with ω hω hlt
  have hsum : N ω (Prod.mk ω ⁻¹' C) = ∑' k, (N ω).restrict (D k) (Prod.mk ω ⁻¹' C) := by
    rw [← Measure.sum_apply _ (measurable_prodMk_left hC),
      sum_restrict_disjointed_spanningSets (N ω) Λ]
  rw [hsum] at hlt ⊢
  exact ENNReal.exists_tsum_eq_natCast hω hlt.ne

/-- On a countably generated measurable space, setwise almost-everywhere equality of a random
measure `M` with a sigma-finite-intensity Poisson random measure `N` upgrades to almost-everywhere
equality of measures. Neither measurability of `M` nor finite total intensity is required. -/
theorem IsPoissonRandomMeasure.ae_eq_of_forall_ae_eq [MeasurableSpace.CountablyGenerated X]
    [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) {M : Ω → Measure X}
    (heq : ∀ A, MeasurableSet A → ∀ᵐ ω ∂P, M ω A = N ω A) : M =ᵐ[P] N :=
  (Measure.ae_eq_of_forall_ae_eq_of_cover (measurableSet_spanningSets Λ) (iUnion_spanningSets Λ)
    h.ae_ne_top_spanningSets fun A hA ↦ (heq A hA).mono fun _ h ↦ h.symm).symm

/-- On a Lindelöf space, a Poisson random measure with locally finite intensity has almost surely
locally finite realizations. The assertion holds simultaneously at every location; open sets need
not be measurable. -/
theorem IsPoissonRandomMeasure.ae_isLocallyFiniteMeasure [TopologicalSpace X] [LindelofSpace X]
    [IsLocallyFiniteMeasure Λ] (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω) := by
  set V := Λ.finiteSpanningSetsInOpen
  have hfinite : ∀ᵐ ω ∂P, ∀ n, N ω (toMeasurable Λ (V.set n)) < ∞ :=
    ae_all_iff.2 fun n ↦ h.ae_lt_top (measurableSet_toMeasurable Λ _)
      ((measure_toMeasurable _).trans_lt (V.finite n))
  filter_upwards [hfinite] with ω hω
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (V.spanning.ge (mem_univ y))
  exact ⟨_, Filter.mem_of_superset ((V.set_mem n).mem_nhds hn) (subset_toMeasurable Λ _), hω n⟩

section Atoms

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X] [WeaklyLocallyCompactSpace X]
  [SigmaCompactSpace X] [MeasurableSpace.CountablyGenerated X] [IsFiniteMeasureOnCompacts Λ]

/-- If the intensity is finite on compact sets, the atoms of almost every realization of a Poisson
random measure on a countably generated, locally compact, sigma-compact Hausdorff space form a
closed set. -/
theorem IsPoissonRandomMeasure.ae_isClosed_positiveSingletons (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, IsClosed (N ω).positiveSingletons := by
  filter_upwards [h.ae_isIntegerValued, h.ae_isLocallyFiniteMeasure] with ω hω _
  exact hω.isClosed_positiveSingletons

/-- If the intensity is finite on compact sets, the atoms of almost every realization of a Poisson
random measure on a countably generated, locally compact, sigma-compact Hausdorff space form a
discrete set. -/
theorem IsPoissonRandomMeasure.ae_isDiscrete_positiveSingletons (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, IsDiscrete (N ω).positiveSingletons := by
  filter_upwards [h.ae_isIntegerValued, h.ae_isLocallyFiniteMeasure] with ω hω _
  exact hω.isDiscrete_positiveSingletons

end Atoms

end TauCeti.Probability
