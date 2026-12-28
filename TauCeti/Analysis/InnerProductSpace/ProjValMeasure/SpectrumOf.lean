/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralType
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Perfect

/-!
# The spectrum of a projection-valued measure on a class of vectors

Let `P` be a projection-valued measure on a topological measurable space `X` and let `p` be a
property of vectors. The spectrum of `P` on the vectors satisfying `p` is the support of `P` on
these vectors: `t` lies in it when every neighbourhood of `t` is charged by the diagonal measure
`μ_f = P.diag f` of some vector `f` satisfying `p`. The absolutely continuous, singular
continuous and pure point spectra `TauCeti.ProjValMeasure.acSpectrum`,
`TauCeti.ProjValMeasure.scSpectrum` and `TauCeti.ProjValMeasure.ppSpectrum` are instances, for
`p` the property of being of absolutely continuous, singular continuous or pure point type.

## Main results

* `TauCeti.ProjValMeasure.spectrumOf`: the spectrum of `P` on the vectors satisfying `p`.
* `TauCeti.ProjValMeasure.isClosed_spectrumOf`: it is closed.
* `TauCeti.ProjValMeasure.support_diag_subset_spectrumOf`,
  `TauCeti.ProjValMeasure.spectrumOf_subset_support`: it contains the support of the diagonal
  measure of each vector satisfying `p`, and lies in the support of every measure dominating all
  these diagonal measures.
* `TauCeti.ProjValMeasure.spectrumOf_eq_empty_iff`: on a hereditarily Lindelöf space, it is empty
  exactly when `0` is the only vector satisfying `p`.
* `Filter.HasBasis.mem_spectrumOf_iff` and `TauCeti.ProjValMeasure.mem_spectrumOf_iff_forall_Ioo`:
  membership can be tested on a basis of neighbourhoods, for instance on the intervals
  `(t - ε, t + ε)` on the real line.
* `TauCeti.ProjValMeasure.mem_spectrumOf_mem_iff_forall_Ioo`: on the real line, `t` lies in the
  spectrum of `P` on a subspace `U` exactly when `P((t - ε, t + ε))` does not vanish on `U` for
  every `ε > 0`.
* `TauCeti.ProjValMeasure.perfect_spectrumOf`: on a hereditarily Lindelöf space, if no diagonal
  measure of a vector satisfying `p` charges a singleton, the spectrum is a perfect set.
* `TauCeti.ProjValMeasure.mem_spectrumOf_iff_exists_mem_support`: on a first countable `T₁`
  opens-measurable space, if `p` passes to every vector whose diagonal measure is absolutely
  continuous with respect to a countable sum of diagonal measures of vectors satisfying `p`, a
  single vector satisfying `p` witnesses membership.

## Implementation notes

The single-vector characterisation glues countably many vectors. If some vector satisfying `p`
charges `{t}`, it is the witness. Otherwise, given a decreasing open neighbourhood basis `V_n` of
`t`, each `V_n` is charged by some vector satisfying `p`, which then charges an annulus
`V_n \ V_m` because it does not charge `{t}`. The annuli along a suitable subsequence are pairwise
disjoint, and
`TauCeti.ProjValMeasure.exists_diag_absolutelyContinuous_sum_restrict_forall_diag_ne_zero`
produces one vector charging all of them, whose diagonal measure is dominated by the glued ones.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, (3.85).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VII.2.
-/

public section

open MeasureTheory Measure Filter Set Function Topology

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectrum of a projection-valued measure `P` on the vectors satisfying `p`: the points `t`
every neighbourhood of which is charged by the diagonal measure `P.diag f` of some vector `f`
satisfying `p`. -/
def spectrumOf (P : ProjValMeasure X H) (p : H → Prop) : Set X :=
  {t | ∀ U ∈ 𝓝 t, ∃ f : H, p f ∧ 0 < P.diag f U}

variable {P : ProjValMeasure X H} {p : H → Prop} {t : X}

/-- Unfolding lemma for `TauCeti.ProjValMeasure.spectrumOf`. -/
theorem mem_spectrumOf_iff :
    t ∈ P.spectrumOf p ↔ ∀ U ∈ 𝓝 t, ∃ f : H, p f ∧ 0 < P.diag f U :=
  Iff.rfl

/-- Membership in `P.spectrumOf p` can be tested on a basis of neighbourhoods. -/
theorem _root_.Filter.HasBasis.mem_spectrumOf_iff {ι : Sort*} {q : ι → Prop} {s : ι → Set X}
    (hs : (𝓝 t).HasBasis q s) :
    t ∈ P.spectrumOf p ↔ ∀ i, q i → ∃ f : H, p f ∧ 0 < P.diag f (s i) := by
  refine ⟨fun h i hi ↦ h _ (hs.mem_of_mem hi), fun h U hU ↦ ?_⟩
  obtain ⟨i, hi, hiU⟩ := hs.mem_iff.1 hU
  obtain ⟨f, hf, hpos⟩ := h i hi
  exact ⟨f, hf, hpos.trans_le (measure_mono hiU)⟩

/-- The support of the diagonal measure of a vector satisfying `p` lies in `P.spectrumOf p`. -/
theorem support_diag_subset_spectrumOf {f : H} (hf : p f) :
    (P.diag f).support ⊆ P.spectrumOf p :=
  fun _ ht U hU ↦ ⟨f, hf, (mem_support_iff_forall _).1 ht U hU⟩

/-- If the diagonal measure of every vector satisfying `p` is absolutely continuous with respect to
`μ`, then `P.spectrumOf p` lies in the support of `μ`. -/
theorem spectrumOf_subset_support {μ : Measure X} (h : ∀ f : H, p f → P.diag f ≪ μ) :
    P.spectrumOf p ⊆ μ.support := fun t ht ↦
  (mem_support_iff_forall t).2 fun U hU ↦ by
    obtain ⟨f, hf, hpos⟩ := mem_spectrumOf_iff.1 ht U hU
    exact pos_iff_ne_zero.2 fun h0 ↦ hpos.ne' (h f hf h0)

/-- The spectrum of `P` on the vectors satisfying `p` is closed. -/
theorem isClosed_spectrumOf (P : ProjValMeasure X H) (p : H → Prop) :
    IsClosed (P.spectrumOf p) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht ↦ ?_)
  simp only [mem_compl_iff, mem_spectrumOf_iff, not_forall, not_exists, not_and, not_lt,
    nonpos_iff_eq_zero] at ht
  obtain ⟨U, hU, hU0⟩ := ht
  filter_upwards [eventually_mem_nhds_iff.2 hU] with s hs hsσ
  obtain ⟨f, hf, hpos⟩ := hsσ U hs
  exact hpos.ne' (hU0 f hf)

/-- On a hereditarily Lindelöf space, the spectrum of `P` on the vectors satisfying `p` is empty
exactly when `0` is the only vector satisfying `p`. -/
theorem spectrumOf_eq_empty_iff [HereditarilyLindelofSpace X] :
    P.spectrumOf p = ∅ ↔ ∀ f : H, p f → f = 0 := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_⟩
  · by_contra hf0
    have hdiag : P.diag f ≠ 0 := fun h0 ↦ hf0 <| by
      simpa [h0] using (P.diag_univ f).symm
    obtain ⟨t, ht⟩ := nonempty_support hdiag
    exact (h ▸ support_diag_subset_spectrumOf hf ht : t ∈ (∅ : Set X))
  · obtain ⟨f, hf, hpos⟩ := ht univ univ_mem
    simp [h f hf] at hpos

/-- On a hereditarily Lindelöf space, if no diagonal measure of a vector satisfying `p` charges a
singleton, the spectrum of `P` on these vectors is a perfect set: it is closed and has no isolated
points. -/
theorem perfect_spectrumOf [HereditarilyLindelofSpace X]
    (hp : ∀ f : H, p f → ∀ x : X, P.diag f {x} = 0) : Perfect (P.spectrumOf p) := by
  refine ⟨isClosed_spectrumOf P p, preperfect_iff_nhds.2 fun t ht U hU ↦ ?_⟩
  obtain ⟨f, hf, hpos⟩ := mem_spectrumOf_iff.1 ht U hU
  have hdiff : 0 < P.diag f (U \ {t}) := by
    rwa [measure_sdiff_null (hp f hf t)]
  obtain ⟨y, ⟨hyU, hyt⟩, hy⟩ := nonempty_inter_support_of_pos hdiff
  exact ⟨y, ⟨hyU, support_diag_subset_spectrumOf hf hy⟩, hyt⟩

/-! ### A single witnessing vector -/

section SingleVector

variable [OpensMeasurableSpace X]

/-- If no diagonal measure of a vector satisfying `p` charges `{t}` and `t ∈ P.spectrumOf p`, then
for a decreasing open neighbourhood basis `V` of `t` each `V n` contains an annulus `V n \ V m`,
with `n < m`, charged by the diagonal measure of a vector satisfying `p`. -/
private theorem exists_lt_diag_sdiff_ne_zero [T1Space X] (ht : t ∈ P.spectrumOf p)
    (hatom : ∀ g : H, p g → P.diag g {t} = 0) {V : ℕ → Set X}
    (hVo : ∀ n, IsOpen (V n)) (hV : (𝓝 t).HasAntitoneBasis V) (n : ℕ) :
    ∃ m, n < m ∧ ∃ g : H, p g ∧ P.diag g (V n \ V m) ≠ 0 := by
  have hVinter : ⋂ n, V n = {t} := by simpa using biInter_basis_nhds hV.toHasBasis
  obtain ⟨g, hg, hpos⟩ := mem_spectrumOf_iff.1 ht (V n) (hV.mem n)
  have hlim : Tendsto (fun m ↦ P.diag g (V m)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hVinter, hatom g hg] using
      tendsto_measure_iInter_atTop (μ := P.diag g)
        (fun m ↦ (hVo m).measurableSet.nullMeasurableSet) hV.antitone ⟨0, measure_ne_top _ _⟩
  obtain ⟨m, hnm, hm⟩ := ((eventually_gt_atTop n).and ((tendsto_order.1 hlim).2 _ hpos)).exists
  refine ⟨m, hnm, g, hg, ?_⟩
  rw [measure_sdiff (hV.antitone hnm.le) (hVo m).measurableSet.nullMeasurableSet
    (measure_ne_top _ _)]
  exact (tsub_pos_of_lt hm).ne'

/-- On a first countable `T₁` opens-measurable space a single vector witnesses membership in the
spectrum of `P` on the vectors satisfying `p`, provided `p` passes to every vector whose diagonal
measure is absolutely continuous with respect to a countable sum of diagonal measures of vectors
satisfying `p`: then `t ∈ P.spectrumOf p` exactly when `t` lies in the support of `P.diag f` for
some `f` satisfying `p`. -/
theorem mem_spectrumOf_iff_exists_mem_support [FirstCountableTopology X] [T1Space X]
    (hp : ∀ (g : ℕ → H) (f : H), (∀ n, p (g n)) → P.diag f ≪ Measure.sum (fun n ↦ P.diag (g n)) →
      p f) :
    t ∈ P.spectrumOf p ↔ ∃ f : H, p f ∧ t ∈ (P.diag f).support := by
  refine ⟨fun ht ↦ ?_, fun ⟨f, hf, hft⟩ ↦ support_diag_subset_spectrumOf hf hft⟩
  -- A vector satisfying `p` whose diagonal measure charges `{t}` witnesses membership.
  by_cases hatom : ∃ g : H, p g ∧ P.diag g {t} ≠ 0
  · obtain ⟨g, hg, hgt⟩ := hatom
    refine ⟨g, hg, (mem_support_iff_forall t).2 fun U hU ↦ ?_⟩
    exact (pos_iff_ne_zero.2 hgt).trans_le
      (measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hU)))
  simp only [not_exists, not_and, not_not] at hatom
  -- Otherwise use a decreasing open basis `V` at `t`; each `V n` is charged on an annulus.
  obtain ⟨V, hVo, hV⟩ := (nhds_basis_opens t).exists_antitone_subbasis
  choose m hm g hg hgV using exists_lt_diag_sdiff_ne_zero ht hatom (fun n ↦ (hVo n).2) hV
  -- Along the iterates `s k = m^[k] 0` the annuli `V (s k) \ V (s (k + 1))` are disjoint.
  set s : ℕ → ℕ := fun k ↦ m^[k] 0
  have hs_succ : ∀ k, s (k + 1) = m (s k) := fun k ↦ Function.iterate_succ_apply' m k 0
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun k ↦ hs_succ k ▸ hm (s k)
  set A : ℕ → Set X := fun k ↦ V (s k) \ V (s (k + 1))
  have hA : ∀ k, MeasurableSet (A k) := fun k ↦
    (hVo _).2.measurableSet.diff (hVo _).2.measurableSet
  have hd : Pairwise (Disjoint on A) := by
    refine (pairwise_disjoint_on A).2 fun i j hij ↦ ?_
    refine disjoint_left.2 fun x hxi hxj ↦ hxi.2 ?_
    exact hV.antitone (hs.monotone (Nat.succ_le_of_lt hij)) hxj.1
  obtain ⟨f, hf, hfA⟩ := P.exists_diag_absolutelyContinuous_sum_restrict_forall_diag_ne_zero hA hd
    (g := fun k ↦ g (s k)) fun k ↦ by simpa [A, hs_succ] using hgV (s k)
  refine ⟨f, hp (fun k ↦ g (s k)) f (fun k ↦ hg (s k)) (hf.trans ?_), ?_⟩
  · exact absolutelyContinuous_sum_left fun k ↦ (absolutelyContinuous_of_le restrict_le_self).trans
      (absolutelyContinuous_of_le (le_sum (fun k ↦ P.diag (g (s k))) k))
  refine (hV.toHasBasis.mem_measureSupport).2 fun i _ ↦ ?_
  refine (pos_iff_ne_zero.2 (hfA i)).trans_le (measure_mono ?_)
  exact sdiff_subset.trans (hV.antitone (hs.le_apply))

end SingleVector

/-- On the real line, `t ∈ P.spectrumOf p` exactly when for every `ε > 0` the interval
`(t - ε, t + ε)` is charged by the diagonal measure of a vector satisfying `p`. -/
theorem mem_spectrumOf_iff_forall_Ioo {P : ProjValMeasure ℝ H} {t : ℝ} :
    t ∈ P.spectrumOf p ↔ ∀ ε > 0, ∃ f : H, p f ∧ 0 < P.diag f (Ioo (t - ε) (t + ε)) := by
  simpa [Real.ball_eq_Ioo] using Metric.nhds_basis_ball.mem_spectrumOf_iff (P := P) (p := p)

/-- On the real line, `t` lies in the spectrum of `P` on a subspace `U` exactly when for every
`ε > 0` the projection of `(t - ε, t + ε)` does not vanish on `U`, that is, `P((t - ε, t + ε)) Q`
is nonzero for the orthogonal projection `Q` onto `U`. -/
theorem mem_spectrumOf_mem_iff_forall_Ioo {P : ProjValMeasure ℝ H} {U : Submodule ℂ H}
    [U.HasOrthogonalProjection] {t : ℝ} :
    t ∈ P.spectrumOf (· ∈ U) ↔
      ∀ ε > 0, P.proj (Ioo (t - ε) (t + ε)) measurableSet_Ioo * U.starProjection ≠ 0 :=
  mem_spectrumOf_iff_forall_Ioo.trans (forall₂_congr fun _ _ ↦ P.exists_mem_diag_pos_iff _)

end ProjValMeasure
end TauCeti
