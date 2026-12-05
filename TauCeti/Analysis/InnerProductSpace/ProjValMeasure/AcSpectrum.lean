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
# The absolutely continuous spectrum of a projection-valued measure

Let `P` be a projection-valued measure on a topological measurable space `X`, for instance the
spectral measure of a self-adjoint operator on `ℝ`, and let `ν` be a reference measure, for
instance Lebesgue measure. A vector `f` is of absolutely continuous type when its diagonal
measure `μ_f = P.diag f` is absolutely continuous with respect to `ν`. The *absolutely continuous
spectrum* `σ_ac(P)` is the support of `P` on these vectors: `t ∈ σ_ac(P)` when every neighbourhood
of `t` is charged by `μ_f` for some `f` of absolutely continuous type. For the spectral measure of
a self-adjoint operator `A` and `ν` Lebesgue measure, this is expected to be the spectrum of the
absolutely continuous part of `A`; that identification is not proved here.

No separability of the Hilbert space and no maximal spectral vector are assumed. The vectors of
absolutely continuous type need not be the range of a spectral projection, and the definition
quantifies over them directly.

## Main results

* `TauCeti.ProjValMeasure.acSpectrum`: the absolutely continuous spectrum.
* `TauCeti.ProjValMeasure.isClosed_acSpectrum`: `σ_ac(P)` is closed.
* `TauCeti.ProjValMeasure.acSpectrum_eq_empty_iff`: on a hereditarily Lindelöf space, `σ_ac(P)`
  is empty exactly when `0` is the only vector of absolutely continuous type.
* `TauCeti.ProjValMeasure.mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv`: for `σ`-finite
  `ν`, `t ∈ σ_ac(P)` exactly when every neighbourhood of `t` carries absolutely continuous mass
  `ν.withDensity (μ_f.rnDeriv ν)` of some vector `f`.
* `TauCeti.ProjValMeasure.mem_acSpectrum_iff_exists_mem_support` and
  `TauCeti.ProjValMeasure.mem_acSpectrum_iff_exists_mem_support_withDensity_rnDeriv`: on a first
  countable `T₁` opens-measurable space a single vector witnesses membership; if moreover `ν` is
  `σ`-finite, `σ_ac(P)` is the union of the supports of the absolutely continuous parts of the
  diagonal measures.
* `TauCeti.ProjValMeasure.perfect_acSpectrum`: on a hereditarily Lindelöf space, if `ν` has zero
  singleton masses, `σ_ac(P)` is closed with no isolated points.
* `TauCeti.ProjValMeasure.subset_acSpectrum_iff_of_isOpen`,
  `TauCeti.ProjValMeasure.disjoint_acSpectrum_iff_of_isOpen` and
  `TauCeti.ProjValMeasure.Icc_subset_acSpectrum_iff`: for `σ`-finite `ν`, criteria for an open
  set or a closed interval to lie in, or (on a hereditarily Lindelöf space) to avoid, `σ_ac(P)`
  in terms of the absolutely continuous parts of the diagonal measures.

## Implementation notes

The single-vector characterisation glues countably many vectors. Given a decreasing open
neighbourhood basis `V_n` of `t`, each `V_n` is charged by some vector of absolutely continuous
type, which then charges an annulus `V_n \ V_m` because it does not charge `{t}`. The annuli
along a suitable subsequence are pairwise disjoint, and
`TauCeti.ProjValMeasure.exists_diag_absolutelyContinuous_forall_diag_ne_zero` produces one vector
of absolutely continuous type charging all of them.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, Lemma 3.15 and (3.85).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VII.2.
-/

public section

open MeasureTheory Measure Filter Set Function Topology
open scoped ENNReal

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **absolutely continuous spectrum** of a projection-valued measure `P` relative to a
reference measure `ν`: the points `t` every neighbourhood of which is charged by the diagonal
measure `P.diag f` of some vector `f` whose diagonal measure is absolutely continuous with
respect to `ν`. -/
def acSpectrum (P : ProjValMeasure X H) (ν : Measure X) : Set X :=
  {t | ∀ U ∈ 𝓝 t, ∃ f : H, P.diag f ≪ ν ∧ 0 < P.diag f U}

variable {P : ProjValMeasure X H} {ν : Measure X} {t : X}

/-- Unfolding lemma for `TauCeti.ProjValMeasure.acSpectrum`. -/
theorem mem_acSpectrum_iff :
    t ∈ P.acSpectrum ν ↔ ∀ U ∈ 𝓝 t, ∃ f : H, P.diag f ≪ ν ∧ 0 < P.diag f U :=
  Iff.rfl

/-- Membership in the absolutely continuous spectrum can be tested on a basis of
neighbourhoods. -/
theorem _root_.Filter.HasBasis.mem_acSpectrum_iff {ι : Sort*} {p : ι → Prop} {s : ι → Set X}
    (hs : (𝓝 t).HasBasis p s) :
    t ∈ P.acSpectrum ν ↔ ∀ i, p i → ∃ f : H, P.diag f ≪ ν ∧ 0 < P.diag f (s i) := by
  refine ⟨fun h i hi ↦ h _ (hs.mem_of_mem hi), fun h U hU ↦ ?_⟩
  obtain ⟨i, hi, hiU⟩ := hs.mem_iff.1 hU
  obtain ⟨f, hf, hpos⟩ := h i hi
  exact ⟨f, hf, hpos.trans_le (measure_mono hiU)⟩

/-- The support of the diagonal measure of a vector of absolutely continuous type lies in the
absolutely continuous spectrum. -/
theorem support_diag_subset_acSpectrum {f : H} (hf : P.diag f ≪ ν) :
    (P.diag f).support ⊆ P.acSpectrum ν :=
  fun _ ht U hU ↦ ⟨f, hf, (mem_support_iff_forall _).1 ht U hU⟩

/-- The absolutely continuous spectrum is closed. -/
theorem isClosed_acSpectrum (P : ProjValMeasure X H) (ν : Measure X) :
    IsClosed (P.acSpectrum ν) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht ↦ ?_)
  simp only [mem_compl_iff, mem_acSpectrum_iff, not_forall, not_exists, not_and, not_lt,
    nonpos_iff_eq_zero] at ht
  obtain ⟨U, hU, hU0⟩ := ht
  filter_upwards [eventually_mem_nhds_iff.2 hU] with s hs hsσ
  obtain ⟨f, hf, hpos⟩ := hsσ U hs
  exact hpos.ne' (hU0 f hf)

/-- On a hereditarily Lindelöf space, the absolutely continuous spectrum is empty exactly when
`0` is the only vector whose diagonal measure is absolutely continuous. -/
theorem acSpectrum_eq_empty_iff [HereditarilyLindelofSpace X] :
    P.acSpectrum ν = ∅ ↔ ∀ f : H, P.diag f ≪ ν → f = 0 := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_⟩
  · by_contra hf0
    have hdiag : P.diag f ≠ 0 := fun h0 ↦ hf0 <| by
      simpa [h0] using (P.diag_univ f).symm
    obtain ⟨t, ht⟩ := nonempty_support hdiag
    exact (h ▸ support_diag_subset_acSpectrum hf ht : t ∈ (∅ : Set X))
  · obtain ⟨f, hf, hpos⟩ := ht univ univ_mem
    simp [h f hf] at hpos

/-! ### Absolutely continuous parts -/

/-- The support of the absolutely continuous part of any diagonal measure lies in the absolutely
continuous spectrum. -/
theorem support_withDensity_rnDeriv_diag_subset_acSpectrum (f : H) :
    (ν.withDensity ((P.diag f).rnDeriv ν)).support ⊆ P.acSpectrum ν := by
  obtain ⟨g, hg⟩ := P.exists_diag_eq_withDensity_rnDeriv ν f
  rw [← hg]
  exact support_diag_subset_acSpectrum (hg ▸ withDensity_absolutelyContinuous _ _)

/-- For `σ`-finite `ν`, a point lies in the absolutely continuous spectrum exactly when every
neighbourhood of it carries absolutely continuous mass of some diagonal measure. -/
theorem mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv [SigmaFinite ν] :
    t ∈ P.acSpectrum ν ↔
      ∀ U ∈ 𝓝 t, ∃ f : H, 0 < ν.withDensity ((P.diag f).rnDeriv ν) U := by
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨f, hf, hpos⟩ := h U hU
    exact ⟨f, by rwa [Measure.withDensity_rnDeriv_eq _ _ hf]⟩
  · obtain ⟨f, hpos⟩ := h U hU
    obtain ⟨g, hg⟩ := P.exists_diag_eq_withDensity_rnDeriv ν f
    exact ⟨g, hg ▸ withDensity_absolutelyContinuous _ _, hg ▸ hpos⟩

/-! ### Perfectness and interval criteria -/

/-- On a hereditarily Lindelöf space, if the reference measure has zero singleton masses, the
absolutely continuous spectrum is a perfect set: it is closed and has no isolated points. -/
theorem perfect_acSpectrum [HereditarilyLindelofSpace X] [NullSingletonClass ν] :
    Perfect (P.acSpectrum ν) := by
  refine ⟨isClosed_acSpectrum P ν, preperfect_iff_nhds.2 fun t ht U hU ↦ ?_⟩
  obtain ⟨f, hf, hpos⟩ := ht U hU
  have hdiff : 0 < P.diag f (U \ {t}) := by
    rwa [measure_sdiff_null (hf (measure_singleton t))]
  obtain ⟨y, ⟨hyU, hyt⟩, hy⟩ := nonempty_inter_support_of_pos hdiff
  exact ⟨y, ⟨hyU, support_diag_subset_acSpectrum hf hy⟩, hyt⟩

/-- For `σ`-finite `ν`, an open set lies in the absolutely continuous spectrum exactly when each
of its nonempty open subsets carries absolutely continuous mass of some diagonal measure. -/
theorem subset_acSpectrum_iff_of_isOpen [SigmaFinite ν] {U : Set X} (hU : IsOpen U) :
    U ⊆ P.acSpectrum ν ↔ ∀ J : Set X, IsOpen J → J.Nonempty → J ⊆ U →
      ∃ f : H, 0 < ν.withDensity ((P.diag f).rnDeriv ν) J := by
  refine ⟨fun h J hJ ⟨s, hs⟩ hJU ↦ ?_, fun h t htU ↦ ?_⟩
  · exact mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv.1 (h (hJU hs)) J (hJ.mem_nhds hs)
  · refine mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv.2 fun W hW ↦ ?_
    obtain ⟨f, hf⟩ := h (interior W ∩ U) (isOpen_interior.inter hU)
      ⟨t, mem_interior_iff_mem_nhds.2 hW, htU⟩ inter_subset_right
    exact ⟨f, hf.trans_le (measure_mono (inter_subset_left.trans interior_subset))⟩

/-- On a hereditarily Lindelöf space, for `σ`-finite `ν`, an open set avoids the absolutely
continuous spectrum exactly when it carries no absolutely continuous mass of any diagonal
measure. -/
theorem disjoint_acSpectrum_iff_of_isOpen [HereditarilyLindelofSpace X] [SigmaFinite ν]
    {U : Set X} (hU : IsOpen U) :
    Disjoint (P.acSpectrum ν) U ↔ ∀ f : H, ν.withDensity ((P.diag f).rnDeriv ν) U = 0 := by
  refine ⟨fun h f ↦ ?_, fun h ↦ disjoint_left.2 fun t ht htU ↦ ?_⟩
  · by_contra hf
    obtain ⟨y, hyU, hy⟩ := nonempty_inter_support_of_pos (pos_iff_ne_zero.2 hf)
    exact disjoint_left.1 h (support_withDensity_rnDeriv_diag_subset_acSpectrum f hy) hyU
  · obtain ⟨f, hf⟩ :=
      mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv.1 ht U (hU.mem_nhds htU)
    exact hf.ne' (h f)

/-! ### A single witnessing vector -/

section SingleVector

variable [OpensMeasurableSpace X]

/-- If no absolutely continuous diagonal measure charges `{t}` and `t ∈ σ_ac(P)`, then for a
decreasing open neighbourhood basis `V` of `t` each `V n` contains an annulus `V n \ V m`, with
`n < m`, charged by an absolutely continuous diagonal measure. -/
private theorem exists_lt_diag_sdiff_ne_zero [T1Space X] (ht : t ∈ P.acSpectrum ν)
    (hatom : ∀ g : H, P.diag g ≪ ν → P.diag g {t} = 0) {V : ℕ → Set X}
    (hVo : ∀ n, IsOpen (V n)) (hV : (𝓝 t).HasAntitoneBasis V) (n : ℕ) :
    ∃ m, n < m ∧ ∃ g : H, P.diag g ≪ ν ∧ P.diag g (V n \ V m) ≠ 0 := by
  have hVinter : ⋂ n, V n = {t} := by simpa using biInter_basis_nhds hV.toHasBasis
  obtain ⟨g, hg, hpos⟩ := ht (V n) (hV.mem n)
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
absolutely continuous spectrum: `t ∈ σ_ac(P)` exactly when `t` lies in the support of
`P.diag f` for some `f` whose diagonal measure is absolutely continuous. -/
theorem mem_acSpectrum_iff_exists_mem_support [FirstCountableTopology X] [T1Space X] :
    t ∈ P.acSpectrum ν ↔ ∃ f : H, P.diag f ≪ ν ∧ t ∈ (P.diag f).support := by
  refine ⟨fun ht ↦ ?_, fun ⟨f, hf, hft⟩ ↦ support_diag_subset_acSpectrum hf hft⟩
  -- An atom at `t` of an absolutely continuous diagonal measure witnesses membership.
  by_cases hatom : ∃ g : H, P.diag g ≪ ν ∧ P.diag g {t} ≠ 0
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
  obtain ⟨f, hf, hfA⟩ := P.exists_diag_absolutelyContinuous_forall_diag_ne_zero hA hd
    (fun k ↦ hg (s k)) fun k ↦ by simpa [A, hs_succ] using hgV (s k)
  refine ⟨f, hf, (hV.toHasBasis.mem_measureSupport).2 fun i _ ↦ ?_⟩
  refine (pos_iff_ne_zero.2 (hfA i)).trans_le (measure_mono ?_)
  exact sdiff_subset.trans (hV.antitone (hs.le_apply))

/-- On a first countable `T₁` opens-measurable space, for `σ`-finite `ν`, `t ∈ σ_ac(P)` exactly
when `t` lies in the support of the absolutely continuous part `ν.withDensity (μ_f.rnDeriv ν)` of
a single diagonal measure. -/
theorem mem_acSpectrum_iff_exists_mem_support_withDensity_rnDeriv [FirstCountableTopology X]
    [T1Space X] [SigmaFinite ν] :
    t ∈ P.acSpectrum ν ↔ ∃ f : H, t ∈ (ν.withDensity ((P.diag f).rnDeriv ν)).support := by
  refine ⟨fun ht ↦ ?_, fun ⟨f, hf⟩ ↦ support_withDensity_rnDeriv_diag_subset_acSpectrum f hf⟩
  obtain ⟨f, hf, hft⟩ := mem_acSpectrum_iff_exists_mem_support.1 ht
  exact ⟨f, by rwa [Measure.withDensity_rnDeriv_eq _ _ hf]⟩

end SingleVector

/-! ### Spectral measures on the real line -/

section Real

variable {P : ProjValMeasure ℝ H} {ν : Measure ℝ}

/-- On the real line, `t ∈ σ_ac(P)` exactly when for every `ε > 0` the interval
`(t - ε, t + ε)` is charged by an absolutely continuous diagonal measure. -/
theorem mem_acSpectrum_iff_forall_Ioo {t : ℝ} :
    t ∈ P.acSpectrum ν ↔
      ∀ ε > 0, ∃ f : H, P.diag f ≪ ν ∧ 0 < P.diag f (Ioo (t - ε) (t + ε)) := by
  simpa [Real.ball_eq_Ioo] using Metric.nhds_basis_ball.mem_acSpectrum_iff (P := P) (ν := ν)

/-- The interval criterion: for `σ`-finite `ν` and `a < b`, the closed interval `[a, b]` lies in
the absolutely continuous spectrum exactly when every nonempty open subset of `(a, b)` carries
absolutely continuous mass of some diagonal measure. -/
theorem Icc_subset_acSpectrum_iff [SigmaFinite ν] {a b : ℝ} (hab : a < b) :
    Icc a b ⊆ P.acSpectrum ν ↔ ∀ J : Set ℝ, IsOpen J → J.Nonempty → J ⊆ Ioo a b →
      ∃ f : H, 0 < ν.withDensity ((P.diag f).rnDeriv ν) J := by
  rw [← subset_acSpectrum_iff_of_isOpen isOpen_Ioo, ← closure_Ioo hab.ne,
    (isClosed_acSpectrum P ν).closure_subset_iff]

end Real

end ProjValMeasure
end TauCeti
