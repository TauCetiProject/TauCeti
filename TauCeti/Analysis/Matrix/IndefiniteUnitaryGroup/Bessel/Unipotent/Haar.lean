/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FreeEntries
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.LevelDilation
public import TauCeti.GroupTheory.SemidirectProduct.Graph
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
public import TauCeti.MeasureTheory.Measure.Haar.SemidirectGraph
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.MeasureTheory.Group.Prod
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Bases
public import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Haar measures on the unipotent Bessel groups `U⁰ ⊆ U`, with orbit cutoffs

Let `U⁰ = TauCeti.besselU0 ϱ (middleGram N)` be the group of complex isometries of the split form
of `diag(1_κ, -N)` that are block unitriangular for the levels and fix the frame, for `N ≠ 0`, and
let `μ⁰ = TauCeti.besselU0Volume ϱ κ N` be the pull-back of Lebesgue measure along the free entries
`c = (c₁, c₂, c₃)` (`Matrix.besselFreeEntries`).

In the free entries the product of `U⁰` is a skew translation
(`TauCeti.besselFreeEntries_mul`): `c(uv) = c(u) + c(v) + (0, q(c₁(u), c₁(v)))`, where the
correction `q(x, y)` (`TauCeti.besselFreeCoordsMulCorrection`) has the entries
`-Σ_i x_{ai} conj(y_{bi})` for `a < b` and `-Im Σ_i x_{ai} conj(y_{ai})` for `a < ϱ`; this is the
composition law `μ(uv) = μ(u) + μ(v) + ω(u)ᴴ ω(v)` of the coordinates `(ω, μ)` of `U⁰`, read in the
free entries. So left and right translations by an element of `U⁰` act on the free entries by maps
of the form `(x, y) ↦ (x + a, y + g(x))`, which preserve Lebesgue measure. Hence `μ⁰` is a left
and right invariant Haar measure on `U⁰`; it is σ-finite (`TauCeti.sigmaFinite_besselU0Volume`)
and, being two-sided invariant, invariant under inversion.

`U⁰` is closed in the unitary group `G_N` of the split form (`Matrix.isClosed_besselU0`), and `G_N`
is a closed subset of the matrices. So the action of `U⁰` on `G_N` by left multiplication is proper,
and `G_N` is σ-compact: the action has an orbit cutoff for `μ⁰`, a measurable
`β : G_N → ℝ≥0∞` with `∫⁻ u, β (u • y) ∂μ⁰ = 1` for every `y`. For `N = 1`, `G_N` is the real group
`G₁`: for an s-finite `U⁰`-invariant measure `μ` on `G₁`, the measure `μ⁰.cutoffMeasure μ` computes
the integrals over `U⁰ \ G₁` of measurable `U⁰`-invariant functions. The invariance properties and
the cutoff are instances, for `N` with `[NeZero N]`. With the canonical σ-algebras on `U⁰` and
`G_N`, which are Borel (`Units.borelSpace`), the invariance instances are found by instance search.

Every Haar measure `ν` on the unipotent Bessel group `U = TauCeti.besselU ϱ (middleGram N)` is
also right invariant and invariant under inversion, the action of `U` on `G_N` by left
multiplication has an orbit cutoff for `ν`, and conjugation by the image of the embedding
`ι = TauCeti.splitInclusion ϱ N` of `U(κ)` preserves `ν`. Conjugation by an element normalising
`U` scales `ν` by a positive factor, multiplicative in the element, and the conjugations of
`MeasureTheory.Measure.measurePreserving_normalizerConj_of_forall_exists_conj_mem` keep `ν`: a
level dilation `d` (`TauCeti.exists_levelDilation`) normalises `U` and brings any given `u ∈ U`
into the compact set of the elements of `U` with entries of norm at most `1 + r`, and the image of
`ι` is compact. These are instances, for `N` with `[NeZero N]`, except for the conjugation
invariance, which is stated for the conjugation action `Subgroup.semidirectGraphAction` of `U(κ)`
on `U`. For `N = 1` and an s-finite left invariant measure `μ` on `G₁`, the measure
`ν.cutoffMeasure μ` computes the integrals over `U \ G₁` of measurable `U`-invariant functions.

For `N ≠ 0`, conjugation by the image of `ι` also preserves `μ⁰` on `U⁰`. Hence, for an s-finite
measure `μ` on `U(κ)` invariant under inversion, the measure `μ⁰ × μ` on the group `U⁰ ι(U(κ))`,
in the coordinates `(u, h) ↦ u ι(h)`, is invariant under inversion.

## Main results

* `TauCeti.isHaarMeasure_besselU0Volume`, `TauCeti.isMulRightInvariant_besselU0Volume`,
  `TauCeti.isInvInvariant_besselU0Volume`: `μ⁰` is a left Haar measure that is right invariant and
  invariant under inversion.
* `TauCeti.hasOrbitCutoff_besselU0Volume`: the action of `U⁰` on `G_N` by left multiplication has
  an orbit cutoff for `μ⁰`.
* `TauCeti.isMulRightInvariant_of_isHaarMeasure_besselU`,
  `TauCeti.isInvInvariant_of_isHaarMeasure_besselU`: every Haar measure on `U` is right invariant
  and invariant under inversion.
* `TauCeti.regular_of_isHaarMeasure_of_isClosed`: Haar measures on a closed subgroup of the unitary
  group are regular.
* `TauCeti.measurePreserving_semidirectGraphAction_splitInclusion_of_isClosed`: conjugation by
  `ι(h)`, for `h ∈ U(κ)`, preserves every Haar measure on a closed subgroup normalised by `ι`.
* `TauCeti.measurePreserving_semidirectGraphAction_splitInclusion`: conjugation by `ι(h)`, for
  `h ∈ U(κ)`, preserves every Haar measure on `U`.
* `TauCeti.hasOrbitCutoff_of_isHaarMeasure_besselU`: the action of `U` on `G_N` by left
  multiplication has an orbit cutoff for every Haar measure on `U`.
* `TauCeti.measurePreserving_semidirectGraphAction_splitInclusion_besselU0Volume`: conjugation by
  `ι(h)` preserves `μ⁰`.
* `TauCeti.measurePreserving_semidirectGraphAction_inv_inv_besselU0Volume_prod`: inversion on
  `U⁰ ι(U(κ))` preserves `μ⁰ × μ`.

## References

* The statements follow the Lean project grh-lean (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`, declarations
  `New.RealPlace.IsUnimodularHaar`, `New.RealPlace.isUnimodularHaar_besselHaar₀`,
  `New.RealPlace.exists_measurePreserving_freeEntries` and
  `New.RealPlace.IsUnimodularHaar.of_freeEntries`. There right invariance comes from right
  translations acting on the free entries through a unitriangular linear map, and the other
  properties from the uniqueness of Haar measure and the invariance of Haar measures under
  conjugation by the Bessel subgroup; here both translations are skew translations of the free
  entries, read off from the composition law of the coordinates `(ω, μ)`, and inversion invariance
  follows from two-sided invariance. The orbit cutoff comes from the existence of cutoffs for
  proper actions (`MeasureTheory.hasOrbitCutoff_of_properSMul`), as there.
* The statements about `U` follow the same project, in the community repository
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean) at revision `bc0e48a9c6`, file
  `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`, declarations
  `New.RealPlace.measurePreserving_conj_bessel` and the instance
  `New.RealPlace.IsUnimodularHaar New.Shape.besselHaar`, for the measure `besselHaar` defined in
  `src/Lib/DiscreteSeries/Bessel/Basic.lean` and used in `New.besselQuotMeasure`. There they are
  proved for one measure, the image of Lebesgue measure under a parametrisation of `U`, for
  `N = 1`, and conjugation invariance for the whole Bessel subgroup; here they are proved for every
  Haar measure on `U`, with a compact set in place of a norm bound.
* The conjugation and inversion invariance on `U⁰ ι(U(κ))` adapt the inversion of the measure on
  the fixer of the frame in the proof of `New.RealPlace.lintegral_lintegral_gramSection_le`, in
  `src/New/Spanning/Bessel/SobolevBound.lean` of the community repository at revision
  `bc0e48a9c6`.
* H. Xue, *Bessel models for real unitary groups: the tempered case*, Duke Math. J. 172 (2023).
* R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the Archimedean case*, Astérisque 418 (2020), for the Bessel subgroups of unitary groups
  and their Haar measures.
-/

public section

open Matrix MeasureTheory Measure

namespace TauCeti

section BesselU0

/-! ### Invariance of `μ⁰` -/

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ} [NeZero N]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))]

/-- A self-map of `U⁰` that acts on the free entries by a skew translation
`(x, y) ↦ (x + a, y + g(x))`, with `g` continuous, preserves `μ⁰`: skew translations preserve
Lebesgue measure. -/
private theorem measurePreserving_besselU0Volume_of_skew (a : Fin ϱ → κ → ℂ)
    {g : (Fin ϱ → κ → ℂ) → ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ)}
    (hg : Continuous g)
    {f : besselU0 ϱ (middleGram (κ := κ) N) → besselU0 ϱ (middleGram (κ := κ) N)}
    (hf : ∀ u, besselFreeEntries ((f u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      ((besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1 + a,
        (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).2 +
          g (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1)) :
    MeasurePreserving f (besselU0Volume ϱ κ N) (besselU0Volume ϱ κ N) := by
  have hS : MeasurePreserving (fun c : BesselFreeCoords ϱ κ ↦ (c.1 + a, c.2 + g c.1)) :=
    measurePreserving_skew_add_right volume volume a hg.measurable
  have he := measurePreserving_besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)
  refine he.comp_left_iff.mp ?_
  have hfe : (besselU0FreeEntriesHomeomorph (NeZero.ne N)).toMeasurableEquiv ∘ f =
      (fun c : BesselFreeCoords ϱ κ ↦ (c.1 + a, c.2 + g c.1)) ∘
        (besselU0FreeEntriesHomeomorph (NeZero.ne N)).toMeasurableEquiv :=
    funext fun u ↦ by simp [hf]
  rw [hfe]
  exact hS.comp he

/-- **`μ⁰` is a left Haar measure on `U⁰`.** Left translation by `u` acts on the free entries by
`(x, y) ↦ (x + c₁(u), y + c₂₃(u) + q(c₁(u), x))`. -/
instance isHaarMeasure_besselU0Volume : (besselU0Volume ϱ κ N).IsHaarMeasure := by
  have hm : (besselU0Volume ϱ κ N).IsMulLeftInvariant := ⟨fun u ↦ by
    obtain ⟨c, hc⟩ : ∃ c, besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = c := ⟨_, rfl⟩
    refine (measurePreserving_besselU0Volume_of_skew c.1
      (g := fun x ↦ c.2 + besselFreeCoordsMulCorrection c.1 x) (by fun_prop) fun v ↦ ?_).map_eq
    rw [besselFreeEntries_mul, hc]
    exact Prod.ext (by simp [add_comm]) (by simp only [Prod.snd_add]; abel)⟩
  rw [besselU0Volume_eq_map ϱ κ (NeZero.ne N)] at hm ⊢
  have := (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).symm.continuous
    |>.isOpenPosMeasure_map (μ := volume)
      (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).symm.surjective
  have := IsFiniteMeasureOnCompacts.map volume
    (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).symm
  exact {}

/-- **`μ⁰` is right invariant.** Right translation by `u` acts on the free entries by
`(x, y) ↦ (x + c₁(u), y + c₂₃(u) + q(x, c₁(u)))`. -/
instance isMulRightInvariant_besselU0Volume : (besselU0Volume ϱ κ N).IsMulRightInvariant :=
  ⟨fun u ↦ by
    obtain ⟨c, hc⟩ : ∃ c, besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = c := ⟨_, rfl⟩
    refine (measurePreserving_besselU0Volume_of_skew c.1
      (g := fun x ↦ c.2 + besselFreeCoordsMulCorrection x c.1) (by fun_prop) fun v ↦ ?_).map_eq
    rw [besselFreeEntries_mul, hc]
    exact Prod.ext (by simp) (by simp only [Prod.snd_add]; abel)⟩

/-- **`μ⁰` is invariant under inversion**, being left and right invariant. -/
instance isInvInvariant_besselU0Volume : (besselU0Volume ϱ κ N).IsInvInvariant :=
  isInvInvariant_of_isMulRightInvariant _

/-! ### The orbit cutoff -/

/-- **The action of `U⁰` on the unitary group `G_N` of the split form by left multiplication has an
orbit cutoff for `μ⁰`**: a measurable `β : G_N → ℝ≥0∞` with `∫⁻ u, β (u • y) ∂μ⁰ = 1` for every
`y`. -/
instance hasOrbitCutoff_besselU0Volume
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))] :
    HasOrbitCutoff (besselU0Volume ϱ κ N)
      (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :=
  Subgroup.hasOrbitCutoff_of_isClosed _

end BesselU0

/-! ### Conjugation by `ι(U(κ))` -/

section SplitInclusionConj

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ} [NeZero N]
  {V : Subgroup (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
  [IsClosed (V : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))]
  [MeasurableSpace V] [BorelSpace V]

/-- Haar measures on a closed subgroup `V` of the unitary group of `splitGram ϱ (middleGram N)`,
such as `U` or `U⁰`, are regular, as `V` is locally compact and metrizable. -/
theorem regular_of_isHaarMeasure_of_isClosed (ν : Measure V) [ν.IsHaarMeasure] : ν.Regular := by
  have : TopologicalSpace.PseudoMetrizableSpace
      (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :=
    .subtype (X := GL (BesselIndex ϱ κ) ℂ) (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
  have : TopologicalSpace.PseudoMetrizableSpace V :=
    .subtype (X := unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) V
  have : LocallyCompactSpace V := (IsClosed.isClosedEmbedding_subtypeVal ‹_›).locallyCompactSpace
  infer_instance

/-- **Conjugation by `ι(U(κ))` preserves Haar measures.** Let `V` be a closed subgroup of the
unitary group of `splitGram ϱ (middleGram N)` normalised by the image of `ι`, such as `U` or `U⁰`.
For `h ∈ U(κ)`, the automorphism `u ↦ ι(h) u ι(h)⁻¹` of `V` preserves every Haar measure `ν` on
`V`: the image of `ι` is a compact group normalising `V`. -/
theorem measurePreserving_semidirectGraphAction_splitInclusion_of_isClosed (ν : Measure V)
    [ν.IsHaarMeasure] (hV : ∀ h : unitaryGroup κ ℂ, splitInclusion ϱ N h ∈
      Subgroup.normalizer (V : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))))
    (h : unitaryGroup κ ℂ) :
    MeasurePreserving (V.semidirectGraphAction (splitInclusion ϱ N) hV h) ν ν := by
  have hT : (splitInclusion (κ := κ) ϱ N).range ≤ Subgroup.normalizer (V : Set _) := by
    rintro _ ⟨h, rfl⟩
    exact hV h
  have := regular_of_isHaarMeasure_of_isClosed ν
  have : LocallyCompactSpace V := (IsClosed.isClosedEmbedding_subtypeVal ‹_›).locallyCompactSpace
  have h_mp := measurePreserving_normalizerConj_of_forall_exists_conj_mem ν hT
    (isCompact_range (continuous_splitInclusion ϱ N)) (fun t ht ↦ ⟨1, one_mem _, by simpa using ht⟩)
    (MonoidHom.mem_range.2 ⟨h, rfl⟩)
  convert h_mp using 1
  ext u
  simp [Subgroup.semidirectGraphAction_apply_val]

end SplitInclusionConj

/-! ### Haar measures on `U` -/

section BesselU

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ} [NeZero N]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) N))]
  (ν : Measure (besselU ϱ (middleGram (κ := κ) N))) [ν.IsHaarMeasure]

/-- Haar measures on `U` are regular, as `U` is metrizable and σ-compact. -/
instance regular_of_isHaarMeasure_besselU : ν.Regular :=
  regular_of_isHaarMeasure_of_isClosed ν

open scoped Matrix.Norms.L2Operator in
/-- **Haar measures on `U` are right invariant.** For `u ∈ U`, conjugation by the level dilation
`d = diag(T ^ (ϱ - level i))` with `T = max 1 ‖u‖` multiplies the entries of `u` above the levels
by `T ^ (level i - level j)`, so `d⁻¹ u d` lies in the compact set of the elements of `U` whose
entries have norm at most `1 + r`, with `r` the size of the basis; and `d` normalises `U`. -/
instance isMulRightInvariant_of_isHaarMeasure_besselU : ν.IsMulRightInvariant := by
  let mat (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ := ((g : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
  have hG := unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (NeZero.ne N).isUnit))
  let r : ℝ := 1 + Fintype.card (BesselIndex ϱ κ)
  have hS : IsCompact ((besselU ϱ (middleGram (κ := κ) N) : Set _) ∩
      mat ⁻¹' (Metric.closedBall (0 : ℂ) r).matrix) :=
    (hG.isCompact_preimage (isCompact_closedBall 0 r).matrix).inter_left
      (isClosed_besselU (middleGram (κ := κ) N))
  refine Measure.isMulRightInvariant_of_forall_exists_conj_mem ν hS fun u hu ↦ ?_
  obtain ⟨d, hd_entry, hd_norm⟩ :=
    exists_levelDilation (ϱ := ϱ) (middleGram (κ := κ) N) (le_max_left 1 ‖mat u‖)
  have hT : ((max 1 ‖mat u‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (one_pos.trans_le (le_max_left _ _)).ne'
  have hd := mem_normalizer_besselU_of_forall_inv_mul_mul_apply hT hd_entry
  refine ⟨d, hd, (Subgroup.mem_normalizer_iff''.1 hd u).1 hu, fun i j ↦ ?_⟩
  -- the entries of `d⁻¹ u d` are bounded by its norm
  have h_le : ‖mat u‖ / max 1 ‖mat u‖ ≤ 1 :=
    div_le_one_of_le₀ (le_max_right _ _) (one_pos.trans_le (le_max_left _ _)).le
  rw [mem_closedBall_zero_iff]
  calc ‖mat (d⁻¹ * u * d) i j‖ ≤ ‖mat (d⁻¹ * u * d)‖ := norm_apply_le_l2_opNorm _ i j
    _ ≤ 1 + Fintype.card (BesselIndex ϱ κ) * (‖mat u‖ / max 1 ‖mat u‖) := by
      rw [← mul_div_assoc]
      exact hd_norm u hu
    _ ≤ r := by
      grw [h_le, mul_one]

/-- **Haar measures on `U` are invariant under inversion**, being left and right invariant. -/
instance isInvInvariant_of_isHaarMeasure_besselU : ν.IsInvInvariant :=
  isInvInvariant_of_isMulRightInvariant ν

/-- **Conjugation by `ι(U(κ))` preserves Haar measures on `U`.** For `h ∈ U(κ)`, the automorphism
`u ↦ ι(h) u ι(h)⁻¹` of `U` preserves every Haar measure `ν` on `U`: the image of `ι` is a compact
group normalising `U`. -/
theorem measurePreserving_semidirectGraphAction_splitInclusion
    (hU : ∀ h : unitaryGroup κ ℂ, splitInclusion ϱ N h ∈
      Subgroup.normalizer (besselU ϱ (middleGram (κ := κ) N) : Set _)) (h : unitaryGroup κ ℂ) :
    MeasurePreserving
      ((besselU ϱ (middleGram (κ := κ) N)).semidirectGraphAction (splitInclusion ϱ N) hU h)
      ν ν :=
  measurePreserving_semidirectGraphAction_splitInclusion_of_isClosed ν hU h

/-- **The action of `U` on `G_N` by left multiplication has an orbit cutoff** for every Haar
measure `ν` on `U`: a measurable `β : G_N → ℝ≥0∞` with `∫⁻ u, β (u • y) ∂ν = 1` for every `y`. -/
instance hasOrbitCutoff_of_isHaarMeasure_besselU
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))] :
    HasOrbitCutoff ν (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :=
  Subgroup.hasOrbitCutoff_of_isClosed ν

end BesselU

/-! ### Conjugation and inversion on the fixer `U⁰ ι(U(κ))` -/

section BesselU0Conj

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ} [NeZero N]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))]

/-- **Conjugation by `ι(U(κ))` preserves `μ⁰`.** For `h ∈ U(κ)`, the automorphism
`u ↦ ι(h) u ι(h)⁻¹` of `U⁰` preserves `μ⁰ = TauCeti.besselU0Volume ϱ κ N`. -/
theorem measurePreserving_semidirectGraphAction_splitInclusion_besselU0Volume
    (h : unitaryGroup κ ℂ) :
    MeasurePreserving ((besselU0 ϱ (middleGram (κ := κ) N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU0 h)
      (besselU0Volume ϱ κ N) (besselU0Volume ϱ κ N) :=
  measurePreserving_semidirectGraphAction_splitInclusion_of_isClosed _ _ h

variable [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]

/-- **Inversion on the fixer of the Bessel frame.** In the coordinates `(u, h) ↦ u ι(h)` of
`U⁰ ι(U(κ))`, inversion `(u, h) ↦ (ι(h)⁻¹ u⁻¹ ι(h), h⁻¹)` preserves `μ⁰ × μ`, for every s-finite
measure `μ` on `U(κ)` invariant under inversion. -/
theorem measurePreserving_semidirectGraphAction_inv_inv_besselU0Volume_prod
    (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ] [μ.IsInvInvariant] :
    MeasurePreserving (fun q : besselU0 ϱ (middleGram (κ := κ) N) × unitaryGroup κ ℂ ↦
      ((besselU0 ϱ (middleGram (κ := κ) N)).semidirectGraphAction (splitInclusion ϱ N)
        splitInclusion_mem_normalizer_besselU0 q.2⁻¹ q.1⁻¹, q.2⁻¹))
      ((besselU0Volume ϱ κ N).prod μ) ((besselU0Volume ϱ κ N).prod μ) := by
  refine Subgroup.measurePreserving_semidirectGraphAction_inv_inv_prod ?_
    measurePreserving_semidirectGraphAction_splitInclusion_besselU0Volume
  refine Continuous.measurable (continuous_induced_rng.2 ?_)
  simp only [Function.comp_def, Subgroup.semidirectGraphAction_apply_val]
  fun_prop

end BesselU0Conj

end TauCeti
