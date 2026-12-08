/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FreeEntries
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.LevelDilation
public import TauCeti.GroupTheory.SemidirectProduct.Graph
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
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

## Main results

* `TauCeti.isHaarMeasure_besselU0Volume`, `TauCeti.isMulRightInvariant_besselU0Volume`,
  `TauCeti.isInvInvariant_besselU0Volume`: `μ⁰` is a left Haar measure that is right invariant and
  invariant under inversion.
* `TauCeti.hasOrbitCutoff_unitaryGroupOf_splitGram_of_isClosed`: the action of a closed subgroup
  of `G_N` on `G_N` by left multiplication has an orbit cutoff for every nonzero s-finite right
  invariant measure finite on compact sets.
* `TauCeti.hasOrbitCutoff_besselU0Volume`: the action of `U⁰` on `G_N` by left multiplication has
  an orbit cutoff for `μ⁰`.
* `TauCeti.isMulRightInvariant_of_isHaarMeasure_besselU`,
  `TauCeti.isInvInvariant_of_isHaarMeasure_besselU`: every Haar measure on `U` is right invariant
  and invariant under inversion.
* `TauCeti.measurePreserving_semidirectGraphAction_splitInclusion`: conjugation by `ι(h)`, for
  `h ∈ U(κ)`, preserves every Haar measure on `U`.
* `TauCeti.hasOrbitCutoff_of_isHaarMeasure_besselU`: the action of `U` on `G_N` by left
  multiplication has an orbit cutoff for every Haar measure on `U`.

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
* H. Xue, *Bessel models for real unitary groups: the tempered case*, Duke Math. J. 172 (2023).
* R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the Archimedean case*, Astérisque 418 (2020), for the Bessel subgroups of unitary groups
  and their Haar measures.
-/

public section

open Matrix MeasureTheory Measure

namespace TauCeti

/-! ### Orbit cutoffs for closed subgroups of `G_N` -/

section Cutoff

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ} [NeZero N]

/-- **Closed subgroups of `G_N` act with orbit cutoffs.** Let `H` be a closed subgroup of the
unitary group `G_N` of the split form, for `N ≠ 0`, and `ν` a nonzero s-finite right invariant
measure on `H`, finite on compact sets. Then the action of `H` on `G_N` by left multiplication has
an orbit cutoff for `ν`: a measurable `β : G_N → ℝ≥0∞` with `∫⁻ h, β (h • y) ∂ν = 1` for every
`y`. The action is proper, as `H` is closed in `G_N`, and `G_N` is σ-compact, being closed in the
matrices. -/
theorem hasOrbitCutoff_unitaryGroupOf_splitGram_of_isClosed
    {H : Subgroup (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
    [IsClosed (H : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [SFinite ν] [ν.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν]
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))] :
    HasOrbitCutoff ν (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) := by
  have hG := unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (NeZero.ne N).isUnit))
  have := hG.sigmaCompactSpace
  -- a cutoff for the Borel σ-algebra of `G_N` is measurable for any finer σ-algebra
  have hb : @HasOrbitCutoff _ _ ν _ (borel (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
      _ := by
    let _ : MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) := borel _
    have : BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) := ⟨rfl⟩
    exact hasOrbitCutoff_of_properSMul
  obtain ⟨β, hβ, hβ_one⟩ := hb.exists_isOrbitCutoff
  exact ⟨β, hβ.mono OpensMeasurableSpace.borel_le le_rfl, hβ_one⟩

end Cutoff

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
  hasOrbitCutoff_unitaryGroupOf_splitGram_of_isClosed _

end BesselU0

/-! ### Haar measures on `U` -/

section BesselU

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}

/-- The unitary group `G_N` of the split form of `diag(1_κ, -N)`, for `N ≠ 0`, is locally
compact, being closed in the matrices. -/
instance locallyCompactSpace_unitaryGroupOf_splitGram [NeZero N] :
    LocallyCompactSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :=
  (unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (NeZero.ne N).isUnit))).locallyCompactSpace

/-- The unipotent Bessel group `U` is locally compact, being closed in `G_N`. -/
instance locallyCompactSpace_besselU [NeZero N] :
    LocallyCompactSpace (besselU ϱ (middleGram (κ := κ) N)) :=
  (isClosed_besselU (middleGram (κ := κ) N)).isClosedEmbedding_subtypeVal.locallyCompactSpace

variable (ϱ N) in
/-- The embedding `ι` of `U(κ)` into `G_N` is continuous. -/
@[fun_prop]
theorem continuous_splitInclusion : Continuous (splitInclusion (κ := κ) ϱ N) := by
  have h_mat : Continuous fun h : unitaryGroup κ ℂ ↦
      ((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
    simp only [coe_splitInclusion]
    fun_prop
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (Units.continuous_iff.2 ⟨h_mat, ?_⟩)
  -- `ι(h)⁻¹ = ι(h⁻¹)`
  refine (h_mat.comp continuous_inv).congr fun h ↦ ?_
  rw [Function.comp_apply, map_inv]
  -- the inverse in the subgroup `unitaryGroupOf` is the inverse in `GL`
  rfl

variable [NeZero N] [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) N))]
  (ν : Measure (besselU ϱ (middleGram (κ := κ) N))) [ν.IsHaarMeasure]

/-- Haar measures on `U` are regular, as `U` is metrizable and σ-compact. -/
instance regular_of_isHaarMeasure_besselU : ν.Regular := by
  have : TopologicalSpace.PseudoMetrizableSpace
      (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :=
    .subtype (X := GL (BesselIndex ϱ κ) ℂ) (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
  have : TopologicalSpace.PseudoMetrizableSpace (besselU ϱ (middleGram (κ := κ) N)) :=
    .subtype (X := unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
      (besselU ϱ (middleGram (κ := κ) N))
  infer_instance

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
  have h_conj (v : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) (i j : BesselIndex ϱ κ) :
      mat (d⁻¹ * v * d) i j =
        ((max 1 ‖mat u‖ : ℝ) : ℂ) ^ ((splitLevel i : ℤ) - splitLevel j) * mat v i j := by
    have h_mat : mat (d⁻¹ * v * d) = (((d : GL (BesselIndex ϱ κ) ℂ)⁻¹ : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * mat v * (d : GL (BesselIndex ϱ κ) ℂ) := by
      simp [mat]
    rw [h_mat]
    exact hd_entry _ i j
  -- `d⁻¹ v d` agrees with `1` below the levels exactly when `v` does.
  have hd : d ∈ Subgroup.normalizer (besselU ϱ (middleGram (κ := κ) N) : Set _) := by
    refine Subgroup.mem_normalizer_iff''.2 fun v ↦ ?_
    simp only [mem_besselU_iff_forall_le]
    refine forall₂_congr fun i j ↦ imp_congr_right fun hij ↦ ?_
    -- the entries of `v` and `d⁻¹ v d` are those of their matrices `mat v` and `mat (d⁻¹ v d)`
    change mat v i j = _ ↔ mat (d⁻¹ * v * d) i j = _
    rw [h_conj]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · simp [one_apply_ne hne, zpow_ne_zero _ hT]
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
      ν ν := by
  have hT : (splitInclusion (κ := κ) ϱ N).range ≤
      Subgroup.normalizer (besselU ϱ (middleGram (κ := κ) N) : Set _) := by
    rintro _ ⟨h, rfl⟩
    exact hU h
  have h_mp := Measure.measurePreserving_normalizerConj_of_forall_exists_conj_mem ν hT
    (isCompact_range (continuous_splitInclusion ϱ N)) (fun t ht ↦ ⟨1, one_mem _, by simpa using ht⟩)
    (MonoidHom.mem_range.2 ⟨h, rfl⟩)
  convert h_mp using 1
  ext u
  simp [Subgroup.semidirectGraphAction_apply_val]

/-- **The action of `U` on `G_N` by left multiplication has an orbit cutoff** for every Haar
measure `ν` on `U`: a measurable `β : G_N → ℝ≥0∞` with `∫⁻ u, β (u • y) ∂ν = 1` for every `y`. -/
instance hasOrbitCutoff_of_isHaarMeasure_besselU
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))] :
    HasOrbitCutoff ν (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :=
  hasOrbitCutoff_unitaryGroupOf_splitGram_of_isClosed ν

end BesselU

end TauCeti
