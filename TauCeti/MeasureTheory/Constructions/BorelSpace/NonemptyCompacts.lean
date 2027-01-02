/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Topology.Algebra.NonemptyCompacts
public import TauCeti.Topology.Sets.VietorisTopology

public import TauCeti.Analysis.Normed.Affine.Vietoris
import TauCeti.MeasureTheory.Group.Measure

/-!
# The Borel structure of the nonempty compact sets, and sets of translates hitting a closed set

The nonempty compact subsets of a topological space carry Mathlib's Vietoris topology, which for
a metric space is the topology of the Hausdorff metric. Mathlib gives them no measurable
structure; this file names the Borel σ-algebra of that topology and proves that the pairs
`(g, K)` for which the translate `g • K` hits a closed set `F` form a closed set. These pairs
form a measurable set for the product σ-algebra when the acting space has measurable open sets
and either factor of the product is second countable. Fubini's theorem gives the measure of
any measurable hitting set for a product measure. This is the
measure-theoretic input of the hitting numbers of germ-grain models: the grains hitting `F` are
counted by a random measure evaluated at that set.

## Main definitions

* `TauCeti.compactsMeasurableSpace X`: the Borel σ-algebra of `TopologicalSpace.NonemptyCompacts X`,
  an abbreviation meant to be used as a local instance.
* `TopologicalSpace.NonemptyCompacts.center c`: the centring map `K ↦ K - c K` of a centre map `c`.
* `TauCeti.IsCentreFunction c`: `c` is a measurable, translation-covariant centre map.

## Main results

* `TauCeti.compactsMeasurableSpace_def`, `TauCeti.borelSpace_nonemptyCompacts`: the σ-algebra is
  the Borel σ-algebra.
* `Measurable.nonemptyCompacts_map`: the image of a measurable nonempty compact set under a
  continuous map with a measurable parameter, such as its translate by a random vector, is
  measurable.
* `Topology.IsClosedEmbedding.measurableEmbedding_nonemptyCompacts_map`: the image map of nonempty
  compact sets induced by a closed embedding is a measurable embedding.
* `TauCeti.isClosed_setOf_smul_inter_nonempty` and its additive form
  `isClosed_setOf_vadd_inter_nonempty`: for a continuous action and a closed set `F`, the set of
  pairs `(g, K)` with `g • K` hitting `F` is closed.
* `TauCeti.measurableSet_setOf_smul_inter_nonempty` and
  `measurableSet_setOf_vadd_inter_nonempty`: this set is measurable for the product σ-algebra
  when the acting space has measurable open sets and either product factor is second countable.
* `TauCeti.measurableSet_setOfPred_mem_interior`: in a second-countable `T₁` space with
  measurable open sets, the pairs `(x, K)` with `x` in the interior of `K` form a measurable set
  for the product σ-algebra.
* `TauCeti.aemeasurable_of_ae_coe_eq_closedBall`: in a pseudometric space, the radius of a random
  compact ball about a fixed point is an almost everywhere measurable function of the ball.
* `TauCeti.measurableSet_setOfPred_const_mem_interior`: in a first-countable `T₁` space, the
  nonempty compact sets whose interior contains a given point form a measurable set.
* `MeasureTheory.Measure.prod_setOf_smul_inter_nonempty` and
  `MeasureTheory.Measure.prod_setOf_vadd_inter_nonempty`: in a group, the `μ ⊗ Q`-measure of
  the set is `∫⁻ K, μ (F / K) ∂Q`, additively `∫⁻ K, μ (F - K) ∂Q`.
* `TopologicalSpace.NonemptyCompacts.measurable_shift`: the shift map `(x, K) ↦ K + x` of
  `TauCeti.Topology.Algebra.NonemptyCompacts` is measurable.
* `TopologicalSpace.NonemptyCompacts.measurable_shift_left`: the translation `K ↦ K + x` by a
  fixed `x` is measurable, and `TopologicalSpace.NonemptyCompacts.measure_coe_shift`: it preserves
  every right-invariant measure.
* `TopologicalSpace.NonemptyCompacts.measurable_measure_coe`: in a Hausdorff space with measurable
  open sets, where the space or the Vietoris space of its nonempty compact sets is second
  countable, the measure of a nonempty compact set under an s-finite measure depends measurably
  on the set.
* `TopologicalSpace.NonemptyCompacts.center`, `TopologicalSpace.NonemptyCompacts.measurable_center`:
  the centring map `K ↦ K - c K` of a centre map `c`, measurable when `c` is.
* `TopologicalSpace.NonemptyCompacts.shift_center`: translating the centring `K - c K` back by
  `c K` recovers `K`; `TopologicalSpace.NonemptyCompacts.interior_center`: the interior of the
  centring is the centring of the interior.
* `TauCeti.IsCentreFunction`: a centre function, a measurable centre map with
  `c (K + x) = c K + x`; it does not see translations or previous centrings
  (`TauCeti.IsCentreFunction.center_shift`, `TauCeti.IsCentreFunction.center_center`).
* `MeasureTheory.Measure.map_center_map_prod`: for a centre function `c`, the map
  `K ↦ (c K, K - c K)` carries the image of `μ ⊗ Q` under the shift
  map to the product of the left-invariant measure `μ` and the law of `K - c K` under `Q`.
* `MeasureTheory.Measure.measurable_measure_coe_add` and
  `MeasureTheory.Measure.measurable_measure_coe_sub`: when the relevant hitting set is measurable,
  for instance for a closed set `F`, the integrands `K ↦ μ (K + F)` and `K ↦ μ (K - F)` are
  measurable.
* `MeasureTheory.Measure.measurable_measure_preimage_add_inter`: for a measurable set `U`, the
  function `(x, K) ↦ μ ((· + x)⁻¹' U ∩ K)` is measurable.
* `MeasureTheory.Measure.toReal_lintegral_measure_sub_pair`: for a translation-invariant
  measure `μ` and a grain law `Q` of finite mean measure, the mean measure of
  `K − {x, y}` is twice the mean measure of `K` minus the mean overlap `μ(K ∩ (K + (x − y)))`.

The measure formula follows R. Schneider and W. Weil, *Stochastic and Integral Geometry*,
Springer, 2008, proof of Theorem 9.1.1, p. 380. The statements are adapted from B. Braams,
`lean-MSSS`, `MSSS/StochasticGeometry/RandomClosedSets.lean`
(<https://github.com/bjbraams/lean-MSSS>), where the grains are closed sets with the Fell
σ-algebra.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Pointwise ENNReal

namespace TauCeti

/-- The Borel σ-algebra of the nonempty compact subsets of a topological space, for the Vietoris
topology; on a metric space this is the topology of the Hausdorff metric. It is an
abbreviation, to be used as a local instance. -/
abbrev compactsMeasurableSpace (X : Type*) [TopologicalSpace X] :
    MeasurableSpace (NonemptyCompacts X) :=
  borel (NonemptyCompacts X)

/-- The σ-algebra `TauCeti.compactsMeasurableSpace X` is the Borel σ-algebra of the nonempty
compact sets. -/
theorem compactsMeasurableSpace_def (X : Type*) [TopologicalSpace X] :
    compactsMeasurableSpace X = borel (NonemptyCompacts X) :=
  (rfl)

attribute [local instance] compactsMeasurableSpace

/-- With the σ-algebra `TauCeti.compactsMeasurableSpace`, the nonempty compact sets form a Borel
space. -/
theorem borelSpace_nonemptyCompacts (X : Type*) [TopologicalSpace X] :
    BorelSpace (NonemptyCompacts X) :=
  ⟨compactsMeasurableSpace_def X⟩

/-- **The radius of a random ball is measurable.** In a pseudometric space, if almost every nonempty
compact set `K` is the closed ball about a fixed point `x` with radius `R K`, then `R` is almost
everywhere measurable. -/
theorem aemeasurable_of_ae_coe_eq_closedBall {X : Type*} [PseudoMetricSpace X]
    {Q : Measure (NonemptyCompacts X)} {R : NonemptyCompacts X → ℝ} {x : X}
    (hR : ∀ᵐ K : NonemptyCompacts X ∂Q, (K : Set X) = Metric.closedBall x (R K)) :
    AEMeasurable R Q := by
  have : BorelSpace (NonemptyCompacts X) := borelSpace_nonemptyCompacts X
  refine (nullMeasurable_of_Iic fun c ↦ ?_).aemeasurable
  by_cases h : ∃ K₀ : NonemptyCompacts X, (K₀ : Set X) = Metric.closedBall x c ∧ c < R K₀
  · -- Almost everywhere, `R K ≤ c` if and only if `K` does not contain `closedBall x c`.
    obtain ⟨K₀, hK₀, hc⟩ := h
    have hclosed : IsClosed {K : NonemptyCompacts X |
        ∀ y ∈ Metric.closedBall x c, ∀ ε > 0, ((K : Set X) ∩ Metric.closedBall y ε).Nonempty} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun ε ↦
        isClosed_iInter fun _ ↦
          NonemptyCompacts.isClosed_inter_nonempty_of_isClosed Metric.isClosed_closedBall
    refine hclosed.measurableSet.compl.nullMeasurableSet.congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hR] with K hK
    rw [mem_compl_iff, mem_ofPred_eq, mem_preimage, mem_Iic]
    refine ⟨fun hKc ↦ not_lt.1 fun hlt ↦ hKc fun y hy ε hε ↦
      ⟨y, hK ▸ Metric.closedBall_subset_closedBall hlt.le hy, Metric.mem_closedBall_self hε.le⟩,
      fun hRc hcK ↦ ?_⟩
    have hcl : IsClosed (K : Set X) := hK ▸ Metric.isClosed_closedBall
    have hsub : Metric.closedBall x c ⊆ K := fun y hy ↦ hcl.closure_eq ▸
      (mem_closure_iff_nhds_basis' Metric.nhds_basis_closedBall).2 fun ε hε ↦
        inter_comm _ _ ▸ hcK y hy ε hε
    have hKK₀ : K = K₀ := SetLike.coe_injective <| hK₀ ▸
      (hK.trans_subset (Metric.closedBall_subset_closedBall hRc)).antisymm hsub
    exact hc.not_ge (hKK₀ ▸ hRc)
  · -- Almost everywhere, `R K ≤ c` if and only if `K ⊆ closedBall x c`.
    refine (NonemptyCompacts.isClosed_subsets_of_isClosed (Metric.isClosed_closedBall (x := x)
      (ε := c))).measurableSet.nullMeasurableSet.congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hR] with K hK
    rw [mem_preimage, mem_Iic]
    exact ⟨fun hKc ↦ not_lt.1 fun hlt ↦ h ⟨K, hKc.antisymm
      (hK ▸ Metric.closedBall_subset_closedBall hlt.le), hlt⟩,
      fun hRc ↦ hK.trans_subset (Metric.closedBall_subset_closedBall hRc)⟩

end TauCeti

attribute [local instance] TauCeti.compactsMeasurableSpace

/-- The image of a measurable nonempty compact set `K a` under a continuous map `f (g a)` whose
parameter `g a` is measurable, with `f` jointly continuous, is a measurable nonempty compact set,
provided the parameter space has measurable open sets and it or the space of nonempty compact sets
is second countable. -/
theorem Measurable.nonemptyCompacts_map {A M X Y : Type*} [MeasurableSpace A] [TopologicalSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopologyEither M (NonemptyCompacts X)] {K : A → NonemptyCompacts X} {g : A → M}
    {f : M → X → Y} (hK : Measurable K) (hg : Measurable g) (hf : Continuous f.uncurry) :
    Measurable fun a ↦ (K a).map (f (g a)) (hf.uncurry_left (g a)) := by
  have : BorelSpace (NonemptyCompacts X) := TauCeti.borelSpace_nonemptyCompacts X
  have : BorelSpace (NonemptyCompacts Y) := TauCeti.borelSpace_nonemptyCompacts Y
  have hc : Continuous fun p : M × NonemptyCompacts X ↦ p.2.map (f p.1) (hf.uncurry_left p.1) :=
    Continuous.nonemptyCompacts_map' continuous_snd (by fun_prop)
  exact hc.measurable.comp (hg.prodMk hK)

/-- The image map `K ↦ f '' K` of nonempty compact sets induced by a closed embedding `f` is a
measurable embedding, for the Borel σ-algebras of the Vietoris topologies. -/
theorem Topology.IsClosedEmbedding.measurableEmbedding_nonemptyCompacts_map {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsClosedEmbedding f) :
    MeasurableEmbedding (NonemptyCompacts.map f hf.continuous) := by
  have : BorelSpace (NonemptyCompacts X) := TauCeti.borelSpace_nonemptyCompacts X
  have : BorelSpace (NonemptyCompacts Y) := TauCeti.borelSpace_nonemptyCompacts Y
  exact hf.nonemptyCompacts_map.measurableEmbedding

namespace TopologicalSpace.NonemptyCompacts

section Hit

variable {X : Type*} [TopologicalSpace X]

/-- The nonempty compact sets meeting a target set. -/
def hit (F : Set X) : Set (NonemptyCompacts X) :=
  {K | ((K : Set X) ∩ F).Nonempty}

/-- The hitting set as a set of nonempty compact sets. -/
theorem hit_def (F : Set X) :
    hit F = {K : NonemptyCompacts X | ((K : Set X) ∩ F).Nonempty} := by rfl

/-- Membership in a hitting set. -/
@[simp] theorem mem_hit {F : Set X} {K : NonemptyCompacts X} :
    K ∈ hit F ↔ ((K : Set X) ∩ F).Nonempty := Iff.rfl

/-- Hitting a fixed closed set is a Borel event. -/
theorem measurableSet_hit {F : Set X} (hF : IsClosed F) : MeasurableSet (hit F) := by
  have := TauCeti.borelSpace_nonemptyCompacts X
  exact (isClosed_inter_nonempty_of_isClosed hF).measurableSet

/-- Every nonempty compact set meets some member of a cover. -/
theorem iUnion_hit_eq_univ {ι : Sort*} {s : ι → Set X} (hs : ⋃ i, s i = univ) :
    ⋃ i, hit (s i) = univ := by
  refine eq_univ_of_forall fun K ↦ mem_iUnion.2 ?_
  obtain ⟨y, hy⟩ := K.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (show y ∈ ⋃ i, s i by rw [hs]; trivial)
  exact ⟨i, y, hy, hi⟩

end Hit

/-- Every nonempty compact set meets a closed ball of natural radius about `x`. -/
@[simp] theorem iUnion_hit_closedBall_nat {X : Type*} [PseudoMetricSpace X] (x : X) :
    ⋃ n : ℕ, hit (Metric.closedBall x n) = univ :=
  iUnion_hit_eq_univ (Metric.iUnion_closedBall_nat x)

/-- Affine dimension is Borel measurable on nonempty compact sets in a finite-dimensional
affine space over a complete nontrivially normed field. -/
theorem measurable_finrank_vectorSpan (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [TopologicalSpace P] [AddTorsor E P] [IsTopologicalAddTorsor P] :
    Measurable fun K : NonemptyCompacts P ↦ Module.finrank 𝕜 (vectorSpan 𝕜 (K : Set P)) := by
  let : TopologicalSpace (Set P) := TopologicalSpace.vietoris P
  have := TauCeti.borelSpace_nonemptyCompacts P
  exact ((vietoris.lowerSemicontinuous_finrank_vectorSpan 𝕜).comp continuous_coe).measurable

variable {E : Type*} [Add E] [TopologicalSpace E] [ContinuousAdd E]

/-- The shift map is measurable when `E` has measurable open sets and `E` or the space of
nonempty compact sets is second countable. -/
theorem measurable_shift [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopologyEither E (NonemptyCompacts E)] :
    Measurable (shift : E × NonemptyCompacts E → NonemptyCompacts E) := by
  rw [funext shift_def]
  exact measurable_snd.nonemptyCompacts_map (f := fun x y ↦ y + x) measurable_fst (by fun_prop)

/-- A translation-invariant measure gives the translate `K + x` the measure of `K`. -/
theorem measure_coe_shift {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E} [μ.IsAddRightInvariant] (x : E)
    (K : NonemptyCompacts E) : μ (shift (x, K) : Set E) = μ K := by
  rw [coe_shift, image_add_right, measure_preimage_add_right]

/-- The translation `K ↦ K + x` of nonempty compact sets by a fixed `x` is measurable. -/
theorem measurable_shift_left (x : E) : Measurable fun K : NonemptyCompacts E ↦ shift (x, K) := by
  have : BorelSpace (NonemptyCompacts E) := TauCeti.borelSpace_nonemptyCompacts E
  simp_rw [shift_def]
  exact (continuous_add_const x).nonemptyCompacts_map.measurable

/-- In a Hausdorff space with measurable open sets, where the space or the Vietoris space of its
nonempty compact sets is second countable, the measure of a nonempty compact set under an s-finite
measure depends measurably on the set. -/
theorem measurable_measure_coe {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopologyEither X (NonemptyCompacts X)]
    {μ : Measure X} [SFinite μ] : Measurable fun K : NonemptyCompacts X ↦ μ K := by
  have : BorelSpace (NonemptyCompacts X) := TauCeti.borelSpace_nonemptyCompacts X
  exact measurable_measure_prodMk_right isClosed_setOfPred_mem.measurableSet

section Center

variable {E : Type*} [Sub E] [TopologicalSpace E] [ContinuousSub E]

/-- The centring map of a centre map `c`: a nonempty compact set `K` goes to its translate
`K - c K`. -/
def center (c : NonemptyCompacts E → E) (K : NonemptyCompacts E) : NonemptyCompacts E :=
  K.map (· - c K) (continuous_sub_right (c K))

/-- The defining formula of `NonemptyCompacts.center`. -/
theorem center_def (c : NonemptyCompacts E → E) (K : NonemptyCompacts E) :
    center c K = K.map (· - c K) (continuous_sub_right (c K)) :=
  (rfl)

/-- The carrier of `center c K` is the image of `K` under `y ↦ y - c K`. -/
@[simp]
theorem coe_center (c : NonemptyCompacts E → E) (K : NonemptyCompacts E) :
    (center c K : Set E) = (· - c K) '' (K : Set E) := by
  rw [center_def, coe_map]

/-- The centring map of a measurable centre map is measurable when `E` has measurable open sets
and `E` or the space of nonempty compact sets is second countable. -/
theorem measurable_center [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopologyEither E (NonemptyCompacts E)] {c : NonemptyCompacts E → E}
    (hcm : Measurable c) : Measurable (center c) :=
  measurable_id.nonemptyCompacts_map (f := fun x y ↦ y - x) hcm (by fun_prop)

/-- A nonempty compact set is the translate of its centring by its centre. -/
@[simp]
theorem shift_center {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (c : NonemptyCompacts E → E) (K : NonemptyCompacts E) : shift (c K, center c K) = K := by
  refine NonemptyCompacts.ext ?_
  simp only [coe_shift, coe_center, image_image, sub_add_cancel, image_id']

/-- The interior of the centring `K - c K` is the image of the interior of `K` under
`y ↦ y - c K`. -/
theorem interior_center {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (c : NonemptyCompacts E → E) (K : NonemptyCompacts E) :
    interior (center c K : Set E) = (· - c K) '' interior (K : Set E) := by
  rw [coe_center, ← Homeomorph.coe_subRight, Homeomorph.image_interior]

end Center

end TopologicalSpace.NonemptyCompacts

namespace TauCeti

section CentreFunction

variable {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [MeasurableSpace E] {c : NonemptyCompacts E → E}

/-- A **centre function**: a measurable map `c` from nonempty compact sets to points which is
covariant under translations, `c (K + x) = c K + x`. -/
structure IsCentreFunction (c : NonemptyCompacts E → E) : Prop where
  /-- The centre function is measurable. -/
  measurable : Measurable c
  /-- The centre of a translate is the translate of the centre. -/
  apply_shift (x : E) (K : NonemptyCompacts E) : c (NonemptyCompacts.shift (x, K)) = c K + x

/-- The centre of a set is the centre of its centring for another centre map `c'`, shifted by
`c' K`. -/
theorem IsCentreFunction.apply_eq_apply_center_add (hc : IsCentreFunction c)
    (c' : NonemptyCompacts E → E) (K : NonemptyCompacts E) :
    c K = c (NonemptyCompacts.center c' K) + c' K := by
  conv_lhs => rw [← NonemptyCompacts.shift_center c' K, hc.apply_shift]

/-- A centre function sends each centred set to the origin. -/
theorem IsCentreFunction.apply_center (hc : IsCentreFunction c) (K : NonemptyCompacts E) :
    c (NonemptyCompacts.center c K) = 0 := by
  simpa using hc.apply_eq_apply_center_add c K

/-- The centring of a translate is the centring of the set. -/
@[simp]
theorem IsCentreFunction.center_shift (hc : IsCentreFunction c) (x : E) (K : NonemptyCompacts E) :
    NonemptyCompacts.center c (NonemptyCompacts.shift (x, K)) = NonemptyCompacts.center c K := by
  refine NonemptyCompacts.ext ?_
  simp only [NonemptyCompacts.coe_center, NonemptyCompacts.coe_shift, hc.apply_shift, image_image,
    add_sub_add_right_eq_sub]

/-- Centring for a centre function does not see a previous centring for another centre map. -/
@[simp]
theorem IsCentreFunction.center_center (hc : IsCentreFunction c) (c' : NonemptyCompacts E → E)
    (K : NonemptyCompacts E) :
    NonemptyCompacts.center c (NonemptyCompacts.center c' K) = NonemptyCompacts.center c K := by
  conv_rhs => rw [← NonemptyCompacts.shift_center c' K, hc.center_shift]

end CentreFunction

end TauCeti

namespace TauCeti

variable {M α : Type*} [TopologicalSpace M] [TopologicalSpace α]

/-- For a continuous action of `M` on `α` and a closed set `F`, the pairs `(g, K)` for
which `g • K` hits `F` form a measurable set for the product σ-algebra, provided `M` has
measurable open sets and either `M` or the Vietoris space of nonempty compact sets is second
countable. -/
@[to_additive /-- For a continuous additive action of `M` on `α` and a closed set `F`, the
pairs `(g, K)` for which `g +ᵥ K` hits `F` form a measurable set for the product σ-algebra,
provided `M` has measurable open sets and either `M` or the Vietoris space of nonempty compact
sets is second countable. -/]
theorem measurableSet_setOf_smul_inter_nonempty [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopologyEither M (NonemptyCompacts α)] [SMul M α] [ContinuousSMul M α]
    {F : Set α} (hF : IsClosed F) :
    MeasurableSet {p : M × NonemptyCompacts α | ((p.1 • (p.2 : Set α)) ∩ F).Nonempty} := by
  have : BorelSpace (NonemptyCompacts α) := TauCeti.borelSpace_nonemptyCompacts α
  exact (isClosed_setOf_smul_inter_nonempty hF).measurableSet

section Interior

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- In a second-countable `T₁` space with measurable open sets, the pairs `(x, K)` of a point and a
nonempty compact set with `x` in the interior of `K` form a measurable set for the product
σ-algebra. -/
theorem measurableSet_setOfPred_mem_interior [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] :
    MeasurableSet {p : X × NonemptyCompacts X | p.1 ∈ interior (p.2 : Set X)} := by
  have : BorelSpace (NonemptyCompacts X) := TauCeti.borelSpace_nonemptyCompacts X
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  -- The set is the union over the basic open sets `b` of the products of `b` with the closed set
  -- of nonempty compact sets containing `b`.
  have h : {p : X × NonemptyCompacts X | p.1 ∈ interior (p.2 : Set X)} =
      ⋃ b ∈ B, b ×ˢ {K : NonemptyCompacts X | b ⊆ (K : Set X)} := by
    ext ⟨x, K⟩
    simp only [mem_ofPred_eq, mem_interior_iff_mem_nhds, hB.mem_nhds_iff, mem_iUnion, mem_prod,
      exists_prop]
  rw [h]
  exact .biUnion hBc fun b hb ↦
    (hB.isOpen hb).measurableSet.prod (NonemptyCompacts.isClosed_supersets b).measurableSet

/-- In a first-countable `T₁` space, the nonempty compact sets whose interior contains a given
point `x` form a measurable set. -/
theorem measurableSet_setOfPred_const_mem_interior [FirstCountableTopology X] (x : X) :
    MeasurableSet {K : NonemptyCompacts X | x ∈ interior (K : Set X)} := by
  have : BorelSpace (NonemptyCompacts X) := TauCeti.borelSpace_nonemptyCompacts X
  obtain ⟨U, hU⟩ := (nhds x).exists_antitone_basis
  -- The set is the union over `n` of the closed sets of nonempty compact sets containing `U n`.
  have h : {K : NonemptyCompacts X | x ∈ interior (K : Set X)} =
      ⋃ n, {K : NonemptyCompacts X | U n ⊆ (K : Set X)} := by
    ext K
    simp only [mem_ofPred_eq, mem_interior_iff_mem_nhds, hU.mem_iff, mem_iUnion]
  rw [h]
  exact .iUnion fun n ↦ (NonemptyCompacts.isClosed_supersets (U n)).measurableSet

end Interior

end TauCeti

/-- For s-finite measures `μ` on a group `E` and `Q` on its nonempty compact sets, a
measurable set of pairs `(x, K)` for which `x • K` hits `F` has `μ ⊗ Q`-measure
`∫⁻ K, μ (F / K) ∂Q`. No compatibility between the group operations and the topology or
σ-algebra is needed beyond measurability of this hitting set. -/
@[to_additive MeasureTheory.Measure.prod_setOf_vadd_inter_nonempty
/-- For s-finite measures `μ` on an additive group `E` and `Q` on its nonempty compact sets,
a measurable set of pairs `(x, K)` for which `x +ᵥ K` hits `F` has `μ ⊗ Q`-measure
`∫⁻ K, μ (F - K) ∂Q`. No compatibility between the group operations and the topology or
σ-algebra is needed beyond measurability of this hitting set. -/]
theorem MeasureTheory.Measure.prod_setOf_smul_inter_nonempty {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [Group E] (μ : Measure E) [SFinite μ]
    (Q : Measure (NonemptyCompacts E)) [SFinite Q] {F : Set E}
    (hF : MeasurableSet {p : E × NonemptyCompacts E |
      ((p.1 • (p.2 : Set E)) ∩ F).Nonempty}) :
    μ.prod Q {p : E × NonemptyCompacts E | ((p.1 • (p.2 : Set E)) ∩ F).Nonempty} =
      ∫⁻ K, μ (F / (K : Set E)) ∂Q := by
  rw [Measure.prod_apply_symm hF]
  refine lintegral_congr fun K ↦ congrArg μ ?_
  ext x
  simp only [mem_preimage, mem_ofPred_eq, Set.smul_inter_nonempty_iff', Set.mem_div]
  aesop

/-- For a negation-invariant s-finite measure `μ` on an additive group and an
s-finite grain measure `Q`, the scaled intensity of a measurable hitting set is the scale
times the mean measure of `K - F`. Negation exchanges `F - K` and `K - F`. -/
theorem MeasureTheory.Measure.prod_smul_setOf_vadd_inter_nonempty {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [AddGroup E] [MeasurableNeg E]
    (μ : Measure E) [SFinite μ] [μ.IsNegInvariant] (c : ℝ≥0∞)
    (Q : Measure (NonemptyCompacts E)) [SFinite Q] {F : Set E}
    (hF : MeasurableSet {p : E × NonemptyCompacts E |
      ((p.1 +ᵥ (p.2 : Set E)) ∩ F).Nonempty}) :
    (c • μ).prod Q {p : E × NonemptyCompacts E |
      ((p.1 +ᵥ (p.2 : Set E)) ∩ F).Nonempty} =
      c * ∫⁻ K, μ ((K : Set E) - F) ∂Q := by
  rw [Measure.prod_smul_left, smul_apply, smul_eq_mul,
    Measure.prod_setOf_vadd_inter_nonempty μ Q hF]
  simp_rw [← neg_sub F, Measure.measure_neg]

/-- Let `c` be a centre function on the nonempty compact sets of an additive topological group,
a measurable map with `c (K + x) = c K + x`. The image of `μ ⊗ Q` under `(x, K) ↦ K + x` is
carried by `K ↦ (c K, K - c K)` to the product of the left-invariant measure `μ` and the law
of `K - c K` under `Q`. -/
theorem MeasureTheory.Measure.map_center_map_prod {E : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant] (Q : Measure (NonemptyCompacts E))
    [SFinite Q] {c : NonemptyCompacts E → E} (hc : TauCeti.IsCentreFunction c) :
    ((μ.prod Q).map NonemptyCompacts.shift).map (fun K ↦ (c K, NonemptyCompacts.center c K)) =
      μ.prod (Q.map (NonemptyCompacts.center c)) := by
  have hcm := hc.measurable
  have hcent := NonemptyCompacts.measurable_center hcm
  have hcomp : (fun K ↦ (c K, NonemptyCompacts.center c K)) ∘ NonemptyCompacts.shift =
      fun p ↦ (c p.2 + p.1, NonemptyCompacts.center c p.2) := by
    funext ⟨x, K⟩
    exact Prod.ext (hc.apply_shift x K) (hc.center_shift x K)
  rw [Measure.map_map (hcm.prodMk hcent) NonemptyCompacts.measurable_shift, hcomp]
  ext S hS
  have hmeas : Measurable fun p : E × NonemptyCompacts E ↦
      (c p.2 + p.1, NonemptyCompacts.center c p.2) :=
    ((hcm.comp measurable_snd).add measurable_fst).prodMk (hcent.comp measurable_snd)
  rw [Measure.map_apply hmeas hS, Measure.prod_apply_symm (hmeas hS),
    Measure.prod_apply_symm hS, lintegral_map (measurable_measure_prodMk_right hS) hcent]
  -- The section at `K` is the translate by `c K` of a section of `S`.
  refine lintegral_congr fun K ↦ ?_
  exact measure_preimage_add μ (c K) ((·, NonemptyCompacts.center c K) ⁻¹' S)

/-- For an s-finite measure `μ` on an additive group with a measurable negation and a set `F`
whose hitting set of pairs `(x, K)` with `x +ᵥ K` hitting `-F` is measurable, the measure
`μ(K + F)` depends measurably on the nonempty compact set `K`: `K + F` is the section at `K` of
the hitting set, up to negation. -/
theorem MeasureTheory.Measure.measurable_measure_coe_add {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [AddGroup E] [MeasurableNeg E] (μ : Measure E) [SFinite μ] {F : Set E}
    (hF : MeasurableSet {p : E × NonemptyCompacts E |
      ((p.1 +ᵥ (p.2 : Set E)) ∩ -F).Nonempty}) :
    Measurable fun K : NonemptyCompacts E ↦ μ ((K : Set E) + F) := by
  -- `x ∈ K + F` exactly when `-x +ᵥ K` hits `-F`.
  have hS := hF.preimage (measurable_neg.prodMap measurable_id)
  convert measurable_measure_prodMk_right (μ := μ) hS using 2 with K
  congr 1
  ext x
  simp only [mem_preimage, Prod.map_apply, id_eq, mem_ofPred_eq, Set.mem_add]
  constructor
  · rintro ⟨k, hk, f, hf, rfl⟩
    exact ⟨-f, ⟨k, hk, by simp⟩, by simpa using hf⟩
  · rintro ⟨y, ⟨k, hk, rfl⟩, hf⟩
    exact ⟨k, hk, -(-x +ᵥ k), by simpa using hf, by simp⟩

/-- For an s-finite measure `μ` on an additive group with a measurable negation and a set `F`
whose hitting set of pairs `(x, K)` with `x +ᵥ K` hitting `F` is measurable, the measure
`μ(K - F)` depends measurably on the nonempty compact set `K`: this is
`MeasureTheory.Measure.measurable_measure_coe_add` for `-F`. -/
theorem MeasureTheory.Measure.measurable_measure_coe_sub {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [AddGroup E] [MeasurableNeg E] (μ : Measure E) [SFinite μ] {F : Set E}
    (hF : MeasurableSet {p : E × NonemptyCompacts E |
      ((p.1 +ᵥ (p.2 : Set E)) ∩ F).Nonempty}) :
    Measurable fun K : NonemptyCompacts E ↦ μ ((K : Set E) - F) := by
  simp_rw [sub_eq_add_neg]
  exact μ.measurable_measure_coe_add (by simpa only [neg_neg] using hF)

/-- For a measurable set `U` in a second-countable Hausdorff space with a continuous addition, the
measure `μ ((· + x)⁻¹' U ∩ K)` of the part of `K` translated into `U` by `x` depends measurably on
the pair `(x, K)`. -/
theorem MeasureTheory.Measure.measurable_measure_preimage_add_inter {E : Type*} [Add E]
    [TopologicalSpace E] [ContinuousAdd E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SFinite μ] {U : Set E}
    (hU : MeasurableSet U) :
    Measurable fun p : E × NonemptyCompacts E ↦ μ ((· + p.1) ⁻¹' U ∩ p.2) := by
  have := TauCeti.borelSpace_nonemptyCompacts E
  have hmem : MeasurableSet {q : (E × NonemptyCompacts E) × E | q.2 ∈ q.1.2} :=
    (NonemptyCompacts.isClosed_setOfPred_mem.measurableSet).preimage
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact measurable_measure_prodMk_left
    (((measurable_snd.add (measurable_fst.comp measurable_fst)) hU).inter hmem)

/-- For a translation-invariant s-finite measure `μ` on an additive group and a
measure `Q` on the nonempty compact sets with finite mean measure `∫⁻ K, μ K ∂Q`, the mean
measure of `K − {x, y}` equals twice the mean measure of `K` minus the mean overlap measure
`μ(K ∩ (K + (x − y)))`: integrated inclusion–exclusion for the two translates of `K`. -/
theorem MeasureTheory.Measure.toReal_lintegral_measure_sub_pair {E : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [AddCommGroup E] [MeasurableAdd E] [MeasurableNeg E] (μ : Measure E) [SFinite μ]
    [μ.IsAddLeftInvariant] (Q : Measure (NonemptyCompacts E))
    (hQ : ∫⁻ K, μ (K : Set E) ∂Q ≠ ∞) (x y : E)
    (hF : MeasurableSet {p : E × NonemptyCompacts E |
      ((p.1 +ᵥ (p.2 : Set E)) ∩ {x, y}).Nonempty}) :
    (∫⁻ K, μ ((K : Set E) - {x, y}) ∂Q).toReal =
      2 * (∫⁻ K, μ (K : Set E) ∂Q).toReal -
        (∫⁻ K, μ ((K : Set E) ∩ ((x - y) +ᵥ (K : Set E))) ∂Q).toReal := by
  -- Integrate inclusion–exclusion for the two translates, then use finiteness to take real parts.
  have hsum := lintegral_add_left (μ := Q) (Measure.measurable_measure_coe_sub μ hF)
    fun K ↦ μ ((K : Set E) ∩ ((x - y) +ᵥ (K : Set E)))
  rw [lintegral_congr fun K ↦ Measure.measure_sub_pair_add_measure_inter_vadd μ
    K.isCompact.measurableSet x y, lintegral_const_mul' _ _ (by simp)] at hsum
  have hne := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hQ
  rw [hsum] at hne
  have hreal := congrArg ENNReal.toReal hsum.symm
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 hne).1 (ENNReal.add_ne_top.1 hne).2,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  exact eq_sub_of_add_eq hreal
