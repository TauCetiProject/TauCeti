/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import TauCeti.Topology.Sets.VietorisTopology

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
* `TopologicalSpace.NonemptyCompacts.shift`: the shift map `(x, K) ↦ K + x`.
* `TopologicalSpace.NonemptyCompacts.center c`: the centring map `K ↦ K - c K` of a centre map `c`.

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
* `MeasureTheory.Measure.prod_setOf_smul_inter_nonempty` and
  `MeasureTheory.Measure.prod_setOf_vadd_inter_nonempty`: in a group, the `μ ⊗ Q`-measure of
  the set is `∫⁻ K, μ (F / K) ∂Q`, additively `∫⁻ K, μ (F - K) ∂Q`.
* `TopologicalSpace.NonemptyCompacts.shift`, `TopologicalSpace.NonemptyCompacts.measurable_shift`:
  the shift map `(x, K) ↦ K + x` and its measurability.
* `TopologicalSpace.NonemptyCompacts.measurable_shift_left`: the translation `K ↦ K + x` by a
  fixed `x` is measurable.
* `TopologicalSpace.NonemptyCompacts.measurable_map_shift`: the translate of an s-finite measure on
  the nonempty compact sets by `x` depends measurably on `x`.
* `TopologicalSpace.NonemptyCompacts.shift_shift` and
  `TopologicalSpace.NonemptyCompacts.shift_zero`: shifting by `y` and then by `x` is shifting by
  `y + x`, and shifting by `0` does nothing.
* `TopologicalSpace.NonemptyCompacts.shift_eq_map_constVAdd`: translating a nonempty compact set
  is taking its image under a continuous affine translation.
* `TopologicalSpace.NonemptyCompacts.center`, `TopologicalSpace.NonemptyCompacts.measurable_center`:
  the centring map `K ↦ K - c K` of a centre map `c`, measurable when `c` is.
* `MeasureTheory.Measure.map_center_map_prod`: for a measurable centre map `c` with
  `c (K + x) = c K + x`, the map `K ↦ (c K, K - c K)` carries the image of `μ ⊗ Q` under the shift
  map to the product of the left-invariant measure `μ` and the law of `K - c K` under `Q`.
* `MeasureTheory.Measure.measurable_measure_coe_sub`: for a negation-invariant measure, the
  integrand `K ↦ μ (K - F)` is measurable.
* `MeasureTheory.Measure.toReal_lintegral_measure_sub_pair`: for a translation- and
  negation-invariant measure `μ` and a grain law `Q` of finite mean measure, the mean measure of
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

variable {E : Type*} [Add E] [TopologicalSpace E] [ContinuousAdd E]

/-- The shift map `(x, K) ↦ K + x` on pairs of a point and a nonempty compact set. -/
def shift (p : E × NonemptyCompacts E) : NonemptyCompacts E :=
  p.2.map (· + p.1) (continuous_add_const p.1)

/-- The defining formula of `NonemptyCompacts.shift`. -/
theorem shift_def (p : E × NonemptyCompacts E) :
    shift p = p.2.map (· + p.1) (continuous_add_const p.1) :=
  (rfl)

/-- The carrier of `shift (x, K)` is the image of `K` under `y ↦ y + x`. -/
@[simp]
theorem coe_shift (p : E × NonemptyCompacts E) :
    (shift p : Set E) = (· + p.1) '' (p.2 : Set E) := by
  rw [shift_def, coe_map]

/-- The shift map is measurable when `E` has measurable open sets and `E` or the space of
nonempty compact sets is second countable. -/
theorem measurable_shift [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopologyEither E (NonemptyCompacts E)] :
    Measurable (shift : E × NonemptyCompacts E → NonemptyCompacts E) :=
  measurable_snd.nonemptyCompacts_map (f := fun x y ↦ y + x) measurable_fst (by fun_prop)

/-- The translation `K ↦ K + x` of nonempty compact sets by a fixed `x` is measurable. -/
theorem measurable_shift_left (x : E) : Measurable fun K : NonemptyCompacts E ↦ shift (x, K) := by
  have : BorelSpace (NonemptyCompacts E) := TauCeti.borelSpace_nonemptyCompacts E
  exact (continuous_add_const x).nonemptyCompacts_map.measurable

/-- For an s-finite measure `μ` on the nonempty compact sets, the translate of `μ` by `x` depends
measurably on `x`, when `E` has measurable open sets and `E` or the space of nonempty compact sets
is second countable. -/
theorem measurable_map_shift [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopologyEither E (NonemptyCompacts E)] (μ : Measure (NonemptyCompacts E))
    [SFinite μ] : Measurable fun x : E ↦ μ.map fun K ↦ shift (x, K) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp_rw [Measure.map_apply (measurable_shift_left _) hA]
  exact measurable_measure_prodMk_left (measurable_shift hA)

/-- Shifting by `y` and then by `x` is shifting by `y + x`. -/
@[simp]
theorem shift_shift {E : Type*} [AddSemigroup E] [TopologicalSpace E] [ContinuousAdd E] (x y : E)
    (K : NonemptyCompacts E) : shift (x, shift (y, K)) = shift (y + x, K) := by
  refine NonemptyCompacts.ext ?_
  simp only [coe_shift, image_image, add_assoc]

/-- Shifting by `0` does nothing. -/
@[simp]
theorem shift_zero {E : Type*} [AddZeroClass E] [TopologicalSpace E] [ContinuousAdd E]
    (K : NonemptyCompacts E) : shift ((0 : E), K) = K := by
  refine NonemptyCompacts.ext ?_
  simp only [coe_shift, add_zero, image_id']

/-- The translate `K + x` of a nonempty compact set is its image under the continuous affine
equivalence `y ↦ x + y`. -/
theorem shift_eq_map_constVAdd {k E : Type*} [Ring k] [AddCommGroup E] [Module k E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (x : E) :
    (fun K ↦ shift (x, K)) =
      fun K : NonemptyCompacts E ↦ K.map (ContinuousAffineEquiv.constVAdd k E x)
        (ContinuousAffineEquiv.constVAdd k E x).continuous := by
  funext K
  refine NonemptyCompacts.ext ?_
  simp only [coe_shift, coe_map]
  refine image_congr fun y _ ↦ ?_
  simp [← ContinuousAffineEquiv.coe_coe, ContinuousAffineEquiv.constVAdd_coe, add_comm]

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

end Center

end TopologicalSpace.NonemptyCompacts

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

/-- Let `c` be a measurable centre map on the nonempty compact sets of an additive
topological group, so that `c (K + x) = c K + x`. The image of `μ ⊗ Q` under `(x, K) ↦ K + x` is
carried by `K ↦ (c K, K - c K)` to the product of the left-invariant measure `μ` and the law
of `K - c K` under `Q`. -/
theorem MeasureTheory.Measure.map_center_map_prod {E : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant] (Q : Measure (NonemptyCompacts E))
    [SFinite Q] {c : NonemptyCompacts E → E} (hcm : Measurable c)
    (hc : ∀ K x, c (K.map (· + x) (continuous_add_const x)) = c K + x) :
    ((μ.prod Q).map NonemptyCompacts.shift).map (fun K ↦ (c K, NonemptyCompacts.center c K)) =
      μ.prod (Q.map (NonemptyCompacts.center c)) := by
  have hcent := NonemptyCompacts.measurable_center hcm
  have hcomp : (fun K ↦ (c K, NonemptyCompacts.center c K)) ∘ NonemptyCompacts.shift =
      fun p ↦ (c p.2 + p.1, NonemptyCompacts.center c p.2) := by
    funext p
    simp only [Function.comp_apply, NonemptyCompacts.shift_def, hc]
    refine congrArg _ (NonemptyCompacts.ext ?_)
    simp only [NonemptyCompacts.coe_center, NonemptyCompacts.coe_map, hc, image_image,
      add_sub_add_right_eq_sub]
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

/-- For a negation-invariant s-finite measure `μ` on an additive group and a set `F` whose
hitting set of pairs `(x, K)` with `x +ᵥ K` hitting `F` is measurable, the measure `μ(K - F)`
depends measurably on the nonempty compact set `K`: it is the measure of the section `F - K` of
the hitting set, up to negation. -/
theorem MeasureTheory.Measure.measurable_measure_coe_sub {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [AddGroup E] [MeasurableNeg E] (μ : Measure E) [SFinite μ]
    [μ.IsNegInvariant] {F : Set E}
    (hF : MeasurableSet {p : E × NonemptyCompacts E |
      ((p.1 +ᵥ (p.2 : Set E)) ∩ F).Nonempty}) :
    Measurable fun K : NonemptyCompacts E ↦ μ ((K : Set E) - F) := by
  convert measurable_measure_prodMk_right (μ := μ) hF using 2 with K
  rw [← neg_sub F, Measure.measure_neg]
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, Set.vadd_inter_nonempty_iff', Set.mem_sub]
  aesop

/-- For a translation- and negation-invariant s-finite measure `μ` on an additive group and a
measure `Q` on the nonempty compact sets with finite mean measure `∫⁻ K, μ K ∂Q`, the mean
measure of `K − {x, y}` equals twice the mean measure of `K` minus the mean overlap measure
`μ(K ∩ (K + (x − y)))`: integrated inclusion–exclusion for the two translates of `K`. -/
theorem MeasureTheory.Measure.toReal_lintegral_measure_sub_pair {E : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [AddCommGroup E] [MeasurableAdd E] [MeasurableNeg E] (μ : Measure E) [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (Q : Measure (NonemptyCompacts E))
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
