/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt

-- Access the outer-measure construction of `Measure.pi`, for product measures of non-σ-finite
-- factors.
import all Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.BigOperators.Group.Finset.Equiv
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.BooleanPartition
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Coordinate projections of finite product measures

This file records measure-preserving coordinate projections and refreshes for finite product
measures.

**Projecting along an embedding.** If `e : ι ↪ κ`, restriction of an assignment on `κ` to the
coordinates in the image of `e` pushes the product measure `Measure.pi μ` forward to the product
measure `Measure.pi fun i ↦ μ (e i)` on `ι`. The retained factors are arbitrary measures, and the
discarded factors are σ-finite but need not be probability measures: it suffices that their
product is one. For probability factors this is the
finite-family form of the fact that a subfamily of independent coordinates is still independent,
with the same laws. Without the condition on the product of the discarded factors, the restriction
is still quasi-measure-preserving.

Conversely, if a function of the retained coordinates is almost everywhere strongly measurable as a
function on the whole product, then it is so on the product of the retained factors, provided that
all factors are σ-finite and the discarded ones are nonzero.

**Boxes and points for arbitrary factors.** Without σ-finiteness, a finite product measure gives
a box at most the product of the measures of its sides (`MeasureTheory.Measure.pi_pi_le`), and a
point exactly the product of the masses of its coordinates (`TauCeti.pi_singleton`).

**Splitting off the first coordinate.** `MeasurableEquiv.piFinSuccAbove` at `0` is `Fin.cons` in
the reverse direction (`MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons`). Read forwards,
`Fin.cons` carries the product of a measure `μ` on `α 0` with the product measure `Measure.pi ν`
on `∀ i : Fin n, α i.succ` to the product measure `Measure.pi (Fin.cons μ ν)` on
`∀ i : Fin (n + 1), α i`; this is Mathlib's `MeasureTheory.measurePreserving_piFinSuccAbove` at
`0`, stated for `Fin.cons`; for `volume` in every factor it is
`MeasureTheory.volume_preserving_finCons`. Applied to both points of a pair, it carries
`(μ ⊗ μ) ⊗ (Measure.pi ν ⊗ Measure.pi ν)` to the square of `Measure.pi (Fin.cons μ ν)`, which
splits an integral over pairs of points into one over pairs of first coordinates and one over pairs
of remaining coordinates.

**Currying.** A product measure over the pairs `⟨i, j⟩` of a sigma type is the product over `i`
of the product measures over `j`: `MeasurableEquiv.piCurry` carries one to the other. Mathlib has
this for products of probability measures (`MeasureTheory.Measure.infinitePi_map_piCurry`); here
the factors are σ-finite. It regroups the coordinates of a product of products, for instance when
an orthonormal basis is chosen in each factor of a Euclidean product.

**Fibrewise maps.** Grouping coordinates along a finite map and applying a measure-preserving
map to each fibre gives the product of the fibre laws. In particular, sums over disjoint fibres
remain independent, so distribution-specific aggregation reduces to the law of each fibre sum.

**Reading off a pair of coordinates.** The evaluation map `x ↦ (x a, x b)` at two distinct indices
pushes `Measure.pi μ` forward to the product measure `μ a ⊗ μ b`. It is the restriction along the
embedding `![a, b]` of `Fin 2`, so it suffices that the product of the factors other than `μ a`
and `μ b` is one. This is what transports an almost-everywhere statement about a pair back to the
product space. For probability factors it says that distinct coordinates are independent, each
with its own law; it is then the two-variable companion of Mathlib's `measurePreserving_eval`.

**Splitting off one coordinate.** `MeasurableEquiv.piSplitAt` pushes `Measure.pi μ` forward to
`μ i₀ ⊗ Measure.pi fun j : {i // i ≠ i₀} ↦ μ j`. Mathlib splits a product measure along a
predicate and leaves both halves as products over subtypes; a construction that singles out one
index wants the one-element half collapsed to the factor itself.

**Shearing one coordinate by another.** For a right-invariant measure on an additive group,
`x ↦ Function.update x j (x j - x i)` with `i ≠ j` preserves the product of copies of it: in the
splitting at `j` it is a skew product whose fibre maps are translations.
Followed by the splitting at `i`, the shear of `i` by `j` gives the relative coordinates
`MeasurableEquiv.piSplitAtSub`, `x ↦ (x i - x j, x restricted to the indices other than i)`,
which carry the product of copies of `μ` to `μ` times the product over the other indices.
Shearing two coordinates `j` and `k` by a third coordinate `i` bounds the measure of the
assignments whose coordinates `j` and `k` lie in a set `S` relative to the coordinate `i` by the
measure of a box.

**Refreshing a pair of coordinates.** Overwriting two coordinates by an independent pair whose law
`μ a ⊗ μ b` is a probability measure samples the same law: the map

`(z, s, t) ↦ Function.update (Function.update z a s) b t`

pushes `(Measure.pi μ) ⊗ (μ a ⊗ μ b)` forward to `Measure.pi μ`. The two overwritten coordinates
carry the fresh samples and the remaining coordinates keep the ones they had, which is the product
law again. The coordinates need not be distinct: for `a = b` the second update overwrites the
first, and the map is a single refresh.

**Splitting a box.** Cutting a closed box `Set.Icc a b` in a product of partial orders along
coordinate `k` at `t` produces two sub-boxes that are almost-everywhere disjoint for any product
measure whose `k`-th factor has no atoms, as their intersection lies in the coordinate hyperplane
`x k = t`, which is null by Mathlib's `MeasureTheory.Measure.pi_hyperplane`.

**Mixing two samples.** For independent samples `x⁰`, `x¹` of a product of probability measures
and a set of indices `s`, the point `s.piecewise x¹ x⁰` reading the coordinates in `s` from `x¹`
and the others from `x⁰` is again a sample of the product. The vertices of the box spanned by two
independent points of a product space are of this form, one for each `s`. For σ-finite factors the
map `(x⁰, x¹) ↦ s.piecewise x¹ x⁰` is still quasi-measure-preserving.

**Three and four coordinates.** Mathlib identifies `Fin 2 → β` with `β × β`
(`MeasurableEquiv.finTwoArrow`, `measurePreserving_finTwoArrow`). `finThreeArrow`
and `finFourArrow` are the next two cases, identifying `Fin 3 → β` and `Fin 4 → β`
with the right-nested products `β × β × β` and `β × β × β × β`; under them the product measure
`Measure.pi μ` becomes the iterated product of the factors `μ i`. The paired version,
`finFourArrowPairPair`, groups alternate coordinates as `((x 0, x 2), (x 1, x 3))` and carries
the product measure to `(μ 0 ⊗ μ 2) ⊗ (μ 1 ⊗ μ 3)`.

**Nonzero products.** A finite product of nonzero σ-finite measures is nonzero, since its total
mass is the product of the nonzero total masses of the factors. Mathlib has no such `NeZero`
instance for `Measure.pi`. Likewise a finite product of measures that are each zero or a
probability measure is zero or a probability measure. The factors `Fin.tail μ i = μ i.succ` of
the tail of a family of σ-finite or probability measures are again σ-finite or probability
measures.

**Finite products.** If a finite product of nonzero measures is finite, then every factor is finite,
for arbitrary factors. This is the converse of Mathlib's instance that a finite product of finite
measures is finite.

**Boxes without σ-finiteness.** A finite product measure gives a box `Set.univ.pi s` at most the
product of the measures of its sides, for arbitrary factors and sides. Mathlib's
`MeasureTheory.Measure.pi_pi` computes the measure of a box exactly, but only for σ-finite factors.

**Extensionality from boxes.** A finite measure on a finite product space, which need not be a
product measure, is determined by its values on measurable boxes `Set.univ.pi s`, because boxes
form a π-system generating the product σ-algebra and contain the whole space. The same holds on
`γ × (∀ i, α i)` for the products `S ×ˢ Set.univ.pi s`. These are the box analogues of Mathlib's
`MeasureTheory.Measure.ext_prod`; Mathlib's `MeasureTheory.Measure.pi_eq` covers only the case
where one side is a product measure.

**Extensionality from lower orthants.** For a finite family of second-countable linear orders `α i`
with their Borel sets, the lower orthants `Set.Iic a`, the sets of points `y` with `y i ≤ a i` for
every `i`, already determine a finite measure on `∀ i, α i`. For a probability measure on `ι → ℝ`
this says that the joint distribution function determines the law. It extends Mathlib's
`MeasureTheory.Measure.ext_of_Iic` from one coordinate to finitely many.

**Integrating over fibres.** Splitting the coordinates along a predicate `p` with Mathlib's
`MeasurableEquiv.piEquivPiSubtypeProd`, the product measure of a measurable set is the integral,
over the coordinates outside `p`, of the product measures of its fibres. This is the
finite-product form of `MeasureTheory.Measure.prod_apply_symm`.

**Sums and multiples of factors.** A product of finite sums of measures expands, as in
`Finset.prod_univ_sum`, into the sum of the products of one summand from each factor, and scaling
the factors by `c i : ℝ≥0` scales the product measure by `∏ i, c i`. Together they expand the
`n`-fold product of a mixture of laws into products of its components. Enlarging the factors
enlarges the product measure, for arbitrary factors; with scaling, bounds `μ i ≤ c i • ν i` with
finite `c i : ℝ≥0` and σ-finite `ν i` give `Measure.pi μ ≤ (∏ i, c i) • Measure.pi ν`.

**Restriction to a box.** The restriction of a product measure to a box with measurable sides is
the product of the restrictions, for arbitrary factors. Mathlib's
`MeasureTheory.Measure.restrict_pi_pi` allows arbitrary sides but asks for σ-finite factors.

**Volume of a product of pairs.** On `∀ i, α i × β i`, the volume is the product over `i` of the
product volumes `volume ⊗ volume` on the factors `α i × β i`, combining Mathlib's `volume_pi` and
`MeasureTheory.Measure.volume_eq_prod`.

## Main statements

* `MeasureTheory.Measure.inv_mul_pi_preimage_comp_embedding_le` — the inverse of the product of
  the discarded masses times the measure of a preimage is at most the retained product measure
  of the set, for arbitrary factors and sets;
* `TauCeti.measurePreserving_pi_comp_embedding` — restricting a product assignment along an
  embedding is measure preserving;
* `TauCeti.measurePreserving_pi_comp_equiv` — relabelling a product assignment along a bijection
  is measure preserving;
* `MeasureTheory.Measure.measurePreserving_finCons` — prepending a coordinate with `Fin.cons` is
  measure preserving;
* `MeasureTheory.Measure.measurePreserving_finCons_succ` — the same for a product measure
  `Measure.pi μ` given in advance, whose first factor `μ 0` is split off;
* `MeasureTheory.Measure.lintegral_pi_le_lintegral_finCons` — the integral of an arbitrary function
  is at most the iterated integral over the remaining coordinates and the first one;
* `MeasureTheory.Measure.measurePreserving_finCons_prod` — prepending first coordinates to both
  points of a pair is measure preserving;
* `TauCeti.measurePreserving_piCurry` — currying a product measure over a sigma type is measure
  preserving;
* `TauCeti.measurePreserving_flip`: exchanging the two arguments of a function of two finite
  arguments is measure preserving;
* `TauCeti.measurePreserving_pi_fiberwise` — applying measure-preserving maps to disjoint fibres
  gives the product of their laws;
* `TauCeti.measurePreserving_eval_pair` — reading off two distinct coordinates is measure
  preserving;
* `MeasureTheory.Measure.quasiMeasurePreserving_eval_pair` — reading off two distinct coordinates
  is quasi-measure-preserving for arbitrary σ-finite factors;
* `TauCeti.measurePreserving_piSplitAt` — separating the coordinate `i₀` from the rest is
  measure preserving;
* `TauCeti.measurePreserving_piFinsetSplitAt` — separating the coordinate `i ∈ s` of a product
  indexed by a finset `s` from its coordinates on `s.erase i` is measure preserving;
* `TauCeti.measurePreserving_update_sub` — subtracting one coordinate from another preserves a
  product of copies of a right-invariant measure;
* `TauCeti.pi_sub_mem_sub_mem_le` — the assignments whose coordinates `j` and `k` lie in a set `S`
  relative to the coordinate `i` and all of whose values lie in `K` have measure at most
  `μ K ^ (card ι - 2) * μ S ^ 2`;
* `TauCeti.map_update_prod_pi_update`, `TauCeti.measurePreserving_update_prod_pi_update` —
  overwriting one coordinate by an independent draw from another σ-finite measure replaces the
  factor at that coordinate, and scales the product measure by the total mass of the old factor;
* `TauCeti.map_update_prod_pi`, `TauCeti.measurePreserving_update_prod_pi` — a one-coordinate
  refresh scales the product measure by the total mass of the refreshed factor, and so is measure
  preserving for a probability factor;
* `TauCeti.measurePreserving_update_eval_swap` — exchanging a coordinate with an independent copy
  preserves the law of the pair;
* `TauCeti.measurePreserving_update_update` — the two-coordinate refresh is measure
  preserving;
* `TauCeti.measurable_piecewise_snd_fst` — reading the coordinates in a set `s` from the second
  component of a pair of points and the others from the first is measurable;
* `TauCeti.measurePreserving_piecewise` — choosing each coordinate from one of two independent
  samples of a product of probability measures is measure preserving;
* `TauCeti.quasiMeasurePreserving_piecewise` — for σ-finite factors, the same choice of coordinates
  is quasi-measure-preserving;
* `TauCeti.aeDisjoint_Icc_update` — the two halves of a box cut along a coordinate hyperplane
  are almost-everywhere disjoint;
* `TauCeti.finThreeArrow` and `TauCeti.finFourArrow`, with
  `TauCeti.measurePreserving_finThreeArrow` and `TauCeti.measurePreserving_finFourArrow` — functions
  on `Fin 3` and `Fin 4` as iterated products, carrying `Measure.pi` to the iterated product
  measure;
* `TauCeti.finFourArrowPairPair` and `TauCeti.measurePreserving_finFourArrowPairPair` — functions
  on `Fin 4` as two pairs of alternate coordinates, carrying `Measure.pi` to a product of two
  product measures.
* `MeasureTheory.Measure.instNeZeroPi` — a finite product of nonzero σ-finite measures is
  nonzero;
* `MeasureTheory.AEStronglyMeasurable.of_pi_comp_embedding` — a function of the coordinates
  selected by an embedding that is almost everywhere strongly measurable for the whole product
  measure is so for the product of the selected factors;
* `MeasureTheory.Measure.pi_pi_le` — a finite product measure gives a box at most the product of
  the measures of its sides, with no σ-finiteness assumption;
* `MeasureTheory.Measure.ae_pi_of_ae` — coordinate predicates holding almost everywhere in the
  factors hold simultaneously almost everywhere under the finite product;
* `MeasureTheory.Measure.ext_pi` — two finite measures on a finite product that agree on
  measurable boxes are equal;
* `MeasureTheory.Measure.ext_of_univ_pi_of_disjoint` determines measures from boxes built from
  disjoint measurable sets within an increasing cover by sets of finite box measure.
* `MeasureTheory.Measure.ext_pi_of_Iic` — two measures on a finite product of linear orders that
  agree on every lower orthant are equal, provided the first is finite;
* `MeasureTheory.Measure.ext_prod_pi` — two finite measures on `γ × (∀ i, α i)` that agree
  on products of a measurable set and a measurable box are equal;
* `MeasureTheory.Measure.pi_finsetSum` — a product of finite sums of measures is the sum of the
  products of the summands;
* `MeasureTheory.Measure.pi_smul` — scaling the factors scales the product measure;
* `MeasureTheory.Measure.pi_dirac` — a finite product of Dirac measures is the Dirac measure at
  the tuple of points;
* `MeasureTheory.Measure.pi_mono` — the product measure is monotone in its factors, with no
  σ-finiteness assumption;
* `MeasureTheory.Measure.pi_eq_zero_of_eq_zero` — a product measure with a zero factor is zero,
  with no σ-finiteness assumption;
* `MeasureTheory.Measure.sigmaFinite_of_pi` — the factors of a σ-finite product of nonzero measures
  are σ-finite;
* `MeasureTheory.Measure.isFiniteMeasure_of_pi` — the factors of a finite product of nonzero
  measures are finite, with no σ-finiteness assumption;
* `MeasureTheory.Measure.restrict_pi_pi_of_measurableSet` — the restriction of a product measure
  to a box with measurable sides is the product of the restrictions, with no σ-finiteness
  assumption;
* `MeasureTheory.Measure.quasiMeasurePreserving_pi_comp_embedding` — restricting a product
  assignment along an embedding is quasi-measure-preserving if the discarded factors are σ-finite;
* `MeasureTheory.Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm` — the product measure
  of a set is the integral of the measures of its fibres over the coordinates satisfying a
  predicate;
* `MeasureTheory.Measure.map_pi_prod` — a finite product of binary products of σ-finite measures
  rearranges into the binary product of the finite products;
* `MeasureTheory.volume_pi_prod_eq_pi` — the volume on a finite product of pairs is the product of
  the product volumes;
* `MeasureTheory.volume_preserving_sumFinOne` — combining two scalar coordinates and an `ι`-indexed
  vector into a function on `Fin 1 ⊕ ι ⊕ Fin 1` preserves `volume`.
* `MeasureTheory.measurePreserving_piOptionEquivProd_symm`,
  `MeasureTheory.measurePreserving_piOptionEquivProd_symm_restrict_pi` — adjoining the coordinate
  at `none` carries `Measure.pi (μ ∘ some) ⊗ μ none` to `Measure.pi μ`, also for the restrictions
  to boxes.

## Implementation

`measurePreserving_pi_comp_embedding` allows non-σ-finite retained factors, for which Mathlib's
`Measure.pi` lemmas are unavailable, so it works with the construction of `Measure.pi` from the
maximal outer measure `OuterMeasure.pi` that is at most the product of the side measures on boxes
(`OuterMeasure.le_pi`). The pushforward of `Measure.pi μ` along the restriction satisfies this
bound on boxes over `ι`, since the discarded sides of a preimage box have total mass one.
Conversely, `Measure.pi (μ ∘ e) ⊗ Measure.pi (discarded factors)`, carried back to the coordinates
on `κ`, satisfies it on boxes over `κ`, and it gives the preimage of a measurable set `A` of
assignments on `ι` the mass `Measure.pi (μ ∘ e) A`.

`measurePreserving_update_update` compares the two measures on boxes. For `a = b` the factor
`μ a` is a probability measure, and the map is two one-coordinate refreshes in a row.
-/

public section

open Function MeasureTheory Set

open scoped ENNReal NNReal

namespace TauCeti

/-- A finite product measure gives a box at most the product of the measures of its sides, for
arbitrary factors and sides. This is the measure form of Mathlib's
`MeasureTheory.OuterMeasure.pi_pi_le`; Mathlib's `MeasureTheory.Measure.pi_pi` computes the measure
of a box exactly, for σ-finite factors. -/
theorem _root_.MeasureTheory.Measure.pi_pi_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) (s : ∀ i, Set (α i)) :
    Measure.pi μ (univ.pi s) ≤ ∏ i, μ i (s i) :=
  calc Measure.pi μ (univ.pi s) ≤ Measure.pi μ (univ.pi fun i ↦ toMeasurable (μ i) (s i)) :=
        measure_mono <| pi_mono fun i _ ↦ subset_toMeasurable _ _
    _ ≤ ∏ i, μ i (toMeasurable (μ i) (s i)) := by
        rw [Measure.pi, toMeasure_apply _ _ (.univ_pi fun i ↦ measurableSet_toMeasurable _ _)]
        exact OuterMeasure.pi_pi_le _ _
    _ = ∏ i, μ i (s i) := by simp_rw [measure_toMeasurable]

/-- Coordinate predicates that hold almost everywhere in their respective factors hold
simultaneously almost everywhere under the finite product, without σ-finiteness. -/
theorem _root_.MeasureTheory.Measure.ae_pi_of_ae {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} {p : ∀ i, α i → Prop}
    (h : ∀ i, ∀ᵐ y ∂μ i, p i y) : ∀ᵐ x ∂Measure.pi μ, ∀ i, p i (x i) := by
  classical
  refine Filter.eventually_all.2 fun i => ae_iff.2 ?_
  have hi : Measure.pi μ (eval i ⁻¹' {y | ¬ p i y}) = 0 := by
    rw [← univ_pi_update_univ]
    refine le_antisymm ((Measure.pi_pi_le _ _).trans_eq ?_) bot_le
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa only [update_self] using ae_iff.1 (h i))
  exact hi

/-- A finite product measure gives a point the product of the masses of its coordinates, for
arbitrary factors: Mathlib's `MeasureTheory.Measure.pi_singleton` without σ-finiteness. -/
theorem pi_singleton {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : ∀ i, α i) : Measure.pi μ {f} = ∏ i, μ i {f i} := by
  refine le_antisymm (by simpa [univ_pi_singleton] using Measure.pi_pi_le μ fun i ↦ {f i}) ?_
  -- Every box containing the point has at least this product as the product of the measures of
  -- its sides.
  have h : (∏ i, μ i {f i}) • OuterMeasure.dirac f ≤
      OuterMeasure.pi fun i ↦ (μ i).toOuterMeasure := by
    refine OuterMeasure.le_pi.2 fun s _ ↦ ?_
    by_cases hf : f ∈ univ.pi s
    · simpa [hf] using Finset.prod_le_prod fun i _ ↦
        measure_mono (singleton_subset_iff.2 (hf i (mem_univ i)))
    · simp [hf]
  rw [Measure.pi]
  simpa using (h {f}).trans (le_toMeasure_apply _ _ _)

open Classical in
/-- For arbitrary factors whose discarded total masses multiply to `c`, the pushforward of
`Measure.pi μ` along the restriction, divided by `c`, is at most the product measure on `ι`, since
the preimage of a box lies in a box whose discarded sides are full. For `c = 1` this is one
inequality of `measurePreserving_pi_comp_embedding`. -/
theorem _root_.MeasureTheory.Measure.inv_mul_pi_preimage_comp_embedding_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : κ → Type*} [∀ j, MeasurableSpace (α j)] (μ : ∀ j, Measure (α j)) (e : ι ↪ κ)
    (A : Set (∀ i, α (e i))) :
    (∏ j : {j // j ∉ range e}, μ j univ)⁻¹ *
        Measure.pi μ ((fun x : ∀ j, α j => fun i => x (e i)) ⁻¹' A) ≤
      Measure.pi (fun i => μ (e i)) A := by
  set r : (∀ j, α j) → ∀ i, α (e i) := fun x i ↦ x (e i)
  set c := ∏ j : {j // j ∉ range e}, μ j univ with hc
  have h : c⁻¹ • OuterMeasure.map r (Measure.pi μ).toOuterMeasure ≤
      OuterMeasure.pi fun i ↦ (μ (e i)).toOuterMeasure := by
    refine OuterMeasure.le_pi.2 fun t _ ↦ ?_
    calc c⁻¹ * Measure.pi μ (r ⁻¹' univ.pi t)
        ≤ c⁻¹ * Measure.pi μ (univ.pi fun j ↦ eval j '' (r ⁻¹' univ.pi t)) := by
          gcongr
          exact subset_pi_eval_image _ _
      _ ≤ c⁻¹ * ∏ j, μ j (eval j '' (r ⁻¹' univ.pi t)) := by
          gcongr
          exact Measure.pi_pi_le _ _
      _ ≤ c⁻¹ * (c * ∏ i, μ (e i) (t i)) := by
          rw [← e.injective.prod_comp_mul_prod_subtype_notMem_range, mul_comm c, hc]
          gcongr with i
          · exact image_subset_iff.2 fun x hx ↦ hx i (mem_univ i)
          · exact subset_univ _
      _ ≤ ∏ i, μ (e i) (t i) := by
          rw [← mul_assoc]
          exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one c)
  calc c⁻¹ * Measure.pi μ (r ⁻¹' A)
      = (c⁻¹ • OuterMeasure.map r (Measure.pi μ).toOuterMeasure) A := rfl
    _ ≤ OuterMeasure.pi (fun i ↦ (μ (e i)).toOuterMeasure) A := h A
    _ ≤ Measure.pi (fun i => μ (e i)) A := le_toMeasure_apply _ _ _

open Classical in
/-- Restricting a finite product-distributed assignment along an embedding of index types is
measure preserving: the product measure `Measure.pi μ` is pushed forward to the product of the
factors `μ (e i)` selected by the embedding. The retained factors are arbitrary. The discarded
factors, those outside the range of the embedding, are σ-finite but need not be probability
measures; it suffices that their product is one, that is, that their total masses multiply
to `1`. -/
theorem measurePreserving_pi_comp_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : κ → Type*} [∀ j, MeasurableSpace (α j)] (μ : ∀ j, Measure (α j)) (e : ι ↪ κ)
    [∀ j : {j // j ∉ range e}, SigmaFinite (μ j)]
    [IsProbabilityMeasure (Measure.pi fun j : {j // j ∉ range e} ↦ μ j)] :
    MeasurePreserving (fun x : ∀ j, α j => fun i => x (e i))
      (Measure.pi μ) (Measure.pi fun i => μ (e i)) := by
  set r : (∀ j, α j) → ∀ i, α (e i) := fun x i ↦ x (e i)
  set P := Measure.pi fun i ↦ μ (e i)
  set ν := Measure.pi fun j : {j // j ∉ range e} ↦ μ j with hν
  have hr : Measurable r := measurable_pi_iff.2 fun i ↦ measurable_pi_apply (e i)
  have hone : ∏ j : {j // j ∉ range e}, μ j univ = 1 := by
    rw [← Measure.pi_univ, ← hν, measure_univ]
  -- An assignment on `κ` is its restriction along `e` together with its discarded coordinates.
  let E : (∀ j, α j) ≃ (∀ i, α (e i)) × ∀ j : {j // j ∉ range e}, α j :=
    (Equiv.piEquivPiSubtypeProd (· ∈ range e) α).trans <| .prodCongr
      (Equiv.piCongrLeft (fun j : range e ↦ α j) (.ofInjective e e.injective)).symm (.refl _)
  have hE (x : ∀ j, α j) : E x = (r x, fun j : {j // j ∉ range e} ↦ x j) := rfl
  have hrE (p) : r (E.symm p) = p.1 :=
    congrArg Prod.fst ((hE _).symm.trans (E.apply_symm_apply p))
  refine ⟨hr, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hr hA]
  refine le_antisymm ?_ ?_
  · simpa only [hone, inv_one, one_mul] using Measure.inv_mul_pi_preimage_comp_embedding_le μ e A
  · -- Conversely, `P ⊗ ν` carried back to `κ` lies below the product outer measure on `κ`, and it
    -- gives `r ⁻¹' A` the mass `P A`.
    have h : OuterMeasure.map E.symm (P.prod ν).toOuterMeasure ≤
        OuterMeasure.pi fun j ↦ (μ j).toOuterMeasure := by
      refine OuterMeasure.le_pi.2 fun s _ ↦ ?_
      calc (P.prod ν) (E.symm ⁻¹' univ.pi s)
          ≤ (P.prod ν) ((univ.pi fun i ↦ s (e i)) ×ˢ univ.pi fun j : {j // j ∉ range e} ↦ s j) := by
            refine measure_mono fun p hp ↦ ?_
            rw [mem_preimage, mem_univ_pi] at hp
            rw [← E.apply_symm_apply p, hE]
            exact ⟨fun i _ ↦ hp (e i), fun j _ ↦ hp j⟩
        _ = P (univ.pi fun i ↦ s (e i)) * ν (univ.pi fun j : {j // j ∉ range e} ↦ s j) :=
            Measure.prod_prod _ _
        _ ≤ (∏ i, μ (e i) (s (e i))) * ∏ j : {j // j ∉ range e}, μ j (s j) :=
            mul_le_mul' (Measure.pi_pi_le _ _) (Measure.pi_pi_le _ _)
        _ = ∏ j, μ j (s j) :=
            e.injective.prod_comp_mul_prod_subtype_notMem_range fun j ↦ μ j (s j)
    calc P A = (P.prod ν) (A ×ˢ univ) := by rw [Measure.prod_prod, measure_univ, mul_one]
      _ = (P.prod ν) (E.symm ⁻¹' (r ⁻¹' A)) := by
          congr 1
          ext p
          simp [hrE]
      _ ≤ OuterMeasure.pi (fun j ↦ (μ j).toOuterMeasure) (r ⁻¹' A) := h _
      _ = Measure.pi μ (r ⁻¹' A) := by rw [Measure.pi, toMeasure_apply _ _ (hr hA)]

/-- **Relabelling coordinates.** Relabelling a finite product assignment along a bijection
`e : ι ≃ κ` of index types is measure preserving: `x ↦ fun i ↦ x (e i)` pushes the product measure
`Measure.pi μ` forward to the product of the relabelled factors `μ (e i)`. The factors are
arbitrary. -/
theorem measurePreserving_pi_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : κ → Type*} [∀ j, MeasurableSpace (α j)] (μ : ∀ j, Measure (α j)) (e : ι ≃ κ) :
    MeasurePreserving (fun x : ∀ j, α j => fun i => x (e i))
      (Measure.pi μ) (Measure.pi fun i => μ (e i)) := by
  classical
  -- Every coordinate lies in the range of `e`, so no factor is discarded.
  have : IsEmpty {j // j ∉ range e.toEmbedding} := ⟨fun j ↦ j.property (by simp)⟩
  have (j : {j // j ∉ range e.toEmbedding}) : SigmaFinite (μ j) := isEmptyElim j
  have : IsProbabilityMeasure (Measure.pi fun j : {j // j ∉ range e.toEmbedding} ↦ μ j) := by
    rw [Measure.pi_of_empty]
    infer_instance
  exact measurePreserving_pi_comp_embedding μ e.toEmbedding

/-- **Prepending a coordinate.** `Fin.cons` carries the product of a measure `μ` on `α 0` with the
product measure `Measure.pi ν` on `∀ i : Fin n, α i.succ` to the product measure
`Measure.pi (Fin.cons μ ν)` on `∀ i : Fin (n + 1), α i`, whose first factor is `μ` and whose
other factors are the `ν i`. -/
theorem _root_.MeasureTheory.Measure.measurePreserving_finCons {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)] (μ : Measure (α 0))
    (ν : ∀ i : Fin n, Measure (α i.succ)) [SigmaFinite μ] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (fun p : α 0 × (∀ i : Fin n, α i.succ) ↦ (Fin.cons p.1 p.2 : ∀ i, α i))
      (μ.prod (Measure.pi ν)) (Measure.pi (Fin.cons μ ν)) := by
  have (i : Fin (n + 1)) : SigmaFinite ((Fin.cons μ ν : ∀ i, Measure (α i)) i) := by
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> infer_instance
  -- This is Mathlib's `measurePreserving_piFinSuccAbove` at `0`, read backwards. Its source is
  -- `μ.prod (Measure.pi ν)` by `rfl`: the factor of `Fin.cons μ ν` at `0` is `μ`, and its factor
  -- at `Fin.succAbove 0 i`, which is `i.succ` by `rfl` (Mathlib's `Fin.succAbove_zero`), is `ν i`.
  have h : MeasurePreserving (MeasurableEquiv.piFinSuccAbove α 0).symm (μ.prod (Measure.pi ν))
      (Measure.pi (Fin.cons μ ν)) :=
    (measurePreserving_piFinSuccAbove (Fin.cons μ ν : ∀ i, Measure (α i)) 0).symm
  exact h.congr measurable_id.comp_finCons <| .of_forall fun p ↦
    MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2

/-- **Splitting off the first factor of a product measure.** `Fin.cons` carries the product of
`μ 0` with the product measure of the remaining factors `μ i.succ` to `Measure.pi μ`. In
particular, for a single measure `P`, it carries `P.prod (Measure.pi fun _ : Fin n ↦ P)` to
`Measure.pi fun _ : Fin (n + 1) ↦ P`. -/
theorem _root_.MeasureTheory.Measure.measurePreserving_finCons_succ {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun p : α 0 × (∀ i : Fin n, α i.succ) ↦ (Fin.cons p.1 p.2 : ∀ i, α i))
      ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)) (Measure.pi μ) := by
  have hμ : (Fin.cons (μ 0) fun i ↦ μ i.succ : ∀ i, Measure (α i)) = μ := Fin.cons_self_tail μ
  simpa only [hμ] using Measure.measurePreserving_finCons (μ 0) fun i : Fin n ↦ μ i.succ

/-- **Tonelli's inequality for the first coordinate.** For a function `F` on a product space that
need not be measurable, the integral of `F` is at most the iterated integral, first over the
remaining coordinates and then over the first one. -/
theorem _root_.MeasureTheory.Measure.lintegral_pi_le_lintegral_finCons {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (F : (∀ i, α i) → ℝ≥0∞) :
    ∫⁻ x, F x ∂Measure.pi μ ≤
      ∫⁻ w, ∫⁻ y, F (Fin.cons w y) ∂Measure.pi (fun i : Fin n ↦ μ i.succ) ∂μ 0 := by
  rw [← (Measure.measurePreserving_finCons_succ μ).lintegral_comp_emb
    TauCeti.MeasureTheory.measurableEmbedding_finCons]
  exact lintegral_prod_le _

/-- **Prepending a coordinate, for volume.** `Fin.cons` carries the volume of `β × (Fin n → β)`
to the volume of `Fin (n + 1) → β`: `MeasureTheory.Measure.measurePreserving_finCons_succ` with
`volume` in every factor. -/
theorem _root_.MeasureTheory.volume_preserving_finCons (β : Type*) [MeasureSpace β]
    [SigmaFinite (volume : Measure β)] (n : ℕ) :
    MeasurePreserving (fun p : β × (Fin n → β) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → β))
      volume volume := by
  simpa only [Measure.volume_eq_prod, volume_pi] using
    Measure.measurePreserving_finCons_succ fun _ : Fin (n + 1) ↦ (volume : Measure β)

/-- **Prepending first coordinates to a pair of points.** Applying `Fin.cons` in each factor,
`((a, a'), (y, y')) ↦ (Fin.cons a y, Fin.cons a' y')` carries
`(μ.prod μ).prod ((Measure.pi ν).prod (Measure.pi ν))` to the square of
`Measure.pi (Fin.cons μ ν)`: the two `Fin.cons` maps of
`MeasureTheory.Measure.measurePreserving_finCons`, after regrouping the factors with
`MeasureTheory.measurePreserving_prodProdProdComm`. -/
theorem _root_.MeasureTheory.Measure.measurePreserving_finCons_prod {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)] (μ : Measure (α 0))
    (ν : ∀ i : Fin n, Measure (α i.succ)) [SigmaFinite μ] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving
      (fun z : (α 0 × α 0) × ((∀ i : Fin n, α i.succ) × (∀ i : Fin n, α i.succ)) ↦
        ((Fin.cons z.1.1 z.2.1 : ∀ i, α i), (Fin.cons z.1.2 z.2.2 : ∀ i, α i)))
      ((μ.prod μ).prod ((Measure.pi ν).prod (Measure.pi ν)))
      ((Measure.pi (Fin.cons μ ν)).prod (Measure.pi (Fin.cons μ ν))) :=
  have h := Measure.measurePreserving_finCons μ ν
  (h.prod h).comp (measurePreserving_prodProdProdComm _ _ _ _)

/-- **Currying a finite product measure.** A product measure indexed by the pairs `⟨i, j⟩` with
`j : κ i` is carried by `MeasurableEquiv.piCurry` to the product over `i` of the product measures
over `j`.

Mathlib's `MeasureTheory.Measure.infinitePi_map_piCurry` is the corresponding statement for
products of probability measures; here the factors are only σ-finite. -/
theorem measurePreserving_piCurry {ι : Type*} {κ : ι → Type*} [Fintype ι] [∀ i, Fintype (κ i)]
    {X : ∀ i, κ i → Type*} [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j))
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X)
      (Measure.pi fun p : (i : ι) × κ i => μ p.1 p.2) (Measure.pi fun i => Measure.pi (μ i)) := by
  refine MeasurePreserving.symm _ ⟨(MeasurableEquiv.piCurry X).symm.measurable,
    (Measure.pi_eq fun s _ => ?_).symm⟩
  have hpre : Sigma.uncurry ⁻¹' univ.pi s = univ.pi fun i => univ.pi fun j => s ⟨i, j⟩ := by
    simpa using uncurry_preimage_sigma_pi univ (fun _ => univ) s
  rw [MeasurableEquiv.map_apply, MeasurableEquiv.coe_piCurry_symm, hpre, Measure.pi_pi,
    ← Finset.univ_sigma_univ, Finset.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

/-- Currying a finite product indexed by pairs preserves the product measure for arbitrary
sigma-finite coordinate measures. -/
theorem measurePreserving_curry {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : ι → κ → Measure α) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α)
      (Measure.pi fun p : ι × κ ↦ μ p.1 p.2) (Measure.pi fun i ↦ Measure.pi (μ i)) := by
  convert (measurePreserving_piCurry μ).comp
    ((measurePreserving_piCongrLeft
      (fun p : ι × κ ↦ μ p.1 p.2) (Equiv.sigmaEquivProd ι κ)).symm) using 1
  ext z i j
  simp only [MeasurableEquiv.coe_curry, MeasurableEquiv.coe_piCurry, Function.comp_apply,
    Function.curry, Sigma.curry]
  exact (Equiv.piCongrLeft_symm_apply (fun _ : ι × κ ↦ α)
    (Equiv.sigmaEquivProd ι κ) z ⟨i, j⟩).symm

/-- Exchanging the two arguments of a function of two finite arguments (`flip`) preserves the
product measures, for σ-finite measures depending on both arguments. -/
theorem measurePreserving_flip {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : ι → κ → Measure α) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (flip : (ι → κ → α) → κ → ι → α) (Measure.pi fun i ↦ Measure.pi (μ i))
      (Measure.pi fun j ↦ Measure.pi fun i ↦ μ i j) := by
  convert (measurePreserving_curry (ι := κ) (κ := ι) fun j i ↦ μ i j).comp
    (((measurePreserving_piCongrLeft (fun p : ι × κ ↦ μ p.1 p.2) (Equiv.prodComm κ ι)).symm _).comp
      ((measurePreserving_curry μ).symm _)) using 1
  ext f k i
  simp only [Function.comp_apply, MeasurableEquiv.coe_curry, MeasurableEquiv.coe_curry_symm,
    MeasurableEquiv.piCongrLeft, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
    Equiv.piCongrLeft_symm_apply, Function.curry_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Function.uncurry_apply_pair, flip]

/-- Applying a measure-preserving map to each fibre of a finite coordinate map gives the product
of the fibre laws. The coordinate measures and the fibre laws need only be σ-finite. -/
theorem measurePreserving_pi_fiberwise {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {α : ι → Type*} {β : κ → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ j, MeasurableSpace (β j)]
    (f : ι → κ) (μ : ∀ i, Measure (α i)) (ν : ∀ j, Measure (β j))
    [∀ i, SigmaFinite (μ i)] [∀ j, SigmaFinite (ν j)]
    {g : ∀ j, (∀ i : {i // f i = j}, α i) → β j}
    (hg : ∀ j, MeasurePreserving (g j) (Measure.pi fun i : {i // f i = j} => μ i) (ν j)) :
    MeasurePreserving (fun x j => g j (fun i => x i)) (Measure.pi μ) (Measure.pi ν) := by
  -- Reindex the coordinates by their fibres, then curry the product.
  have h₁ : MeasurePreserving
      (fun (x : ∀ i, α i) (p : (j : κ) × {i // f i = j}) => x p.2)
      (Measure.pi μ) (Measure.pi fun p : (j : κ) × {i // f i = j} => μ p.2) := by
    have h := (measurePreserving_piCongrLeft μ (Equiv.sigmaFiberEquiv f)).symm
      (MeasurableEquiv.piCongrLeft α (Equiv.sigmaFiberEquiv f))
    have hfun : ⇑(MeasurableEquiv.piCongrLeft α (Equiv.sigmaFiberEquiv f)).symm =
        fun (x : ∀ i, α i) (p : (j : κ) × {i // f i = j}) => x p.2 := by
      funext x p
      exact Equiv.piCongrLeft_symm_apply α (Equiv.sigmaFiberEquiv f) x p
    rw [hfun] at h
    exact h
  exact ((measurePreserving_pi _ _ hg).comp
    (measurePreserving_piCurry fun (j : κ) (i : {i // f i = j}) => μ i)).comp h₁

open Classical in
/-- **Two distinct coordinates of a product measure.** Reading off the coordinates `a ≠ b` of a
product-distributed assignment pushes `Measure.pi μ` forward to the product measure `μ a ⊗ μ b`.
The other factors need not be probability measures; it suffices that their product is one, that
is, that their total masses multiply to `1`.

For probability factors this says that two distinct coordinates are independent, each with its
own law (the one-coordinate statement is Mathlib's `MeasureTheory.measurePreserving_eval`). -/
theorem measurePreserving_eval_pair {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {a b : ι}
    [IsProbabilityMeasure (Measure.pi fun i : {i // i ≠ a ∧ i ≠ b} ↦ μ i)] (hab : a ≠ b) :
    MeasurePreserving (fun x : ∀ i, α i => (x a, x b)) (Measure.pi μ) ((μ a).prod (μ b)) := by
  let e : Fin 2 ↪ ι := ⟨![a, b], Matrix.injective_pair_iff_ne.2 hab⟩
  -- The coordinates outside the range of `e` are those other than `a` and `b`.
  have hcongr := measurePreserving_piCongrLeft (fun j : {j // j ∉ range e} ↦ μ j)
    (Equiv.subtypeEquivRight fun j : ι ↦ show j ≠ a ∧ j ≠ b ↔ j ∉ range e by
      simp [e, eq_comm, and_comm])
  have : IsProbabilityMeasure (Measure.pi fun j : {j // j ∉ range e} ↦ μ j) :=
    hcongr.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hcongr.measurable.aemeasurable).2 ‹_›
  exact (measurePreserving_piFinTwo fun i => μ (e i)).comp (measurePreserving_pi_comp_embedding μ e)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

/-- **Splitting off one coordinate of a finite product measure.** `MeasurableEquiv.piSplitAt`,
which reads a product-distributed assignment as its value at `i₀` paired with its values at the
remaining indices, pushes `Measure.pi μ` forward to
`μ i₀ ⊗ Measure.pi fun j : {i // i ≠ i₀} => μ j`.

This is Mathlib's `MeasureTheory.measurePreserving_piEquivPiSubtypeProd` for the predicate
`(· = i₀)`, with the one-element factor collapsed to `μ i₀`. -/
theorem measurePreserving_piSplitAt (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i₀ : ι) :
    MeasurePreserving (MeasurableEquiv.piSplitAt i₀ α)
      (Measure.pi μ) ((μ i₀).prod (Measure.pi fun j : {i // i ≠ i₀} => μ j)) := by
  let _ : Unique {i : ι // i = i₀} := ⟨⟨⟨i₀, rfl⟩⟩, fun x => Subtype.ext x.property⟩
  let _ : Fintype {i : ι // i = i₀} := Subtype.fintype _
  have hfun :
      Prod.map (MeasurableEquiv.piUnique fun i : {i : ι // i = i₀} => α i) id ∘
        MeasurableEquiv.piEquivPiSubtypeProd α (· = i₀) =
      ⇑(MeasurableEquiv.piSplitAt i₀ α) := by
    funext x
    rw [MeasurableEquiv.piSplitAt_apply]
    -- The singleton factor evaluates at its default element `⟨i₀, rfl⟩`.
    rfl
  rw [← hfun]
  exact ((measurePreserving_piUnique fun i : {i : ι // i = i₀} => μ i).prod
    (MeasurePreserving.id (Measure.pi fun j : {i : ι // i ≠ i₀} => μ j))).comp
    (measurePreserving_piEquivPiSubtypeProd μ (· = i₀))

omit [Fintype ι] in
/-- **Splitting off one coordinate of a finite product measure indexed by a finset.**
`MeasurableEquiv.piFinsetSplitAt` pushes `Measure.pi fun j : s ↦ μ j` forward to
`μ i ⊗ Measure.pi fun j : s.erase i ↦ μ j`. This is the form in which Fubini's theorem splits off
one direction of a coordinate box `∏_{j ∈ s} [aⱼ, bⱼ]`, leaving a box indexed by `s.erase i`. -/
theorem measurePreserving_piFinsetSplitAt (μ : ∀ j, Measure (α j)) [∀ j, SigmaFinite (μ j)]
    {s : Finset ι} {i : ι} (hi : i ∈ s) :
    MeasurePreserving (MeasurableEquiv.piFinsetSplitAt hi α) (Measure.pi fun j : s ↦ μ j)
      ((μ i).prod (Measure.pi fun j : s.erase i ↦ μ j)) := by
  have hfun : ⇑(MeasurableEquiv.piFinsetSplitAt hi α) =
      Prod.map id (MeasurableEquiv.piCongrLeft (fun j : s.erase i ↦ α j)
        (Finset.subtypeNeEquivErase hi)) ∘
        MeasurableEquiv.piSplitAt ⟨i, hi⟩ fun j : s ↦ α j := by
    funext x
    simp only [MeasurableEquiv.piFinsetSplitAt_apply, Function.comp_apply,
      MeasurableEquiv.piSplitAt_apply, Prod.map_apply, id_eq, MeasurableEquiv.coe_piCongrLeft,
      Prod.mk.injEq, true_and]
    funext j
    exact Eq.symm <| (Equiv.piCongrLeft_apply_eq_cast _ j).trans (cast_eq _ _)
  rw [hfun]
  exact ((MeasurePreserving.id (μ i)).prod
    (measurePreserving_piCongrLeft (fun j : s.erase i ↦ μ j) _)).comp
    (measurePreserving_piSplitAt (fun j : s ↦ μ j) ⟨i, hi⟩)

/-- **Shearing one coordinate by another.** Subtracting the coordinate `i` from a different
coordinate `j` preserves a finite product of copies of a right-invariant measure: after separating
the coordinate `j` with `MeasurableEquiv.piSplitAt`, the map translates each fibre over the
remaining coordinates. -/
theorem measurePreserving_update_sub {β : Type*} [MeasurableSpace β] [AddGroup β]
    [MeasurableAdd β] [MeasurableSub₂ β] (μ : Measure β) [SigmaFinite μ] [μ.IsAddRightInvariant]
    {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun x : ι → β => update x j (x j - x i))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  let e := MeasurableEquiv.piSplitAt j fun _ : ι => β
  have he : MeasurePreserving e (Measure.pi fun _ => μ)
      (μ.prod (Measure.pi fun _ : {l // l ≠ j} => μ)) := measurePreserving_piSplitAt _ j
  have hskew := (MeasurePreserving.id (Measure.pi fun _ : {l // l ≠ j} => μ)).skew_product
    (g := fun r y => y - r ⟨i, hij⟩) (by fun_prop)
    (.of_forall fun r => (measurePreserving_sub_right μ (r ⟨i, hij⟩)).map_eq)
  have hshear := (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap
  convert (MeasurePreserving.symm e he).comp (hshear.comp he) using 1
  funext x l
  by_cases hl : l = j
  · subst hl
    simp [e]
  · simp [e, hl, MeasurableEquiv.piSplitAt_symm_apply_ne _ _ l hl]

/-- **Relative coordinates preserve a product of copies of a right-invariant measure**: for
distinct `i` and `j`, `MeasurableEquiv.piSplitAtSub` pushes `Measure.pi fun _ ↦ μ` forward to
`μ ⊗ Measure.pi fun _ : {k // k ≠ i} ↦ μ`. -/
theorem measurePreserving_piSplitAtSub {β : Type*} [MeasurableSpace β] [AddGroup β]
    [MeasurableAdd₂ β] [MeasurableSub₂ β] (μ : Measure β) [SigmaFinite μ]
    [μ.IsAddRightInvariant] {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (MeasurableEquiv.piSplitAtSub hij) (Measure.pi fun _ ↦ μ)
      (μ.prod (Measure.pi fun _ : {k // k ≠ i} ↦ μ)) := by
  convert (measurePreserving_piSplitAt (fun _ : ι ↦ μ) i).comp
    (measurePreserving_update_sub μ hij.symm) using 1
  funext x
  refine Prod.ext (by simp) (funext fun k ↦ ?_)
  simp [update_of_ne k.property]

omit [DecidableEq ι] in
/-- **Two coordinates near a third.** In a product of copies of a right-invariant measure, the
assignments with all values in `K` whose coordinates `j` and `k` differ from the coordinate `i` by
elements of `S` have measure at most `μ K ^ (card ι - 2) * μ S ^ 2`, for distinct `i`, `j`, `k`.
Shearing `j` and `k` by `i` (`TauCeti.measurePreserving_update_sub`) carries these assignments into
the box with sides `S` at `j` and `k` and `K` elsewhere. -/
theorem pi_sub_mem_sub_mem_le {β : Type*} [MeasurableSpace β] [AddGroup β] [MeasurableAdd β]
    [MeasurableSub₂ β] (μ : Measure β) [SigmaFinite μ] [μ.IsAddRightInvariant] {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (K S : Set β) :
    Measure.pi (fun _ ↦ μ) {x : ι → β | (∀ l, x l ∈ K) ∧ x j - x i ∈ S ∧ x k - x i ∈ S} ≤
      μ K ^ (Fintype.card ι - 2) * μ S ^ 2 := by
  classical
  let shear : (ι → β) → ι → β := fun x ↦
    update (update x j (x j - x i)) k (update x j (x j - x i) k - update x j (x j - x i) i)
  have hshear : MeasurePreserving shear (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
    (measurePreserving_update_sub μ hik).comp (measurePreserving_update_sub μ hij)
  let box : ι → Set β := fun l ↦ if l = j ∨ l = k then S else K
  have hsub : {x : ι → β | (∀ l, x l ∈ K) ∧ x j - x i ∈ S ∧ x k - x i ∈ S} ⊆
      shear ⁻¹' univ.pi box := by
    rintro x ⟨hK, hj, hk⟩ l -
    by_cases hlk : l = k
    · simpa [shear, box, hlk, hjk.symm, hij] using hk
    by_cases hlj : l = j
    · simpa [shear, box, hlj, hjk] using hj
    simpa [shear, box, hlj, hlk] using hK l
  have hcard : (Finset.univ.filter fun l : ι ↦ l = j ∨ l = k).card = 2 := by
    rw [show (Finset.univ.filter fun l : ι ↦ l = j ∨ l = k) = {j, k} by ext; simp,
      Finset.card_pair hjk]
  have hcard' : (Finset.univ.filter fun l : ι ↦ ¬(l = j ∨ l = k)).card =
      Fintype.card ι - 2 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun l : ι ↦ l = j ∨ l = k)
    rw [Finset.card_univ] at this
    omega
  calc _ ≤ Measure.pi (fun _ ↦ μ) (shear ⁻¹' univ.pi box) := measure_mono hsub
    _ ≤ Measure.pi (fun _ ↦ μ) (univ.pi box) := hshear.measure_preimage_le _
    _ = μ K ^ (Fintype.card ι - 2) * μ S ^ 2 := by
      simp only [Measure.pi_pi, box, apply_ite μ, Finset.prod_ite, Finset.prod_const, hcard,
        hcard', mul_comm]

/-- **Replacing one coordinate.** Overwriting the `i`-th coordinate of a product sample by an
independent draw from a σ-finite measure `ν` pushes `Measure.pi μ ⊗ ν` forward to `μ i univ` times
the product measure whose `i`-th factor is `ν` and whose other factors are those of `μ`: the
discarded old coordinate contributes its total mass, which may be infinite. -/
theorem map_update_prod_pi_update (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    (ν : Measure (α i)) [SigmaFinite ν] :
    Measure.map (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2) ((Measure.pi μ).prod ν) =
      μ i Set.univ • Measure.pi (Function.update μ i ν) := by
  let e := MeasurableEquiv.piSplitAt i α
  let rest := Measure.pi fun j : {j // j ≠ i} => μ j
  have (j : ι) : SigmaFinite (update μ i ν j) :=
    (forall_update_iff μ fun _ m ↦ SigmaFinite m).2 ⟨inferInstance, fun _ _ ↦ inferInstance⟩ j
  have hfun : (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2) =
      (e.symm ∘ Prod.swap) ∘ Prod.map (Prod.snd ∘ e) id := by
    ext1 ⟨x, b⟩
    conv_lhs => rw [← e.symm_apply_apply x]
    exact MeasurableEquiv.update_piSplitAt_symm i (e x) b
  -- First split off the old coordinate and discard it, which leaves its total mass as a factor.
  have hdrop : MeasurePreserving (Prod.snd ∘ e) (Measure.pi μ) (μ i Set.univ • rest) :=
    MeasurePreserving.comp ⟨measurable_snd, Measure.map_snd_prod⟩ (measurePreserving_piSplitAt μ i)
  have hkeep : MeasurePreserving (Prod.map (Prod.snd ∘ e) id) ((Measure.pi μ).prod ν)
      (μ i Set.univ • rest.prod ν) := by
    simpa only [Measure.prod_smul_left] using hdrop.prod (MeasurePreserving.id ν)
  -- Then insert the new coordinate.
  have hsplit : MeasurePreserving e (Measure.pi (update μ i ν)) (ν.prod rest) := by
    have hrest : (fun j : {j // j ≠ i} => update μ i ν j) = fun j : {j // j ≠ i} => μ j :=
      funext fun j => update_of_ne j.property _ _
    simpa only [update_self, hrest] using measurePreserving_piSplitAt (update μ i ν) i
  have hinsert : MeasurePreserving (e.symm ∘ Prod.swap) (rest.prod ν) (Measure.pi (update μ i ν)) :=
    (hsplit.symm e).comp Measure.measurePreserving_swap
  rw [hfun]
  exact ((hinsert.smul_measure (μ i Set.univ)).comp hkeep).map_eq

/-- **Resampling one coordinate.** Overwriting the `i`-th coordinate of a product sample by an
independent draw from `μ i` pushes `Measure.pi μ ⊗ μ i` forward to `μ i univ • Measure.pi μ`: the
discarded old coordinate contributes its total mass, which may be infinite. -/
theorem map_update_prod_pi (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι) :
    Measure.map (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) = μ i Set.univ • Measure.pi μ := by
  rw [map_update_prod_pi_update, update_eq_self]

/-- Overwriting the probability coordinate `i` of a sample of `Measure.pi μ` by an independent draw
from `ν` gives a sample of the product measure whose `i`-th factor is `ν` and whose other factors
are those of `μ`. -/
theorem measurePreserving_update_prod_pi_update (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) [IsProbabilityMeasure (μ i)] (ν : Measure (α i)) [SigmaFinite ν] :
    MeasurePreserving (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2)
      ((Measure.pi μ).prod ν) (Measure.pi (Function.update μ i ν)) :=
  ⟨measurable_update', by rw [map_update_prod_pi_update, measure_univ, one_smul]⟩

/-- Resampling one probability coordinate of a product sample from an independent draw of that
coordinate's law preserves the product measure. -/
theorem measurePreserving_update_prod_pi (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) [IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  simpa only [update_eq_self] using measurePreserving_update_prod_pi_update μ i (μ i)

/-- **Exchanging a coordinate with an independent copy preserves the law.** Over a finite product
of σ-finite measures, the exchange `(x, z) ↦ (update x i z, x i)` preserves
`Measure.pi μ ⊗ μ i`. -/
theorem measurePreserving_update_eval_swap (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) :
    MeasurePreserving (fun q : (∀ j, α j) × α i => (Function.update q.1 i q.2, q.1 i))
      ((Measure.pi μ).prod (μ i)) ((Measure.pi μ).prod (μ i)) := by
  -- Split off the `i`-th coordinate, `x = (a, r)`, and exchange `a` with `z`.
  let e := MeasurableEquiv.piSplitAt i α
  have hsplit := measurePreserving_piSplitAt μ i
  have hfun : (fun q : (∀ j, α j) × α i => (Function.update q.1 i q.2, q.1 i)) =
      Prod.map e.symm id ∘ Prod.map Prod.swap id ∘ Prod.swap ∘ MeasurableEquiv.prodAssoc ∘
        Prod.map e id := by
    ext1 ⟨x, b⟩
    conv_lhs => rw [← e.symm_apply_apply x]
    simp [e, MeasurableEquiv.prodAssoc]
  rw [hfun]
  exact ((MeasurePreserving.symm e hsplit).prod (MeasurePreserving.id (μ i))).comp
    (((Measure.measurePreserving_swap.prod (MeasurePreserving.id (μ i))).comp
      Measure.measurePreserving_swap).comp
      ((measurePreserving_prodAssoc _ _ _).comp (hsplit.prod (MeasurePreserving.id (μ i)))))

/-- Overwriting the coordinates `a` and `b` of a product-distributed assignment by an independent
pair leaves the product law unchanged. The coordinates need not be distinct: for `a = b` the second
update overwrites the first. The two factors need not be probability measures; it suffices that
the law `μ a ⊗ μ b` of the fresh pair is one, that is, that their total masses multiply to `1`. -/
theorem measurePreserving_update_update (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (a b : ι) [IsProbabilityMeasure ((μ a).prod (μ b))] :
    MeasurePreserving
      (fun w : (∀ i, α i) × α a × α b => update (update w.1 a w.2.1) b w.2.2)
      ((Measure.pi μ).prod ((μ a).prod (μ b))) (Measure.pi μ) := by
  have hmass : μ a univ * μ b univ = 1 := by simp [← Measure.prod_prod]
  rcases eq_or_ne a b with rfl | hab
  · -- For `a = b` the first refresh is overwritten, and `μ a` is a probability measure.
    have : IsProbabilityMeasure (μ a) := ⟨le_antisymm
      (not_lt.1 fun h ↦ (h.trans_le (le_mul_of_one_le_left' h.le)).ne' hmass)
      (not_lt.1 fun h ↦ ((mul_le_of_le_one_left' h.le).trans_lt h).ne hmass)⟩
    exact (measurePreserving_update_prod_pi μ a).comp
      (((measurePreserving_update_prod_pi μ a).prod (MeasurePreserving.id (μ a))).comp
        (measurePreserving_prodAssoc (Measure.pi μ) (μ a) (μ a)).symm)
  refine ⟨by fun_prop, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hpre : (fun w : (∀ i, α i) × α a × α b => update (update w.1 a w.2.1) b w.2.2) ⁻¹'
      univ.pi s = univ.pi (update (update s a univ) b univ) ×ˢ (s a ×ˢ s b) := by
    ext ⟨z, x, y⟩
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa [hab] using h a, by simpa using h b⟩
      by_cases hjb : j = b
      · subst hjb; simp
      by_cases hja : j = a
      · subst hja; simp [hjb]
      · simpa [hja, hjb] using h j
    · rintro ⟨h, hx, hy⟩ j
      by_cases hjb : j = b
      · subst hjb; simpa using hy
      by_cases hja : j = a
      · subst hja; simpa [hjb] using hx
      · simpa [hja, hjb] using h j
  -- Split off the factors at `b` and `a`; the remaining factors are untouched.
  have hsplit (t : ∀ i, Set (α i)) : ∏ j, μ j (t j) =
      μ b (t b) * (μ a (t a) * ∏ j ∈ (Finset.univ.erase b).erase a, μ j (t j)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩)]
  have hrest : ∏ j ∈ (Finset.univ.erase b).erase a, μ j (update (update s a univ) b univ j) =
      ∏ j ∈ (Finset.univ.erase b).erase a, μ j (s j) :=
    Finset.prod_congr rfl fun j hj => by
      obtain ⟨hja, hjb⟩ : j ≠ a ∧ j ≠ b := by simpa using hj
      rw [update_of_ne hjb, update_of_ne hja]
  rw [Measure.map_apply (by fun_prop) (.univ_pi hs), hpre, Measure.prod_prod, Measure.prod_prod,
    Measure.pi_pi, hsplit, hsplit, hrest, update_self, update_of_ne hab, update_self]
  calc _ = μ a univ * μ b univ * (μ b (s b) * (μ a (s a) *
        ∏ j ∈ (Finset.univ.erase b).erase a, μ j (s j))) := by ring
    _ = _ := by rw [hmass, one_mul]

/-- The two sub-boxes obtained by splitting `Set.Icc a b` along coordinate `k` at `t` meet in the
hyperplane slice `x k = t`, which is null for a product measure whose `k`-th factor has no atoms;
hence they are almost-everywhere disjoint. -/
theorem aeDisjoint_Icc_update [∀ i, PartialOrder (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] (a b : ∀ i, α i) (k : ι) [NullSingletonClass (μ k)] (t : α k) :
    AEDisjoint (Measure.pi μ) (Icc a (update b k t)) (Icc (update a k t) b) :=
  measure_mono_null (fun x ⟨⟨_, hx₁⟩, ⟨hx₂, _⟩⟩ =>
    le_antisymm (by simpa using hx₁ k) (by simpa using hx₂ k)) (Measure.pi_hyperplane μ k t)

omit [Fintype ι] [DecidableEq ι] in
/-- Reading the coordinates in `s` from the second component of a pair of points and the others
from the first, `x ↦ s.piecewise x.2 x.1`, is measurable. -/
@[fun_prop]
theorem measurable_piecewise_snd_fst {s : Set ι} [DecidablePred (· ∈ s)] :
    Measurable fun x : (∀ i, α i) × (∀ i, α i) => s.piecewise x.2 x.1 := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ s
  · simp only [piecewise_eq_of_mem s _ _ hi]
    fun_prop
  · simp only [piecewise_eq_of_notMem s _ _ hi]
    fun_prop

omit [DecidableEq ι] in
/-- **Choosing each coordinate from one of two independent samples.** If `x⁰` and `x¹` are
independent samples of a finite product of probability measures, the point `s.piecewise x¹ x⁰`,
with the coordinates of `x¹` on `s` and those of `x⁰` off `s`, is again a sample of the product:
each of its coordinates is a coordinate of `x⁰` or of `x¹`, and distinct coordinates stay
independent. -/
theorem measurePreserving_piecewise (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Set ι) [DecidablePred (· ∈ s)] :
    MeasurePreserving (fun x : (∀ i, α i) × (∀ i, α i) => s.piecewise x.2 x.1)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_piecewise_snd_fst, (Measure.pi_eq fun A hA => ?_).symm⟩
  -- A box pulls back to the product of the boxes cut out by `A` on `sᶜ` and on `s`.
  have hpre : (fun x : (∀ i, α i) × (∀ i, α i) => s.piecewise x.2 x.1) ⁻¹' univ.pi A =
      univ.pi (fun i => if i ∈ s then univ else A i) ×ˢ
        univ.pi (fun i => if i ∈ s then A i else univ) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    rw [← forall_and]
    exact forall_congr' fun i => by by_cases hi : i ∈ s <;> simp [hi]
  rw [Measure.map_apply measurable_piecewise_snd_fst (.univ_pi hA), hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ s <;> simp [hi]

omit [DecidableEq ι] in
/-- For σ-finite factors, choosing the coordinates in `s` from the second of two points and the
others from the first pulls null sets of the product measure back to null sets. For probability
measures this map is measure preserving, by `TauCeti.measurePreserving_piecewise`. -/
theorem quasiMeasurePreserving_piecewise (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (s : Set ι) [DecidablePred (· ∈ s)] :
    QuasiMeasurePreserving (fun x : (∀ i, α i) × (∀ i, α i) => s.piecewise x.2 x.1)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  -- Split the coordinates along `s`: keep the `s`-half of one point and the `sᶜ`-half of the other.
  have hfun : (fun x : (∀ i, α i) × (∀ i, α i) => s.piecewise x.2 x.1) = fun x =>
      (MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ s)).symm
        ((MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ s) x.2).1,
          (MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ s) x.1).2) := by
    ext x i
    by_cases hi : i ∈ s <;>
      simp [MeasurableEquiv.piEquivPiSubtypeProd_apply,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hi]
  rw [hfun]
  have he := measurePreserving_piEquivPiSubtypeProd μ (· ∈ s)
  have hs := Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving
  have hsc := Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving
  exact he.symm.quasiMeasurePreserving.comp
    ((hs.prodMap hsc).comp Measure.measurePreserving_swap.quasiMeasurePreserving)

section FinArrow

variable {β : Type*} [MeasurableSpace β]

/-- Functions on `Fin 3` are triples, reading off the three coordinates. Mathlib has the
two-coordinate version, `MeasurableEquiv.finTwoArrow`. -/
def finThreeArrow : (Fin 3 → β) ≃ᵐ β × β × β :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => β) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl β) MeasurableEquiv.finTwoArrow)

/-- `finThreeArrow` reads off the three coordinates. -/
@[simp]
theorem finThreeArrow_apply (x : Fin 3 → β) :
    finThreeArrow x = (x 0, x 1, x 2) := (rfl)

/-- The inverse of `finThreeArrow` sends a triple to the corresponding vector. -/
@[simp]
theorem finThreeArrow_symm_apply (p : β × β × β) :
    finThreeArrow.symm p = ![p.1, p.2.1, p.2.2] :=
  finThreeArrow.symm_apply_eq.2 (by simp)

/-- Under `finThreeArrow` the product measure `Measure.pi μ` on `Fin 3 → β` is the iterated
product `μ 0 ⊗ (μ 1 ⊗ μ 2)`. -/
theorem measurePreserving_finThreeArrow (μ : Fin 3 → Measure β) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (finThreeArrow (β := β)) (Measure.pi μ) ((μ 0).prod ((μ 1).prod (μ 2))) :=
  ((MeasurePreserving.id (μ 0)).prod (measurePreserving_piFinTwo fun i => μ i.succ)).comp
    (measurePreserving_piFinSuccAbove μ 0)

/-- Functions on `Fin 4` are quadruples, reading off the four coordinates. -/
def finFourArrow : (Fin 4 → β) ≃ᵐ β × β × β × β :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => β) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl β) finThreeArrow)

/-- `finFourArrow` reads off the four coordinates. -/
@[simp]
theorem finFourArrow_apply (x : Fin 4 → β) :
    finFourArrow x = (x 0, x 1, x 2, x 3) := (rfl)

/-- The inverse of `finFourArrow` sends a quadruple to the corresponding
vector. -/
@[simp]
theorem finFourArrow_symm_apply (p : β × β × β × β) :
    finFourArrow.symm p = ![p.1, p.2.1, p.2.2.1, p.2.2.2] :=
  finFourArrow.symm_apply_eq.2 (by simp)

/-- Under `finFourArrow` the product measure `Measure.pi μ` on `Fin 4 → β` is the iterated
product `μ 0 ⊗ (μ 1 ⊗ (μ 2 ⊗ μ 3))`. -/
theorem measurePreserving_finFourArrow (μ : Fin 4 → Measure β) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (finFourArrow (β := β)) (Measure.pi μ)
      ((μ 0).prod ((μ 1).prod ((μ 2).prod (μ 3)))) :=
  ((MeasurePreserving.id (μ 0)).prod (measurePreserving_finThreeArrow fun i => μ i.succ)).comp
    (measurePreserving_piFinSuccAbove μ 0)

/-- Functions on `Fin 4` are two pairs of alternate coordinates. -/
def finFourArrowPairPair : (Fin 4 → β) ≃ᵐ (β × β) × (β × β) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => β) (Equiv.swap 1 2)).trans
    finFourArrow).trans MeasurableEquiv.prodAssoc.symm

/-- `finFourArrowPairPair` groups the zeroth and second coordinates, then the first and third. -/
@[simp]
theorem finFourArrowPairPair_apply (x : Fin 4 → β) :
    finFourArrowPairPair x = ((x 0, x 2), (x 1, x 3)) := by
  simp [finFourArrowPairPair, finFourArrow_apply, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, Equiv.swap_apply_def]

/-- The inverse of `finFourArrowPairPair` interleaves the two pairs. -/
@[simp]
theorem finFourArrowPairPair_symm_apply (p : (β × β) × (β × β)) :
    finFourArrowPairPair.symm p = ![p.1.1, p.2.1, p.1.2, p.2.2] :=
  finFourArrowPairPair.symm_apply_eq.2 (by simp)

/-- Under `finFourArrowPairPair` the product measure `Measure.pi μ` on `Fin 4 → β` is
`(μ 0 ⊗ μ 2) ⊗ (μ 1 ⊗ μ 3)`. -/
theorem measurePreserving_finFourArrowPairPair (μ : Fin 4 → Measure β) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (finFourArrowPairPair (β := β)) (Measure.pi μ)
      (((μ 0).prod (μ 2)).prod ((μ 1).prod (μ 3))) := by
  have hswap := measurePreserving_piCongrLeft (fun i => μ (Equiv.swap 1 2 i)) (Equiv.swap 1 2)
  simp only [Equiv.swap_apply_self] at hswap
  exact (measurePreserving_prodAssoc (μ 0) (μ 2) ((μ 1).prod (μ 3))).symm.comp
    ((measurePreserving_finFourArrow _).comp hswap)

end FinArrow

end TauCeti

namespace MeasureTheory.Measure

/-- **Two distinct coordinates of a product of σ-finite measures.** Reading off the coordinates
`a ≠ b` maps null sets of `μ a ⊗ μ b` to null sets of `Measure.pi μ`. -/
theorem quasiMeasurePreserving_eval_pair {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {a b : ι}
    (hab : a ≠ b) :
    QuasiMeasurePreserving (fun x : ∀ i, α i ↦ (x a, x b)) (Measure.pi μ) ((μ a).prod (μ b)) := by
  classical
  -- Split off the coordinate `a`; the coordinate `b` is then a coordinate of the other factor.
  have h := ((MeasureTheory.QuasiMeasurePreserving.id (μ a)).prodMap (quasiMeasurePreserving_eval
    (μ := fun j : {i // i ≠ a} ↦ μ j) ⟨b, hab.symm⟩)).comp
      (TauCeti.measurePreserving_piSplitAt μ a).quasiMeasurePreserving
  have hfun : Prod.map id (eval (⟨b, hab.symm⟩ : {i // i ≠ a})) ∘
      MeasurableEquiv.piSplitAt a α = fun x : ∀ i, α i ↦ (x a, x b) := by
    ext x <;> simp
  rwa [hfun] at h

/-- Taking absolute values coordinatewise sends an i.i.d. sample to an i.i.d. sample from the
law of the absolute value. -/
theorem measurePreserving_pi_abs {α ι : Type*} [Fintype ι] [AddGroup α] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableNeg α] (μ : Measure α)
    [SigmaFinite (μ.map fun t ↦ |t|)] :
    MeasurePreserving (fun (x : ι → α) i ↦ |x i|) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ.map fun t ↦ |t|) :=
  measurePreserving_pi _ _ fun _ ↦ TauCeti.measurable_abs_of_measurableNeg.measurePreserving μ

/-- A finite product of nonzero σ-finite measures is nonzero: its total mass is the product of the
total masses of the factors, none of which vanishes. -/
instance instNeZeroPi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] [∀ i, NeZero (μ i)] :
    NeZero (Measure.pi μ) :=
  ⟨measure_univ_ne_zero.1 <| by simp [pi_univ, Finset.prod_ne_zero_iff, NeZero.ne]⟩

/-- Let `e : ι ↪ κ` be an embedding of finite index types and `H` a function of the coordinates
`x (e i)`. If `x ↦ H fun i ↦ x (e i)` is almost everywhere strongly measurable for the product of
the σ-finite measures `μ j`, `j : κ`, then `H` is so for the product of the selected factors
`μ (e i)`. The discarded factors, those outside the range of `e`, must be nonzero: if one of them
is zero, then the product of all factors is zero, and the hypothesis on `H` is empty. -/
protected theorem _root_.MeasureTheory.AEStronglyMeasurable.of_pi_comp_embedding {ι κ X : Type*}
    [Fintype ι] [Fintype κ] [TopologicalSpace X] {α : κ → Type*} [∀ j, MeasurableSpace (α j)]
    {μ : ∀ j, Measure (α j)} [∀ j, SigmaFinite (μ j)] {e : ι ↪ κ} {H : (∀ i, α (e i)) → X}
    (hH : AEStronglyMeasurable (fun x : ∀ j, α j ↦ H fun i ↦ x (e i)) (Measure.pi μ))
    (hμ : ∀ j ∉ range e, μ j ≠ 0) :
    AEStronglyMeasurable H (Measure.pi fun i ↦ μ (e i)) := by
  classical
  have (j : {j // j ∉ range e}) : NeZero (μ j) := ⟨hμ j j.property⟩
  -- Up to reindexing, an assignment on `κ` is its restriction along `e` together with its discarded
  -- coordinates, and `H` is a function of the first of the two.
  let s : ι ⊕ {j // j ∉ range e} ≃ κ :=
    ((Equiv.ofInjective e e.injective).sumCongr (.refl _)).trans (.sumCompl (· ∈ range e))
  have h := (measurePreserving_piCongrLeft μ s).comp
    (measurePreserving_sumPiEquivProdPi_symm fun b ↦ μ (s b))
  refine .of_comp_fst (ν := Measure.pi fun j : {j // j ∉ range e} ↦ μ j) ?_ (NeZero.ne _)
  exact (hH.comp_measurePreserving h).congr <| .of_forall fun z ↦
    congrArg H (funext fun i ↦ Equiv.piCongrLeft_apply_apply α s _ (.inl i))

/-- A finite product of measures that are each zero or a probability measure is zero or a
probability measure: its total mass is the product of the total masses, each `0` or `1`. -/
instance instIsZeroOrProbabilityMeasurePi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsZeroOrProbabilityMeasure (μ i)] : IsZeroOrProbabilityMeasure (Measure.pi μ) := by
  classical
  constructor
  rw [pi_univ]
  by_cases h : ∃ i, μ i univ = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  · exact Or.inr (Finset.prod_eq_one fun i _ ↦
      (IsZeroOrProbabilityMeasure.measure_univ (μ := μ i)).resolve_left fun hi ↦ h ⟨i, hi⟩)

/-- The factors of `Fin.tail μ` are σ-finite when those of `μ` are: `Fin.tail μ i` unfolds to
`μ i.succ`. -/
instance instSigmaFiniteFinTail {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : Fin n) :
    SigmaFinite (Fin.tail μ i) :=
  inferInstanceAs (SigmaFinite (μ i.succ))

/-- The factors of `Fin.tail μ` are probability measures when those of `μ` are: `Fin.tail μ i`
unfolds to `μ i.succ`. -/
instance instIsProbabilityMeasureFinTail {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) : IsProbabilityMeasure (Fin.tail μ i) :=
  inferInstanceAs (IsProbabilityMeasure (μ i.succ))

variable {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **Finite measures on a finite product are determined by boxes.** Two measures on
`∀ i, α i` agreeing on every measurable box `Set.univ.pi s` are equal, provided the first is finite;
the box `Set.univ` then makes the second finite too. -/
theorem ext_pi {μ ν : Measure (∀ i, α i)} [IsFiniteMeasure μ]
    (h : ∀ s : ∀ i, Set (α i), (∀ i, MeasurableSet (s i)) → μ (univ.pi s) = ν (univ.pi s)) :
    μ = ν := by
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact h s fun i ↦ hs i (mem_univ i)
  · simpa using h (fun _ ↦ univ) fun _ ↦ .univ

/-- **Extensionality on boxes with disjoint sides.** Let `W k` be an increasing sequence of
measurable sets covering `X`, and let `μ` and `ν` be measures on a finite power `ι → X` with `μ`
finite on every box `(W k)^ι`. If `μ` and `ν` agree on every box `∏ᵢ B (c i)` built from a finite
family of pairwise disjoint measurable subsets `B j` of a common `W k`, then `μ = ν`. -/
theorem ext_of_univ_pi_of_disjoint {X : Type*} [MeasurableSpace X]
    {μ ν : Measure (ι → X)}
    {W : ℕ → Set X} (hWm : ∀ k, MeasurableSet (W k)) (hWmono : Monotone W)
    (hWU : ⋃ k, W k = univ) (hfin : ∀ k, μ (univ.pi fun _ ↦ W k) ≠ ∞)
    (h : ∀ (k m : ℕ) (B : Fin m → Set X) (c : ι → Fin m),
      (∀ j, MeasurableSet (B j)) → (∀ j, B j ⊆ W k) → Pairwise (Function.onFun Disjoint B) →
        μ (univ.pi fun i ↦ B (c i)) = ν (univ.pi fun i ↦ B (c i))) :
    μ = ν := by
  have hU : ⋃ k, univ.pi (fun _ : ι ↦ W k) = univ := by
    rw [iUnion_univ_pi_of_monotone fun _ ↦ hWmono, hWU, Set.pi_univ]
  refine ext_of_iUnion_eq_univ hU fun k ↦ ?_
  have : IsFiniteMeasure (μ.restrict (univ.pi fun _ : ι ↦ W k)) :=
    isFiniteMeasure_restrict.2 (hfin k)
  refine ext_pi fun A hA ↦ apply_univ_pi_eq_of_disjoint hA fun m B c hB hd ↦ ?_
  rw [restrict_apply (.univ_pi fun i ↦ hB (c i)), restrict_apply (.univ_pi fun i ↦ hB (c i)),
    ← pi_inter_distrib]
  exact h k m (fun j ↦ B j ∩ W k) c (fun j ↦ (hB j).inter (hWm k)) (fun _ ↦ inter_subset_right)
    (hd.mono fun _ _ hdj ↦ hdj.mono inter_subset_left inter_subset_left)

/-- **Finite measures on a finite product are determined by lower orthants.** Two measures on
`∀ i, α i`, each `α i` a second-countable linear order with its Borel sets, that agree on every
`Set.Iic a` are equal, provided the first is finite. -/
theorem ext_pi_of_Iic [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
    [∀ i, LinearOrder (α i)] [∀ i, OrderTopology (α i)] [∀ i, BorelSpace (α i)]
    {μ ν : Measure (∀ i, α i)} [IsFiniteMeasure μ] (h : ∀ a, μ (Iic a) = ν (Iic a)) :
    μ = ν := by
  rcases isEmpty_or_nonempty (∀ i, α i) with hα | hα
  · exact Subsingleton.elim _ _
  have (i : ι) : Nonempty (α i) := hα.map (· i)
  choose u hu hlim using fun i ↦
    Filter.exists_seq_monotone_tendsto_atTop_atTop (α i)
  have hspan (i : ι) : ⋃ n, Iic (u i n) = univ :=
    iUnion_eq_univ_iff.2 fun x ↦ ((hlim i).eventually_ge_atTop x).exists
  -- The orthants `Iic (fun i ↦ u i n)` increase to the whole space.
  have hmono : Monotone fun n ↦ Iic fun i ↦ u i n := fun m n hmn ↦
    Iic_subset_Iic.2 fun i ↦ hu i hmn
  have huniv : ⋃ n, Iic (fun i ↦ u i n) = univ := iUnion_eq_univ_iff.2 fun x ↦
    (Filter.eventually_all.2 fun i ↦ (hlim i).eventually_ge_atTop (x i)).exists
  refine ext_of_generate_finite _ (generateFrom_eq_pi (C := fun i ↦ range (Iic : α i → _))
    (fun i ↦ ((borel_eq_generateFrom_Iic _).symm.trans BorelSpace.measurable_eq.symm))
    fun i ↦ ⟨fun n ↦ Iic (u i n), fun n ↦ mem_range_self _, hspan i⟩).symm
    (IsPiSystem.pi fun i ↦ isPiSystem_Iic) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    choose a ha using fun i ↦ hs i (mem_univ i)
    rw [← funext ha, pi_univ_Iic]
    exact h a
  · rw [← huniv, hmono.measure_iUnion, hmono.measure_iUnion]
    simp only [h]

/-- **Finite measures on `γ × (∀ i, α i)` are determined by box rectangles.** Two measures agreeing
on every product `S ×ˢ Set.univ.pi s` of a measurable set and a measurable box are equal, provided
the first is finite. -/
theorem ext_prod_pi {γ : Type*} [MeasurableSpace γ] {μ ν : Measure (γ × ∀ i, α i)}
    [IsFiniteMeasure μ]
    (h : ∀ S : Set γ, MeasurableSet S → ∀ s : ∀ i, Set (α i), (∀ i, MeasurableSet (s i)) →
      μ (S ×ˢ univ.pi s) = ν (S ×ˢ univ.pi s)) :
    μ = ν := by
  refine ext_of_generate_finite (image2 (· ×ˢ ·) {S : Set γ | MeasurableSet S}
    (univ.pi '' univ.pi fun i ↦ {s : Set (α i) | MeasurableSet s})) ?_ ?_ ?_ ?_
  · exact (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
      isCountablySpanning_measurableSet
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)).symm
  · exact MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi
  · rintro _ ⟨S, hS, _, ⟨s, hs, rfl⟩, rfl⟩
    exact h S hS s fun i ↦ hs i (mem_univ i)
  · simpa using h univ .univ (fun _ ↦ univ) fun _ ↦ .univ

/-- **Expanding a product of finite sums of measures.** The product of the finite sums
`∑ j ∈ t i, μ i j` is the sum, over the choices `x ∈ Fintype.piFinset t` of one summand in each
coordinate, of the product measures `Measure.pi fun i ↦ μ i (x i)`. This is the measure form of
`Finset.prod_univ_sum`. -/
theorem pi_finsetSum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {κ : ι → Type*} (t : ∀ i, Finset (κ i))
    (μ : ∀ i, κ i → Measure (α i)) [∀ i j, SigmaFinite (μ i j)] :
    Measure.pi (fun i ↦ ∑ j ∈ t i, μ i j) =
      ∑ x ∈ Fintype.piFinset t, Measure.pi fun i ↦ μ i (x i) := by
  have (i : ι) : SigmaFinite (∑ j ∈ t i, μ i j) :=
    Finset.sum_induction _ SigmaFinite (fun _ _ _ _ ↦ inferInstance) inferInstance
      fun _ _ ↦ inferInstance
  refine pi_eq fun s _ ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, pi_pi, Finset.prod_univ_sum]

/-- **Scaling the factors of a product measure.** Multiplying each factor of a finite product
measure by a scalar `c i` multiplies the product measure by `∏ i, c i`. -/
theorem pi_smul {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (c : ι → ℝ≥0) (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  refine pi_eq fun s _ ↦ ?_
  simp only [pi_pi, coe_nnreal_smul_apply, Finset.prod_mul_distrib, ENNReal.ofNNReal_finsetProd]

/-- The finite product of Dirac measures at `a i` is the Dirac measure at `a`. -/
@[simp]
theorem pi_dirac {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (a : ∀ i, α i) :
    (Measure.pi fun i ↦ Measure.dirac (a i)) = Measure.dirac a := by
  refine pi_eq fun s hs ↦ ?_
  classical
  simp [dirac_apply' _ (.univ_pi hs), fun i ↦ dirac_apply' (a i) (hs i), Set.indicator,
    Finset.prod_boole]

/-- **Monotonicity of a product measure in its factors.** If `μ i ≤ ν i` for every `i`, then
`Measure.pi μ ≤ Measure.pi ν`, for arbitrary factors: both sides come from Mathlib's outer
measure `MeasureTheory.OuterMeasure.pi`, the largest outer measure bounded on boxes by the
product of the side measures. -/
@[gcongr]
theorem pi_mono {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ ν : ∀ i, Measure (α i)} (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.pi, Measure.pi, toMeasure_apply _ _ hs, toMeasure_apply _ _ hs]
  refine OuterMeasure.le_pi.2 (fun t _ ↦ ?_) s
  exact (OuterMeasure.pi_pi_le _ t).trans (Finset.prod_le_prod fun i _ ↦ h i (t i))

/-- **A product measure with a zero factor is zero.** If one factor `μ k` of a finite product
measure vanishes, then so does `Measure.pi μ`, for arbitrary factors. -/
theorem pi_eq_zero_of_eq_zero {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} {k : ι} (hk : μ k = 0) :
    Measure.pi μ = 0 := by
  rw [← measure_univ_eq_zero, ← Set.pi_univ univ]
  refine le_antisymm ((pi_pi_le _ _).trans_eq ?_) bot_le
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- **The factors of a σ-finite product measure are σ-finite.** If `Measure.pi μ` is σ-finite and no
factor is zero, then every factor `μ i` is σ-finite, for arbitrary factors. A zero factor has to be
excluded, since it makes the product zero whatever the other factors are. -/
theorem sigmaFinite_of_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, NeZero (μ i)]
    [SigmaFinite (Measure.pi μ)] (i : ι) : SigmaFinite (μ i) := by
  classical
  -- The space is covered by countably many sets `t k n`, the product of whose projections is
  -- finite.
  have hcover (k : ℕ) : ∃ t : ℕ → Set (∀ i, α i), spanningSets (Measure.pi μ) k ⊆ ⋃ n, t n ∧
      ∑' n, ⨆ _ : (t n).Nonempty, piPremeasure (fun i ↦ (μ i).toOuterMeasure) (t n) < ∞ := by
    have h := measure_spanningSets_lt_top (Measure.pi μ) k
    generalize spanningSets (Measure.pi μ) k = s, measurableSet_spanningSets (Measure.pi μ) k = hs
      at h ⊢
    rw [Measure.pi, toMeasure_apply _ _ hs, OuterMeasure.pi, OuterMeasure.boundedBy_apply] at h
    simpa only [iInf_lt_iff, exists_prop] using h
  choose t ht hsum using hcover
  have hfin {k n : ℕ} (hn : (t k n).Nonempty) (h0 : ∀ i, μ i (eval i '' t k n) ≠ 0) (i : ι) :
      μ i (eval i '' t k n) ≠ ∞ := by
    have hprod : ∏ i, μ i (eval i '' t k n) ≠ ∞ := by
      refine ne_top_of_le_ne_top (hsum k).ne (le_trans ?_ (le_tsum _ n))
      simp only [hn, iSup_pos, piPremeasure, Measure.coe_toOuterMeasure, le_refl]
    exact fun hi ↦ hprod (WithTop.prod_eq_top (Finset.mem_univ i) hi fun j _ ↦ h0 j)
  -- The point `x` avoids every null projection.
  have hx (i : ι) : ∃ x : α i, ∀ p : ℕ × ℕ, x ∈ eval i '' t p.1 p.2 →
      μ i (eval i '' t p.1 p.2) ≠ 0 := by
    by_contra! h
    refine NeZero.ne (μ i) (measure_univ_eq_zero.1 (measure_mono_null (fun x _ ↦ ?_)
      ((measure_biUnion_null_iff
        (to_countable {p : ℕ × ℕ | μ i (eval i '' t p.1 p.2) = 0})).2 fun _ hp ↦ hp)))
    obtain ⟨p, hp, h0⟩ := h x
    exact mem_biUnion h0 hp
  choose x hx using hx
  -- Moving `x` along the coordinate `i` covers `α i` by projections of finite measure.
  refine sigmaFinite_of_countable
    (S := {s | μ i s ≠ ∞} ∩ range fun p : ℕ × ℕ ↦ eval i '' t p.1 p.2)
    ((countable_range _).mono inter_subset_right) (fun s hs ↦ hs.1.lt_top)
    (eq_univ_of_forall fun y ↦ ?_)
  obtain ⟨k, hk⟩ := mem_iUnion.1
    ((iUnion_spanningSets (Measure.pi μ)).symm ▸ mem_univ (update x i y))
  obtain ⟨n, hn⟩ := mem_iUnion.1 (ht k hk)
  refine ⟨_, ⟨fun htop ↦ ?_, (k, n), rfl⟩, _, hn, update_self i y x⟩
  refine hfin ⟨_, hn⟩ (fun j ↦ ?_) i htop
  obtain rfl | hj := eq_or_ne j i
  · exact htop ▸ ENNReal.top_ne_zero
  · exact hx j (k, n) ⟨_, hn, update_of_ne hj y x⟩

/-- **The factors of a finite product measure are finite.** If `Measure.pi μ` is a finite measure
and no factor is zero, then every factor `μ i` is finite, for arbitrary factors. A zero factor has
to be excluded, since it makes the product zero whatever the other factors are. -/
theorem isFiniteMeasure_of_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, NeZero (μ i)]
    [IsFiniteMeasure (Measure.pi μ)] (i : ι) : IsFiniteMeasure (μ i) := by
  have (i : ι) : SigmaFinite (μ i) := sigmaFinite_of_pi i
  refine ⟨lt_top_iff_ne_top.2 fun hi ↦ measure_ne_top (Measure.pi μ) univ ?_⟩
  rw [Measure.pi_univ]
  exact WithTop.prod_eq_top (Finset.mem_univ i) hi fun j _ ↦
    measure_univ_ne_zero.2 (NeZero.ne (μ j))

/-- **Restricting a product measure to a box.** For arbitrary factors and measurable sides `s i`,
the restriction of `Measure.pi μ` to the box `univ.pi s` is the product of the restrictions of the
factors. Mathlib's `MeasureTheory.Measure.restrict_pi_pi` is the version for σ-finite factors and
arbitrary sides. -/
theorem restrict_pi_pi_of_measurableSet {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) {s : ∀ i, Set (α i)}
    (hs : ∀ i, MeasurableSet (s i)) :
    (Measure.pi μ).restrict (univ.pi s) = Measure.pi fun i ↦ (μ i).restrict (s i) := by
  refine le_antisymm (Measure.le_iff.2 fun A hA ↦ ?_) ?_
  · -- The restricted product is at most the product of the restricted sides on every box.
    rw [Measure.pi, Measure.pi, toMeasure_apply _ _ hA, ← Measure.pi]
    refine OuterMeasure.le_pi.2 (fun t _ ↦ ?_) A
    calc (Measure.pi μ).restrict (univ.pi s) (univ.pi t)
        = Measure.pi μ (univ.pi fun i ↦ t i ∩ s i) := by
          rw [Measure.restrict_apply' (.univ_pi hs), pi_inter_distrib]
      _ ≤ ∏ i, μ i (t i ∩ s i) := Measure.pi_pi_le _ _
      _ = ∏ i, (μ i).restrict (s i) (t i) := by simp_rw [Measure.restrict_apply' (hs _)]
  · -- The product of the restrictions is concentrated on the box and is at most `Measure.pi μ`.
    have hmem : ∀ᵐ x ∂Measure.pi fun i ↦ (μ i).restrict (s i), x ∈ univ.pi s := by
      simpa only [mem_univ_pi] using Measure.ae_pi_of_ae fun i ↦ ae_restrict_mem (hs i)
    rw [← Measure.restrict_eq_self_of_ae_mem hmem]
    exact Measure.restrict_mono_measure (pi_mono fun i ↦ Measure.restrict_le_self) _

/-- **Restriction to some coordinates of a product measure.** Restricting a finite product
assignment along an embedding `e` of index types pulls null sets of the product of the selected
factors `μ (e i)` back to null sets of `Measure.pi μ`. The retained factors are arbitrary, and the
discarded ones are σ-finite. If the product of the discarded factors is a probability measure, the
restriction is measure preserving, by `TauCeti.measurePreserving_pi_comp_embedding`. -/
theorem quasiMeasurePreserving_pi_comp_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : κ → Type*} [∀ j, MeasurableSpace (α j)] (μ : ∀ j, Measure (α j)) (e : ι ↪ κ)
    [hσ : ∀ j : {j // j ∉ range e}, SigmaFinite (μ j)] :
    QuasiMeasurePreserving (fun x : ∀ j, α j ↦ fun i ↦ x (e i))
      (Measure.pi μ) (Measure.pi fun i ↦ μ (e i)) := by
  classical
  -- Exhaust the space by boxes whose retained sides are full and whose discarded sides have
  -- finite measure.
  have hs (j : κ) : ∃ s : ℕ → Set (α j), Monotone s ∧ (∀ n, MeasurableSet (s n)) ∧
      ⋃ n, s n = univ ∧ (j ∈ range e → ∀ n, s n = univ) ∧ (j ∉ range e → ∀ n, μ j (s n) ≠ ∞) := by
    by_cases hj : j ∈ range e
    · exact ⟨fun _ ↦ univ, monotone_const, fun _ ↦ .univ, iUnion_const _, fun _ _ ↦ rfl,
        fun h ↦ (h hj).elim⟩
    · have : SigmaFinite (μ j) := hσ ⟨j, hj⟩
      exact ⟨spanningSets (μ j), monotone_spanningSets _, measurableSet_spanningSets _,
        iUnion_spanningSets _, fun h ↦ (hj h).elim,
        fun _ n ↦ (measure_spanningSets_lt_top _ n).ne⟩
  choose s hmono hmeas hU hret hfin using hs
  have hr : Measurable fun x : ∀ j, α j ↦ fun i ↦ x (e i) := by fun_prop
  refine ⟨hr.aemeasurable, .mk fun A hA h0 ↦ ?_⟩
  rw [map_apply hr hA, ← inter_univ (_ ⁻¹' A), ← Set.pi_univ univ, ← funext hU,
    ← iUnion_univ_pi_of_monotone hmono, inter_iUnion, measure_iUnion_null_iff]
  intro n
  rw [← restrict_apply (hr hA), restrict_pi_pi_of_measurableSet μ fun j ↦ hmeas j n]
  have h := inv_mul_pi_preimage_comp_embedding_le (fun j ↦ (μ j).restrict (s j n)) e A
  simp only [hret _ (mem_range_self _), restrict_univ, h0, nonpos_iff_eq_zero, mul_eq_zero,
    ENNReal.inv_eq_zero] at h
  refine h.resolve_left (ENNReal.prod_ne_top fun j _ ↦ ?_)
  simpa using hfin j j.property n

/-- **Fibres over a set of coordinates.** The measure of a set under a finite product measure is
the integral, over the coordinates outside `p`, of the product measures of its fibres over the
coordinates in `p`. This is `MeasureTheory.Measure.prod_apply_symm` transported along Mathlib's
splitting `MeasurableEquiv.piEquivPiSubtypeProd` of the coordinates. -/
theorem pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] {s : Set (∀ i, α i)} (hs : MeasurableSet s) :
    Measure.pi μ s = ∫⁻ z, Measure.pi (fun i : {i // p i} ↦ μ i)
      {y | (MeasurableEquiv.piEquivPiSubtypeProd α p).symm (y, z) ∈ s}
        ∂Measure.pi fun i : {i // ¬p i} ↦ μ i := by
  rw [← (measurePreserving_piEquivPiSubtypeProd μ p).symm.measure_preimage hs.nullMeasurableSet,
    Measure.prod_apply_symm ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm.measurable hs)]
  rfl

/-- A finite product of binary products of σ-finite measures rearranges into the binary product of
the two finite products. This is `MeasureTheory.measurePreserving_arrowProdEquivProdArrow` for
spaces that may depend on the index. -/
theorem map_pi_prod {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    (Measure.pi fun i ↦ (μ i).prod (ν i)).map (fun x ↦ (fun i ↦ (x i).1, fun i ↦ (x i).2)) =
      (Measure.pi μ).prod (Measure.pi ν) := by
  refine (prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi
    (FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn)
    (FiniteSpanningSetsIn.pi fun i ↦ (ν i).toFiniteSpanningSetsIn) ?_).symm
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hpre : (fun x : ∀ i, α i × β i ↦ (fun i ↦ (x i).1, fun i ↦ (x i).2)) ⁻¹'
      (univ.pi s ×ˢ univ.pi t) = univ.pi fun i ↦ s i ×ˢ t i := by
    ext
    simp [Set.mem_pi, forall_and]
  rw [Measure.map_apply (by fun_prop) ((MeasurableSet.univ_pi fun i ↦ hs i trivial).prod
    (MeasurableSet.univ_pi fun i ↦ ht i trivial)), hpre]
  simp_rw [Measure.pi_pi, Measure.prod_prod, Finset.prod_mul_distrib]

end MeasureTheory.Measure

namespace MeasureTheory

variable {n : ℕ} {α : Fin (n + 2) → Type*} [∀ k, MeasurableSpace (α k)]

/-- Splitting off a pair preserves the finite product of coordinatewise sigma-finite measures. -/
theorem measurePreserving_piFinPair (μ : ∀ k, Measure (α k)) [∀ k, SigmaFinite (μ k)]
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinPair (α := α) i j) (Measure.pi μ)
      (((μ i).prod (μ (i.succAbove j))).prod
        (Measure.pi fun l ↦ μ (i.succAbove (j.succAbove l)))) := by
  have h := ((measurePreserving_prodAssoc (μ i) (μ (i.succAbove j))
        (Measure.pi fun l ↦ μ (i.succAbove (j.succAbove l)))).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id (μ i)).prod
        (measurePreserving_piFinSuccAbove (fun k ↦ μ (i.succAbove k)) j)).comp
      (measurePreserving_piFinSuccAbove μ i))
  refine h.congr (MeasurableEquiv.piFinPair i j).measurable (Filter.Eventually.of_forall ?_)
  intro z
  rw [MeasurableEquiv.piFinPair_apply]
  rfl

/-- The volume on a finite product of pairs is the product over the coordinates of the product
volumes on the pairs. -/
theorem volume_pi_prod_eq_pi {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasureSpace (α i)]
    [∀ i, MeasureSpace (β i)] :
    (volume : Measure (∀ i, α i × β i)) =
      Measure.pi fun i ↦ (volume : Measure (α i)).prod (volume : Measure (β i)) := by
  rw [volume_pi]
  exact congrArg Measure.pi (funext fun _ ↦ Measure.volume_eq_prod _ _)

/-- Combining two scalar coordinates and an `ι`-indexed vector into a function on
`Fin 1 ⊕ ι ⊕ Fin 1` preserves `volume`. -/
theorem volume_preserving_sumFinOne {ι : Type*} [Fintype ι] {α : Type*} [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] :
    MeasurePreserving
      (fun r : α × α × (ι → α) ↦
        (Sum.elim (fun _ : Fin 1 ↦ r.1) (Sum.elim r.2.2 fun _ : Fin 1 ↦ r.2.1) :
          Fin 1 ⊕ ι ⊕ Fin 1 → α))
      volume volume := by
  have h₁ := (volume_preserving_funUnique (Fin 1) α).symm
  have h₂ := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ Fin 1 ↦ α
  have h₃ := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Fin 1 ⊕ ι ⊕ Fin 1 ↦ α
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  convert (h₃.comp (h₁.prod (h₂.comp ((MeasurePreserving.id _).prod h₁)))).comp
    ((MeasurePreserving.id _).prod Measure.measurePreserving_swap) using 1
  ext r i
  rcases i with _ | i | _ <;> simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

/-- Joining two coordinate vectors along an equivalence `e : η ⊕ B ≃ κ` preserves product
measures `Measure.pi μ`. -/
theorem measurePreserving_sumElim_comp_symm {A η B κ : Type*} [MeasurableSpace A] [Fintype η]
    [Fintype B] [Fintype κ] (μ : κ → Measure A) [∀ i, SigmaFinite (μ i)] (e : η ⊕ B ≃ κ) :
    MeasurePreserving (fun p : (η → A) × (B → A) ↦ Sum.elim p.1 p.2 ∘ e.symm)
      ((Measure.pi fun i ↦ μ (e (Sum.inl i))).prod (Measure.pi fun j ↦ μ (e (Sum.inr j))))
      (Measure.pi μ) :=
  (measurePreserving_arrowCongr' (fun i ↦ μ (e i)) μ e (.refl A) (fun _ ↦ .id _)).comp
    (measurePreserving_sumPiEquivProdPi_symm (X := fun _ ↦ A) (fun i ↦ μ (e i)))

/-- Joining two coordinate vectors along an equivalence `e : η ⊕ B ≃ κ` preserves `volume`. -/
theorem volume_measurePreserving_sumElim_comp_symm {A η B κ : Type*} [MeasureSpace A] [Fintype η]
    [Fintype B] [Fintype κ] [SigmaFinite (volume : Measure A)] (e : η ⊕ B ≃ κ) :
    MeasurePreserving (fun p : (η → A) × (B → A) ↦ Sum.elim p.1 p.2 ∘ e.symm)
      ((volume : Measure (η → A)).prod (volume : Measure (B → A))) volume :=
  measurePreserving_sumElim_comp_symm (fun _ ↦ volume) e

end MeasureTheory

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {β : Option ι → Type*} [∀ i, MeasurableSpace (β i)]

/-- Adjoining the coordinate at `none` carries the product of `Measure.pi fun i ↦ μ (some i)` and
`μ none` to the product measure `Measure.pi μ`. -/
theorem measurePreserving_piOptionEquivProd_symm (μ : ∀ i, Measure (β i))
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (MeasurableEquiv.piOptionEquivProd β).symm
      ((Measure.pi fun i ↦ μ (some i)).prod (μ none)) (Measure.pi μ) :=
  ⟨(MeasurableEquiv.piOptionEquivProd β).symm.measurable, Measure.pi_map_piOptionEquivProd μ⟩

/-- Adjoining the coordinate at `none` carries the product of the restrictions of
`Measure.pi fun i ↦ μ (some i)` and of `μ none` to the sides of a box to the restriction of
`Measure.pi μ` to the box. -/
theorem measurePreserving_piOptionEquivProd_symm_restrict_pi (μ : ∀ i, Measure (β i))
    [∀ i, SigmaFinite (μ i)] (s : ∀ i, Set (β i)) :
    MeasurePreserving (MeasurableEquiv.piOptionEquivProd β).symm
      (((Measure.pi fun i ↦ μ (some i)).restrict (Set.univ.pi fun i ↦ s (some i))).prod
        ((μ none).restrict (s none)))
      ((Measure.pi μ).restrict (Set.univ.pi s)) := by
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  exact measurePreserving_piOptionEquivProd_symm fun i ↦ (μ i).restrict (s i)

end MeasureTheory
