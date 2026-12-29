/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.Hellinger.Basic
import TauCeti.InformationTheory.Hellinger.DataProcessing
import TauCeti.InformationTheory.Hellinger.Prod
import TauCeti.Probability.ProductMeasure

/-!
# The Hellinger affinity of product measures

The Hellinger affinity is multiplicative over products of σ-finite measures:
`hellingerAffinity (P.prod P') (Q.prod Q') = hellingerAffinity P Q * hellingerAffinity P' Q'` and
`hellingerAffinity (Measure.pi P) (Measure.pi Q) = ∏ i, hellingerAffinity (P i) (Q i)`. For the
laws of `n` independent observations from `P` and from `Q` the affinity is therefore the `n`-th
power, and the squared Hellinger distance is `2 (1 - (1 - sqHellinger P Q / 2) ^ n)`: this is the
form used in lower bounds for samples of size `n`.

The affinity is the `toReal` value of the Hellinger integral of order `1/2`
(`TauCeti.hellingerAffinity_eq_toReal_hellingerIntegral`), and the first two identities follow
from the multiplicativity of the Hellinger integral (`TauCeti.hellingerIntegral_prod`,
`TauCeti.hellingerIntegral_pi`).

For an infinite product `Measure.infinitePi` of probability measures whose factors differ only on
a finite set `S` of coordinates, the product splits into the finite block over `S` and the block
over its complement (`TauCeti.measurePreserving_piEquivPiSubtypeProd_infinitePi`); the complement
block is the same probability measure under both products, with affinity `1`. For factors that
differ at any coordinates, data processing along the restriction to a finite set `I` of coordinates
bounds the affinity of the infinite products by that of the finite blocks over `I`.

## Main results

* `TauCeti.hellingerAffinity_prod`: the affinity of binary products.
* `TauCeti.hellingerAffinity_pi`: the affinity of finite products, for dependent products.
* `TauCeti.hellingerAffinity_pi_const`, `TauCeti.sqHellinger_pi_const`: the affinity and the
  squared Hellinger distance of the laws of independent observations indexed by a finite type.
* `TauCeti.mutuallySingular_pi_iff`: finite products of σ-finite measures are mutually singular
  exactly when the factors are mutually singular at some coordinate.
* `TauCeti.hellingerAffinity_infinitePi`: the affinity of infinite products of probability
  measures whose factors agree outside a finite set.
* `TauCeti.hellingerAffinity_infinitePi_le_prod`: the affinity of two infinite products is at
  most the product of the affinities of the factors over any finite set of coordinates.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Definition 2.3,
  property (iv), p. 83.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The Hellinger affinity of binary products of σ-finite measures is the product of the
affinities. -/
theorem hellingerAffinity_prod (P Q : Measure X) (P' Q' : Measure Y) [SigmaFinite P]
    [SigmaFinite Q] [SigmaFinite P'] [SigmaFinite Q'] :
    hellingerAffinity (P.prod P') (Q.prod Q') =
      hellingerAffinity P Q * hellingerAffinity P' Q' := by
  simp only [hellingerAffinity_eq_toReal_hellingerIntegral, hellingerIntegral_prod,
    ENNReal.toReal_mul]

/-- The Hellinger affinity of finite products of σ-finite measures is the product of the
affinities. -/
theorem hellingerAffinity_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q : ∀ i, Measure (X i)) [∀ i, SigmaFinite (P i)]
    [∀ i, SigmaFinite (Q i)] :
    hellingerAffinity (Measure.pi P) (Measure.pi Q) = ∏ i, hellingerAffinity (P i) (Q i) := by
  simp only [hellingerAffinity_eq_toReal_hellingerIntegral, hellingerIntegral_pi,
    ENNReal.toReal_prod]

/-- The Hellinger affinity between the laws of independent observations from `P` and from `Q`,
indexed by a finite type `ι`, is `hellingerAffinity P Q ^ Fintype.card ι`. -/
theorem hellingerAffinity_pi_const (ι : Type*) [Fintype ι] (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] :
    hellingerAffinity (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ Q) =
      hellingerAffinity P Q ^ Fintype.card ι := by
  rw [hellingerAffinity_pi, Finset.prod_const, Finset.card_univ]

/-- The squared Hellinger distance between the laws of independent observations from `P` and
from `Q`, indexed by a finite type `ι` with `n` elements, is
`2 (1 - (1 - sqHellinger P Q / 2) ^ n)`. -/
theorem sqHellinger_pi_const (ι : Type*) [Fintype ι] (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] :
    sqHellinger (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ Q) =
      2 * (1 - (1 - sqHellinger P Q / 2) ^ Fintype.card ι) := by
  rw [sqHellinger_def, hellingerAffinity_pi_const, sqHellinger_def]
  congr 3
  ring

/-- Finite products of σ-finite measures are mutually singular exactly when the two factors at some
coordinate are mutually singular. -/
theorem mutuallySingular_pi_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P Q : ∀ i, Measure (X i)} [∀ i, SigmaFinite (P i)]
    [∀ i, SigmaFinite (Q i)] : Measure.pi P ⟂ₘ Measure.pi Q ↔ ∃ i, P i ⟂ₘ Q i := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  simp only [← hellingerIntegral_eq_zero_iff h0 h1, hellingerIntegral_pi, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and]

/-- The Hellinger affinity of infinite products of probability measures whose factors agree
outside a finite set `S` of coordinates is the product of the affinities over `S`. -/
theorem hellingerAffinity_infinitePi {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (S : Finset ι) (hPQ : ∀ i ∉ S, P i = Q i) :
    hellingerAffinity (Measure.infinitePi P) (Measure.infinitePi Q) =
      ∏ i ∈ S, hellingerAffinity (P i) (Q i) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)
  have hmap (R : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (R i)] :=
    (measurePreserving_piEquivPiSubtypeProd_infinitePi R (· ∈ S)).map_eq
  have hcompl : (fun i : {i // i ∉ S} ↦ P i) = fun i : {i // i ∉ S} ↦ Q i :=
    funext fun i ↦ hPQ i i.property
  -- Split both products into the block over `S` and the block over its complement; the
  -- complement blocks are the same probability measure, of affinity `1`.
  rw [← e.measurableEmbedding.hellingerAffinity_map, hmap P, hmap Q, hellingerAffinity_prod,
    hcompl, hellingerAffinity_self, probReal_univ, mul_one]
  -- The blocks over `S` are finite products.
  simp_rw [Measure.infinitePi_eq_pi, hellingerAffinity_pi]
  exact Finset.prod_coe_sort S fun i ↦ hellingerAffinity (P i) (Q i)

/-- The Hellinger affinity of two infinite products is at most the product of the affinities of
the factors over any finite set `I` of coordinates. -/
theorem hellingerAffinity_infinitePi_le_prod {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q : ∀ i, Measure (X i)) (I : Finset ι) :
    hellingerAffinity (Measure.infinitePi P) (Measure.infinitePi Q) ≤
      ∏ i ∈ I, hellingerAffinity (P i) (Q i) := by
  have hprod := Finset.prod_nonneg fun i (_ : i ∈ I) ↦ hellingerAffinity_nonneg (P i) (Q i)
  -- Unless all factors are probability measures, one of the products is `0`.
  by_cases hP : ∀ i, IsProbabilityMeasure (P i)
  swap
  · rwa [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hP,
      hellingerAffinity_zero_left]
  by_cases hQ : ∀ i, IsProbabilityMeasure (Q i)
  swap
  · rwa [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hQ,
      hellingerAffinity_zero_right]
  have h := hellingerAffinity_le_hellingerAffinity_map (P := Measure.infinitePi P)
    (Q := Measure.infinitePi Q) (g := I.restrict)
    (Finset.measurable_restrict I).aemeasurable (Finset.measurable_restrict I).aemeasurable
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict,
    hellingerAffinity_pi] at h
  exact h.trans_eq (Finset.prod_coe_sort I fun i ↦ hellingerAffinity (P i) (Q i))

end TauCeti
