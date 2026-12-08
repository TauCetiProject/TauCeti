/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.Hellinger.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.ProductMeasure

/-!
# The Hellinger affinity of product measures

The Hellinger affinity is multiplicative over products of σ-finite measures:
`hellingerAffinity (P.prod P') (Q.prod Q') = hellingerAffinity P Q * hellingerAffinity P' Q'` and
`hellingerAffinity (Measure.pi P) (Measure.pi Q) = ∏ i, hellingerAffinity (P i) (Q i)`. For the
laws of `n` independent observations from `P` and from `Q` the affinity is therefore the `n`-th
power, and the squared Hellinger distance is `2 (1 - (1 - sqHellinger P Q / 2) ^ n)`: this is the
form used in lower bounds for samples of size `n`.

With the dominating measures `P + Q` on each factor, the density of a product is the product of
the densities, the square root of a product of nonnegative numbers is the product of the square
roots, and the integral of a product of functions of separate coordinates is the product of the
integrals.

For an infinite product `Measure.infinitePi` of probability measures whose factors differ only on
a finite set `S` of coordinates, the product splits into the finite block over `S` and the block
over its complement (`TauCeti.measurePreserving_piEquivPiSubtypeProd_infinitePi`); the complement
block is the same probability measure under both products, with affinity `1`.

## Main results

* `TauCeti.hellingerAffinity_prod`: the affinity of binary products.
* `TauCeti.hellingerAffinity_pi`: the affinity of finite products, for dependent products.
* `TauCeti.hellingerAffinity_pi_const`, `TauCeti.sqHellinger_pi_const`: the affinity and the
  squared Hellinger distance of the laws of independent observations indexed by a finite type.
* `TauCeti.hellingerAffinity_infinitePi`: the affinity of infinite products of probability
  measures whose factors agree outside a finite set.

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
  -- A product of measures dominated by `P + Q` and `P' + Q'` has the product density.
  have key {R : Measure X} {R' : Measure Y} (h : R ≪ P + Q) (h' : R' ≪ P' + Q')
      [SigmaFinite R] [SigmaFinite R'] :
      R.prod R' = ((P + Q).prod (P' + Q')).withDensity
        fun z ↦ R.rnDeriv (P + Q) z.1 * R'.rnDeriv (P' + Q') z.2 := by
    rw [← prod_withDensity (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _),
      Measure.withDensity_rnDeriv_eq _ _ h, Measure.withDensity_rnDeriv_eq _ _ h']
  have eP := key (Measure.absolutelyContinuous_self_add P Q)
    (Measure.absolutelyContinuous_self_add P' Q')
  have eQ := key (Measure.absolutelyContinuous_add_self P Q)
    (Measure.absolutelyContinuous_add_self P' Q')
  have sP : SigmaFinite (((P + Q).prod (P' + Q')).withDensity
      fun z ↦ P.rnDeriv (P + Q) z.1 * P'.rnDeriv (P' + Q') z.2) := eP ▸ inferInstance
  have sQ : SigmaFinite (((P + Q).prod (P' + Q')).withDensity
      fun z ↦ Q.rnDeriv (P + Q) z.1 * Q'.rnDeriv (P' + Q') z.2) := eQ ▸ inferInstance
  rw [eP, eQ, hellingerAffinity_withDensity (by fun_prop) (by fun_prop), hellingerAffinity_def,
    hellingerAffinity_def, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  beta_reduce
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_mul_mul_comm, Real.sqrt_mul (by positivity)]

/-- The Hellinger affinity of finite products of σ-finite measures is the product of the
affinities. -/
theorem hellingerAffinity_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q : ∀ i, Measure (X i)) [∀ i, SigmaFinite (P i)]
    [∀ i, SigmaFinite (Q i)] :
    hellingerAffinity (Measure.pi P) (Measure.pi Q) = ∏ i, hellingerAffinity (P i) (Q i) := by
  have eP := Measure.pi_eq_withDensity_prod_rnDeriv
    fun i ↦ Measure.absolutelyContinuous_self_add (P i) (Q i)
  have eQ := Measure.pi_eq_withDensity_prod_rnDeriv
    fun i ↦ Measure.absolutelyContinuous_add_self (P i) (Q i)
  have sP : SigmaFinite ((Measure.pi fun i ↦ P i + Q i).withDensity
      fun x ↦ ∏ i, (P i).rnDeriv (P i + Q i) (x i)) := eP ▸ inferInstance
  have sQ : SigmaFinite ((Measure.pi fun i ↦ P i + Q i).withDensity
      fun x ↦ ∏ i, (Q i).rnDeriv (P i + Q i) (x i)) := eQ ▸ inferInstance
  have hm (R : ∀ i, Measure (X i)) :
      AEMeasurable (fun x : ∀ i, X i ↦ ∏ i, (R i).rnDeriv (P i + Q i) (x i))
        (Measure.pi fun i ↦ P i + Q i) :=
    (Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i)).aemeasurable
  rw [eP, eQ, hellingerAffinity_withDensity (hm P) (hm Q)]
  simp only [hellingerAffinity_def]
  rw [← integral_fintype_prod_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  rw [ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
    Real.sqrt_prod _ fun i _ ↦ by positivity]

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

end TauCeti
