/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Separation
public import TauCeti.Algebra.Cluster.Seed.Specialization.Semifield.Transport

import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Semifield functoriality and ring specialization of cluster algebras

Let `sP` be a normalized binomial seed over the group ring `ℤ[P]` with initial data `(B, y)` in
a semiring ambient algebra. By `Seed.clusterAlgebra_le_chartAlgebra_of_commRing`,
`sP.clusterAlgebra S` lies in `sP.chartAlgebra S` for arbitrary frozen rows. Using
`Seed.specializeClusterAlgebraAmbient` on `sP.chartAlgebra S`, this module constructs:

1. Coefficient transport (`Seed.clusterAlgebraHomOfCoefficientMap`): for
   `σ : CoefficientSemifieldHom P Q'`, a realization `φ' : Q' →* C'ˣ` into a commutative semiring,
   a ring homomorphism `ψ : ℤ[P] →+* C'` with `ψ p = φ' (σ p)`, and a realized seed `sG` with
   normalized binomial state `(B, σ ∘ y)` along which every mutation word of `sP` exists, the ring
   homomorphism `sP.clusterAlgebra S →+* sG.clusterAlgebra S` that expands in the chart of `sP`,
   applies `ψ` to the coefficients and evaluates in the chart of `sG`, with coordinate,
   frozen-inverse, scalar, uniqueness and expansion laws. Constructions 2 and 3 are its
   instances, the mutation words being supplied by the relevant totality theorems.
2. Coefficient-semifield functoriality (`Seed.clusterAlgebraHomOfSemifieldHom`): for
   `φ : CoefficientSemifieldHom P Q` and a *generating* seed `sQ` over `ℤ[Q]` whose state is the
   normalized binomial state for `(B, φ ∘ y)` in a commutative ring `G`, a ring homomorphism
   `sP.clusterAlgebra S →+* sQ.clusterAlgebra S` sending each coordinate reached along a word to
   the coordinate of `sQ` reached along the same word, with identity, composition and re-rooting
   laws, and intertwining the Laurent expansions via `AddMonoidAlgebra.mapRingHom`.
3. Ring specialization (`Seed.clusterAlgebraHomOfRealization`): for a unit realization
   `φ : P →* Cˣ` into a commutative ring and a *generating and admissible* realized seed `sC` in
   a semiring ambient algebra `E` whose state is the normalized binomial state for `(B, y)`, the
   corresponding ring homomorphism `sP.clusterAlgebra S →+* sC.clusterAlgebra S`, with the same
   coordinate, frozen-inverse, uniqueness and expansion laws, and, when the two realized seeds
   share their Laurent chart, its factorization through semifield functoriality.

All three constructions transport coordinates along every mutation word that exists on both
sides; the targets of 2 and 3 are total classes, so every word exists there. Without frozen
variables, the specialized formal representatives `B.normalizedLaurent y w j` represent the
realized coordinates of *any* realized normalized binomial seed, with no generating or
admissibility hypothesis (`Seed.IsMutationWord.laurentChart_mapRingHom_normalizedLaurent`, in
`TauCeti.Algebra.Cluster.Seed.Laurent.Semifield`).

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  Definition 12.1 (coefficient specialization) and Proposition 12.2 (its extension to a ring
  homomorphism of cluster algebras). `Seed.clusterAlgebraHomOfSemifieldHom` is this
  specialization for coefficient-semifield homomorphisms, and
  `Seed.clusterAlgebraHomOfRealization` extends it to admissible ring realizations.
-/

public section

namespace TauCeti.Seed

open CoefficientSemifield ExchangeMatrix

section Helpers

private theorem eq_of_coordinates_aux
    {𝕂 𝕂' R R' I K F G : Type*} [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂']
    [CommSemiring R] [CommSemiring R'] [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
    [Semiring F] [Algebra R F] [Semiring G] [Algebra R' G]
    {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R'}
    {sP : Seed c row 1 F} {sG : Seed c' row 1 G} (S : Set {i : I // i ∉ Set.range row})
    (hword : ∀ {w : List K} {tP : Seed c row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    {f g : sP.clusterAlgebra S →+* sG.clusterAlgebra S}
    (halg : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hf : ∀ (w : List K) (tP : Seed c row 1 F) (tG : Seed c' row 1 G)
      (hwP : sP.IsMutationWord w tP) (_hwG : sG.IsMutationWord w tG) (k : K),
      (f ⟨_, mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩ : G) =
        tG.chart.monomial (Finsupp.single (row k) 1))
    (hg : ∀ (w : List K) (tP : Seed c row 1 F) (tG : Seed c' row 1 G)
      (hwP : sP.IsMutationWord w tP) (_hwG : sG.IsMutationWord w tG) (k : K),
      (g ⟨_, mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩ : G) =
        tG.chart.monomial (Finsupp.single (row k) 1))
    (hfr : ∀ j : {i : I // i ∉ Set.range row},
      (f ⟨_, sP.frozen_coordinate_mem_clusterAlgebra S j⟩ : G) =
        sG.chart.monomial (Finsupp.single j.val 1))
    (hgr : ∀ j : {i : I // i ∉ Set.range row},
      (g ⟨_, sP.frozen_coordinate_mem_clusterAlgebra S j⟩ : G) =
        sG.chart.monomial (Finsupp.single j.val 1)) :
    f = g := by
  refine eq_of_clusterAlgebra_generators sP S halg (fun tP htP k ↦ Subtype.ext ?_)
    (fun j ↦ Subtype.ext ((hfr j).trans (hgr j).symm))
  obtain ⟨w, hwP⟩ := reachable_iff_exists_isMutationWord.mp htP
  obtain ⟨tG, hwG⟩ := hword hwP
  exact (hf w tP tG hwP hwG k).trans (hg w tP tG hwP hwG k).symm

/-- Specializing along `ψ` into `t` and then along `χ` into `u` is specializing along `χ.comp ψ`,
for the ambient specializations of cluster algebras. -/
private theorem specializeClusterAlgebraAmbient_comp_apply
    {𝕂 𝕂' 𝕂'' R R' R'' I K F G H : Type*} [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂']
    [CommMonoidWithZero 𝕂''] [CommSemiring R] [CommSemiring R'] [CommSemiring R''] [Fintype I]
    [DecidableEq I] [DecidableEq K] {row : K ↪ I} [Semiring F] [Algebra R F] [Semiring G]
    [Algebra R' G] [Semiring H] [Algebra R'' H] {c : CoefficientSystem 𝕂 R}
    {c' : CoefficientSystem 𝕂' R'} {c'' : CoefficientSystem 𝕂'' R''}
    (ψ : R →+* R') (χ : R' →+* R'') {s : Seed c row 1 F} {t : Seed c' row 1 G}
    (u : Seed c'' row 1 H) (S : Set {i : I // i ∉ Set.range row})
    (hles : s.clusterAlgebra S ≤ s.chartAlgebra S) (hlet : t.clusterAlgebra S ≤ t.chartAlgebra S)
    (x : s.clusterAlgebra S) {y : t.clusterAlgebra S}
    (hy : (y : G) = specializeClusterAlgebraAmbient ψ s t S hles x) :
    specializeClusterAlgebraAmbient χ t u S hlet y =
      specializeClusterAlgebraAmbient (χ.comp ψ) s u S hles x := by
  rw [specializeClusterAlgebraAmbient_apply_eq_specializeChart,
    specializeClusterAlgebraAmbient_apply_eq_specializeChart,
    ← specializeChart_specializeChart ψ χ s t u S]
  exact congrArg (specializeChart χ t u S) (Subtype.ext ((Subalgebra.coe_inclusion _ _).trans
    (hy.trans (specializeClusterAlgebraAmbient_apply_eq_specializeChart ψ s t S hles x))))

end Helpers

section CoefficientMap

variable {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [Semiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommSemiring C'] [Semiring G] [Algebra C' G]
  (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
  (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))

/-- **Coefficient transport of cluster algebras** (FZ IV, Proposition 12.2, in the generality
of a coefficient map into any realization). Let `sP` over `ℤ[P]` have normalized binomial state
`(B, y)`, let `σ : CoefficientSemifieldHom P Q'`, and let `ψ : ℤ[P] →+* C'` send each `p : P`
to `φ' (σ p)`. If `sG` is a seed for the realization `φ' : Q' →* C'ˣ` with normalized binomial
state `(B, σ ∘ y)` along which every mutation word of `sP` exists, this is the ring homomorphism
`sP.clusterAlgebra S →+* sG.clusterAlgebra S` which expands in the chart of `sP`, applies `ψ` to
the coefficients, and evaluates in the chart of `sG`: the codomain restriction of
`specializeClusterAlgebraAmbient`. -/
noncomputable def clusterAlgebraHomOfCoefficientMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ {w : List K} {tP : Seed _ row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    (S : Set {i : I // i ∉ Set.range row}) :
    sP.clusterAlgebra S →+* sG.clusterAlgebra S :=
  (specializeClusterAlgebraAmbient ψ sP sG S
      (sP.clusterAlgebra_le_chartAlgebra_of_commRing S)).codRestrict (sG.clusterAlgebra S)
    (sP.clusterAlgebra_ringHom_mem_clusterAlgebra_of_words sG S _ hword
      (fun r ↦ by
        rw [specializeClusterAlgebraAmbient_algebraMap]
        exact (sG.clusterAlgebra S).algebraMap_mem (ψ r))
      (fun hwP hwG i ↦
        hwP.specializeClusterAlgebraAmbient_coordinate_ofNormalizedBinomials σ φ' ψ hψ
          hstateP hstateG S hwG i))

/-- The ambient value of `clusterAlgebraHomOfCoefficientMap` is
`specializeClusterAlgebraAmbient`, through `RingHom.codRestrict_apply`. -/
private theorem val_clusterAlgebraHomOfCoefficientMap_eq_ambient
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ {w : List K} {tP : Seed _ row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S x :
        sG.clusterAlgebra S) : G) =
      specializeClusterAlgebraAmbient ψ sP sG S (sP.clusterAlgebra_le_chartAlgebra_of_commRing S)
        x := by
  rw [clusterAlgebraHomOfCoefficientMap, RingHom.codRestrict_apply]

/-- Unfolding the ambient value of `clusterAlgebraHomOfCoefficientMap`. -/
theorem val_clusterAlgebraHomOfCoefficientMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ {w : List K} {tP : Seed _ row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S x :
        sG.clusterAlgebra S) : G) =
      sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (sP.laurentChartExpansion S
          (Subalgebra.inclusion (sP.clusterAlgebra_le_chartAlgebra_of_commRing S) x))) :=
  (val_clusterAlgebraHomOfCoefficientMap_eq_ambient σ φ' ψ hψ sP sG hstateP hstateG hword S x).trans
    (specializeClusterAlgebraAmbient_apply ψ sP sG S _ x)

/-- `clusterAlgebraHomOfCoefficientMap` acts on ground scalars `ℤ[P]` via `ψ`. -/
@[simp]
theorem clusterAlgebraHomOfCoefficientMap_algebraMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ {w : List K} {tP : Seed _ row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    (S : Set {i : I // i ∉ Set.range row})
    (r : MonoidAlgebra ℤ P) :
    clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S
        (algebraMap (MonoidAlgebra ℤ P) _ r) =
      algebraMap C' (sG.clusterAlgebra S) (ψ r) := by
  apply Subtype.ext
  rw [val_clusterAlgebraHomOfCoefficientMap_eq_ambient, specializeClusterAlgebraAmbient_algebraMap,
    Subalgebra.coe_algebraMap]

/-- Along matching mutation words, `clusterAlgebraHomOfCoefficientMap` maps each coordinate over
`ℤ[P]` to the corresponding coordinate of `sG`. -/
theorem val_clusterAlgebraHomOfCoefficientMap_coordinate
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ {w : List K} {tP : Seed _ row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    (S : Set {i : I // i ∉ Set.range row})
    {w : List K} {tP : Seed _ row 1 F} {tG : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwG : sG.IsMutationWord w tG) (j : I) :
    ((clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ : sG.clusterAlgebra S) : G) =
      (tG.chart.monomial (Finsupp.single j 1) : G) :=
  (val_clusterAlgebraHomOfCoefficientMap_eq_ambient σ φ' ψ hψ sP sG hstateP hstateG hword S _).trans
    (hwP.specializeClusterAlgebraAmbient_coordinate_ofNormalizedBinomials σ φ' ψ hψ
      hstateP hstateG S hwG j)

/-- `clusterAlgebraHomOfCoefficientMap` sends the inverse of an initial frozen coordinate of `sP`
to the inverse of the corresponding initial frozen coordinate of `sG`. -/
theorem val_clusterAlgebraHomOfCoefficientMap_inv_frozen
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ {w : List K} {tP : Seed _ row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    (S : Set {i : I // i ∉ Set.range row})
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    ((clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S
        ⟨_, sP.inv_frozen_mem_clusterAlgebra S hj⟩ : sG.clusterAlgebra S) : G) =
      (((sG.chart.monomial (Finsupp.single j.val 1))⁻¹ : Gˣ) : G) :=
  (val_clusterAlgebraHomOfCoefficientMap_eq_ambient σ φ' ψ hψ sP sG hstateP hstateG hword S _).trans
    (specializeClusterAlgebraAmbient_inv_frozen ψ sP sG S _ hj)

/-- `clusterAlgebraHomOfCoefficientMap` is uniquely characterized by its action on `ℤ[P]`,
reachable mutable coordinates along words, and initial frozen coordinates. -/
theorem clusterAlgebraHomOfCoefficientMap_unique
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ {w : List K} {tP : Seed _ row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    (S : Set {i : I // i ∉ Set.range row})
    (f : sP.clusterAlgebra S →+* sG.clusterAlgebra S)
    (halg : ∀ r : MonoidAlgebra ℤ P,
      f (algebraMap (MonoidAlgebra ℤ P) _ r) = algebraMap C' (sG.clusterAlgebra S) (ψ r))
    (hvar : ∀ (w : List K) (tP : Seed _ row 1 F) (tG : Seed _ row 1 G)
      (hwP : sP.IsMutationWord w tP) (_hwG : sG.IsMutationWord w tG) (k : K),
      (f ⟨tP.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩ : G) =
        tG.chart.monomial (Finsupp.single (row k) 1))
    (hfr : ∀ j : {i : I // i ∉ Set.range row},
      (f ⟨sP.chart.monomial (Finsupp.single j.val 1),
          sP.frozen_coordinate_mem_clusterAlgebra S j⟩ : G) =
        sG.chart.monomial (Finsupp.single j.val 1)) :
    f = clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S :=
  eq_of_coordinates_aux S hword
    (fun r ↦ (halg r).trans (clusterAlgebraHomOfCoefficientMap_algebraMap σ φ' ψ hψ sP sG hstateP
      hstateG hword S r).symm)
    hvar (fun _ _ _ hwP hwG k ↦ val_clusterAlgebraHomOfCoefficientMap_coordinate σ φ' ψ hψ sP sG
      hstateP hstateG hword S hwP hwG (row k))
    hfr (fun j ↦ val_clusterAlgebraHomOfCoefficientMap_coordinate σ φ' ψ hψ sP sG hstateP hstateG
      hword S (.nil sP) (.nil sG) j.val)

/-- Every element in the image of `clusterAlgebraHomOfCoefficientMap` belongs to the target initial
chart algebra `sG.chartAlgebra S`. -/
theorem clusterAlgebraHomOfCoefficientMap_mem_chartAlgebra
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ {w : List K} {tP : Seed _ row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    (clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S x : G) ∈
      sG.chartAlgebra S :=
  (val_clusterAlgebraHomOfCoefficientMap_eq_ambient σ φ' ψ hψ sP sG hstateP hstateG hword S
    x).symm ▸ specializeClusterAlgebraAmbient_mem_chartAlgebra ψ sP sG S _ x

/-- `clusterAlgebraHomOfCoefficientMap` intertwines `laurentChartExpansion` via
`AddMonoidAlgebra.mapRingHom ψ`. -/
@[simp]
theorem laurentChartExpansion_clusterAlgebraHomOfCoefficientMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ {w : List K} {tP : Seed _ row 1 F}, sP.IsMutationWord w tP →
      ∃ tG, sG.IsMutationWord w tG)
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    sG.laurentChartExpansion S
        ⟨clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S x,
          clusterAlgebraHomOfCoefficientMap_mem_chartAlgebra σ φ' ψ hψ sP sG hstateP hstateG hword
            S x⟩ =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (sP.laurentChartExpansion S
          (Subalgebra.inclusion (sP.clusterAlgebra_le_chartAlgebra_of_commRing S) x)) :=
  (congrArg (sG.laurentChartExpansion S) (Subtype.ext
    (val_clusterAlgebraHomOfCoefficientMap_eq_ambient σ φ' ψ hψ sP sG hstateP hstateG hword S
      x))).trans
    (laurentChartExpansion_specializeClusterAlgebraAmbient ψ sP sG S _ x)

end CoefficientMap

section SemifieldHom

variable {P Q I K F G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [Semiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommRing G] [Algebra (MonoidAlgebra ℤ Q) G]

/-- **Coefficient specialization along a semifield homomorphism** (FZ IV, Definition 12.1 and
Proposition 12.2). Let `sP` over `ℤ[P]` have normalized binomial state `(B, y)` and let `sQ`
over `ℤ[Q]` be generating with normalized binomial state `(B, φ ∘ y)`. Then
`φ : CoefficientSemifieldHom P Q` induces the ring homomorphism
`sP.clusterAlgebra S →+* sQ.clusterAlgebra S` which expands in the chart of `sP`, maps
coefficients along `φ`, and evaluates in the chart of `sQ`. -/
noncomputable def clusterAlgebraHomOfSemifieldHom
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row}) :
    sP.clusterAlgebra S →+* sQ.clusterAlgebra S :=
  clusterAlgebraHomOfCoefficientMap φ (MonoidAlgebra.of ℤ Q).toHomUnits
    (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom) (fun p ↦ by simp [MonoidAlgebra.of_apply])
    sP sQ hstateP hstateQ (fun {w _} _ ↦ hsQ.exists_isMutationWord_ofCoefficientSemifield w) S

/-- Unfolding the ambient value of `clusterAlgebraHomOfSemifieldHom`. -/
theorem val_clusterAlgebraHomOfSemifieldHom
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S x :
        sQ.clusterAlgebra S) : G) =
      sQ.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (sP.laurentChartExpansion S
          (Subalgebra.inclusion (sP.clusterAlgebra_le_chartAlgebra_of_commRing S) x))) :=
  val_clusterAlgebraHomOfCoefficientMap _ _ _ _ sP sQ hstateP hstateQ _ S x

/-- `clusterAlgebraHomOfSemifieldHom` acts on ground scalars via
`MonoidAlgebra.mapDomainRingHom`. -/
@[simp]
theorem clusterAlgebraHomOfSemifieldHom_algebraMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (r : MonoidAlgebra ℤ P) :
    clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S
        (algebraMap (MonoidAlgebra ℤ P) _ r) =
      algebraMap (MonoidAlgebra ℤ Q) _ (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom r) :=
  clusterAlgebraHomOfCoefficientMap_algebraMap _ _ _ _ sP sQ hstateP hstateQ _ S r

/-- Along matching mutation words, `clusterAlgebraHomOfSemifieldHom` maps each seed coordinate to
the corresponding coordinate over `Q`. -/
theorem val_clusterAlgebraHomOfSemifieldHom_coordinate
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    {w : List K} {tP : Seed _ row 1 F} {tQ : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwQ : sQ.IsMutationWord w tQ) (j : I) :
    ((clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ : sQ.clusterAlgebra S) : G) =
      (tQ.chart.monomial (Finsupp.single j 1) : G) :=
  val_clusterAlgebraHomOfCoefficientMap_coordinate _ _ _ _ sP sQ hstateP hstateQ _ S hwP hwQ j

/-- `clusterAlgebraHomOfSemifieldHom` is uniquely characterized by its action on `ℤ[P]`, reachable
mutable coordinates along words, and initial frozen coordinates. -/
theorem clusterAlgebraHomOfSemifieldHom_unique
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (f : sP.clusterAlgebra S →+* sQ.clusterAlgebra S)
    (halg : ∀ r : MonoidAlgebra ℤ P,
      f (algebraMap (MonoidAlgebra ℤ P) _ r) =
        algebraMap (MonoidAlgebra ℤ Q) _ (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom r))
    (hvar : ∀ (w : List K) (tP : Seed _ row 1 F) (tQ : Seed _ row 1 G)
      (hwP : sP.IsMutationWord w tP) (_hwQ : sQ.IsMutationWord w tQ) (k : K),
      (f ⟨tP.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩ : G) =
        tQ.chart.monomial (Finsupp.single (row k) 1))
    (hfr : ∀ j : {i : I // i ∉ Set.range row},
      (f ⟨sP.chart.monomial (Finsupp.single j.val 1),
          sP.frozen_coordinate_mem_clusterAlgebra S j⟩ : G) =
        sQ.chart.monomial (Finsupp.single j.val 1)) :
    f = clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S :=
  clusterAlgebraHomOfCoefficientMap_unique _ _ _ _ sP sQ hstateP hstateQ _ S f halg hvar hfr

/-- `clusterAlgebraHomOfSemifieldHom` commutes with `laurentChartExpansion` via
`AddMonoidAlgebra.mapRingHom`. -/
@[simp]
theorem laurentChartExpansion_inclusion_clusterAlgebraHomOfSemifieldHom
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    sQ.laurentChartExpansion S (Subalgebra.inclusion
        (sQ.clusterAlgebra_le_chartAlgebra_of_commRing S)
        (clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S x)) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (sP.laurentChartExpansion S
          (Subalgebra.inclusion (sP.clusterAlgebra_le_chartAlgebra_of_commRing S) x)) :=
  (congrArg (sQ.laurentChartExpansion S) (Subtype.ext
    (Subalgebra.coe_inclusion (sQ.clusterAlgebra_le_chartAlgebra_of_commRing S) _))).trans
    (laurentChartExpansion_clusterAlgebraHomOfCoefficientMap φ (MonoidAlgebra.of ℤ Q).toHomUnits
      (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom) (fun p ↦ by simp [MonoidAlgebra.of_apply])
      sP sQ hstateP hstateQ (fun {w _} _ ↦ hsQ.exists_isMutationWord_ofCoefficientSemifield w) S x)

/-- `clusterAlgebraHomOfSemifieldHom` for `CoefficientSemifieldHom.id` is the identity map. -/
@[simp]
theorem clusterAlgebraHomOfSemifieldHom_id
    {B : ExchangeMatrix row} {y : K → Q}
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row}) :
    clusterAlgebraHomOfSemifieldHom sQ sQ (CoefficientSemifieldHom.id Q) hstateQ hsQ
        (by simpa using hstateQ) S =
      RingHom.id (sQ.clusterAlgebra S) := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  rw [RingHom.id_apply, val_clusterAlgebraHomOfSemifieldHom,
    CoefficientSemifieldHom.toMonoidHom_id, MonoidAlgebra.mapDomainRingHom_id,
    AddMonoidAlgebra.mapRingHom_id, RingHom.id_apply, sQ.laurentChart_laurentChartExpansion,
    Subalgebra.coe_inclusion]

/-- `clusterAlgebraHomOfSemifieldHom` is functorial under composition of coefficient-semifield
homomorphisms. -/
theorem clusterAlgebraHomOfSemifieldHom_comp
    {R' H' : Type*} [CoefficientSemifield R'] [CommRing H'] [Algebra (MonoidAlgebra ℤ R') H']
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (sR : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ R').toHomUnits)
      row 1 H')
    (φ : CoefficientSemifieldHom P Q) (χ : CoefficientSemifieldHom Q R')
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (hsR : sR.IsGenerating) (hstateR : sR.state = ExchangeData.ofNormalizedBinomials B (χ ∘ φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row}) :
    (clusterAlgebraHomOfSemifieldHom sQ sR χ hstateQ hsR hstateR S).comp
        (clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S) =
      clusterAlgebraHomOfSemifieldHom sP sR (χ.comp φ) hstateP hsR
        (by simpa [Function.comp_def] using hstateR) S := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  rw [RingHom.comp_apply]
  refine (val_clusterAlgebraHomOfCoefficientMap_eq_ambient _ _ _ _ sQ sR hstateQ hstateR _ S
    _).trans ((specializeClusterAlgebraAmbient_comp_apply _ _ sR S _ _ x
      (val_clusterAlgebraHomOfCoefficientMap_eq_ambient _ _ _ _ sP sQ hstateP hstateQ _ S
        x)).trans ?_)
  rw [← MonoidAlgebra.mapDomainRingHom_comp, ← CoefficientSemifieldHom.toMonoidHom_comp]
  exact (val_clusterAlgebraHomOfCoefficientMap_eq_ambient _ _ _ _ sP sR hstateP _ _ S x).symm

/-- Re-rooting `sP` and `sQ` along matching mutation words commutes with
`clusterAlgebraHomOfSemifieldHom`: the map built from the re-rooted seeds `tP`, `tQ` (with their
reached normalized states) agrees on ambient values with the original one. -/
theorem val_clusterAlgebraHomOfSemifieldHom_reroot
    {B : ExchangeMatrix row} {y : K → P}
    {sP tP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sQ tQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G}
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    {w : List K} (hwP : sP.IsMutationWord w tP) (hwQ : sQ.IsMutationWord w tQ)
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfSemifieldHom tP tQ φ
        (B := B.mutationWord w) (y := ((YSeed.mk y B.principal).mutationWord w).coefficient)
        (hwP.state_eq_ofNormalizedBinomials_principal hstateP)
        (hwQ.isGenerating hsQ) (hwQ.state_eq_ofNormalizedBinomials_map φ hstateQ) S
        ⟨(x : F), by rw [hwP.reachable.clusterAlgebra_eq S]; exact x.property⟩ :
        tQ.clusterAlgebra S) : G) =
      (clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S x :
        sQ.clusterAlgebra S) := by
  have htstateP := hwP.state_eq_ofNormalizedBinomials_principal hstateP
  let eP := Subalgebra.inclusion (le_of_eq (hwP.reachable.clusterAlgebra_eq S).symm)
  let eQ := Subalgebra.inclusion (le_of_eq (hwQ.reachable.clusterAlgebra_eq S))
  let hom := clusterAlgebraHomOfSemifieldHom tP tQ φ htstateP (hwQ.isGenerating hsQ)
    (hwQ.state_eq_ofNormalizedBinomials_map φ hstateQ) S
  -- The ambient value of the re-rooted map, read through the two inclusions.
  have hval (z : sP.clusterAlgebra S) :
      ((eQ.toRingHom.comp (hom.comp eP.toRingHom) z : sQ.clusterAlgebra S) : G) =
        (hom (eP z) : G) := by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact Subalgebra.coe_inclusion _ _
  -- A frozen coordinate of `sP` is the same element as the frozen coordinate of `tP`.
  have hfrozen (j : {i : I // i ∉ Set.range row}) :
      eP ⟨_, sP.frozen_coordinate_mem_clusterAlgebra S j⟩ =
        ⟨_, tP.frozen_coordinate_mem_clusterAlgebra S j⟩ :=
    Subtype.ext (congrArg Units.val (hwP.reachable.frozen_coordinate_eq j.property).symm)
  suffices h : eQ.toRingHom.comp (hom.comp eP.toRingHom) =
      clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S by
    rw [← h, hval]
    -- `eP x` is the re-rooted element: both have ambient value `x`.
    exact congrArg (fun z ↦ (hom z : G)) (Subtype.ext (Subalgebra.coe_inclusion _ x).symm)
  refine clusterAlgebraHomOfSemifieldHom_unique sP sQ φ hstateP hsQ hstateQ S _
    (fun r ↦ ?_) (fun w' uP uQ hwuP hwuQ k ↦ ?_) (fun j ↦ ?_)
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [eP.commutes, clusterAlgebraHomOfSemifieldHom_algebraMap, eQ.commutes]
  · rw [hval]
    exact val_clusterAlgebraHomOfSemifieldHom_coordinate tP tQ φ htstateP (hwQ.isGenerating hsQ)
      _ S (hwP.reverse.append hwuP) (hwQ.reverse.append hwuQ) (row k)
  · rw [hval, hfrozen, val_clusterAlgebraHomOfSemifieldHom_coordinate tP tQ φ htstateP
      (hwQ.isGenerating hsQ) _ S (.nil tP) (.nil tQ) j.val,
      hwQ.reachable.frozen_coordinate_eq j.property]

end SemifieldHom

section Realization

section GeneralRealization

variable {P I K F C E : Type*} [CoefficientSemifield P]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [Semiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommRing C] [Semiring E] [Algebra C E] (φ : P →* Cˣ)

/-- **Ring specialization of the universal cluster algebra** (extending FZ IV, Definition 12.1
and Proposition 12.2, to admissible ring realizations). Let `sP` over `ℤ[P]` have normalized
binomial state `(B, y)`, and let `sC` be a generating and admissible seed for the realization
`φ : P →* Cˣ` with the same normalized binomial state `(B, y)`. Then `φ` induces the ring
homomorphism `sP.clusterAlgebra S →+* sC.clusterAlgebra S` which expands in the chart of `sP`,
applies `ℤ[P] →+* C` to the coefficients, and evaluates in the chart of `sC`. -/
noncomputable def clusterAlgebraHomOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row}) :
    sP.clusterAlgebra S →+* sC.clusterAlgebra S :=
  clusterAlgebraHomOfCoefficientMap (CoefficientSemifieldHom.id P) φ
    (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom (fun p ↦ by simp) sP sC hstateP
    (by rwa [CoefficientSemifieldHom.coe_id, Function.id_comp])
    (fun {w _} _ ↦ hsC.exists_isMutationWord haC w) S

/-- Unfolding the ambient value of `clusterAlgebraHomOfRealization`. -/
theorem val_clusterAlgebraHomOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S x :
        sC.clusterAlgebra S) : E) =
      sC.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.laurentChartExpansion S
          (Subalgebra.inclusion (sP.clusterAlgebra_le_chartAlgebra_of_commRing S) x))) :=
  val_clusterAlgebraHomOfCoefficientMap _ _ _ _ sP sC hstateP _
    (fun {w _} _ ↦ hsC.exists_isMutationWord haC w) S x

/-- `clusterAlgebraHomOfRealization` acts on ground scalars `ℤ[P]` via `MonoidAlgebra.lift`. -/
@[simp]
theorem clusterAlgebraHomOfRealization_algebraMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (r : MonoidAlgebra ℤ P) :
    clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S
        (algebraMap (MonoidAlgebra ℤ P) _ r) =
      algebraMap C (sC.clusterAlgebra S)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ) r) :=
  clusterAlgebraHomOfCoefficientMap_algebraMap _ _ _ _ sP sC hstateP _
    (fun {w _} _ ↦ hsC.exists_isMutationWord haC w) S r

/-- Along matching mutation words, `clusterAlgebraHomOfRealization` maps each coordinate over
`ℤ[P]` to the specialized coordinate in `E`. -/
theorem val_clusterAlgebraHomOfRealization_coordinate
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    {w : List K} {tP : Seed _ row 1 F} {tC : Seed _ row 1 E}
    (hwP : sP.IsMutationWord w tP) (hwC : sC.IsMutationWord w tC) (j : I) :
    ((clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ : sC.clusterAlgebra S) : E) =
      (tC.chart.monomial (Finsupp.single j 1) : E) :=
  val_clusterAlgebraHomOfCoefficientMap_coordinate _ _ _ _ sP sC hstateP _
    (fun {w _} _ ↦ hsC.exists_isMutationWord haC w) S hwP hwC j

/-- `clusterAlgebraHomOfRealization` sends the inverse of an initial frozen coordinate of `sP` to
the inverse of the corresponding initial frozen coordinate of `sC`. -/
theorem val_clusterAlgebraHomOfRealization_inv_frozen
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    ((clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S
        ⟨_, sP.inv_frozen_mem_clusterAlgebra S hj⟩ : sC.clusterAlgebra S) : E) =
      (((sC.chart.monomial (Finsupp.single j.val 1))⁻¹ : Eˣ) : E) :=
  val_clusterAlgebraHomOfCoefficientMap_inv_frozen _ _ _ _ sP sC hstateP _
    (fun {w _} _ ↦ hsC.exists_isMutationWord haC w) S hj

/-- `clusterAlgebraHomOfRealization` is uniquely characterized by its action on `ℤ[P]`, reachable
mutable coordinates along words, and initial frozen coordinates. -/
theorem clusterAlgebraHomOfRealization_unique
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (f : sP.clusterAlgebra S →+* sC.clusterAlgebra S)
    (halg : ∀ r : MonoidAlgebra ℤ P,
      f (algebraMap (MonoidAlgebra ℤ P) _ r) =
        algebraMap C (sC.clusterAlgebra S)
          (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ) r))
    (hvar : ∀ (w : List K) (tP : Seed _ row 1 F) (tC : Seed _ row 1 E)
      (hwP : sP.IsMutationWord w tP) (_hwC : sC.IsMutationWord w tC) (k : K),
      (f ⟨tP.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩ : E) =
        tC.chart.monomial (Finsupp.single (row k) 1))
    (hfr : ∀ j : {i : I // i ∉ Set.range row},
      (f ⟨sP.chart.monomial (Finsupp.single j.val 1),
          sP.frozen_coordinate_mem_clusterAlgebra S j⟩ : E) =
        sC.chart.monomial (Finsupp.single j.val 1)) :
    f = clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S :=
  clusterAlgebraHomOfCoefficientMap_unique _ _ _ _ sP sC hstateP _
    (fun {w _} _ ↦ hsC.exists_isMutationWord haC w) S f halg hvar hfr

/-- `clusterAlgebraHomOfRealization` intertwines `laurentChartExpansion` via
`AddMonoidAlgebra.mapRingHom`. -/
@[simp]
theorem laurentChartExpansion_inclusion_clusterAlgebraHomOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    sC.laurentChartExpansion S (Subalgebra.inclusion
        (sC.clusterAlgebra_le_chartAlgebra_of_commRing S)
        (clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S x)) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.laurentChartExpansion S
          (Subalgebra.inclusion (sP.clusterAlgebra_le_chartAlgebra_of_commRing S) x)) :=
  (congrArg (sC.laurentChartExpansion S) (Subtype.ext
    (Subalgebra.coe_inclusion (sC.clusterAlgebra_le_chartAlgebra_of_commRing S) _))).trans
    (laurentChartExpansion_clusterAlgebraHomOfCoefficientMap (CoefficientSemifieldHom.id P) φ
      (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom (fun p ↦ by simp) sP sC
      hstateP (by rwa [CoefficientSemifieldHom.coe_id, Function.id_comp])
      (fun {w _} _ ↦ hsC.exists_isMutationWord haC w) S x)

/-- **Composition law**: specializing along `φQ.comp ψ.toMonoidHom` agrees, on ambient values,
with first applying `clusterAlgebraHomOfSemifieldHom` for `ψ` and then specializing along `φQ`,
when the two realized seeds share their Laurent chart. -/
theorem val_clusterAlgebraHomOfRealization_comp_homOfSemifieldHom_apply
    {Q G : Type*} [CoefficientSemifield Q] [CommRing G] [Algebra (MonoidAlgebra ℤ Q) G]
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (ψ : CoefficientSemifieldHom P Q) (φQ : Q →* Cˣ)
    (sCQ : Seed (CoefficientSystem.ofCoefficientSemifield φQ) row 1 E)
    (sCP : Seed (CoefficientSystem.ofCoefficientSemifield (φQ.comp ψ.toMonoidHom)) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (ψ ∘ y))
    (hsCQ : sCQ.IsGenerating) (haCQ : sCQ.Admissible)
    (hstateCQ : sCQ.state = ExchangeData.ofNormalizedBinomials B (ψ ∘ y))
    (hsCP : sCP.IsGenerating) (haCP : sCP.Admissible)
    (hstateCP : sCP.state = ExchangeData.ofNormalizedBinomials B y)
    (hchart : sCQ.laurentChart = sCP.laurentChart)
    (S : Set {i : I // i ∉ Set.range row})
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfRealization φQ sQ sCQ hstateQ hsCQ haCQ hstateCQ S
        (clusterAlgebraHomOfSemifieldHom sP sQ ψ hstateP hsQ hstateQ S x) :
        sCQ.clusterAlgebra S) : E) =
      (clusterAlgebraHomOfRealization (φQ.comp ψ.toMonoidHom) sP sCP hstateP hsCP haCP hstateCP
        S x : sCP.clusterAlgebra S) := by
  have hcoeff :
      ((MonoidAlgebra.lift ℤ C Q ((Units.coeHom C).comp φQ)).toRingHom).comp
          (MonoidAlgebra.mapDomainRingHom ℤ ψ.toMonoidHom) =
        (MonoidAlgebra.lift ℤ C P
          ((Units.coeHom C).comp (φQ.comp ψ.toMonoidHom))).toRingHom := by
    refine RingHom.ext fun r ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.lift_mapDomain, MonoidHom.comp_assoc]
  refine (val_clusterAlgebraHomOfCoefficientMap_eq_ambient _ _ _ _ sQ sCQ hstateQ _
    (fun {w _} _ ↦ hsCQ.exists_isMutationWord haCQ w) S _).trans
    ((specializeClusterAlgebraAmbient_comp_apply _ _ sCQ S _ _ x
      (val_clusterAlgebraHomOfCoefficientMap_eq_ambient _ _ _ _ sP sQ hstateP hstateQ _ S
        x)).trans ?_)
  rw [hcoeff, specializeClusterAlgebraAmbient_apply, hchart, val_clusterAlgebraHomOfRealization]

end GeneralRealization

end Realization

end TauCeti.Seed
