/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.SemifieldLaurent.Basic

/-!
# Semifield functoriality and ring specialization of cluster algebras

Let `sP` be a normalized binomial seed over the group ring `ℤ[P]` with initial data `(B, y)` and
`s.clusterAlgebra S ≤ s.chartAlgebra Set.univ` (for generating `sP` this is
`Seed.IsGenerating.clusterAlgebra_le_chartAlgebra_univ`, with arbitrary frozen rows). Using the
cluster Laurent expansion `Seed.clusterLaurentExpansion` of `sP`, this module constructs:

1. Coefficient transport (`Seed.clusterAlgebraHomOfCoefficientMap`): for
   `σ : CoefficientSemifieldHom P Q'`, a realization `φ' : Q' →* C'ˣ` into a commutative semiring,
   a ring homomorphism `ψ : ℤ[P] →+* C'` with `ψ p = φ' (σ p)`, and a realized seed `sG` with
   normalized binomial state `(B, σ ∘ y)` along which every mutation word exists, the ring
   homomorphism `sP.clusterAlgebra S →+* sG.clusterAlgebra S` that expands in the chart of `sP`,
   applies `ψ` to the coefficients and evaluates in the chart of `sG`, with coordinate,
   scalar, uniqueness and expansion laws. Constructions 2 and 3 are its instances, the mutation
   words being supplied by the relevant totality theorems.
2. Coefficient-semifield functoriality (`Seed.clusterAlgebraHomOfSemifieldHom`): for
   `φ : CoefficientSemifieldHom P Q` and a *generating* seed `sQ` over `ℤ[Q]` whose state is the
   normalized binomial state for `(B, φ ∘ y)`, a ring homomorphism
   `sP.clusterAlgebra S →+* sQ.clusterAlgebra S` sending each coordinate reached along a word to
   the coordinate of `sQ` reached along the same word, with identity, composition and re-rooting
   laws, and intertwining the Laurent expansions via `AddMonoidAlgebra.mapRingHom`.
3. Ring specialization (`Seed.clusterAlgebraHomOfRealization`): for a unit realization
   `φ : P →* Cˣ` into a commutative ring and a *generating and admissible* realized seed `sC`
   whose state is the normalized binomial state for `(B, y)`, the corresponding
   ring homomorphism `sP.clusterAlgebra S →+* sC.clusterAlgebra S`, with the same coordinate,
   uniqueness and expansion laws, and its factorization through semifield functoriality.

All three constructions transport coordinates along every mutation word that exists on both
sides; the targets of 2 and 3 are total classes, so every word exists there. Without frozen
variables, the specialized formal representatives `B.normalizedLaurent y w j` represent the
realized coordinates of *any* realized normalized binomial seed
(`Seed.IsMutationWord.laurentChart_mapRingHom_normalizedLaurent`), so its cluster algebra lies in
its upper cluster algebra.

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

private theorem coordinate_mul_eq_in_clusterAlgebra_ofNormalizedBinomials
    {P I K F : Type*} [CoefficientSemifield P] [Fintype I] [DecidableEq I] [DecidableEq K]
    {row : K ↪ I} [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
    {B : ExchangeMatrix row} {y : K → P}
    {sP tP₁ tP₂ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    {w : List K} {k : K} (hwP : sP.IsMutationWord w tP₁) (hstepP : tP₁.IsMutation k tP₂) :
    (⟨_, coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S (row k)⟩ *
        ⟨_, coordinate_mem_clusterAlgebra hwP.reachable S (row k)⟩ : sP.clusterAlgebra S) =
      MonoidAlgebra.of ℤ P
          (((YSeed.mk y B.principal).mutationWord w).coefficient k + 1)⁻¹ •
        (MonoidAlgebra.of ℤ P (((YSeed.mk y B.principal).mutationWord w).coefficient k) •
            ∏ i : {i : I // i ≠ row k},
              ⟨tP₁.chart.monomial (Finsupp.single i.val 1),
                coordinate_mem_clusterAlgebra hwP.reachable S i.val⟩ ^
                ((B.mutationWord w).matrix i.val k)⁺.toNat +
          ∏ i : {i : I // i ≠ row k},
            ⟨tP₁.chart.monomial (Finsupp.single i.val 1),
              coordinate_mem_clusterAlgebra hwP.reachable S i.val⟩ ^
              ((B.mutationWord w).matrix i.val k)⁻.toNat) := by
  have hwP_state : tP₁.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      ((YSeed.mk y B.principal).mutationWord w).coefficient := by
    rw [hwP.state_eq, hstateP, ExchangeData.mutationWord_ofNormalizedBinomials]
  have hexP := tP₁.exchangeElement_mul_coordinate_ofNormalizedBinomials hwP_state k
  rw [← hstepP.coordinate_eq, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits] at hexP
  apply Subtype.ext
  simpa using hexP

private theorem laurentChart_mapRingHom_clusterLaurentExpansion_step_aux
    {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
    [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
    [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
    [CommSemiring C'] [CommSemiring G] [Algebra C' G]
    (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
    (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP₁ tP₂ : Seed _ row 1 F} {tG₁ tG₂ : Seed _ row 1 G} {k : K}
    (hwP : sP.IsMutationWord w tP₁) (hstepP : tP₁.IsMutation k tP₂)
    (hwG : sG.IsMutationWord w tG₁) (hstepG : tG₁.IsMutation k tG₂)
    (ih : ∀ j : I,
      sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
          (sP.clusterLaurentExpansion S hleP
            ⟨tP₁.chart.monomial (Finsupp.single j 1),
              coordinate_mem_clusterAlgebra hwP.reachable S j⟩)) =
        (tG₁.chart.monomial (Finsupp.single j 1) : G)) :
    ∀ j : I,
      sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
          (sP.clusterLaurentExpansion S hleP
            ⟨tP₂.chart.monomial (Finsupp.single j 1),
              coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S j⟩)) =
        (tG₂.chart.monomial (Finsupp.single j 1) : G) := by
  intro j
  obtain rfl | hj := eq_or_ne j (row k)
  · apply (tG₁.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_right_cancel
    let F_hom : sP.clusterAlgebra S →+* G :=
      (sG.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ)).comp
        (sP.clusterLaurentExpansion S hleP).toRingHom
    have hF (x : sP.clusterAlgebra S) :
        F_hom x = sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
          (sP.clusterLaurentExpansion S hleP x)) := rfl
    have hF_alg (r : MonoidAlgebra ℤ P) :
        F_hom (algebraMap (MonoidAlgebra ℤ P) _ r) = algebraMap C' G (ψ r) := by
      rw [hF, AlgHom.commutes, laurentChart_mapRingHom_algebraMap]
    have hexG := tG₁.exchangeElement_mul_coordinate_ofNormalizedBinomials
      (hwG.state_eq_ofNormalizedBinomials_map σ hstateG) k
    rw [← hstepG.coordinate_eq] at hexG
    have hmul : F_hom ⟨_, coordinate_mem_clusterAlgebra
          (hwP.reachable.trans hstepP.step.reachable) S (row k)⟩ *
        (tG₁.chart.monomial (Finsupp.single (row k) 1) : G) =
        F_hom (⟨_, coordinate_mem_clusterAlgebra
            (hwP.reachable.trans hstepP.step.reachable) S (row k)⟩ *
          ⟨_, coordinate_mem_clusterAlgebra hwP.reachable S (row k)⟩) := by
      have hb : F_hom ⟨_, coordinate_mem_clusterAlgebra hwP.reachable S (row k)⟩ =
          (tG₁.chart.monomial (Finsupp.single (row k) 1) : G) := ih (row k)
      rw [map_mul, hb]
    rw [← hF, hmul, coordinate_mul_eq_in_clusterAlgebra_ofNormalizedBinomials hstateP S hwP hstepP,
      Algebra.smul_def, Algebra.smul_def, map_mul, map_add, map_mul, map_prod, map_prod]
    simp only [map_pow, hF_alg, hF, ih]
    rw [hexG, Algebra.smul_def, Algebra.smul_def]
    simp only [Function.comp_apply, hψ, map_inv, map_add, map_one]
  · have hP :
        (⟨(tP₂.chart.monomial (Finsupp.single j 1) : F),
          coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S j⟩ :
          sP.clusterAlgebra S) =
          ⟨tP₁.chart.monomial (Finsupp.single j 1),
            coordinate_mem_clusterAlgebra hwP.reachable S j⟩ :=
      Subtype.ext (congrArg Units.val (hstepP.coordinate_eq_of_ne j hj))
    rw [hP, hstepG.coordinate_eq_of_ne j hj]
    exact ih j

private theorem laurentChart_mapRingHom_clusterLaurentExpansion_word_aux
    {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
    [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
    [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
    [CommSemiring C'] [CommSemiring G] [Algebra C' G]
    (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
    (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tG : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwG : sG.IsMutationWord w tG) (j : I) :
    sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (sP.clusterLaurentExpansion S hleP
          ⟨tP.chart.monomial (Finsupp.single j 1),
            coordinate_mem_clusterAlgebra hwP.reachable S j⟩)) =
      (tG.chart.monomial (Finsupp.single j 1) : G) := by
  induction w using List.reverseRecOn generalizing tP tG j with
  | nil =>
    obtain rfl := isMutationWord_nil_iff.mp hwP
    obtain rfl := isMutationWord_nil_iff.mp hwG
    have hX : sP.clusterLaurentExpansion S hleP
        ⟨sP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra (Reachable.refl sP) S j⟩ = LaurentRing.X j := by
      apply sP.laurentChart_injective
      rw [laurentChart_clusterLaurentExpansion, laurentChart_X]
    rw [hX, LaurentRing.mapRingHom_X, laurentChart_X]
  | append_singleton w k ih =>
    obtain ⟨tP₁, hwP₁, hstepP₁⟩ := isMutationWord_append_iff.mp hwP
    obtain ⟨tG₁, hwG₁, hstepG₁⟩ := isMutationWord_append_iff.mp hwG
    exact laurentChart_mapRingHom_clusterLaurentExpansion_step_aux σ φ' ψ hψ hstateP hstateG S
      hleP hwP₁ (isMutationWord_singleton_iff.mp hstepP₁) hwG₁
      (isMutationWord_singleton_iff.mp hstepG₁) (fun j' ↦ ih hwP₁ hwG₁ j') j

private theorem mem_clusterAlgebra_of_mapRingHom_aux
    {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
    [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
    [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
    [CommSemiring C'] [CommSemiring G] [Algebra C' G]
    (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
    (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ w : List K, ∃ t, sG.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (sP.clusterLaurentExpansion S hleP x)) ∈ sG.clusterAlgebra S := by
  let F_hom : sP.clusterAlgebra S →+* G :=
    (sG.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ)).comp
      (sP.clusterLaurentExpansion S hleP).toRingHom
  have hF (x : sP.clusterAlgebra S) :
      F_hom x = sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (sP.clusterLaurentExpansion S hleP x)) := rfl
  rw [← hF]
  refine ringHom_mem_subsemiring_of_generators sP S (sG.clusterAlgebra S).toSubsemiring F_hom
    (fun r ↦ ?_) (fun tP htP k ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ ?_) x
  · rw [hF, AlgHom.commutes, laurentChart_mapRingHom_algebraMap]
    exact (sG.clusterAlgebra S).algebraMap_mem (ψ r)
  · obtain ⟨w, hwP⟩ := reachable_iff_exists_isMutationWord.mp htP
    obtain ⟨tG, hwG⟩ := hword w
    rw [hF, laurentChart_mapRingHom_clusterLaurentExpansion_word_aux σ φ' ψ hψ hstateP hstateG S
      hleP hwP hwG (row k)]
    exact mutable_coordinate_mem_clusterAlgebra hwG.reachable S k
  · rw [hF, laurentChart_mapRingHom_clusterLaurentExpansion_word_aux σ φ' ψ hψ hstateP hstateG S
      hleP (.nil sP) (.nil sG) j.val]
    exact sG.frozen_coordinate_mem_clusterAlgebra S j
  · rw [hF, clusterLaurentExpansion_inv_frozen sP S hleP hj, AddMonoidAlgebra.mapRingHom_single,
      map_one,
      laurentChart_single, one_smul, ← sG.chart.monomial_inv sG.isAlt]
    exact sG.inv_frozen_mem_clusterAlgebra S hj

private theorem eq_of_coordinates_aux
    {𝕂 𝕂' R R' I K F G : Type*} [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂']
    [CommSemiring R] [CommSemiring R'] [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
    [Semiring F] [Algebra R F] [Semiring G] [Algebra R' G]
    {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R'}
    {sP : Seed c row 1 F} {sG : Seed c' row 1 G} (S : Set {i : I // i ∉ Set.range row})
    (hword : ∀ w : List K, ∃ t, sG.IsMutationWord w t)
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
  obtain ⟨tG, hwG⟩ := hword w
  exact (hf w tP tG hwP hwG k).trans (hg w tP tG hwP hwG k).symm

end Helpers

section CoefficientMap

variable {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommSemiring C'] [CommSemiring G] [Algebra C' G]
  (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
  (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))

/-- **Coefficient transport of cluster algebras** (FZ IV, Proposition 12.2, in the generality
of a coefficient map into any realization). Let `sP` over `ℤ[P]` have normalized binomial state
`(B, y)` and Laurent containment `hleP`, let `σ : CoefficientSemifieldHom P Q'`, and let
`ψ : ℤ[P] →+* C'` send each `p : P` to `φ' (σ p)`. If `sG` is a seed for the realization
`φ' : Q' →* C'ˣ` with normalized binomial state `(B, σ ∘ y)` along which every mutation word
exists, this is the ring homomorphism `sP.clusterAlgebra S →+* sG.clusterAlgebra S` which expands
in the chart of `sP`, applies `ψ` to the coefficients, and evaluates in the chart of `sG`. -/
noncomputable def clusterAlgebraHomOfCoefficientMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ w : List K, ∃ t, sG.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) :
    sP.clusterAlgebra S →+* sG.clusterAlgebra S :=
  RingHom.codRestrict
    ((sG.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ)).comp
      (sP.clusterLaurentExpansion S hleP).toRingHom)
    (sG.clusterAlgebra S)
    (mem_clusterAlgebra_of_mapRingHom_aux σ φ' ψ hψ hstateP hstateG hword S hleP)

/-- Unfolding the ambient value of `clusterAlgebraHomOfCoefficientMap`. -/
theorem val_clusterAlgebraHomOfCoefficientMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ w : List K, ∃ t, sG.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S hleP x :
        sG.clusterAlgebra S) : G) =
      sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (sP.clusterLaurentExpansion S hleP x)) := by
  simp [clusterAlgebraHomOfCoefficientMap]

/-- `clusterAlgebraHomOfCoefficientMap` acts on ground scalars `ℤ[P]` via `ψ`. -/
@[simp]
theorem clusterAlgebraHomOfCoefficientMap_algebraMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ w : List K, ∃ t, sG.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (r : MonoidAlgebra ℤ P) :
    clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S hleP
        (algebraMap (MonoidAlgebra ℤ P) _ r) =
      algebraMap C' (sG.clusterAlgebra S) (ψ r) := by
  apply Subtype.ext
  rw [val_clusterAlgebraHomOfCoefficientMap, AlgHom.commutes, laurentChart_mapRingHom_algebraMap]
  rfl

/-- Along matching mutation words, `clusterAlgebraHomOfCoefficientMap` maps each coordinate over
`ℤ[P]` to the corresponding coordinate of `sG`. -/
theorem val_clusterAlgebraHomOfCoefficientMap_coordinate
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ w : List K, ∃ t, sG.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tG : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwG : sG.IsMutationWord w tG) (j : I) :
    ((clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S hleP
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ : sG.clusterAlgebra S) : G) =
      (tG.chart.monomial (Finsupp.single j 1) : G) := by
  rw [val_clusterAlgebraHomOfCoefficientMap]
  exact laurentChart_mapRingHom_clusterLaurentExpansion_word_aux σ φ' ψ hψ hstateP hstateG S hleP
    hwP hwG j

/-- `clusterAlgebraHomOfCoefficientMap` is uniquely characterized by its action on `ℤ[P]`,
reachable mutable coordinates along words, and initial frozen coordinates. -/
theorem clusterAlgebraHomOfCoefficientMap_unique
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ w : List K, ∃ t, sG.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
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
    f = clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S hleP :=
  eq_of_coordinates_aux S hword
    (fun r ↦ (halg r).trans (clusterAlgebraHomOfCoefficientMap_algebraMap σ φ' ψ hψ sP sG hstateP
      hstateG hword S hleP r).symm)
    hvar (fun _ _ _ hwP hwG k ↦ val_clusterAlgebraHomOfCoefficientMap_coordinate σ φ' ψ hψ sP sG
      hstateP hstateG hword S hleP hwP hwG (row k))
    hfr (fun j ↦ val_clusterAlgebraHomOfCoefficientMap_coordinate σ φ' ψ hψ sP sG hstateP hstateG
      hword S hleP (.nil sP) (.nil sG) j.val)

/-- `clusterAlgebraHomOfCoefficientMap` intertwines `clusterLaurentExpansion` via
`AddMonoidAlgebra.mapRingHom ψ`. -/
@[simp]
theorem clusterLaurentExpansion_clusterAlgebraHomOfCoefficientMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (hword : ∀ w : List K, ∃ t, sG.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleG : sG.clusterAlgebra S ≤ sG.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    sG.clusterLaurentExpansion S hleG
        (clusterAlgebraHomOfCoefficientMap σ φ' ψ hψ sP sG hstateP hstateG hword S hleP x) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ (sP.clusterLaurentExpansion S hleP x) := by
  apply sG.laurentChart_injective
  rw [laurentChart_clusterLaurentExpansion, ← val_clusterAlgebraHomOfCoefficientMap]

end CoefficientMap

section SemifieldHom

variable {P Q I K F G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommRing G] [Algebra (MonoidAlgebra ℤ Q) G]

omit [CoefficientSemifield P] in
private theorem exists_isMutationWord_of_isGenerating
    {sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G} (hsQ : sQ.IsGenerating) (w : List K) :
    ∃ t, sQ.IsMutationWord w t :=
  ⟨_, (isTotal_isGenerating_ofCoefficientSemifield (P := Q) (row := row) (F := G))
    |>.isMutationWord_mutationWord ⟨sQ, hsQ⟩ w⟩

/-- **Coefficient specialization along a semifield homomorphism** (FZ IV, Definition 12.1 and
Proposition 12.2). Let `sP` over `ℤ[P]` have normalized binomial state `(B, y)` and Laurent
containment `hleP` (supplied for generating `sP` by
`IsGenerating.clusterAlgebra_le_chartAlgebra_univ`), and let `sQ` over `ℤ[Q]` be generating with
normalized binomial state `(B, φ ∘ y)`. Then `φ : CoefficientSemifieldHom P Q` induces the ring
homomorphism `sP.clusterAlgebra S →+* sQ.clusterAlgebra S` which expands in the chart of `sP`,
maps coefficients along `φ`, and evaluates in the chart of `sQ`. -/
noncomputable def clusterAlgebraHomOfSemifieldHom
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) :
    sP.clusterAlgebra S →+* sQ.clusterAlgebra S :=
  clusterAlgebraHomOfCoefficientMap φ (MonoidAlgebra.of ℤ Q).toHomUnits
    (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom) (fun p ↦ by simp [MonoidAlgebra.of_apply])
    sP sQ hstateP hstateQ (exists_isMutationWord_of_isGenerating hsQ) S hleP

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP x :
        sQ.clusterAlgebra S) : G) =
      sQ.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (sP.clusterLaurentExpansion S hleP x)) :=
  val_clusterAlgebraHomOfCoefficientMap _ _ _ _ sP sQ hstateP hstateQ _ S hleP x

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (r : MonoidAlgebra ℤ P) :
    clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP
        (algebraMap (MonoidAlgebra ℤ P) _ r) =
      algebraMap (MonoidAlgebra ℤ Q) _ (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom r) :=
  clusterAlgebraHomOfCoefficientMap_algebraMap _ _ _ _ sP sQ hstateP hstateQ _ S hleP r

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tQ : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwQ : sQ.IsMutationWord w tQ) (j : I) :
    ((clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ : sQ.clusterAlgebra S) : G) =
      (tQ.chart.monomial (Finsupp.single j 1) : G) :=
  val_clusterAlgebraHomOfCoefficientMap_coordinate _ _ _ _ sP sQ hstateP hstateQ _ S hleP hwP hwQ j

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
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
    f = clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP :=
  clusterAlgebraHomOfCoefficientMap_unique _ _ _ _ sP sQ hstateP hstateQ _ S hleP f halg hvar hfr

/-- `clusterAlgebraHomOfSemifieldHom` commutes with `clusterLaurentExpansion` via
`AddMonoidAlgebra.mapRingHom`. -/
@[simp]
theorem clusterLaurentExpansion_clusterAlgebraHomOfSemifieldHom
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleQ : sQ.clusterAlgebra S ≤ sQ.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    sQ.clusterLaurentExpansion S hleQ
        (clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP x) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (sP.clusterLaurentExpansion S hleP x) :=
  clusterLaurentExpansion_clusterAlgebraHomOfCoefficientMap _ _ _ _ sP sQ hstateP hstateQ _ S hleP
    hleQ x

/-- `clusterAlgebraHomOfSemifieldHom` for `CoefficientSemifieldHom.id` is the identity map. -/
@[simp]
theorem clusterAlgebraHomOfSemifieldHom_id
    {B : ExchangeMatrix row} {y : K → Q}
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleQ : sQ.clusterAlgebra S ≤ sQ.chartAlgebra Set.univ) :
    clusterAlgebraHomOfSemifieldHom sQ sQ (CoefficientSemifieldHom.id Q) hstateQ hsQ
        (by simpa using hstateQ) S hleQ =
      RingHom.id (sQ.clusterAlgebra S) := by
  symm
  refine clusterAlgebraHomOfSemifieldHom_unique sQ sQ (CoefficientSemifieldHom.id Q) hstateQ hsQ
    (by simpa using hstateQ) S hleQ (RingHom.id _) ?_ ?_ (fun _ ↦ rfl)
  · intro r
    rw [RingHom.id_apply, CoefficientSemifieldHom.toMonoidHom_id,
      MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply]
  · intro w tQ tQ' hwQ hwQ' k
    obtain rfl := hwQ.eq hwQ'
    rfl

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
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleQ : sQ.clusterAlgebra S ≤ sQ.chartAlgebra Set.univ) :
    (clusterAlgebraHomOfSemifieldHom sQ sR χ hstateQ hsR hstateR S hleQ).comp
        (clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP) =
      clusterAlgebraHomOfSemifieldHom sP sR (χ.comp φ) hstateP hsR
        (by simpa [Function.comp_def] using hstateR) S hleP := by
  refine clusterAlgebraHomOfSemifieldHom_unique sP sR (χ.comp φ) hstateP hsR
    (by simpa [Function.comp_def] using hstateR) S hleP _ ?_ ?_ ?_
  · intro r
    rw [RingHom.comp_apply, clusterAlgebraHomOfSemifieldHom_algebraMap,
      clusterAlgebraHomOfSemifieldHom_algebraMap,
      ← RingHom.comp_apply (MonoidAlgebra.mapDomainRingHom ℤ χ.toMonoidHom),
      ← MonoidAlgebra.mapDomainRingHom_comp, CoefficientSemifieldHom.toMonoidHom_comp]
  · intro w tP tR hwP hwR k
    let htot := isTotal_isGenerating_ofCoefficientSemifield (P := Q) (row := row) (F := G)
    let tQ := htot.mutationWord ⟨sQ, hsQ⟩ w
    have hwQ : sQ.IsMutationWord w tQ.val := htot.isMutationWord_mutationWord ⟨sQ, hsQ⟩ w
    rw [RingHom.comp_apply]
    have h1 : clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP
          ⟨tP.chart.monomial (Finsupp.single (row k) 1),
            mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩ =
        ⟨tQ.val.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra hwQ.reachable S k⟩ :=
      Subtype.ext (val_clusterAlgebraHomOfSemifieldHom_coordinate sP sQ φ hstateP hsQ hstateQ S
        hleP hwP hwQ (row k))
    rw [h1]
    exact val_clusterAlgebraHomOfSemifieldHom_coordinate sQ sR χ hstateQ hsR hstateR S hleQ
      hwQ hwR (row k)
  · intro j
    rw [RingHom.comp_apply]
    have h1 : clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP
          ⟨sP.chart.monomial (Finsupp.single j.val 1),
            sP.frozen_coordinate_mem_clusterAlgebra S j⟩ =
        ⟨sQ.chart.monomial (Finsupp.single j.val 1),
          sQ.frozen_coordinate_mem_clusterAlgebra S j⟩ :=
      Subtype.ext (val_clusterAlgebraHomOfSemifieldHom_coordinate sP sQ φ hstateP hsQ hstateQ S
        hleP (IsMutationWord.nil sP) (IsMutationWord.nil sQ) j.val)
    rw [h1]
    exact val_clusterAlgebraHomOfSemifieldHom_coordinate sQ sR χ hstateQ hsR hstateR S hleQ
      (IsMutationWord.nil sQ) (IsMutationWord.nil sR) j.val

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hletP : tP.clusterAlgebra S ≤ tP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfSemifieldHom tP tQ φ
        (B := B.mutationWord w) (y := ((YSeed.mk y B.principal).mutationWord w).coefficient)
        (by rw [hwP.state_eq, hstateP, ExchangeData.mutationWord_ofNormalizedBinomials])
        (hwQ.isGenerating hsQ) (hwQ.state_eq_ofNormalizedBinomials_map φ hstateQ)
        S hletP
        ⟨(x : F), by rw [hwP.reachable.clusterAlgebra_eq S]; exact x.property⟩ :
        tQ.clusterAlgebra S) : G) =
      (clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP x :
        sQ.clusterAlgebra S) := by
  have htstateP : tP.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      ((YSeed.mk y B.principal).mutationWord w).coefficient := by
    rw [hwP.state_eq, hstateP, ExchangeData.mutationWord_ofNormalizedBinomials]
  let eP := Subalgebra.inclusion (le_of_eq (hwP.reachable.clusterAlgebra_eq S).symm)
  let eQ := Subalgebra.inclusion (le_of_eq (hwQ.reachable.clusterAlgebra_eq S))
  let hom := clusterAlgebraHomOfSemifieldHom tP tQ φ htstateP (hwQ.isGenerating hsQ)
    (hwQ.state_eq_ofNormalizedBinomials_map φ hstateQ) S hletP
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
      clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP by
    rw [← h, hval]
    rfl
  refine clusterAlgebraHomOfSemifieldHom_unique sP sQ φ hstateP hsQ hstateQ S hleP _
    (fun r ↦ ?_) (fun w' uP uQ hwuP hwuQ k ↦ ?_) (fun j ↦ ?_)
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [eP.commutes, clusterAlgebraHomOfSemifieldHom_algebraMap, eQ.commutes]
  · rw [hval]
    exact val_clusterAlgebraHomOfSemifieldHom_coordinate tP tQ φ htstateP (hwQ.isGenerating hsQ)
      _ S hletP (hwP.reverse.append hwuP) (hwQ.reverse.append hwuQ) (row k)
  · rw [hval, hfrozen, val_clusterAlgebraHomOfSemifieldHom_coordinate tP tQ φ htstateP
      (hwQ.isGenerating hsQ) _ S hletP (.nil tP) (.nil tQ) j.val,
      hwQ.reachable.frozen_coordinate_eq j.property]

end SemifieldHom

section Realization

section NoFrozen

variable {P K C E : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing C] [CommRing E] [Algebra C E] (φ : P →* Cˣ)

private theorem laurentChart_mapRingHom_normalizedLaurent_step
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t₁ t₂ : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} {k : K} (hw₁ : s.IsMutationWord w t₁) (hstep : t₁.IsMutation k t₂)
    (ih : ∀ j : K,
      s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
          (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
          (B.normalizedLaurent y w j)) =
        (t₁.chart.monomial (Finsupp.single j 1) : E)) :
    ∀ j : K,
      s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
          (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
          (B.normalizedLaurent y (w ++ [k]) j)) =
        (t₂.chart.monomial (Finsupp.single j 1) : E) := by
  intro j
  obtain rfl | hj := eq_or_ne k j
  · apply (t₁.chart.monomial (Finsupp.single k 1)).isUnit.mul_right_cancel
    let ψ : MonoidAlgebra ℤ P →+* C :=
      (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
    let F_hom : LaurentRing (MonoidAlgebra ℤ P) K →+* E :=
      s.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (K →₀ ℤ) ψ)
    have hF (p : LaurentRing (MonoidAlgebra ℤ P) K) :
        F_hom p = s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ) ψ p) := rfl
    have hF_smul (r : MonoidAlgebra ℤ P) (p : LaurentRing (MonoidAlgebra ℤ P) K) :
        F_hom (r • p) = ψ r • F_hom p := by
      rw [hF, hF, AddMonoidAlgebra.mapRingHom_smul, map_smul]
    have hψ (p : P) : ψ (MonoidAlgebra.of ℤ P p) = (φ p : C) := by
      simp [ψ]
    have hF_ih (j' : K) :
        F_hom (B.normalizedLaurent y w j') = (t₁.chart.monomial (Finsupp.single j' 1) : E) :=
      ih j'
    have hmul : F_hom (B.normalizedLaurent y (w ++ [k]) k) *
          (t₁.chart.monomial (Finsupp.single k 1) : E) =
        F_hom (B.normalizedLaurent y (w ++ [k]) k * B.normalizedLaurent y w k) := by
      rw [map_mul, hF_ih k]
    have hex := t₁.exchangeElement_mul_coordinate_ofNormalizedBinomials
      (hw₁.state_eq_ofNormalizedBinomials hstate) k
    rw [← hstep.coordinate_eq] at hex
    simp only [Function.Embedding.refl_apply] at hex
    rw [← hF, hmul, ExchangeMatrix.normalizedLaurent_append_singleton_mul, hF_smul, map_add,
      hF_smul, map_prod, map_prod]
    simp only [map_pow, hF_ih, hψ]
    -- `hex` is indexed by `{i // i ≠ Embedding.refl K k}`, definitionally `{i // i ≠ k}`.
    exact hex.symm
  · rw [normalizedLaurent_append_singleton_of_ne B y w hj.symm, ih j,
      hstep.coordinate_eq_of_ne j (fun h ↦ hj (by simpa using h.symm))]

/-- For a realized normalized binomial seed without frozen variables (no generating or
admissibility hypothesis), applying the specialization ring map `ℤ[P] →+* C` to the formal
normalized Laurent representative recovers every coordinate reached along a mutation word in the
ambient ring `E`. -/
theorem IsMutationWord.laurentChart_mapRingHom_normalizedLaurent
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y w j)) =
      (t.chart.monomial (Finsupp.single j 1) : E) := by
  induction w using List.reverseRecOn generalizing t j with
  | nil =>
    obtain rfl := isMutationWord_nil_iff.mp h
    rw [normalizedLaurent_nil, LaurentRing.mapRingHom_X, laurentChart_X]
  | append_singleton w k ih =>
    obtain ⟨t₁, hw₁, hstep⟩ := isMutationWord_append_iff.mp h
    exact laurentChart_mapRingHom_normalizedLaurent_step φ hstate hw₁
      (isMutationWord_singleton_iff.mp hstep) (fun j' ↦ ih hw₁ j') j

/-- Every coordinate reached from a realized normalized binomial seed without frozen variables lies
in the initial chart algebra `s.chartAlgebra S` (for every `S`, all equal to the full-inversion
chart algebra since there are no frozen coordinates). -/
theorem Reachable.coordinate_mem_chartAlgebra_of_state_eq_ofNormalizedBinomials_realization
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y) (ht : s.Reachable t)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (j : K) :
    (t.chart.monomial (Finsupp.single j 1) : E) ∈ s.chartAlgebra S := by
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
  rw [← hw.laurentChart_mapRingHom_normalizedLaurent φ hstate j,
    s.chartAlgebra_eq_chartAlgebra_univ_of_surjective Function.surjective_id S,
    ← range_laurentChart_eq_chartAlgebra_univ]
  exact AlgHom.mem_range_self _ _

/-- For any realized normalized binomial seed without frozen variables over a commutative ring `C`
(in particular over `ℤ[P]` itself, with `φ = (MonoidAlgebra.of ℤ P).toHomUnits`), every cluster
algebra `s.clusterAlgebra S` is contained in the upper cluster algebra `s.upperClusterAlgebra S`. -/
theorem clusterAlgebra_le_upperClusterAlgebra_of_state_eq_ofNormalizedBinomials_realization
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra S := by
  rw [s.clusterAlgebra_le_upperClusterAlgebra_iff S]
  intro t ht _ hx
  obtain ⟨v, hv, k, rfl⟩ := mem_clusterVariables_iff.mp hx
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
  exact Reachable.coordinate_mem_chartAlgebra_of_state_eq_ofNormalizedBinomials_realization φ
    (hw.state_eq_ofNormalizedBinomials hstate) (ht.symm.trans hv) S k

/-- Without frozen variables, a realized normalized binomial seed has its cluster algebra contained
in the full-inversion Laurent chart algebra. -/
theorem clusterAlgebra_le_chartAlgebra_univ_of_state_eq_ofNormalizedBinomials_realization
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.clusterAlgebra S ≤ s.chartAlgebra Set.univ := by
  rw [← s.chartAlgebra_eq_chartAlgebra_univ_of_surjective Function.surjective_id S]
  exact (clusterAlgebra_le_upperClusterAlgebra_of_state_eq_ofNormalizedBinomials_realization
    φ hstate S).trans (s.upperClusterAlgebra_le_chartAlgebra_self S)

/-- On every mutable coordinate reached by a mutation word `w`, `s.clusterLaurentExpansion` for a
realized normalized binomial seed without frozen variables is the specialized formal
representative `B.normalizedLaurent y w j`. -/
theorem IsMutationWord.clusterLaurentExpansion_coordinate_of_realization
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h : s.IsMutationWord w t)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (j : K) :
    s.clusterLaurentExpansion S
        (clusterAlgebra_le_chartAlgebra_univ_of_state_eq_ofNormalizedBinomials_realization φ
          hstate S)
        ⟨_, coordinate_mem_clusterAlgebra h.reachable S j⟩ =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y w j) :=
  s.clusterLaurentExpansion_eq_of_laurentChart_eq S _
    (h.laurentChart_mapRingHom_normalizedLaurent φ hstate j)

end NoFrozen

section GeneralRealization

variable {P I K F C E : Type*} [CoefficientSemifield P]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommRing C] [CommRing E] [Algebra C E] (φ : P →* Cˣ)

/-- **Ring specialization of the universal cluster algebra** (extending FZ IV, Definition 12.1
and Proposition 12.2, to admissible ring realizations). Let `sP` over `ℤ[P]` have normalized
binomial state `(B, y)` and Laurent containment `hleP` (supplied for generating `sP` by
`IsGenerating.clusterAlgebra_le_chartAlgebra_univ`), and let `sC` be a generating and admissible
seed for the realization `φ : P →* Cˣ` with the same normalized binomial state `(B, y)`. Then
`φ` induces the ring homomorphism `sP.clusterAlgebra S →+* sC.clusterAlgebra S` which expands in
the chart of `sP`, applies `ℤ[P] →+* C` to the coefficients, and evaluates in the chart of
`sC`. -/
noncomputable def clusterAlgebraHomOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) :
    sP.clusterAlgebra S →+* sC.clusterAlgebra S :=
  clusterAlgebraHomOfCoefficientMap (CoefficientSemifieldHom.id P) φ
    (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom (fun p ↦ by simp) sP sC hstateP
    (by rwa [CoefficientSemifieldHom.coe_id, Function.id_comp])
    (fun w ↦ (hsC.existsUnique_isMutationWord_of_admissible haC w).exists) S hleP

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP x :
        sC.clusterAlgebra S) : E) =
      sC.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.clusterLaurentExpansion S hleP x)) :=
  val_clusterAlgebraHomOfCoefficientMap _ _ _ _ sP sC hstateP _ _ S hleP x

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (r : MonoidAlgebra ℤ P) :
    clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP
        (algebraMap (MonoidAlgebra ℤ P) _ r) =
      algebraMap C (sC.clusterAlgebra S)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ) r) :=
  clusterAlgebraHomOfCoefficientMap_algebraMap _ _ _ _ sP sC hstateP _ _ S hleP r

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tC : Seed _ row 1 E}
    (hwP : sP.IsMutationWord w tP) (hwC : sC.IsMutationWord w tC) (j : I) :
    ((clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ : sC.clusterAlgebra S) : E) =
      (tC.chart.monomial (Finsupp.single j 1) : E) :=
  val_clusterAlgebraHomOfCoefficientMap_coordinate _ _ _ _ sP sC hstateP _ _ S hleP hwP hwC j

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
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
    f = clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP :=
  clusterAlgebraHomOfCoefficientMap_unique _ _ _ _ sP sC hstateP _ _ S hleP f halg hvar hfr

/-- `clusterAlgebraHomOfRealization` intertwines `clusterLaurentExpansion` via
`AddMonoidAlgebra.mapRingHom`. -/
@[simp]
theorem clusterLaurentExpansion_clusterAlgebraHomOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleC : sC.clusterAlgebra S ≤ sC.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    sC.clusterLaurentExpansion S hleC
        (clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP x) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.clusterLaurentExpansion S hleP x) :=
  clusterLaurentExpansion_clusterAlgebraHomOfCoefficientMap _ _ _ _ sP sC hstateP _ _ S hleP hleC x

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
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleQ : sQ.clusterAlgebra S ≤ sQ.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfRealization φQ sQ sCQ hstateQ hsCQ haCQ hstateCQ S hleQ
        (clusterAlgebraHomOfSemifieldHom sP sQ ψ hstateP hsQ hstateQ S hleP x) :
        sCQ.clusterAlgebra S) : E) =
      (clusterAlgebraHomOfRealization (φQ.comp ψ.toMonoidHom) sP sCP hstateP hsCP haCP hstateCP
        S hleP x : sCP.clusterAlgebra S) := by
  rw [val_clusterAlgebraHomOfRealization, val_clusterAlgebraHomOfRealization,
    clusterLaurentExpansion_clusterAlgebraHomOfSemifieldHom sP sQ ψ hstateP hsQ hstateQ S hleP hleQ]
  rw [← RingHom.comp_apply (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) _),
    ← AddMonoidAlgebra.mapRingHom_comp, hchart]
  congr 3
  refine MonoidAlgebra.ringHom_ext' (Subsingleton.elim (α := ℤ →+* C) _ _)
    (MonoidHom.ext fun p ↦ ?_)
  rw [MonoidHom.coe_comp, MonoidHom.coe_comp, Function.comp_apply, Function.comp_apply]
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.lift_single]

end GeneralRealization

end Realization

end TauCeti.Seed
