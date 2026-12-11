/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.Cluster.Seed.Expansion
public import TauCeti.Algebra.Cluster.Seed.Separation

/-!
# Laurent expansions over arbitrary coefficient semifields

Let `P` be a coefficient semifield and `sP` a normalized binomial seed over the group ring `ℤ[P]`
with initial data `(B, y)` whose cluster algebra lies in its initial chart algebra (for a
commutative-ring ambient algebra this is `Seed.clusterAlgebra_le_chartAlgebra_of_commRing`,
enlarged to `Set.univ` by `Seed.chartAlgebra_mono`; semiring callers supply it).

*Coefficient transport.* For a ring homomorphism `ψ : ℤ[P] →+* C'` and a seed `sG`,
`Seed.ambientHomOfCoefficientMap` expands an element of `sP.clusterAlgebra S` in the initial chart
of `sP`, applies `ψ` to the coefficients and evaluates in the initial chart of `sG`. When `ψ`
realizes a coefficient-semifield homomorphism `σ` through a realization `φ'` and `sG` has
normalized binomial state `(B, σ ∘ y)`, it sends every coordinate reached along a word `w` to the
coordinate of `sG` reached along `w`
(`Seed.IsMutationWord.ambientHomOfCoefficientMap_coordinate`).

*Formal representatives.* For seeds *without frozen variables*
(`row = Function.Embedding.refl K`), the formal normalized Laurent polynomial
`ExchangeMatrix.normalizedLaurent B y w j` over `ℤ[P]`, which specializes the principal
coefficient variables of `B.principalLaurent w j` to `y` and divides by the realized F-polynomial
value `Qsf.eval y (B.principalFPolynomial w j)`, evaluates in the initial chart to the coordinate
reached along `w`. After specialization along a unit realization `φ : P →* Cˣ` into a commutative
ring this holds for every realized seed
(`Seed.IsMutationWord.laurentChart_mapRingHom_normalizedLaurent`), with no generating or
admissibility hypothesis; the universal case
(`Seed.IsMutationWord.laurentChart_normalizedLaurent`) identifies `normalizedLaurent` with the
Laurent expansion of the coordinate
(`Seed.IsMutationWord.laurentChartExpansion_coordinate_eq_normalizedLaurent`). In
`LaurentRing ℤ[P] K` these representatives satisfy the normalized binomial exchange relation
along every mutation word (`ExchangeMatrix.normalizedLaurent_append_singleton_mul`).

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §§2–3, Proposition 3.6 and Theorem 3.7.
-/

public section

noncomputable section

namespace TauCeti

open CoefficientSemifield

namespace Seed

section Generating

variable {P K F : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]

/-- The expansion formula for a *generating* normalized binomial seed over `ℤ[P]` without
frozen variables, from the separation formula. The general formulas below are derived from it
through the canonical generating source `exists_isGenerating_ofNormalizedBinomials`. -/
private theorem laurentChart_normalizedLaurent_of_isGenerating
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    s.laurentChart (B.normalizedLaurent y w j) =
      (t.chart.monomial (Finsupp.single j 1) : F) := by
  let d := Qsf.eval y (B.principalFPolynomial w j)
  rw [ExchangeMatrix.normalizedLaurent_def, map_smul, Algebra.smul_def,
    h.laurentChart_aeval_eq_coordinate_mul_principalFPolynomial hs hstate
      (B.toPolynomialFractionRing_principalLaurent w j)]
  have hinv : algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P d⁻¹) *
      algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P d) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rw [← mul_assoc, mul_comm (algebraMap _ F _) (t.chart.monomial (Finsupp.single j 1) : F),
    mul_assoc, hinv, mul_one]

end Generating

/-- The canonical generating source: the normalized binomial seed over `ℤ[P]` with state
`(B, y)` realized in the fraction ring of `LaurentRing ℤ[P] K` is generating. -/
private theorem exists_isGenerating_ofNormalizedBinomials {P K : Type*} [CoefficientSemifield P]
    [Fintype K] [DecidableEq K] (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) :
    ∃ s₀ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 (FractionRing (LaurentRing (MonoidAlgebra ℤ P) K)),
      s₀.IsGenerating ∧ s₀.state = ExchangeData.ofNormalizedBinomials B y := by
  let L := LaurentRing (MonoidAlgebra ℤ P) K
  let hd := ExchangeData.isNormalized_ofNormalizedBinomials (MonoidAlgebra.of ℤ P).toHomUnits B y
  let s₀ := Seed.ofLaurentChart _ hd (Algebra.algHom (MonoidAlgebra ℤ P) L (FractionRing L))
    (IsFractionRing.injective L (FractionRing L))
  have hchart : s₀.laurentChart = Algebra.algHom (MonoidAlgebra ℤ P) L (FractionRing L) :=
    Seed.laurentChart_ofLaurentChart _ _ _ _
  refine ⟨s₀, (Seed.isGenerating_iff s₀).mpr
    ⟨(FractionRing.algEquiv L (TotalQuotient L)).symm.restrictScalars _, fun p ↦ ?_⟩,
    Seed.ofLaurentChart_state _ _ _ _⟩
  rw [hchart]
  exact (FractionRing.algEquiv L (TotalQuotient L)).symm.commutes p

section CoefficientMap

variable {P I K F 𝕂' C' G : Type*} [CoefficientSemifield P]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommMonoidWithZero 𝕂'] [CommSemiring C'] [CommSemiring G] [Algebra C' G]
  {c' : CoefficientSystem 𝕂' C'}

/-- The ambient ring homomorphism of coefficient transport: it expands an element of
`sP.clusterAlgebra S` in the initial chart of `sP`, applies `ψ : ℤ[P] →+* C'` to the
coefficients, and evaluates in the initial chart of `sG`. -/
def ambientHomOfCoefficientMap (ψ : MonoidAlgebra ℤ P →+* C')
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed c' row 1 G) (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) :
    sP.clusterAlgebra S →+* G :=
  (sG.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ)).comp
    ((sP.laurentChartExpansion Set.univ).comp (Subalgebra.inclusion hleP)).toRingHom

/-- Unfolding `ambientHomOfCoefficientMap`. -/
theorem ambientHomOfCoefficientMap_apply (ψ : MonoidAlgebra ℤ P →+* C')
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed c' row 1 G) (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) (x : sP.clusterAlgebra S) :
    ambientHomOfCoefficientMap ψ sP sG S hleP x =
      sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (sP.laurentChartExpansion Set.univ (Subalgebra.inclusion hleP x))) :=
  (rfl)

/-- `ambientHomOfCoefficientMap` acts on ground scalars `ℤ[P]` via `ψ`. -/
@[simp]
theorem ambientHomOfCoefficientMap_algebraMap (ψ : MonoidAlgebra ℤ P →+* C')
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed c' row 1 G) (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) (r : MonoidAlgebra ℤ P) :
    ambientHomOfCoefficientMap ψ sP sG S hleP (algebraMap (MonoidAlgebra ℤ P) _ r) =
      algebraMap C' G (ψ r) := by
  rw [ambientHomOfCoefficientMap_apply, AlgHom.commutes, AlgHom.commutes,
    laurentChart_mapRingHom_algebraMap]

/-- `ambientHomOfCoefficientMap` sends the inverse of an initial frozen coordinate of `sP` to
the inverse of the corresponding initial frozen coordinate of `sG`. -/
theorem ambientHomOfCoefficientMap_inv_frozen (ψ : MonoidAlgebra ℤ P →+* C')
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sG : Seed c' row 1 G) (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    ambientHomOfCoefficientMap ψ sP sG S hleP ⟨_, sP.inv_frozen_mem_clusterAlgebra S hj⟩ =
      (((sG.chart.monomial (Finsupp.single j.val 1))⁻¹ : Gˣ) : G) := by
  rw [ambientHomOfCoefficientMap_apply, Subalgebra.inclusion_mk,
    laurentChartExpansion_inv_coordinate, LaurentRing.mapRingHom_val_inv_unitX,
    laurentChart_inv_unitX]

end CoefficientMap

section Transport

variable {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommSemiring C'] [CommSemiring G] [Algebra C' G]
  (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
  (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))

private theorem coordinate_mul_eq_in_clusterAlgebra_ofNormalizedBinomials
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
  have hexP := tP₁.exchangeElement_mul_coordinate_ofNormalizedBinomials
    (hwP.state_eq_ofNormalizedBinomials_principal hstateP) k
  rw [← hstepP.coordinate_eq, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits] at hexP
  apply Subtype.ext
  simpa using hexP

include hψ in
private theorem ambientHomOfCoefficientMap_coordinate_step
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
      ambientHomOfCoefficientMap ψ sP sG S hleP ⟨tP₁.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ =
        (tG₁.chart.monomial (Finsupp.single j 1) : G)) (j : I) :
    ambientHomOfCoefficientMap ψ sP sG S hleP ⟨tP₂.chart.monomial (Finsupp.single j 1),
        coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S j⟩ =
      (tG₂.chart.monomial (Finsupp.single j 1) : G) := by
  obtain rfl | hj := eq_or_ne j (row k)
  · apply (tG₁.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_right_cancel
    have hexG := tG₁.exchangeElement_mul_coordinate_ofNormalizedBinomials
      (hwG.state_eq_ofNormalizedBinomials_map σ hstateG) k
    rw [← hstepG.coordinate_eq] at hexG
    rw [← ih (row k), ← map_mul,
      coordinate_mul_eq_in_clusterAlgebra_ofNormalizedBinomials hstateP S hwP hstepP,
      Algebra.smul_def, Algebra.smul_def, map_mul, map_add, map_mul, map_prod, map_prod]
    simp only [map_pow, ambientHomOfCoefficientMap_algebraMap, ih]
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

include hψ in
/-- **Coefficient transport of coordinates.** Let `sP` over `ℤ[P]` have normalized binomial state
`(B, y)`, let `ψ : ℤ[P] →+* C'` send each `p : P` to `φ' (σ p)`, and let `sG` be a seed for the
realization `φ'` with normalized binomial state `(B, σ ∘ y)`. Along matching mutation words,
`ambientHomOfCoefficientMap` sends each coordinate of `sP` to the corresponding coordinate of
`sG`. -/
theorem IsMutationWord.ambientHomOfCoefficientMap_coordinate
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tG : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwG : sG.IsMutationWord w tG) (j : I) :
    ambientHomOfCoefficientMap ψ sP sG S hleP ⟨tP.chart.monomial (Finsupp.single j 1),
        coordinate_mem_clusterAlgebra hwP.reachable S j⟩ =
      (tG.chart.monomial (Finsupp.single j 1) : G) := by
  induction w using List.reverseRecOn generalizing tP tG j with
  | nil =>
    obtain rfl := isMutationWord_nil_iff.mp hwP
    obtain rfl := isMutationWord_nil_iff.mp hwG
    rw [ambientHomOfCoefficientMap_apply, Subalgebra.inclusion_mk,
      laurentChartExpansion_coordinate, LaurentRing.mapRingHom_X, laurentChart_X]
  | append_singleton w k ih =>
    obtain ⟨tP₁, hwP₁, hstepP₁⟩ := isMutationWord_append_iff.mp hwP
    obtain ⟨tG₁, hwG₁, hstepG₁⟩ := isMutationWord_append_iff.mp hwG
    exact ambientHomOfCoefficientMap_coordinate_step σ φ' ψ hψ hstateP hstateG S hleP hwP₁
      (isMutationWord_singleton_iff.mp hstepP₁) hwG₁ (isMutationWord_singleton_iff.mp hstepG₁)
      (fun j' ↦ ih hwP₁ hwG₁ j') j

end Transport

section NoFrozen

variable {P K C E : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing C] [CommRing E] [Algebra C E] (φ : P →* Cˣ)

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
  obtain ⟨s₀, hs₀, hstate₀⟩ := exists_isGenerating_ofNormalizedBinomials B y
  have hw₀ := (isTotal_isGenerating_ofCoefficientSemifield (P := P) (I := K)
    (row := Function.Embedding.refl K)).isMutationWord_mutationWord ⟨s₀, hs₀⟩ w
  have hle₀ := s₀.clusterAlgebra_le_chartAlgebra_of_commRing Set.univ
  have hexp : s₀.laurentChartExpansion Set.univ
      (Subalgebra.inclusion hle₀ ⟨_, coordinate_mem_clusterAlgebra hw₀.reachable Set.univ j⟩) =
      B.normalizedLaurent y w j := by
    rw [laurentChartExpansion_eq_iff, Subalgebra.coe_inclusion]
    exact laurentChart_normalizedLaurent_of_isGenerating hs₀ hstate₀ hw₀ j
  rw [← hexp, ← ambientHomOfCoefficientMap_apply]
  exact hw₀.ambientHomOfCoefficientMap_coordinate (CoefficientSemifieldHom.id P) φ _
    (fun p ↦ by simp) hstate₀ (by rwa [CoefficientSemifieldHom.coe_id, Function.id_comp])
    Set.univ hle₀ h j

/-- On every coordinate reached by a mutation word `w`, the Laurent expansion
`s.laurentChartExpansion` in the initial chart of a realized normalized binomial seed without
frozen variables is the specialized formal representative `B.normalizedLaurent y w j`. -/
theorem IsMutationWord.laurentChartExpansion_coordinate_of_realization
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h : s.IsMutationWord w t)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (j : K) :
    s.laurentChartExpansion S
        ⟨_, s.clusterAlgebra_le_chartAlgebra_of_commRing S
          (coordinate_mem_clusterAlgebra h.reachable S j)⟩ =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y w j) :=
  (s.laurentChartExpansion_eq_iff S).2 (h.laurentChart_mapRingHom_normalizedLaurent φ hstate j)

end NoFrozen

section CoefficientSemifieldLaurent

variable {P K F : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]

/-- **Expansion formula** for a normalized binomial seed over `ℤ[P]` without frozen variables:
evaluating the formal Laurent representative `normalizedLaurent` in the initial chart recovers
the reached cluster coordinate. This is the realization `MonoidAlgebra.of ℤ P` case of
`IsMutationWord.laurentChart_mapRingHom_normalizedLaurent`. -/
theorem IsMutationWord.laurentChart_normalizedLaurent
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    s.laurentChart (B.normalizedLaurent y w j) =
      (t.chart.monomial (Finsupp.single j 1) : F) := by
  refine Eq.trans ?_
    (h.laurentChart_mapRingHom_normalizedLaurent (MonoidAlgebra.of ℤ P).toHomUnits hstate j)
  -- The specialization map of the tautological realization is the identity of `ℤ[P]`.
  congr 1
  convert (DFunLike.congr_fun (AddMonoidAlgebra.mapRingHom_id (M := K →₀ ℤ)
    (R := MonoidAlgebra ℤ P)) (B.normalizedLaurent y w j)).symm using 3
  exact MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun p ↦ by simp)

/-- In the initial chart of a normalized binomial seed over `ℤ[P]` without frozen variables, the
Laurent expansion of a reached coordinate is `B.normalizedLaurent y w j`. The coordinate lies in
the initial chart by `clusterAlgebra_le_chartAlgebra_of_commRing`. -/
theorem IsMutationWord.laurentChartExpansion_coordinate_eq_normalizedLaurent
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    (j : K) :
    s.laurentChartExpansion S
        ⟨_, s.clusterAlgebra_le_chartAlgebra_of_commRing S
          (coordinate_mem_clusterAlgebra h.reachable S j)⟩ =
      B.normalizedLaurent y w j :=
  (s.laurentChartExpansion_eq_iff S).2 (h.laurentChart_normalizedLaurent hstate j)

end CoefficientSemifieldLaurent

end Seed

namespace ExchangeMatrix

section FormalExchange

variable {P K : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]

/-- In `LaurentRing (MonoidAlgebra ℤ P) K`, the formal Laurent representatives obey the
normalized binomial exchange relation at every step of every mutation word, with the
coefficient and exchange matrix reached along the word. -/
theorem normalizedLaurent_append_singleton_mul
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) (w : List K) (k : K) :
    B.normalizedLaurent y (w ++ [k]) k * B.normalizedLaurent y w k =
      MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k + 1)⁻¹ •
        (MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k) •
            ∏ i : {i : K // i ≠ k},
              B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁺.toNat +
          ∏ i : {i : K // i ≠ k},
            B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁻.toNat) := by
  obtain ⟨s₀, hs₀, hstate⟩ := Seed.exists_isGenerating_ofNormalizedBinomials B y
  let htot := Seed.isTotal_isGenerating_ofCoefficientSemifield (P := P) (I := K) (K := K)
    (row := Function.Embedding.refl K)
    (F := FractionRing (LaurentRing (MonoidAlgebra ℤ P) K))
  let t₁ := htot.mutationWord ⟨s₀, hs₀⟩ w
  have ht₁ : s₀.IsMutationWord w t₁.val := htot.isMutationWord_mutationWord ⟨s₀, hs₀⟩ w
  let t₂ := htot.mutation t₁ k
  have hstep : t₁.val.IsMutation k t₂.val := htot.isMutation_mutation t₁ k
  have ht₂ : s₀.IsMutationWord (w ++ [k]) t₂.val :=
    ht₁.append (Seed.isMutationWord_singleton_iff.mpr hstep)
  apply s₀.laurentChart_injective
  have hl (a : K) := ht₁.laurentChart_normalizedLaurent hstate a
  have hl' := ht₂.laurentChart_normalizedLaurent hstate k
  simp only [map_mul, map_smul, map_add, map_prod, map_pow, hl, hl']
  have hex := t₁.val.exchangeElement_mul_coordinate_ofNormalizedBinomials
    (ht₁.state_eq_ofNormalizedBinomials hstate) k
  rw [← hstep.coordinate_eq] at hex
  simp only [Function.Embedding.refl_apply, MonoidHom.coe_toHomUnits] at hex
  -- `hex` is indexed by `{i // i ≠ Embedding.refl K k}`, definitionally `{i // i ≠ k}`.
  exact hex

end FormalExchange

end ExchangeMatrix

end TauCeti
