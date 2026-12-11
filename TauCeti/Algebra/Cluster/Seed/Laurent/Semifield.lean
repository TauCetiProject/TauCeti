/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.Cluster.Seed.Separation

/-!
# Laurent expansions over arbitrary coefficient semifields

Let `P` be a coefficient semifield and `sP` a normalized binomial seed over the group ring `ℤ[P]`
with initial data `(B, y)` in a semiring ambient algebra. By
`Seed.clusterAlgebra_le_chartAlgebra_of_commRing`, `sP.clusterAlgebra S` lies in `sP.chartAlgebra S`
for arbitrary frozen rows.

*Coefficient transport.* For a ring homomorphism `ψ : ℤ[P] →+* C'` realizing a
coefficient-semifield homomorphism `σ` through `φ' : Q' →* C'ˣ`, and a seed `sG` with normalized
binomial state `(B, σ ∘ y)`, `Seed.specializeClusterAlgebraAmbient` sends every coordinate reached
along a mutation word `w` to the coordinate of `sG` reached along `w`
(`Seed.IsMutationWord.specializeClusterAlgebraAmbient_coordinate_ofNormalizedBinomials`).

*Formal representatives.* For seeds *without frozen variables*
(`row = Function.Embedding.refl K`), the formal normalized Laurent polynomial
`ExchangeMatrix.normalizedLaurent B y w j` over `ℤ[P]`, which specializes the principal
coefficient variables of `B.principalLaurent w j` to `y` and divides by the realized F-polynomial
value `Qsf.eval y (B.principalFPolynomial w j)`, evaluates in the initial chart to the coordinate
reached along `w`. After specialization along a unit realization `φ : P →* Cˣ` into a commutative
ring this holds for every realized seed in any semiring ambient algebra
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
through the canonical generating source `Seed.ofTotalQuotient`. -/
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

section Transport

variable {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [Semiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommSemiring C'] [Semiring G] [Algebra C' G]
  (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
  (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))

include hψ in
/-- **Coefficient transport of coordinates.** Let `sP` over `ℤ[P]` have normalized binomial state
`(B, y)`, let `ψ : ℤ[P] →+* C'` send each `p : P` to `φ' (σ p)`, and let `sG` be a seed for the
realization `φ'` with normalized binomial state `(B, σ ∘ y)`. Along matching mutation words,
`specializeClusterAlgebraAmbient` sends each coordinate of `sP` to the corresponding coordinate
of `sG`. -/
theorem IsMutationWord.specializeClusterAlgebraAmbient_coordinate_ofNormalizedBinomials
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    {w : List K} {tP : Seed _ row 1 F} {tG : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwG : sG.IsMutationWord w tG) (j : I) :
    specializeClusterAlgebraAmbient ψ sP sG S
        (sP.clusterAlgebra_le_chartAlgebra_of_commRing S)
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ =
      (tG.chart.monomial (Finsupp.single j 1) : G) := by
  have hscalar : ψ.toMonoidWithZeroHom.comp
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits).toScalar =
      (CoefficientSystem.ofCoefficientSemifield φ').toScalar.comp
        σ.withZeroMap.toMonoidWithZeroHom := by
    refine MonoidWithZeroHom.ext fun x ↦ ?_
    induction x using WithZero.recZeroCoe with
    | zero => simp
    | coe p => simpa [CoefficientSystem.ofSemifield_toScalar] using hψ p
  refine hwP.specializeClusterAlgebraAmbient_coordinate ψ σ.withZeroMap.toMonoidWithZeroHom
    hscalar (fun hw₁ hw₂ ↦ ?_) S (sP.clusterAlgebra_le_chartAlgebra_of_commRing S) hwG j
  rw [hw₁.state_eq_ofNormalizedBinomials_principal hstateP,
    hw₂.state_eq_ofNormalizedBinomials_map σ hstateG, ExchangeData.map_ofNormalizedBinomials]

end Transport

section NoFrozen

variable {P K C E : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing C] [Semiring E] [Algebra C E] (φ : P →* Cˣ)

/-- For a realized normalized binomial seed without frozen variables (no generating or
admissibility hypothesis), applying the specialization ring map `ℤ[P] →+* C` to the formal
normalized Laurent representative recovers every coordinate reached along a mutation word in the
ambient semiring `E`. -/
theorem IsMutationWord.laurentChart_mapRingHom_normalizedLaurent
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y w j)) =
      (t.chart.monomial (Finsupp.single j 1) : E) := by
  let d := ExchangeData.ofNormalizedBinomials B y
  let s₀ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 (TotalQuotient (LaurentRing (MonoidAlgebra ℤ P) K)) :=
    Seed.ofTotalQuotient
      (c := CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      d (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)
  have hs₀ : s₀.IsGenerating := Seed.isGenerating_ofTotalQuotient
    (c := CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
    d (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)
  have hstate₀ : s₀.state = d := Seed.ofTotalQuotient_state _ _
  obtain ⟨_, hw₀⟩ :=
    (@Seed.IsGenerating.exists_isMutationWord_ofCoefficientSemifield
      P K K (TotalQuotient (LaurentRing (MonoidAlgebra ℤ P) K)) _ _ _
      (Function.Embedding.refl K) _ _ _ s₀ hs₀ w)
  have hle₀ := s₀.clusterAlgebra_le_chartAlgebra_of_commRing Set.univ
  have hexp : s₀.laurentChartExpansion Set.univ
      (Subalgebra.inclusion hle₀ ⟨_, coordinate_mem_clusterAlgebra hw₀.reachable Set.univ j⟩) =
      B.normalizedLaurent y w j := by
    rw [laurentChartExpansion_eq_iff, Subalgebra.coe_inclusion]
    exact laurentChart_normalizedLaurent_of_isGenerating
      (F := TotalQuotient (LaurentRing (MonoidAlgebra ℤ P) K)) hs₀ hstate₀ hw₀ j
  rw [← hexp, ← specializeClusterAlgebraAmbient_apply]
  exact hw₀.specializeClusterAlgebraAmbient_coordinate_ofNormalizedBinomials
    (CoefficientSemifieldHom.id P) φ _ (fun p ↦ by simp) hstate₀
    (by rwa [CoefficientSemifieldHom.coe_id, Function.id_comp]) Set.univ h j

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
  [Semiring F] [Algebra (MonoidAlgebra ℤ P) F]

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
  have hinst : Ring.toIntAlgebra (MonoidAlgebra ℤ P) = MonoidAlgebra.algebra :=
    Subsingleton.elim _ _
  have hlift :
      (MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ P) P
        ((Units.coeHom (MonoidAlgebra ℤ P)).comp (MonoidAlgebra.of ℤ P).toHomUnits)).toRingHom =
        RingHom.id (MonoidAlgebra ℤ P) :=
    MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun p ↦ by simp)
  have hspec :=
    h.laurentChart_mapRingHom_normalizedLaurent (MonoidAlgebra.of ℤ P).toHomUnits hstate j
  rwa [hinst, hlift, AddMonoidAlgebra.mapRingHom_id, RingHom.id_apply] at hspec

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
  let d := ExchangeData.ofNormalizedBinomials B y
  let s₀ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 (TotalQuotient (LaurentRing (MonoidAlgebra ℤ P) K)) :=
    Seed.ofTotalQuotient
      (c := CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      d (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)
  have hs₀ : s₀.IsGenerating := Seed.isGenerating_ofTotalQuotient
    (c := CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
    d (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)
  have hstate : s₀.state = d := Seed.ofTotalQuotient_state _ _
  let htot := Seed.isTotal_isGenerating_ofCoefficientSemifield (P := P) (I := K) (K := K)
    (row := Function.Embedding.refl K)
    (F := TotalQuotient (LaurentRing (MonoidAlgebra ℤ P) K))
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
