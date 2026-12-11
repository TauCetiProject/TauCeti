/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.Cluster.Seed.ClusterLaurentExpansion
public import TauCeti.Algebra.Cluster.Seed.Separation

/-!
# Laurent expansions over arbitrary coefficient semifields

Let `P` be a coefficient semifield and `s` a generating normalized binomial seed over the group
ring `ℤ[P]` with initial coefficients `y`. The results below with an explicit formula are stated
for seeds *without frozen variables* (`row = Function.Embedding.refl K`): there the formal
normalized Laurent polynomial `ExchangeMatrix.normalizedLaurent B y w j` over `ℤ[P]`, which
specializes the principal coefficient variables of `B.principalLaurent w j` to `y` and divides by
the realized F-polynomial value `Qsf.eval y (B.principalFPolynomial w j)`, evaluates in the
initial chart to the coordinate reached along `w`
(`Seed.IsMutationWord.laurentChart_normalizedLaurent`), and it is therefore the cluster Laurent
expansion of that coordinate
(`Seed.IsMutationWord.clusterLaurentExpansion_coordinate_eq_normalizedLaurent`). In
`LaurentRing ℤ[P] K` these representatives satisfy the normalized binomial exchange relation
along every mutation word (`ExchangeMatrix.normalizedLaurent_append_singleton_mul`).

Laurent containment itself needs no such restriction: for every seed over `ℤ[P]` with arbitrary
frozen rows it is `Seed.clusterAlgebra_le_chartAlgebra_of_commRing`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §§2–3, Proposition 3.6 and Theorem 3.7.
-/

public section

noncomputable section

namespace TauCeti

open CoefficientSemifield

namespace Seed

section CoefficientSemifieldLaurent

variable {P K F : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]

/-- **Expansion formula** for a generating normalized binomial seed over `ℤ[P]` without frozen
variables: evaluating the formal Laurent representative `normalizedLaurent` in the initial chart
recovers the reached cluster coordinate. -/
theorem IsMutationWord.laurentChart_normalizedLaurent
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

/-- In the initial chart of a generating normalized binomial seed over `ℤ[P]` without frozen
variables, the cluster Laurent expansion of a reached coordinate is `B.normalizedLaurent y w j`.
The chart containment is supplied by `clusterAlgebra_le_chartAlgebra_of_commRing`. -/
theorem IsMutationWord.clusterLaurentExpansion_coordinate_eq_normalizedLaurent
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    (j : K) :
    s.clusterLaurentExpansion S
        ((s.clusterAlgebra_le_chartAlgebra_of_commRing S).trans (s.chartAlgebra_mono S.subset_univ))
        ⟨_, coordinate_mem_clusterAlgebra h.reachable S j⟩ =
      B.normalizedLaurent y w j :=
  s.clusterLaurentExpansion_eq_of_laurentChart_eq S _
    (h.laurentChart_normalizedLaurent hs hstate j)

end CoefficientSemifieldLaurent

end Seed

namespace ExchangeMatrix

section FormalExchange

variable {P K : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]

private theorem normalizedLaurent_append_singleton_mul_of_isGenerating
    {F : Type*} [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) (w : List K) (k : K)
    (s₀ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F)
    (hs₀ : s₀.IsGenerating) (hstate : s₀.state = ExchangeData.ofNormalizedBinomials B y) :
    B.normalizedLaurent y (w ++ [k]) k * B.normalizedLaurent y w k =
      MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k + 1)⁻¹ •
        (MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k) •
            ∏ i : {i : K // i ≠ k},
              B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁺.toNat +
          ∏ i : {i : K // i ≠ k},
            B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁻.toNat) := by
  let htot := Seed.isTotal_isGenerating_ofCoefficientSemifield (P := P) (I := K) (K := K)
    (row := Function.Embedding.refl K) (F := F)
  let t₁ := htot.mutationWord ⟨s₀, hs₀⟩ w
  have ht₁ : s₀.IsMutationWord w t₁.val := htot.isMutationWord_mutationWord ⟨s₀, hs₀⟩ w
  let t₂ := htot.mutation t₁ k
  have hstep : t₁.val.IsMutation k t₂.val := htot.isMutation_mutation t₁ k
  have ht₂ : s₀.IsMutationWord (w ++ [k]) t₂.val :=
    ht₁.append (Seed.isMutationWord_singleton_iff.mpr hstep)
  apply s₀.laurentChart_injective
  have hl (a : K) := ht₁.laurentChart_normalizedLaurent hs₀ hstate a
  have hl' := ht₂.laurentChart_normalizedLaurent hs₀ hstate k
  simp only [map_mul, map_smul, map_add, map_prod, map_pow, hl, hl']
  have hex := t₁.val.exchangeElement_mul_coordinate_ofNormalizedBinomials
    (ht₁.state_eq_ofNormalizedBinomials hstate) k
  rw [← hstep.coordinate_eq] at hex
  simp only [Function.Embedding.refl_apply, MonoidHom.coe_toHomUnits] at hex
  -- `hex` is indexed by `{i // i ≠ Embedding.refl K k}`, definitionally `{i // i ≠ k}`.
  exact hex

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
  let L := LaurentRing (MonoidAlgebra ℤ P) K
  let hd := ExchangeData.isNormalized_ofNormalizedBinomials (MonoidAlgebra.of ℤ P).toHomUnits B y
  let s₀ := Seed.ofLaurentChart _ hd (Algebra.algHom (MonoidAlgebra ℤ P) L (FractionRing L))
    (IsFractionRing.injective L (FractionRing L))
  have hchart : s₀.laurentChart = Algebra.algHom (MonoidAlgebra ℤ P) L (FractionRing L) :=
    Seed.laurentChart_ofLaurentChart _ _ _ _
  have hs₀ : s₀.IsGenerating := (Seed.isGenerating_iff s₀).mpr
    ⟨(FractionRing.algEquiv L (TotalQuotient L)).symm.restrictScalars _, fun p ↦ by
      rw [hchart]
      exact (FractionRing.algEquiv L (TotalQuotient L)).symm.commutes p⟩
  exact normalizedLaurent_append_singleton_mul_of_isGenerating B y w k s₀ hs₀
    (Seed.ofLaurentChart_state _ _ _ _)

end FormalExchange

end ExchangeMatrix

end TauCeti
