/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.YSeed
public import TauCeti.Algebra.Cluster.Seed.Word
public import TauCeti.Algebra.Cluster.YSeed.Points

import TauCeti.Algebra.Group.Units.Basic

import TauCeti.Algebra.Cluster.Seed.Laurent.Chart

/-!
# Exchange relations for normalized binomial seeds

In a commutative ambient algebra at unit parameter, multiplying the exchange element
`s.exchangeElement k` of a normalized binomial seed by the coordinate at `row k` yields the
Fomin–Zelevinsky two-monomial exchange numerator (which equals the product of the old and new
coordinates whenever a mutation target exists). The formal Laurent numerator evaluates at the
unchanged coordinates via `Seed.exchangeElement_mul_coordinate`. The same coefficient data
characterize admissibility in any ambient semiring algebra; over `ℤ[P]` in a division ring, every
normalized binomial seed is admissible.

For normalized binomial seeds in zero-sum-free semifields, the same exchange relation
identifies coordinate mutation and specialization along words with Y-seed point transport.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007), §2.
-/

public section

namespace TauCeti.Seed

open scoped BigOperators
open CoefficientSystem ExchangeData

variable {P R I K A : Type*} [CoefficientSemifield P] [CommSemiring R] [Fintype I]
  [DecidableEq I] {row : K ↪ I} {B : ExchangeMatrix row} {φ : P →* Rˣ} {y : K → P}

section Semiring

variable [Semiring A] [Algebra R A] {u : Rˣ}

/-- On zero columns, a normalized binomial seed is admissible exactly when the realized sums
`φ(y_k) + 1` are units in its ambient algebra. -/
theorem admissible_iff_isUnit_algebraMap_add_one_of_state_eq_ofNormalizedBinomials
    (s : Seed (ofCoefficientSemifield φ) row u A)
    (hs : s.state = ofNormalizedBinomials B y) :
    s.Admissible ↔ ∀ k, (∀ i, B.matrix i k = 0) →
      IsUnit (algebraMap R A ((φ (y k) : R) + 1)) := by
  simp only [admissible_iff, hs, ofNormalizedBinomials_exchange, valueAtOne_ofNormalizedBinomials,
    map_mul]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  exact Units.isUnit_units_mul (Units.map (algebraMap R A).toMonoidHom (φ (y k + 1)⁻¹)) _

end Semiring

/-- Every normalized binomial seed over `ℤ[P]` in a division ring (with the canonical group-ring
unit map `(MonoidAlgebra.of ℤ P).toHomUnits`) is admissible. -/
theorem admissible_of_state_eq_ofNormalizedBinomials_intMonoidAlgebra {D : Type*}
    [DivisionRing D] [Algebra (MonoidAlgebra ℤ P) D] {u : (MonoidAlgebra ℤ P)ˣ}
    (s : Seed (ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) row u D)
    (hs : s.state = ofNormalizedBinomials B y) :
    s.Admissible := by
  classical
  refine (s.admissible_iff_isUnit_algebraMap_add_one_of_state_eq_ofNormalizedBinomials hs).mpr
    fun k _ ↦ isUnit_iff_ne_zero.mpr fun hz ↦ ?_
  have hinj : Function.Injective (algebraMap (MonoidAlgebra ℤ P) D) := s.chart.algebraMap_injective
  have hsum : ((MonoidAlgebra.of ℤ P (y k) : MonoidAlgebra ℤ P) + 1) = 0 :=
    hinj (by simpa using hz)
  have hc1 := congrArg (fun p : MonoidAlgebra ℤ P ↦ p.coeff (1 : P)) hsum
  by_cases hy : y k = 1
  · simp [MonoidAlgebra.of_apply, hy] at hc1
  · simp [MonoidAlgebra.of_apply, hy] at hc1

section CommSemiring

variable [CommSemiring A] [Algebra R A]

/-- At unit parameter, the product of the exchange element and the coordinate at `row k` is the
usual two-monomial exchange numerator (so it equals the product of the old and new coordinates
whenever a mutation target exists). The auxiliary sum in the denominator is formed in the
coefficient semifield before its inverse is realized in the scalar semiring. -/
theorem exchangeElement_mul_coordinate_ofNormalizedBinomials
    (s : Seed (ofCoefficientSemifield φ) row 1 A)
    (hs : s.state = ofNormalizedBinomials B y) (k : K) :
    s.exchangeElement k * (s.chart.monomial (Finsupp.single (row k) 1) : A) =
      (φ (y k + 1)⁻¹ : R) •
        ((φ (y k) : R) •
            (∏ i : {i : I // i ≠ row k},
              (s.chart.monomial (Finsupp.single i.val 1) : A) ^ (B.matrix i.val k)⁺.toNat) +
          ∏ i : {i : I // i ≠ row k},
            (s.chart.monomial (Finsupp.single i.val 1) : A) ^ (B.matrix i.val k)⁻.toNat) := by
  rw [s.exchangeElement_mul_coordinate k, hs, exchangeNumerator_ofNormalizedBinomials]
  simp only [map_smul, map_add, posMonomial_def, negMonomial_def, LaurentRing.aeval_single,
    one_smul,
    Finsupp.prod_fintype _
      (fun (i : {i : I // i ≠ row k}) (n : ℤ) ↦ s.chart.monomial (Finsupp.single i.val 1) ^ n)
      (fun _ ↦ zpow_zero _),
    posExponent_apply, negExponent_apply, ofNormalizedBinomials_dividedColumn, Units.coe_prod,
    Units.val_zpow_eq_pow_toNat _ (posPart_nonneg _),
    Units.val_zpow_eq_pow_toNat _ (negPart_nonneg _)]

end CommSemiring

section NormalizedBinomial

variable {P R K F : Type*} [CoefficientSemifield P] [CommSemiring R] [Fintype K] [DecidableEq K]
  {φ : P →* Rˣ}

omit [Fintype K] in
/-- Along a mutation word from a normalized binomial seed with arbitrary frozen rows, the reached
state is the normalized binomial state of the mutated matrix, with the coefficients reached from
the initial coefficients along the principal extension of the matrix. -/
theorem IsMutationWord.state_eq_ofNormalizedBinomials_principal {I : Type*} [Fintype I]
    [DecidableEq I] {row : K ↪ I} {u : Rˣ} [Semiring F] [Algebra R F]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) row u F} {B : ExchangeMatrix row}
    {y : K → P} {w : List K} (h : s.IsMutationWord w t)
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y) :
    t.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      ((YSeed.mk y B.principal).mutationWord w).coefficient := by
  rw [h.state_eq, hs, ExchangeData.mutationWord_ofNormalizedBinomials]

/-- Along a mutation word from a normalized binomial seed, the exchange data evolve by matrix
mutation and Y-seed word mutation. -/
theorem IsMutationWord.state_eq_ofNormalizedBinomials {u : Rˣ} [Semiring F] [Algebra R F]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) u F}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P} {w : List K}
    (h : s.IsMutationWord w t) (hs : s.state = ExchangeData.ofNormalizedBinomials B y) :
    t.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      ((YSeed.mk y B).mutationWord w).coefficient := by
  rw [h.state_eq_ofNormalizedBinomials_principal hs, B.principal_eq_self]

omit [Fintype K] in
/-- Along a mutation word from a normalized binomial seed whose initial coefficients are the
images `f ∘ y` under a coefficient-semifield homomorphism, the reached coefficients are the
images of the coefficients reached from `y`. -/
theorem IsMutationWord.state_eq_ofNormalizedBinomials_map {Q I : Type*} [CoefficientSemifield Q]
    [Fintype I] [DecidableEq I] {row : K ↪ I} {u : Rˣ} {ψ : Q →* Rˣ} [Semiring F] [Algebra R F]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield ψ) row u F} {B : ExchangeMatrix row}
    {y : K → P} (f : CoefficientSemifieldHom P Q) {w : List K} (h : s.IsMutationWord w t)
    (hs : s.state = ExchangeData.ofNormalizedBinomials B (f ∘ y)) :
    t.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      (f ∘ ((YSeed.mk y B.principal).mutationWord w).coefficient) := by
  have hmap : (YSeed.mk y B.principal).map f = YSeed.mk (f ∘ y) B.principal :=
    YSeed.ext (funext fun a ↦ YSeed.map_coefficient _ f a) (YSeed.map_exchangeMatrix _ f)
  rw [h.state_eq_ofNormalizedBinomials_principal hs, ← hmap, ← YSeed.map_mutationWord]
  congr 1
  exact funext fun a ↦ YSeed.map_coefficient _ f a

variable [Semifield F] [Subsingleton (AddUnits F)] [Algebra R F]

omit [Subsingleton (AddUnits F)] [Algebra R F] in
private theorem prod_subtype_ne_toNat {row : K ↪ K} (B : ExchangeMatrix row) (k : K)
    (x : K → Fˣ) (ε : ℤ) :
    (∏ i : {i : K // i ≠ row k}, (x i.val : F) ^ (ε * B.matrix i.val k)⁺.toNat) =
      ((∏ i : K, x i ^ (ε * B.matrix i k)⁺ : Fˣ) : F) := by
  simp only [Units.coe_prod, Units.val_zpow_eq_pow_toNat _ (posPart_nonneg _)]
  simpa [B.matrix_row_self k] using
    (Fintype.prod_eq_mul_prod_subtype_ne
      (fun i ↦ (x i : F) ^ (ε * B.matrix i k)⁺.toNat) (row k)).symm

/-- Mutating a normalized binomial seed in a zero-sum-free semifield updates its coordinates by
the corresponding Y-seed point mutation. -/
theorem IsMutation.coordinate_eq_pointMutation
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 F}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P} {k : K}
    (h : s.IsMutation k t) (hs : s.state = ExchangeData.ofNormalizedBinomials B y) (i : K) :
    t.chart.monomial (Finsupp.single i 1) =
      (YSeed.mk y B).pointMutation ((Units.map (algebraMap R F).toMonoidHom).comp φ) k
        (fun j ↦ s.chart.monomial (Finsupp.single j 1)) i := by
  by_cases hi : i = k
  · subst hi
    rw [YSeed.pointMutation_self, YSeed.pointExchange_def]
    apply Units.ext
    apply ((s.chart.monomial (Finsupp.single i 1) : Fˣ).isUnit).mul_left_injective
    have hex := s.exchangeElement_mul_coordinate_ofNormalizedBinomials hs i
    rw [← h.coordinate_eq] at hex
    have hp1 := prod_subtype_ne_toNat B i (fun j ↦ s.chart.monomial (Finsupp.single j 1)) 1
    have hp2 := prod_subtype_ne_toNat B i (fun j ↦ s.chart.monomial (Finsupp.single j 1)) (-1)
    simp only [one_mul, neg_one_mul] at hp1 hp2
    simp_rw [← posPart_neg] at hex
    rw [hp1, hp2] at hex
    simp only [Function.Embedding.refl_apply, Algebra.smul_def] at hex
    dsimp only
    rw [hex]
    simp [Units.val_add_of_subsingleton_addUnits, mul_comm, div_eq_mul_inv]
  · rw [h.coordinate_eq_of_ne i hi, YSeed.pointMutation_of_ne _ _ hi]

/-- Along a mutation word from a normalized binomial seed in a zero-sum-free semifield, the
coordinates evolve by Y-seed word transport. -/
theorem IsMutationWord.coordinate_eq_pointMutationWordEquiv
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 F}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P} {w : List K}
    (h : s.IsMutationWord w t) (hs : s.state = ExchangeData.ofNormalizedBinomials B y) (i : K) :
    t.chart.monomial (Finsupp.single i 1) =
      (YSeed.mk y B).pointMutationWordEquiv ((Units.map (algebraMap R F).toMonoidHom).comp φ) w
        (fun j ↦ s.chart.monomial (Finsupp.single j 1)) i := by
  induction h generalizing B y with
  | nil => simp
  | @cons s t v k w hst _htv ih =>
    have htstate : t.state = ExchangeData.ofNormalizedBinomials
        ((YSeed.mk y B).mutation k).exchangeMatrix ((YSeed.mk y B).mutation k).coefficient := by
      rw [hst.state_eq, hs, ExchangeData.mutation_ofNormalizedBinomials, B.principal_eq_self,
        YSeed.mutation_exchangeMatrix]
    have hcoord : (fun j ↦ t.chart.monomial (Finsupp.single j 1)) =
        (YSeed.mk y B).pointMutation ((Units.map (algebraMap R F).toMonoidHom).comp φ) k
          (fun j ↦ s.chart.monomial (Finsupp.single j 1)) :=
      funext (hst.coordinate_eq_pointMutation hs)
    rw [YSeed.pointMutationWordEquiv_cons, Equiv.trans_apply, YSeed.pointMutationEquiv_apply,
      ← hcoord]
    exact ih htstate

/-- Specializing through a semiring map of zero-sum-free semifields intertwines word mutation
of normalized binomial coordinates with Y-seed word transport. -/
theorem IsMutationWord.map_coordinate_eq_pointMutationWordEquiv
    {S : Type*} [Semifield S] [Subsingleton (AddUnits S)] (f : F →+* S)
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 F}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P} {w : List K}
    (h : s.IsMutationWord w t) (hs : s.state = ExchangeData.ofNormalizedBinomials B y) (i : K) :
    Units.map f.toMonoidHom (t.chart.monomial (Finsupp.single i 1)) =
      (YSeed.mk y B).pointMutationWordEquiv
        ((Units.map (f.comp (algebraMap R F)).toMonoidHom).comp φ) w
        (fun j ↦ Units.map f.toMonoidHom (s.chart.monomial (Finsupp.single j 1))) i := by
  have hmu (u : Fˣ) : f.mapUnits u = Units.map f.toMonoidHom u :=
    Units.ext (f.val_mapUnits u)
  have hcoord := congrArg (fun u ↦ f.mapUnits u) (h.coordinate_eq_pointMutationWordEquiv hs i)
  have hmap : f.mapUnits.toMonoidHom.comp ((Units.map (algebraMap R F).toMonoidHom).comp φ) =
      (Units.map (f.comp (algebraMap R F)).toMonoidHom).comp φ := by
    ext p
    simp
  have hx : ⇑f.mapUnits ∘ (fun j ↦ s.chart.monomial (Finsupp.single j 1)) =
      fun j ↦ Units.map f.toMonoidHom (s.chart.monomial (Finsupp.single j 1)) :=
    funext fun j ↦ hmu _
  have h' := congrFun (YSeed.map_pointMutationWordEquiv (YSeed.mk y B)
    ((Units.map (algebraMap R F).toMonoidHom).comp φ) f.mapUnits w
    (fun j ↦ s.chart.monomial (Finsupp.single j 1))) i
  rw [hmap, hx] at h'
  simpa only [hmu] using hcoord.trans h'

end NormalizedBinomial

end TauCeti.Seed
