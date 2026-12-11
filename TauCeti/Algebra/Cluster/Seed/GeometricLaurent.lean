/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.AlgebraExpansion
public import TauCeti.Algebra.Cluster.Seed.Classical

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.Group.Units.Basic

/-!
# Laurent expansions and the Laurent phenomenon for geometric-type seeds

For any geometric-type exchange matrix `B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)`,
every reachable coordinate in the canonical binary seed `Seed.classicalBinary B` expands as an
explicit integral Laurent polynomial `B.binaryLaurent w i : LaurentRing ℤ (K ⊕ J)` with
nonnegative exponents in the frozen variables `J`. These universal representatives satisfy the
exact binary exchange relations directly in `LaurentRing ℤ (K ⊕ J)` and therefore specialize
along `ℤ →+* R` into any binary classical seed over an arbitrary commutative ring `R`, without
invertibility of `2` or `IsDomain` / `Field` assumptions on the ambient algebra.

Simultaneous relabelling of `row : K ↪ I` to `K ⊕ Frozen row` yields
`Seed.existsUnique_laurentChart_of_isBinary`,
`Seed.Reachable.coordinate_mem_chartAlgebra_of_isBinary`,
and the Laurent phenomenon `Seed.clusterAlgebra_le_upperClusterAlgebra_of_isBinary` for all binary
classical seeds over commutative rings.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  497–529, Theorem 3.1.
* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math.
  154 (2003), 63–121.
-/

public section

noncomputable section

namespace TauCeti

section BinaryLaurent

variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

/-- The universal integral Laurent polynomial representing the `i`-th coordinate after mutation
word `w` in the canonical binary seed `Seed.classicalBinary B`. -/
def ExchangeMatrix.binaryLaurent
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (w : List K) (i : K ⊕ J) :
    LaurentRing ℤ (K ⊕ J) :=
  let t := (Seed.existsUnique_isMutationWord_classicalBinary B w).choose
  let ht : (Seed.classicalBinary B).IsMutationWord w t :=
    (Seed.existsUnique_isMutationWord_classicalBinary B w).choose_spec.1
  (Seed.classicalBinary B).classicalLaurentExpansion ht.reachable i

@[simp]
theorem ExchangeMatrix.binaryLaurent_nil
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (i : K ⊕ J) :
    B.binaryLaurent [] i = LaurentRing.X i := by
  let ht := Seed.existsUnique_isMutationWord_classicalBinary B []
  have hnil : ht.choose = Seed.classicalBinary B :=
    (Seed.isMutationWord_nil_iff.mp ht.choose_spec.1).symm
  apply (Seed.classicalBinary B).laurentChart_injective
  rw [ExchangeMatrix.binaryLaurent,
    (Seed.classicalBinary B).laurentChart_classicalLaurentExpansion, Seed.laurentChart_X]
  have hcoord : ((ht.choose.chart.monomial (Finsupp.single i 1) : _) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) =
      ((Seed.classicalBinary B).chart.monomial (Finsupp.single i 1) : _) := by
    rw [hnil]
  exact hcoord

@[simp]
theorem ExchangeMatrix.binaryLaurent_inr
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (w : List K) (j : J) :
    B.binaryLaurent w (Sum.inr j) = LaurentRing.X (Sum.inr j) := by
  let ht := Seed.existsUnique_isMutationWord_classicalBinary B w
  have hm : ht.choose.chart.monomial (Finsupp.single (Sum.inr j) 1) =
      (Seed.classicalBinary B).chart.monomial (Finsupp.single (Sum.inr j) 1) :=
    ht.choose_spec.1.monomial_eq_of_apply_eq_zero fun k _ ↦ by simp
  apply (Seed.classicalBinary B).laurentChart_injective
  rw [ExchangeMatrix.binaryLaurent,
    (Seed.classicalBinary B).laurentChart_classicalLaurentExpansion, hm, Seed.laurentChart_X]

/-- Every universal binary Laurent polynomial has nonnegative exponents in the frozen
variables `Sum.inr j`. -/
theorem ExchangeMatrix.binaryLaurent_mem_partiallyLaurent
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (w : List K) (i : K ⊕ J) :
    B.binaryLaurent w i ∈ LaurentRing.partiallyLaurent ℤ (Set.range Sum.inl) := by
  cases i with
  | inr j =>
    rw [B.binaryLaurent_inr]
    exact LaurentRing.X_mem_partiallyLaurent _
  | inl j =>
    let ht := Seed.existsUnique_isMutationWord_classicalBinary B w
    have hp : LaurentRing.toPolynomialFractionRing (B.binaryLaurent w (Sum.inl j)) =
        QsfZero.toFractionRing (K ⊕ J)
          ((B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
            w j) := by
      rw [ExchangeMatrix.binaryLaurent, ← Seed.laurentChart_classicalBinary B,
        (Seed.classicalBinary B).laurentChart_classicalLaurentExpansion ht.choose_spec.1.reachable,
        ht.choose_spec.1.coordinate_classicalBinary_eq_toFractionRing j]
    obtain ⟨q, ⟨hq₁, hq₂⟩, _⟩ := Seed.existsUnique_laurent_eq_subtractionFreeCoordinate B w j
    have heq : B.binaryLaurent w (Sum.inl j) = q :=
      LaurentRing.toPolynomialFractionRing_injective (hp.trans hq₁.symm)
    exact heq ▸ hq₂

/-- A single mutation in direction `k` leaves all other universal binary Laurent polynomials
unchanged. -/
theorem ExchangeMatrix.binaryLaurent_append_singleton_of_ne
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (w : List K) (k : K)
    {i : K ⊕ J} (hi : i ≠ Sum.inl k) :
    B.binaryLaurent (w ++ [k]) i = B.binaryLaurent w i := by
  let t₁ := (Seed.existsUnique_isMutationWord_classicalBinary B w).choose
  have hw₁ : (Seed.classicalBinary B).IsMutationWord w t₁ :=
    (Seed.existsUnique_isMutationWord_classicalBinary B w).choose_spec.1
  let t₂ := (Seed.existsUnique_isMutationWord_classicalBinary B (w ++ [k])).choose
  have hw₂ : (Seed.classicalBinary B).IsMutationWord (w ++ [k]) t₂ :=
    (Seed.existsUnique_isMutationWord_classicalBinary B (w ++ [k])).choose_spec.1
  obtain ⟨t₁', hw₁', hstep⟩ := Seed.isMutationWord_append_iff.mp hw₂
  obtain rfl : t₁' = t₁ := hw₁'.eq hw₁
  rw [Seed.isMutationWord_singleton_iff] at hstep
  apply (Seed.classicalBinary B).laurentChart_injective
  rw [ExchangeMatrix.binaryLaurent, ExchangeMatrix.binaryLaurent,
    (Seed.classicalBinary B).laurentChart_classicalLaurentExpansion hw₂.reachable,
    (Seed.classicalBinary B).laurentChart_classicalLaurentExpansion hw₁.reachable,
    hstep.coordinate_eq_of_ne i hi]

private theorem exchangeElement_mul_coordinate_of_isBinary {𝕂 R I K A : Type*}
    [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I] [DecidableEq I]
    {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [CommSemiring A] [Algebra R A]
    (s : Seed c row 1 A) {k : K} (hk : s.state.polynomial k = ExchangePolynomial.binary) :
    s.exchangeElement k * (s.chart.monomial (Finsupp.single (row k) 1) : A) =
      (∏ i : {i : I // i ≠ row k},
        (s.chart.monomial (Finsupp.single i.val 1) : A) ^
          (s.state.exchange.matrix i.val k)⁻.toNat) +
      ∏ i : {i : I // i ≠ row k},
        (s.chart.monomial (Finsupp.single i.val 1) : A) ^
          (s.state.exchange.matrix i.val k)⁺.toNat := by
  classical
  rw [s.exchangeElement_mul_coordinate k, ExchangeData.exchangeNumerator_of_binary c s.state hk,
    map_add, ExchangeData.negMonomial_def, ExchangeData.posMonomial_def,
    LaurentRing.aeval_single, LaurentRing.aeval_single,
    Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _)]
  simp only [Algebra.smul_def, map_one, one_mul, ExchangeData.negExponent_apply,
    ExchangeData.posExponent_apply, ExchangeData.dividedColumn_def, hk,
    ExchangePolynomial.degree_binary, Nat.cast_one, Int.ediv_one, Units.coe_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · rw [← posPart_neg,
      Units.val_zpow_eq_pow_toNat _ (posPart_nonneg (-s.state.exchange.matrix i.val k))]
  · rw [Units.val_zpow_eq_pow_toNat _ (posPart_nonneg (s.state.exchange.matrix i.val k))]

/-- The universal binary Laurent polynomials satisfy the exact binary exchange relation directly
in `LaurentRing ℤ (K ⊕ J)`. -/
theorem ExchangeMatrix.binaryLaurent_mul_append_singleton
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (w : List K) (k : K) :
    B.binaryLaurent (w ++ [k]) (Sum.inl k) * B.binaryLaurent w (Sum.inl k) =
      (∏ i : {i : K ⊕ J // i ≠ Sum.inl k},
        B.binaryLaurent w i.val ^ ((B.mutationWord w).matrix i.val k)⁻.toNat) +
      ∏ i : {i : K ⊕ J // i ≠ Sum.inl k},
        B.binaryLaurent w i.val ^ ((B.mutationWord w).matrix i.val k)⁺.toNat := by
  let t₁ := (Seed.existsUnique_isMutationWord_classicalBinary B w).choose
  have hw₁ : (Seed.classicalBinary B).IsMutationWord w t₁ :=
    (Seed.existsUnique_isMutationWord_classicalBinary B w).choose_spec.1
  let t₂ := (Seed.existsUnique_isMutationWord_classicalBinary B (w ++ [k])).choose
  have hw₂ : (Seed.classicalBinary B).IsMutationWord (w ++ [k]) t₂ :=
    (Seed.existsUnique_isMutationWord_classicalBinary B (w ++ [k])).choose_spec.1
  obtain ⟨t₁', hw₁', hstep⟩ := Seed.isMutationWord_append_iff.mp hw₂
  obtain rfl : t₁' = t₁ := hw₁'.eq hw₁
  rw [Seed.isMutationWord_singleton_iff] at hstep
  have ht₁_state : t₁.state = ExchangeData.binary (B.mutationWord w) := by
    rw [hw₁.state_eq, Seed.classicalBinary_state,
      ExchangeData.mutationWord_binary (CoefficientSystem.isNormalized_trivial _) B w]
  apply (Seed.classicalBinary B).laurentChart_injective
  simp only [map_mul, map_add, map_prod, map_pow, ExchangeMatrix.binaryLaurent,
    (Seed.classicalBinary B).laurentChart_classicalLaurentExpansion hw₁.reachable,
    (Seed.classicalBinary B).laurentChart_classicalLaurentExpansion hw₂.reachable]
  rw [show (t₂.chart.monomial (Finsupp.single (Sum.inl k) 1) : _) = t₁.exchangeElement k from
      hstep.coordinate_eq]
  have hex := exchangeElement_mul_coordinate_of_isBinary t₁
    (by rw [ht₁_state]; exact (ExchangeData.isBinary_binary (B.mutationWord w)).apply k)
  rw [ht₁_state, ExchangeData.binary_exchange] at hex
  simp only [Function.Embedding.inl_apply] at hex
  exact hex

end BinaryLaurent

section BinarySpecialization

open Seed

/-- A single admitted mutation preserves binary exchange polynomials. -/
theorem Seed.IsMutation.isBinary {𝕂 R I K A : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
    [Fintype I] [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
    {u : Rˣ} [Semiring A] [Algebra R A] {s t : Seed c row u A} {k : K}
    (hs : s.state.IsBinary) (h : s.IsMutation k t) : t.state.IsBinary := by
  have hc : c.IsNormalized ExchangePolynomial.binary :=
    hs.apply k ▸ ExchangeData.isNormalized_iff.mp s.isNormalized k
  rw [h.state_eq]
  exact hs.mutation hc k

/-- An admitted mutation word preserves binary exchange polynomials. -/
theorem Seed.IsMutationWord.isBinary {𝕂 R I K A : Type*} [CommMonoidWithZero 𝕂]
    [CommSemiring R] [Fintype I] [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R}
    {row : K ↪ I} {u : Rˣ} [Semiring A] [Algebra R A] {s t : Seed c row u A} {w : List K}
    (hs : s.state.IsBinary) (h : s.IsMutationWord w t) : t.state.IsBinary := by
  induction h with
  | nil => exact hs
  | cons hstep _ ih => exact ih (hstep.isBinary hs)

/-- Reachability preserves binary exchange polynomials. -/
theorem Seed.Reachable.isBinary {𝕂 R I K A : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
    [Fintype I] [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
    {u : Rˣ} [Semiring A] [Algebra R A] {s t : Seed c row u A}
    (hs : s.state.IsBinary) (ht : s.Reachable t) : t.state.IsBinary := by
  obtain ⟨_, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht
  exact hw.isBinary hs

private theorem laurentChart_mapRingHom_binaryLaurent_step
    {𝕂 R K J A : Type*} [CommMonoidWithZero 𝕂] [CommRing R]
    [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    {c : CoefficientSystem 𝕂 R} [CommSemiring A] [Algebra R A]
    {s t₁ t₂ : Seed c (Function.Embedding.inl : K ↪ K ⊕ J) 1 A}
    {w : List K} {k : K} (h₁ : s.IsMutationWord w t₁) (ht₁ : t₁.state.IsBinary)
    (hstep : t₁.IsMutation k t₂)
    (ih : ∀ i : K ⊕ J, s.laurentChart (AddMonoidAlgebra.mapRingHom ((K ⊕ J) →₀ ℤ)
        (Int.castRingHom R) (s.state.exchange.binaryLaurent w i)) =
      (t₁.chart.monomial (Finsupp.single i 1) : A)) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom ((K ⊕ J) →₀ ℤ) (Int.castRingHom R)
        (s.state.exchange.binaryLaurent (w ++ [k]) (Sum.inl k))) =
      (t₂.chart.monomial (Finsupp.single (Sum.inl k) 1) : A) := by
  let g : LaurentRing ℤ (K ⊕ J) →+* A :=
    s.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom ((K ⊕ J) →₀ ℤ) (Int.castRingHom R))
  have hmul := congrArg g (s.state.exchange.binaryLaurent_mul_append_singleton w k)
  simp only [map_mul, map_add, map_prod, map_pow] at hmul
  have ih' (i : K ⊕ J) : g (s.state.exchange.binaryLaurent w i) =
      (t₁.chart.monomial (Finsupp.single i 1) : A) := ih i
  simp only [ih'] at hmul
  have hex := exchangeElement_mul_coordinate_of_isBinary t₁ (ht₁.apply k)
  have hmat : t₁.state.exchange = s.state.exchange.mutationWord w := by
    rw [h₁.state_eq, ExchangeData.mutationWord_exchange]
  simp only [Function.Embedding.inl_apply, hmat, ← hstep.coordinate_eq] at hex
  change s.laurentChart ((AddMonoidAlgebra.mapRingHom ((K ⊕ J) →₀ ℤ) (Int.castRingHom R))
      (s.state.exchange.binaryLaurent (w ++ [k]) (Sum.inl k))) = _
  exact (t₁.chart.monomial (Finsupp.single (Sum.inl k) 1)).isUnit.mul_right_cancel
    (hmul.trans hex.symm)

/-- For any binary seed over an arbitrary commutative ring `R`, the `ℤ`-to-`R` specialization of
`binaryLaurent` evaluates to the corresponding reachable coordinate. -/
theorem Seed.IsMutationWord.laurentChart_mapRingHom_binaryLaurent
    {𝕂 R K J A : Type*} [CommMonoidWithZero 𝕂] [CommRing R]
    [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    {c : CoefficientSystem 𝕂 R} [CommSemiring A] [Algebra R A]
    {s t : Seed c (Function.Embedding.inl : K ↪ K ⊕ J) 1 A} (hs : s.state.IsBinary)
    {w : List K} (h : s.IsMutationWord w t) (i : K ⊕ J) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom ((K ⊕ J) →₀ ℤ) (Int.castRingHom R)
        (s.state.exchange.binaryLaurent w i)) =
      (t.chart.monomial (Finsupp.single i 1) : A) := by
  revert i t
  induction w using List.reverseRecOn with
  | nil =>
    intro t h i
    obtain rfl := Seed.isMutationWord_nil_iff.mp h
    simp [Seed.laurentChart_X]
  | append_singleton w k ih =>
    intro t h i
    obtain ⟨t₁, h₁, hstep⟩ := Seed.isMutationWord_append_iff.mp h
    rw [Seed.isMutationWord_singleton_iff] at hstep
    by_cases hi : i = Sum.inl k
    · subst hi
      exact laurentChart_mapRingHom_binaryLaurent_step h₁ (h₁.isBinary hs) hstep (ih h₁)
    · rw [s.state.exchange.binaryLaurent_append_singleton_of_ne w k hi, ih h₁ i,
        hstep.coordinate_eq_of_ne i hi]

end BinarySpecialization

section ArbitraryRow

open Seed

open scoped Classical in
private noncomputable def rowSumEquiv {I K : Type*} (row : K ↪ I) :
    K ⊕ {i : I // i ∉ Set.range row} ≃ I :=
  (Equiv.sumCongr (Equiv.ofInjective row row.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range row))

private theorem rowSumEquiv_inl {I K : Type*} (row : K ↪ I) (k : K) :
    rowSumEquiv row (Sum.inl k) = row k :=
  (rfl)

private theorem isMutationWord_reindex {𝕂 R I K I' K' A : Type*} [CommMonoidWithZero 𝕂]
    [CommSemiring R] [Fintype I] [DecidableEq I] [DecidableEq K]
    [Fintype I'] [DecidableEq I'] [DecidableEq K'] {c : CoefficientSystem 𝕂 R}
    {row : K ↪ I} {row' : K' ↪ I'} {u : Rˣ} [Semiring A] [Algebra R A]
    (eI : I ≃ I') (eK : K ≃ K') (hr : ∀ k, eI (row k) = row' (eK k))
    {s t : Seed c row u A} {w : List K} (h : s.IsMutationWord w t) :
    (Seed.reindex eI eK hr s).IsMutationWord (w.map eK) (Seed.reindex eI eK hr t) := by
  induction h with
  | nil => exact Seed.isMutationWord_nil_iff.mpr rfl
  | cons hstep _ ih =>
    simpa [List.map_cons] using Seed.IsMutationWord.cons (hstep.reindex eI eK hr) ih

/-- Every reachable coordinate of a binary classical seed over an arbitrary commutative ring `R`
expands as a unique Laurent polynomial in `s.chart`, and that polynomial has nonnegative exponents
at all frozen coordinates (`LaurentRing.partiallyLaurent R (Set.range row)`). -/
theorem Seed.existsUnique_laurentChart_of_isBinary {𝕂 R I K A : Type*}
    [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I] [DecidableEq I] [DecidableEq K]
    {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [CommSemiring A] [Algebra R A]
    {s t : Seed c row 1 A} (hs : s.state.IsBinary) (ht : s.Reachable t) (i : I) :
    ∃! p : LaurentRing R I,
      s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : A) ∧
        p ∈ LaurentRing.partiallyLaurent R (Set.range row) := by
  classical
  let : Fintype K := Fintype.ofInjective row row.injective
  let e := rowSumEquiv row
  have hre : ∀ k, e.symm (row k) = Function.Embedding.inl k :=
    fun k ↦ e.symm_apply_eq.mpr (rowSumEquiv_inl row k).symm
  obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht
  let s' := Seed.reindex e.symm (Equiv.refl K) hre s
  let t' := Seed.reindex e.symm (Equiv.refl K) hre t
  have hw' : s'.IsMutationWord w t' := by
    simpa using isMutationWord_reindex e.symm (Equiv.refl K) hre hw
  have hs' : s'.state.IsBinary := by
    rw [show s'.state = ExchangeData.reindex e.symm (Equiv.refl K) hre s.state from
      Seed.reindex_state e.symm (Equiv.refl K) hre s]
    exact (ExchangeData.isBinary_reindex_iff e.symm (Equiv.refl K) hre s.state).mpr hs
  let q := AddMonoidAlgebra.mapRingHom ((K ⊕ {i : I // i ∉ Set.range row}) →₀ ℤ)
    (Int.castRingHom R) (s'.state.exchange.binaryLaurent w (e.symm i))
  let p : LaurentRing R I := LaurentRing.renameEquiv R e q
  have hp_chart : s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : A) := by
    have hcomp := AlgHom.congr_fun (laurentChart_reindex e.symm (Equiv.refl K) hre s) p
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, p,
      ← LaurentRing.renameEquiv_symm (R := R) e, AlgEquiv.symm_apply_apply] at hcomp
    rw [← hcomp, hw'.laurentChart_mapRingHom_binaryLaurent hs',
      Seed.reindex_monomial e.symm (Equiv.refl K) hre t (Finsupp.single (e.symm i) 1),
      Finsupp.domLCongr_single]
    simp
  have hp_mem : p ∈ LaurentRing.partiallyLaurent R (Set.range row) := by
    change LaurentRing.renameEquiv R e q ∈ _
    rw [LaurentRing.renameEquiv_apply]
    refine LaurentRing.rename_mem_partiallyLaurent (fun _ hx ↦ ?_)
      (LaurentRing.mapRingHom_mem_partiallyLaurent (Int.castRingHom R)
        (s'.state.exchange.binaryLaurent_mem_partiallyLaurent w (e.symm i)))
    obtain ⟨k, rfl⟩ := hx
    exact ⟨k, (rowSumEquiv_inl row k).symm⟩
  exact ⟨p, ⟨hp_chart, hp_mem⟩, fun p' ⟨hp', _⟩ ↦
    s.laurentChart_injective (hp'.trans hp_chart.symm)⟩

/-- Every reachable coordinate of a binary seed over a commutative ring `R` lies in every
localized chart algebra `s.chartAlgebra S`. -/
theorem Seed.Reachable.coordinate_mem_chartAlgebra_of_isBinary {𝕂 R I K A : Type*}
    [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I] [DecidableEq I] [DecidableEq K]
    {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [CommSemiring A] [Algebra R A]
    {s t : Seed c row 1 A} (hs : s.state.IsBinary) (ht : s.Reachable t)
    (S : Set {i : I // i ∉ Set.range row}) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : A) ∈ s.chartAlgebra S := by
  obtain ⟨p, ⟨hp_chart, hp_mem⟩, _⟩ := s.existsUnique_laurentChart_of_isBinary hs ht i
  rw [← hp_chart, s.laurentChart_mem_chartAlgebra_iff S]
  exact LaurentRing.partiallyLaurent_mono Set.subset_union_left hp_mem

/-- The Laurent phenomenon for binary classical seeds over an arbitrary commutative ring `R`:
every cluster algebra `s.clusterAlgebra S` is contained in `s.upperClusterAlgebra S`. -/
theorem Seed.clusterAlgebra_le_upperClusterAlgebra_of_isBinary {𝕂 R I K A : Type*}
    [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I] [DecidableEq I] [DecidableEq K]
    {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [CommSemiring A] [Algebra R A]
    {s : Seed c row 1 A} (hs : s.state.IsBinary) (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra S := by
  rw [s.clusterAlgebra_le_upperClusterAlgebra_iff S]
  intro t ht x hx
  obtain ⟨v, hv, k, rfl⟩ := (Seed.mem_clusterVariables_iff).mp hx
  exact (ht.symm.trans hv).coordinate_mem_chartAlgebra_of_isBinary (ht.isBinary hs) S (row k)

/-- Every cluster algebra of a binary classical seed over `R` lies inside the chart algebra of
every reachable seed. -/
theorem Seed.clusterAlgebra_le_chartAlgebra_of_isBinary {𝕂 R I K A : Type*}
    [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I] [DecidableEq I] [DecidableEq K]
    {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [CommSemiring A] [Algebra R A]
    {s t : Seed c row 1 A} (hs : s.state.IsBinary) (ht : s.Reachable t)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ t.chartAlgebra S :=
  (s.clusterAlgebra_le_upperClusterAlgebra_of_isBinary hs S).trans
    (s.upperClusterAlgebra_le_chartAlgebra ht S)

/-- In a binary seed with geometric-type embedding `Sum.inl`, `clusterExpansion` evaluates every
reachable coordinate (mutable or frozen) to the specialization of `ExchangeMatrix.binaryLaurent`. -/
theorem Seed.IsMutationWord.clusterExpansion_coordinate_of_isBinary {𝕂 R K J A : Type*}
    [CommMonoidWithZero 𝕂] [CommRing R] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    {c : CoefficientSystem 𝕂 R} [CommSemiring A] [Algebra R A]
    {s t : Seed c (Function.Embedding.inl : K ↪ K ⊕ J) 1 A} (hs : s.state.IsBinary)
    {w : List K} (h : s.IsMutationWord w t)
    (S : Set {i : K ⊕ J // i ∉ Set.range (Function.Embedding.inl : K ↪ K ⊕ J)})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) (i : K ⊕ J) :
    s.clusterExpansion S hle
        ⟨(t.chart.monomial (Finsupp.single i 1) : A),
          Seed.coordinate_mem_clusterAlgebra h.reachable S i⟩ =
      AddMonoidAlgebra.mapRingHom ((K ⊕ J) →₀ ℤ) (Int.castRingHom R)
        (s.state.exchange.binaryLaurent w i) := by
  rw [s.clusterExpansion_eq_iff S hle, h.laurentChart_mapRingHom_binaryLaurent hs i]

end ArbitraryRow

end TauCeti
