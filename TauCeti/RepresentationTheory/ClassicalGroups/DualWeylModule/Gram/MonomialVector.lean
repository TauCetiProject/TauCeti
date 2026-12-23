/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.JetInverse
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.OneRowPairing
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.Data.Finsupp.Factorial

/-!
# Monomial-coefficient vectors in Weyl modules and their Schur invariance

This file realises prescribed monomial Fock/Gram polynomials by Schur-invariant integral
Weyl-module vectors, as needed for norm computations and comparison operators on theta lifts.
For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, and an exponent
`δ : Fin N × Fin n →₀ ℕ`, the vector
`v_δ : BoundedSSYT N μ → R`, `T ↦ (bideterminant R μ hμ (ssytFilling T)).coeff δ`,
lists the coefficient of `X ^ δ` in each standard bideterminant. That `v_δ` is fixed by the Schur
matrices of suitable `g` is
`TauCeti.DualWeylModule.schurMatrix_mulVec_coeff_bideterminant_of_col_eq_single`.

## Main results

* `TauCeti.DualWeylModule.gramPoly_coeff_bideterminant`: over any field `K` of characteristic
  zero, if `monomial δ 1` belongs to `dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)`, then
  `gramPoly K N μ hμ v_δ` equals `(hookNumber K μ hN hμ / δ!) • monomial δ 1`.
* `TauCeti.DualWeylModule.exists_int_gramPoly_eq_smul_monomial_of_colLen_le_one`: for a one-row
  Young diagram (`μ.colLen 0 ≤ 1`), a row embedding `e : Fin r ↪ Fin N`, and an exponent `α` of
  degree `μ.rowLen 0`, there is an integer vector `v` whose `gramPoly` over every field of
  characteristic zero is `((μ.rowLen 0)! / α!) • rename (fun i ↦ (e i, 0)) (monomial α 1)` and
  which is fixed by `schurMatrix μ g` over every commutative ring whenever the columns `e` of `g`
  agree with the identity matrix.
* `exists_int_sum_prodGramMatrix_mulVec_eq_smul_monomial_of_colLen_le_one` (in
  `TauCeti.DualWeylModule`): multi-place product analogue producing an integer vector `v` whose
  `prodGramMatrix` expansion, in the variables `Σ τ, Fin N × Fin 1`, over every field of
  characteristic zero yields the product of the placewise scaled, renamed monomials
  `((∏ τ, ((μ τ).rowLen 0)!) / ∏ τ, (α τ)!) • ∏ τ, rename (fun i ↦ ⟨τ, e i, 0⟩) (monomial (α τ) 1)`,
  and which is fixed by `prodSchurMatrix μ g` over every commutative ring whenever the columns `e`
  of each `g τ` agree with the identity matrix.

## Provenance

Adapted and generalized from `New.toPoly_coeff_nablaBasis` and
`New.Rows.exists_int_weylRep_invariant_fockPoly_eq_smul_monomial` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here `gramPoly_coeff_bideterminant` holds over any field of characteristic zero, and the
one-row existence theorems are parametrized directly by the Young diagrams and row embedding rather
than by `U(1)` lift data.
-/

public section

open MvPolynomial Matrix Finset Nat

namespace TauCeti.DualWeylModule

/-- If `monomial δ 1` lies in the dual Weyl module over a field `K` of characteristic zero, then
`gramPoly` sends the vector of `δ`-coefficients of the standard bideterminants to
`(hookNumber K μ hN hμ / δ!) • monomial δ 1`. -/
theorem gramPoly_coeff_bideterminant {K : Type*} [Field K] [CharZero K] {N n : ℕ}
    {μ : YoungDiagram} (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    {δ : Fin N × Fin n →₀ ℕ}
    (hδ : monomial δ (1 : K) ∈ dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)) :
    gramPoly K N μ hμ (fun T ↦ (bideterminant K μ hμ (ssytFilling T)).coeff δ) =
      (hookNumber K μ hN hμ / δ.prod fun _ k ↦ (k ! : K)) • monomial δ (1 : K) := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : BoundedSSYT N μ → K, gramPoly K N μ hμ ξ = monomial δ 1 :=
    (range_gramPoly hμ).ge hδ
  rw [← hξ, ← map_smul]
  congr 1
  ext T
  have hpair := jetPairing_gramPoly_bideterminant hN hμ ξ T
  rw [hξ, jetPairing_monomial, one_mul, coeff_coe] at hpair
  have hfac : (δ.prod fun _ k ↦ (k ! : K)) ≠ 0 := Finsupp.prod_factorial_ne_zero (R := K) δ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hfac, mul_comm, hpair]

/-- **Single-place one-row integral monomial vector.** Let `μ` be a Young diagram with at most
one row (`μ.colLen 0 ≤ 1`), `e : Fin r ↪ Fin N` an embedding of rows, and `α : Fin r →₀ ℕ` an
exponent of degree `μ.rowLen 0`. Then there is an integer vector `v : BoundedSSYT N μ → ℤ` whose
`gramPoly` over every field `K` of characteristic zero equals
`((μ.rowLen 0)! / α!) • rename (fun i ↦ (e i, 0)) (monomial α 1)`, and which is fixed by
`schurMatrix μ g` over every commutative ring `R` whenever the columns `e` of `g` agree with the
identity matrix. -/
theorem exists_int_gramPoly_eq_smul_monomial_of_colLen_le_one {N r : ℕ}
    {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1)
    (e : Fin r ↪ Fin N) {α : Fin r →₀ ℕ} (hα : ∑ i : Fin r, α i = μ.rowLen 0) :
    ∃ v : BoundedSSYT N μ → ℤ,
      (∀ (K : Type*) [Field K] [CharZero K],
        gramPoly K N μ hrow (fun T ↦ (v T : K)) =
          (((μ.rowLen 0)! : K) / α.prod fun _ k ↦ (k ! : K)) •
            MvPolynomial.rename (fun i : Fin r ↦ (e i, (0 : Fin 1))) (monomial α (1 : K))) ∧
      (∀ {R : Type*} [CommRing R] {g : Matrix (Fin N) (Fin N) R},
        (∀ (a : Fin r) (b : Fin N), g b (e a) = if b = e a then 1 else 0) →
        schurMatrix μ g *ᵥ (fun T ↦ (v T : R)) = fun T ↦ (v T : R)) := by
  have hN : μ.colLen 0 ≤ N := by
    by_cases hN0 : N = 0
    · subst hN0
      have hr : r = 0 := by
        by_contra hr0
        exact Fin.elim0 (e ⟨0, Nat.pos_of_ne_zero hr0⟩)
      subst hr
      have h0 : μ.rowLen 0 = 0 := by simpa using hα.symm
      by_contra hpos
      have hmem : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hlt : 0 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
    · exact hrow.trans (Nat.one_le_iff_ne_zero.mpr hN0)
  let ι : Fin r → Fin N × Fin 1 := fun i ↦ (e i, 0)
  have hι : Function.Injective ι := fun _ _ h ↦ e.injective (Prod.mk.inj h).left
  let δ : Fin N × Fin 1 →₀ ℕ := α.mapDomain ι
  refine ⟨fun T ↦ (bideterminant ℤ μ hrow (ssytFilling T)).coeff δ, fun K _ _ ↦ ?_,
    fun {R _ g} hg ↦ ?_⟩
  · have hmem : monomial δ (1 : K) ∈ dualWeylModule K N (fun s : Fin 1 ↦ μ.rowLen s) := by
      have hdeg : (α.mapDomain ι).degree = μ.rowLen 0 := by
        rw [Finsupp.degree_mapDomain, Finsupp.degree_eq_sum, hα]
      have h := monomial_mem_dualWeylModule_of_degree_eq (1 : K) hdeg
      have hfun : (fun _ : Fin 1 ↦ μ.rowLen 0) = fun s : Fin 1 ↦ μ.rowLen s :=
        funext fun s ↦ by rw [Subsingleton.elim s 0]; rfl
      exact hfun ▸ h
    have hfill : ssytFilling (BoundedSSYT.highestWeight μ hN) =
        fun i j hij ↦ ⟨i, (YoungDiagram.mem_iff_lt_colLen.mp hij).trans_le
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hN)⟩ :=
      funext fun _ ↦ funext fun _ ↦ funext fun hij ↦
        Fin.ext (val_ssytFilling_highestWeight μ hN hij)
    have hhook : hookNumber K μ hN hrow = ((μ.rowLen 0)! : K) := by
      rw [hookNumber_def, hfill]
      exact jetPairing_bideterminant_highest_of_colLen_le_one K hrow hN hrow
    simp only [← eq_intCast (Int.castRingHom K), ← coeff_map, map_bideterminant]
    rw [gramPoly_coeff_bideterminant hN hrow hmem, hhook,
      Finsupp.prod_mapDomain_index_inj hι, rename_monomial]
  · simp only [← eq_intCast (Int.castRingHom R), ← coeff_map, map_bideterminant]
    refine schurMatrix_mulVec_coeff_bideterminant_of_col_eq_single μ hrow
      (S := Set.range e) (fun p hp ↦ ?_) (fun a ha b ↦ ?_)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
      exact ⟨i, rfl⟩
    · obtain ⟨i, rfl⟩ := ha
      exact hg i b

/-- **Multi-place one-row integral monomial vector.** Let `Φ` be a finite type of places, `μ` a
family of one-row Young diagrams (`(μ τ).colLen 0 ≤ 1`), `e : Fin r ↪ Fin N` a row embedding, and
`α : Φ → (Fin r →₀ ℕ)` exponents of degree `(μ τ).rowLen 0` at each `τ`. Then there is an integer
vector `v : (∀ τ, BoundedSSYT N (μ τ)) → ℤ` whose `prodGramMatrix` expansion over every field `K`
of characteristic zero equals
`((∏ τ, ((μ τ).rowLen 0)!) / ∏ τ, (α τ)!) • ∏ τ, rename (fun i ↦ ⟨τ, e i, 0⟩) (monomial (α τ) 1)`,
and which is fixed by `prodSchurMatrix μ g` over every commutative ring `R` whenever the columns
`e` of each `g τ` agree with the identity matrix. -/
theorem exists_int_sum_prodGramMatrix_mulVec_eq_smul_monomial_of_colLen_le_one {Φ : Type*}
    [Fintype Φ] [DecidableEq Φ] {N r : ℕ} {μ : Φ → YoungDiagram} (hrow : ∀ τ, (μ τ).colLen 0 ≤ 1)
    (e : Fin r ↪ Fin N) {α : Φ → (Fin r →₀ ℕ)}
    (hα : ∀ τ, ∑ i : Fin r, α τ i = (μ τ).rowLen 0) :
    ∃ v : (∀ τ : Φ, BoundedSSYT N (μ τ)) → ℤ,
      (∀ (K : Type*) [Field K] [CharZero K],
        ∑ T : ∀ τ : Φ, BoundedSSYT N (μ τ),
          (prodGramMatrix K (fun _ ↦ N) μ *ᵥ (fun U ↦ (v U : K))) T •
            (∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
              (bideterminant K (μ τ) (hrow τ) (ssytFilling (T τ)))) =
          ((∏ τ : Φ, ((μ τ).rowLen 0)! : K) / ∏ τ : Φ, (α τ).prod fun _ k ↦ (k ! : K)) •
            ∏ τ : Φ, MvPolynomial.rename
              (fun i : Fin r ↦ (⟨τ, e i, 0⟩ : Σ _ : Φ, Fin N × Fin 1))
              (monomial (α τ) (1 : K))) ∧
      (∀ {R : Type*} [CommRing R] {g : Φ → Matrix (Fin N) (Fin N) R},
        (∀ (τ : Φ) (a : Fin r) (b : Fin N), g τ b (e a) = if b = e a then 1 else 0) →
        prodSchurMatrix μ g *ᵥ (fun T ↦ (v T : R)) = fun T ↦ (v T : R)) := by
  choose w hw_poly hw_inv using fun τ : Φ ↦
    exists_int_gramPoly_eq_smul_monomial_of_colLen_le_one (hrow τ) e (hα τ)
  refine ⟨fun T ↦ ∏ τ : Φ, w τ (T τ), fun K _ _ ↦ ?_, fun {R _ g} hg ↦ ?_⟩
  · have hcast : (fun U : ∀ τ : Φ, BoundedSSYT N (μ τ) ↦ ((∏ τ, w τ (U τ) : ℤ) : K)) =
        fun U ↦ ∏ τ, (w τ (U τ) : K) := funext fun U ↦ by simp
    rw [hcast, prodGramMatrix_def, kroneckerPi_mulVec_prod _ fun τ U ↦ (w τ U : K)]
    have hprod : (∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
        (gramPoly K N (μ τ) (hrow τ) (fun T ↦ (w τ T : K)))) =
        ∑ T : ∀ τ : Φ, BoundedSSYT N (μ τ),
          (∏ τ : Φ, (gramMatrix K N (μ τ) *ᵥ fun U ↦ (w τ U : K)) (T τ)) •
            ∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
              (bideterminant K (μ τ) (hrow τ) (ssytFilling (T τ))) := by
      simp only [gramPoly_apply, map_sum, map_smul, Fintype.prod_sum, Finset.prod_smul]
    rw [← hprod, Finset.prod_congr rfl fun τ _ ↦ by
      rw [hw_poly τ K, map_smul, MvPolynomial.rename_rename]]
    simp only [Finset.prod_smul, Finset.prod_div_distrib, Function.comp_def]
  · have hcast : (fun T : ∀ τ : Φ, BoundedSSYT N (μ τ) ↦ ((∏ τ, w τ (T τ) : ℤ) : R)) =
        fun T ↦ ∏ τ, (w τ (T τ) : R) := funext fun T ↦ by simp
    rw [hcast, prodSchurMatrix_def, kroneckerPi_mulVec_prod _ fun τ U ↦ (w τ U : R)]
    ext T
    exact Finset.prod_congr rfl fun τ _ ↦ congrFun (hw_inv τ (hg τ)) (T τ)

end TauCeti.DualWeylModule
