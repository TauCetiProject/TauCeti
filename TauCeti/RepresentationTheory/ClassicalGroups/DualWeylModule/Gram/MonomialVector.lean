/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.JetInverse
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.OneRowPairing
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution

/-!
# Monomial-coefficient vectors in Weyl modules and their Schur invariance

For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, and an exponent
`δ : Fin N × Fin n →₀ ℕ`, consider the vector
`v_δ : BoundedSSYT N μ → R`, `T ↦ (bideterminant R μ hμ (ssytFilling T)).coeff δ`,
listing the coefficient of `X ^ δ` in each standard bideterminant.

* `TauCeti.DualWeylModule.gramPoly_coeff_bideterminant`: over any field `K` of characteristic
  zero, if `monomial δ 1` belongs to `dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)`, then
  `gramPoly K N μ hμ v_δ` equals `(hookNumber K μ hN hμ / δ!) • monomial δ 1`.
* `TauCeti.DualWeylModule.schurMatrix_mulVec_coeff_bideterminant` and
  `TauCeti.DualWeylModule.prodSchurMatrix_mulVec_coeff_bideterminant`: over any additively
  torsion-free commutative ring `R`, if `mvPolynomialMulLeft gᵀ` fixes `monomial δ 1`, then
  `schurMatrix μ g` (respectively `prodSchurMatrix μ g`) fixes the monomial-coefficient vector
  `v_δ` (respectively its multi-place product).
* `TauCeti.DualWeylModule.monomial_mapDomain_mem_dualWeylModule_of_colLen_le_one`: for a one-row
  Young diagram (`μ.colLen 0 ≤ 1`), a row embedding `e : Fin r ↪ Fin N`, and an exponent `α` of
  degree `μ.rowLen 0`, the monomial `monomial (α.mapDomain fun i ↦ (e i, 0)) 1` lies in the dual
  Weyl module over every commutative ring `R`.
* `TauCeti.DualWeylModule.exists_int_gramPoly_eq_smul_monomial_of_colLen_le_one` and
  `TauCeti.DualWeylModule.exists_int_prodGramPoly_eq_smul_monomial_of_colLen_le_one`: for
  one-row Young diagrams (`μ.colLen 0 ≤ 1`), a row embedding `e : Fin r ↪ Fin N`, and an exponent
  `α` of degree `μ.rowLen 0`, there is an integer vector `v` whose `gramPoly` over any field of
  characteristic zero is `((μ.rowLen 0)! / α!) • rename (fun i ↦ (e i, 0)) (monomial α 1)` and
  which is fixed by `schurMatrix μ g` (respectively `prodSchurMatrix μ g`) over every additively
  torsion-free commutative ring whenever the columns `e` of `g` agree with the identity matrix.

## Provenance

Adapted and generalized from `New.toPoly_coeff_nablaBasis`, `New.schur_mulVec_coeff_nablaBasis`,
and `New.Rows.exists_int_weylRep_invariant_fockPoly_eq_smul_monomial` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here `gramPoly_coeff_bideterminant` holds over any field of characteristic zero,
`schurMatrix_mulVec_coeff_bideterminant` holds over any additively torsion-free commutative ring
(including `ℤ`), and the one-row existence theorems are parametrized directly by the Young
diagrams and row embedding rather than by `U(1)` lift data.
-/

public section

open MvPolynomial Matrix Finset Nat

namespace TauCeti.DualWeylModule

section GeneralDiagram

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
  have hfac : (δ.prod fun _ k ↦ (k ! : K)) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (eq_div_iff_mul_eq hfac).mpr (by rw [mul_comm, hpair]) |> fun h ↦ by
    rw [div_mul_eq_mul_div, ← h]

/-- Over any additively torsion-free commutative ring `R`, if `mvPolynomialMulLeft gᵀ` fixes
`monomial δ 1`, then `schurMatrix μ g` fixes the vector of `δ`-coefficients of the standard
bideterminants. -/
theorem schurMatrix_mulVec_coeff_bideterminant {R : Type*} [CommRing R] [IsAddTorsionFree R]
    {N n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    {g : Matrix (Fin N) (Fin N) R} {δ : Fin N × Fin n →₀ ℕ}
    (hg : mvPolynomialMulLeft gᵀ (monomial δ (1 : R)) = monomial δ (1 : R)) :
    schurMatrix μ g *ᵥ (fun T ↦ (bideterminant R μ hμ (ssytFilling T)).coeff δ) =
      fun T ↦ (bideterminant R μ hμ (ssytFilling T)).coeff δ := by
  ext T
  have hpair : jetPairing (monomial δ (1 : R))
      (mvPolynomialMulLeft g (bideterminant R μ hμ (ssytFilling T)) :
        MvPowerSeries (Fin N × Fin n) R) =
      jetPairing (monomial δ (1 : R))
        (bideterminant R μ hμ (ssytFilling T) : MvPowerSeries (Fin N × Fin n) R) := by
    rw [jetPairing_mvPolynomialMulLeft, hg]
  rw [mvPolynomialMulLeft_bideterminant μ hμ g T, jetPairing_monomial, jetPairing_monomial,
    one_mul, coeff_coe, coeff_coe, coeff_sum] at hpair
  have hfac_nat : (δ.prod fun _ k ↦ k !) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _
  have hcast : (δ.prod fun _ k ↦ (k ! : R)) = ((δ.prod fun _ k ↦ k ! : ℕ) : R) := by
    simp [Finsupp.prod]
  rw [hcast, ← nsmul_eq_mul, ← nsmul_eq_mul] at hpair
  have hsum : (∑ U : BoundedSSYT N μ,
      (schurMatrix μ g T U • bideterminant R μ hμ (ssytFilling U)).coeff δ) =
      (schurMatrix μ g *ᵥ fun U ↦ (bideterminant R μ hμ (ssytFilling U)).coeff δ) T := by
    simp [mulVec, dotProduct, smul_eq_C_mul, coeff_C_mul]
  rw [hsum] at hpair
  exact ((AddCommute.all _ _).nsmul_right_inj hfac_nat).mp hpair

/-- Multi-place version of `schurMatrix_mulVec_coeff_bideterminant`: if `mvPolynomialMulLeft (g τ)ᵀ`
fixes `monomial (δ τ) 1` for every `τ : Φ`, then `prodSchurMatrix μ g` fixes the product of the
monomial-coefficient vectors. -/
theorem prodSchurMatrix_mulVec_coeff_bideterminant {R : Type*} [CommRing R] [IsAddTorsionFree R]
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ} {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R}
    {δ : ∀ τ, Fin (N τ) × Fin (n τ) →₀ ℕ}
    (hg : ∀ τ, mvPolynomialMulLeft (g τ)ᵀ (monomial (δ τ) (1 : R)) = monomial (δ τ) (1 : R)) :
    prodSchurMatrix μ g *ᵥ
        (fun T ↦ ∏ τ, (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))).coeff (δ τ)) =
      fun T ↦ ∏ τ, (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))).coeff (δ τ) := by
  rw [prodSchurMatrix_def,
    kroneckerPi_mulVec_prod _ fun τ U ↦ (bideterminant R (μ τ) (hμ τ) (ssytFilling U)).coeff (δ τ)]
  ext T
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  exact congrFun (schurMatrix_mulVec_coeff_bideterminant (hμ τ) (hg τ)) (T τ)

end GeneralDiagram

section OneRow

/-- For a one-row Young diagram (`μ.colLen 0 ≤ 1`), a row embedding `e : Fin r ↪ Fin N`, and an
exponent `α : Fin r →₀ ℕ` of degree `μ.rowLen 0`, the monomial
`monomial (α.mapDomain fun i ↦ (e i, 0)) 1` lies in the dual Weyl module over every commutative
ring `R`. -/
theorem monomial_mapDomain_mem_dualWeylModule_of_colLen_le_one (R : Type*) [CommRing R]
    {N r : ℕ} {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1) (e : Fin r ↪ Fin N)
    {α : Fin r →₀ ℕ} (hα : ∑ i : Fin r, α i = μ.rowLen 0) :
    monomial (α.mapDomain fun i : Fin r ↦ (e i, (0 : Fin 1))) (1 : R) ∈
      dualWeylModule R N (fun s : Fin 1 ↦ μ.rowLen s) := by
  let ι : Fin r → Fin N × Fin 1 := fun i ↦ (e i, 0)
  let c : Fin N → ℕ := fun a ↦ α.mapDomain e a
  have hc : ∑ a : Fin N, c a = μ.rowLen 0 := by
    have hsum : (α.mapDomain e).sum (fun _ k ↦ k) = α.sum (fun _ k ↦ k) :=
      Finsupp.sum_mapDomain_index_inj e.injective
    simpa [c, Finsupp.sum_fintype] using hsum.trans (by simpa [Finsupp.sum_fintype] using hα)
  obtain ⟨U, hU⟩ := exists_boundedSSYT_rowEntryCount_eq hrow hc
  rw [← span_bideterminant_ssytFilling_eq R N hrow]
  have hbid : bideterminant R μ hrow (ssytFilling U) = monomial (α.mapDomain ι) (1 : R) := by
    rw [bideterminant_eq_monomial_of_colLen_le_one R hrow hrow]
    refine congrArg (fun d ↦ monomial d (1 : R)) ?_
    ext ⟨a, j⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hsymm : (Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin 1 ↦
        if (p.snd : ℕ) = 0 then rowEntryCount μ (ssytFilling U) p.fst else 0) (a, (0 : Fin 1)) =
        rowEntryCount μ (ssytFilling U) a := by
      simp
    rw [hsymm, hU]
    simp only [c, ι]
    by_cases ha : ∃ i : Fin r, e i = a
    · obtain ⟨i, rfl⟩ := ha
      rw [Finsupp.mapDomain_apply, Finsupp.mapDomain_apply]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      simp [Finsupp.single_apply, e.injective.eq_iff]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ ha,
        Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨i, hi⟩ ↦ ha ⟨i, (Prod.mk.inj hi).left⟩)]
  exact hbid ▸ Submodule.subset_span ⟨U, rfl⟩

/-- **Single-place one-row integral monomial vector.** Let `μ` be a Young diagram with at most
one row (`μ.colLen 0 ≤ 1`), `e : Fin r ↪ Fin N` an embedding of rows, and `α : Fin r →₀ ℕ` an
exponent of degree `μ.rowLen 0`. Then there is an integer vector `v : BoundedSSYT N μ → ℤ` whose
`gramPoly` over every field `K` of characteristic zero equals
`((μ.rowLen 0)! / α!) • rename (fun i ↦ (e i, 0)) (monomial α 1)`, and which is fixed by
`schurMatrix μ g` over every additively torsion-free commutative ring `R` whenever the columns `e`
of `g` agree with the identity matrix. -/
theorem exists_int_gramPoly_eq_smul_monomial_of_colLen_le_one {N r : ℕ}
    {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1) (hN : μ.colLen 0 ≤ N)
    (e : Fin r ↪ Fin N) {α : Fin r →₀ ℕ} (hα : ∑ i : Fin r, α i = μ.rowLen 0) :
    ∃ v : BoundedSSYT N μ → ℤ,
      (∀ (K : Type*) [Field K] [CharZero K],
        gramPoly K N μ hrow (fun T ↦ (v T : K)) =
          (((μ.rowLen 0)! : K) / α.prod fun _ k ↦ (k ! : K)) •
            MvPolynomial.rename (fun i : Fin r ↦ (e i, (0 : Fin 1))) (monomial α (1 : K))) ∧
      (∀ {R : Type*} [CommRing R] [IsAddTorsionFree R] {g : Matrix (Fin N) (Fin N) R},
        (∀ (a : Fin r) (b : Fin N), g b (e a) = if b = e a then 1 else 0) →
        schurMatrix μ g *ᵥ (fun T ↦ (v T : R)) = fun T ↦ (v T : R)) := by
  let ι : Fin r → Fin N × Fin 1 := fun i ↦ (e i, 0)
  have hι : Function.Injective ι := fun _ _ h ↦ e.injective (Prod.mk.inj h).left
  let δ : Fin N × Fin 1 →₀ ℕ := α.mapDomain ι
  refine ⟨fun T ↦ (bideterminant ℤ μ hrow (ssytFilling T)).coeff δ, fun K _ _ ↦ ?_,
    fun {R _ _ g} hg ↦ ?_⟩
  · have hcast : (fun T ↦ ((bideterminant ℤ μ hrow (ssytFilling T)).coeff δ : K)) =
        fun T ↦ (bideterminant K μ hrow (ssytFilling T)).coeff δ :=
      funext fun T ↦ by
        rw [← map_bideterminant ℤ (Int.castRingHom K), coeff_map, eq_intCast]
    have hmem := monomial_mapDomain_mem_dualWeylModule_of_colLen_le_one K hrow e hα
    have hfill : ssytFilling (BoundedSSYT.highestWeight μ hN) =
        fun i j hij ↦ ⟨i, (YoungDiagram.mem_iff_lt_colLen.mp hij).trans_le
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hN)⟩ :=
      funext fun _ ↦ funext fun _ ↦ funext fun hij ↦
        Fin.ext (val_ssytFilling_highestWeight μ hN hij)
    have hhook : hookNumber K μ hN hrow = ((μ.rowLen 0)! : K) := by
      rw [hookNumber_def, hfill]
      exact jetPairing_bideterminant_highest_of_colLen_le_one K hrow hN hrow
    rw [hcast, gramPoly_coeff_bideterminant hN hrow hmem, hhook,
      Finsupp.prod_mapDomain_index_inj hι, rename_monomial]
  · have hcast : (fun T ↦ ((bideterminant ℤ μ hrow (ssytFilling T)).coeff δ : R)) =
        fun T ↦ (bideterminant R μ hrow (ssytFilling T)).coeff δ :=
      funext fun T ↦ by
        rw [← map_bideterminant ℤ (Int.castRingHom R), coeff_map, eq_intCast]
    have hfix : mvPolynomialMulLeft gᵀ (monomial δ (1 : R)) = monomial δ (1 : R) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_mapDomain_index_inj hι, map_finsuppProd]
      refine Finsupp.prod_congr fun a _ ↦ ?_
      rw [map_pow, mvPolynomialMulLeft_X, Finset.sum_eq_single (e a)]
      · simp [ι, hg a (e a)]
      · intro b _ hba
        simp [ι, hg a b, hba]
      · intro h
        exact absurd (Finset.mem_univ (e a)) h
    rw [hcast]
    exact schurMatrix_mulVec_coeff_bideterminant hrow hfix

/-- **Multi-place one-row integral monomial vector.** Let `Φ` be a finite type of places, `μ` a
family of one-row Young diagrams (`(μ τ).colLen 0 ≤ 1`), `e : Fin r ↪ Fin N` a row embedding, and
`α : Φ → (Fin r →₀ ℕ)` exponents of degree `(μ τ).rowLen 0` at each `τ`. Then there is an integer
vector `v : (∀ τ, BoundedSSYT N (μ τ)) → ℤ` whose multi-place Gram polynomial over every field `K`
of characteristic zero equals
`((∏ τ, ((μ τ).rowLen 0)!) / ∏ τ, (α τ)!) • ∏ τ, rename (fun i ↦ (τ, e i, 0)) (monomial (α τ) 1)`,
and which is fixed by `prodSchurMatrix μ g` over every additively torsion-free commutative ring `R`
whenever the columns `e` of each `g τ` agree with the identity matrix. -/
theorem exists_int_prodGramPoly_eq_smul_monomial_of_colLen_le_one {Φ : Type*} [Fintype Φ]
    [DecidableEq Φ] {N r : ℕ} {μ : Φ → YoungDiagram} (hrow : ∀ τ, (μ τ).colLen 0 ≤ 1)
    (hN : ∀ τ, (μ τ).colLen 0 ≤ N) (e : Fin r ↪ Fin N) {α : Φ → (Fin r →₀ ℕ)}
    (hα : ∀ τ, ∑ i : Fin r, α τ i = (μ τ).rowLen 0) :
    ∃ v : (∀ τ : Φ, BoundedSSYT N (μ τ)) → ℤ,
      (∀ (K : Type*) [Field K] [CharZero K],
        ∑ T : ∀ τ : Φ, BoundedSSYT N (μ τ),
          (prodGramMatrix K (fun _ ↦ N) μ *ᵥ (fun U ↦ (v U : K))) T •
            (∏ τ : Φ, MvPolynomial.rename (fun p : Fin N × Fin 1 ↦ (τ, p))
              (bideterminant K (μ τ) (hrow τ) (ssytFilling (T τ)))) =
          ((∏ τ : Φ, ((μ τ).rowLen 0)! : K) / ∏ τ : Φ, (α τ).prod fun _ k ↦ (k ! : K)) •
            ∏ τ : Φ, MvPolynomial.rename (fun i : Fin r ↦ (τ, e i, (0 : Fin 1)))
              (monomial (α τ) (1 : K))) ∧
      (∀ {R : Type*} [CommRing R] [IsAddTorsionFree R] {g : Φ → Matrix (Fin N) (Fin N) R},
        (∀ (τ : Φ) (a : Fin r) (b : Fin N), g τ b (e a) = if b = e a then 1 else 0) →
        prodSchurMatrix μ g *ᵥ (fun T ↦ (v T : R)) = fun T ↦ (v T : R)) := by
  choose w hw_poly hw_inv using fun τ : Φ ↦
    exists_int_gramPoly_eq_smul_monomial_of_colLen_le_one (hrow τ) (hN τ) e (hα τ)
  refine ⟨fun T ↦ ∏ τ : Φ, w τ (T τ), fun K _ _ ↦ ?_, fun {R _ _ g} hg ↦ ?_⟩
  · have hcast : (fun U : ∀ τ : Φ, BoundedSSYT N (μ τ) ↦ ((∏ τ, w τ (U τ) : ℤ) : K)) =
        fun U ↦ ∏ τ, (w τ (U τ) : K) := funext fun U ↦ by simp
    rw [hcast, prodGramMatrix_def, kroneckerPi_mulVec_prod _ fun τ U ↦ (w τ U : K)]
    have hprod : (∏ τ : Φ, MvPolynomial.rename (fun p : Fin N × Fin 1 ↦ (τ, p))
        (gramPoly K N (μ τ) (hrow τ) (fun T ↦ (w τ T : K)))) =
        ∑ T : ∀ τ : Φ, BoundedSSYT N (μ τ),
          (∏ τ : Φ, (gramMatrix K N (μ τ) *ᵥ fun U ↦ (w τ U : K)) (T τ)) •
            ∏ τ : Φ, MvPolynomial.rename (fun p : Fin N × Fin 1 ↦ (τ, p))
              (bideterminant K (μ τ) (hrow τ) (ssytFilling (T τ))) := by
      simp only [gramPoly_apply, map_sum, map_smul, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp only [smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    rw [← hprod, Finset.prod_congr rfl fun τ _ ↦ by
      rw [hw_poly τ K, map_smul, MvPolynomial.rename_rename]]
    simp only [smul_eq_C_mul, Finset.prod_mul_distrib, Function.comp_def]
    rw [← map_prod C, Finset.prod_div_distrib]
  · have hcast : (fun T : ∀ τ : Φ, BoundedSSYT N (μ τ) ↦ ((∏ τ, w τ (T τ) : ℤ) : R)) =
        fun T ↦ ∏ τ, (w τ (T τ) : R) := funext fun T ↦ by simp
    rw [hcast, prodSchurMatrix_def, kroneckerPi_mulVec_prod _ fun τ U ↦ (w τ U : R)]
    ext T
    exact Finset.prod_congr rfl fun τ _ ↦ congrFun (hw_inv τ (hg τ)) (T τ)

end OneRow

end TauCeti.DualWeylModule
