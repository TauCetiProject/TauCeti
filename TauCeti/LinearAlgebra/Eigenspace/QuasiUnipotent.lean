/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow

/-!
# Quasi-unipotence of endomorphisms conjugate to a power of themselves

Let `K` be an algebraically closed field, `V` a finite-dimensional `K`-vector space of dimension
`d`, and `T`, `F` endomorphisms of `V` with `T * F = F * T ^ q` and `F`, `T` injective. Every
eigenvalue `μ` of `T` is nonzero and satisfies `μ ^ (q ^ i - 1) = 1` for some `1 ≤ i ≤ d`
(`Module.End.HasEigenvalue.exists_pow_pow_sub_one_eq_one_of_mul_eq_mul_pow`). So for the
exponent `m = ∏_{1 ≤ i ≤ d} (q ^ i - 1)`, which depends only on `q` and `d`, every eigenvalue
satisfies `μ ^ m = 1`, and by the Cayley–Hamilton theorem `(T ^ m - 1) ^ d = 0`. In particular
`T` is quasi-unipotent: a positive power of `T` is unipotent when `1 < q`.

This is the linear algebra behind Grothendieck's `ℓ`-adic monodromy theorem: a tame inertia
generator `τ` and a Frobenius element `φ` satisfy `φ τ φ⁻¹ = τ ^ q`, so `T = ρ τ` and `F = ρ φ⁻¹`
satisfy `T * F = F * T ^ q` for a representation `ρ` on `V`.

## Main results

* `Module.End.HasEigenvalue.pow_prod_pow_sub_one_eq_one_of_mul_eq_mul_pow`: every eigenvalue
  `μ` of `T` satisfies `μ ^ ∏_{1 ≤ i ≤ d} (q ^ i - 1) = 1`.
* `Module.End.pow_prod_pow_sub_one_sub_one_pow_finrank_eq_zero_of_mul_eq_mul_pow`:
  `(T ^ ∏_{1 ≤ i ≤ d} (q ^ i - 1) - 1) ^ d = 0`.
* `Module.End.exists_pos_isNilpotent_pow_sub_one_of_mul_eq_mul_pow`: if `1 < q`, then
  `T ^ m - 1` is nilpotent for some `0 < m`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, Modular functions
  of one variable II, Lecture Notes in Math. 349 (1973), §8.
-/

public section

open Function Module Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {T F : End K V} {q : ℕ}

/-- **A uniform exponent kills all eigenvalues.** If `T * F = F * T ^ q` with `F` and `T`
injective, every eigenvalue `μ` of `T` satisfies `μ ^ ∏_{1 ≤ i ≤ dim V} (q ^ i - 1) = 1`. -/
theorem HasEigenvalue.pow_prod_pow_sub_one_eq_one_of_mul_eq_mul_pow (hTF : T * F = F * T ^ q)
    (hF : Injective F) (hT : Injective T) {μ : K} (hμ : T.HasEigenvalue μ) :
    μ ^ ∏ i ∈ Finset.Icc 1 (finrank K V), (q ^ i - 1) = 1 := by
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    exact hv.2 (hT (by rw [hv.apply_eq_smul, zero_smul, map_zero]))
  obtain ⟨i, hi, hμi⟩ := hμ.exists_pow_pow_sub_one_eq_one_of_mul_eq_mul_pow hTF hF hμ₀
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i ↦ q ^ i - 1) hi
  rw [hc, pow_mul, hμi, one_pow]

/-- **Quasi-unipotence with an explicit exponent.** If `T * F = F * T ^ q` with `F` and `T`
injective on a space of dimension `d`, then `(T ^ ∏_{1 ≤ i ≤ d} (q ^ i - 1) - 1) ^ d = 0`. -/
theorem pow_prod_pow_sub_one_sub_one_pow_finrank_eq_zero_of_mul_eq_mul_pow
    (hTF : T * F = F * T ^ q) (hF : Injective F) (hT : Injective T) :
    (T ^ ∏ i ∈ Finset.Icc 1 (finrank K V), (q ^ i - 1) - 1) ^ finrank K V = 0 := by
  set m := ∏ i ∈ Finset.Icc 1 (finrank K V), (q ^ i - 1)
  have hdvd : T.charpoly ∣ (X ^ m - 1) ^ T.charpoly.roots.card := calc
    T.charpoly = (T.charpoly.roots.map fun μ ↦ X - C μ).prod :=
      (IsAlgClosed.splits _).eq_prod_roots_of_monic T.charpoly_monic
    _ ∣ (T.charpoly.roots.map fun _ ↦ (X ^ m - 1 : K[X])).prod := by
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun μ hμ ↦ dvd_iff_isRoot.mpr ?_
      have hμ' : T.HasEigenvalue μ := (hasEigenvalue_iff_isRoot_charpoly T μ).mpr
        ((mem_roots T.charpoly_monic.ne_zero).mp hμ)
      simp [hμ'.pow_prod_pow_sub_one_eq_one_of_mul_eq_mul_pow hTF hF hT, m]
    _ = (X ^ m - 1) ^ T.charpoly.roots.card := by
      rw [Multiset.map_const', Multiset.prod_replicate]
  have h0 := map_dvd (aeval T) hdvd
  rw [LinearMap.aeval_self_charpoly, zero_dvd_iff, map_pow, map_sub, map_pow, aeval_X,
    map_one] at h0
  exact pow_eq_zero_of_le ((card_roots' _).trans T.charpoly_natDegree.le) h0

/-- **Quasi-unipotence.** If `1 < q` and `T * F = F * T ^ q` with `F` and `T` injective, then
some positive power of `T` is unipotent. -/
theorem exists_pos_isNilpotent_pow_sub_one_of_mul_eq_mul_pow (hq : 1 < q)
    (hTF : T * F = F * T ^ q) (hF : Injective F) (hT : Injective T) :
    ∃ m, 0 < m ∧ IsNilpotent (T ^ m - 1) :=
  ⟨_, Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt
      (Nat.one_lt_pow (by have := (Finset.mem_Icc.mp hi).1; omega) hq),
    _, pow_prod_pow_sub_one_sub_one_pow_finrank_eq_zero_of_mul_eq_mul_pow hTF hF hT⟩

end Module.End
