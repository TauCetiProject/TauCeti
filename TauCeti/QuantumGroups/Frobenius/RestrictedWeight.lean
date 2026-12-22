/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum

/-!
# Restricted weights

Let `D` be a symmetrizable Cartan datum with weight lattice `X`, and let `L ≥ 1`. If every family of
integers is the family `(⟨λ, hᵢ⟩)ᵢ` of exactly one weight `λ`, as for a simply connected semisimple
root datum, then every weight is `λ₀ + L λ₁` for exactly one pair of weights with
`0 ≤ ⟨λ₀, hᵢ⟩ < L` for every `i`, and `λ₁` is dominant if `λ` is.

This is the decomposition of the highest weight in the quantum Steinberg tensor product theorem for
`L` coprime to the symmetrizers. For every `L`, the theorem uses the Frobenius orders `ℓᵢ` and the
modified weight lattice `X* = {λ' | ∀ i, ℓᵢ ∣ ⟨λ', hᵢ⟩}` in place of `L` and `L X`: every weight is
`λ₀ + λ'` for exactly one `λ₀` with `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` for every `i` and one `λ' ∈ X*`. Both are
cases of division with remainder of the integers `⟨λ, hᵢ⟩` by integers `nᵢ ≥ 1`.

## Main definitions

* `TauCeti.CartanDatum.IsRestricted`: the weights with `0 ≤ ⟨λ, hᵢ⟩ < nᵢ` for every `i`.

## Main results

* `TauCeti.CartanDatum.existsUnique_isRestricted_add_nsmul`: the decomposition `λ = λ₀ + L λ₁`
  exists and is unique.
* `TauCeti.CartanDatum.IsRestricted.isDominant_of_add_nsmul`: `λ₁` is dominant if `λ` is.
* `TauCeti.CartanDatum.existsUnique_isRestricted_add_mem_modifiedWeightLattice`: the decomposition
  `λ = λ₀ + λ'` with `λ' ∈ X*`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §35.1.
* H. H. Andersen, K. X. Wen, *Representations of quantum algebras. The mixed case*, J. reine angew.
  Math. 427 (1992), 35--50, §1.10.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- A weight `λ` is **restricted**, for a family `n` of natural numbers, if `0 ≤ ⟨λ, hᵢ⟩ < nᵢ` for
every simple coroot `hᵢ`. In the Steinberg tensor product theorem `nᵢ` is the parameter order `L`
or the Frobenius order `ℓᵢ`. -/
def IsRestricted (n : ι → ℕ) (lam : X) : Prop :=
  ∀ i, 0 ≤ D.coweight lam i ∧ D.coweight lam i < n i

theorem isRestricted_iff {n : ι → ℕ} {lam : X} :
    D.IsRestricted n lam ↔ ∀ i, 0 ≤ D.coweight lam i ∧ D.coweight lam i < n i :=
  Iff.rfl

/-- The zero weight is restricted. -/
theorem isRestricted_zero {n : ι → ℕ} (hn : ∀ i, 0 < n i) : D.IsRestricted n 0 := fun i => by
  rw [coweight_zero]
  exact ⟨le_rfl, Int.natCast_pos.2 (hn i)⟩

variable {D} {n : ι → ℕ} {L : ℕ}

/-- A restricted weight is dominant. -/
theorem IsRestricted.isDominant {lam : X} (h : D.IsRestricted n lam) : D.IsDominant lam :=
  D.isDominant_iff.2 fun i => (h i).1

/-! ### Division with remainder -/

/-- If `λ = λ₀ + λ'` with `λ₀` restricted and `nᵢ ∣ ⟨λ', hᵢ⟩`, then `⟨λ₀, hᵢ⟩` is the remainder of
`⟨λ, hᵢ⟩` modulo `nᵢ`. -/
theorem IsRestricted.coweight_eq_emod {lam₀ mu : X} (h : D.IsRestricted n lam₀) {i : ι}
    (hmu : (n i : ℤ) ∣ D.coweight mu i) :
    D.coweight lam₀ i = D.coweight (lam₀ + mu) i % n i := by
  obtain ⟨c, hc⟩ := hmu
  rw [coweight_add, hc, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (h i).1 (h i).2]

/-- If `λ₀ + λ'` is dominant, with `λ₀` restricted and `nᵢ ∣ ⟨λ', hᵢ⟩` for every `i`, then `λ'` is
dominant. -/
theorem IsRestricted.isDominant_of_add {lam₀ mu : X} (h : D.IsRestricted n lam₀)
    (hmu : ∀ i, (n i : ℤ) ∣ D.coweight mu i) (hdom : D.IsDominant (lam₀ + mu)) :
    D.IsDominant mu :=
  D.isDominant_iff.2 fun i => by
    have h1 := D.isDominant_iff.1 hdom i
    have h2 := h.coweight_eq_emod (hmu i)
    have h3 := Int.mul_ediv_add_emod (D.coweight (lam₀ + mu) i) (n i)
    have h4 : D.coweight mu i = n i * (D.coweight (lam₀ + mu) i / n i) := by
      rw [← h2, D.coweight_add lam₀ mu i] at h3
      rw [D.coweight_add lam₀ mu i]
      omega
    rw [h4]
    exact mul_nonneg (Int.natCast_nonneg _) (Int.ediv_nonneg h1 (Int.natCast_nonneg _))

/-- Every weight is `λ₀ + λ'` with `λ₀` restricted and `nᵢ ∣ ⟨λ', hᵢ⟩` for every `i`, if every
family of integers is `(⟨λ, hᵢ⟩)ᵢ` for some weight `λ`. -/
theorem exists_isRestricted_add (hn : ∀ i, 0 < n i) (hD : Function.Surjective D.coweight)
    (lam : X) : ∃ lam₀, D.IsRestricted n lam₀ ∧
      ∃ mu, (∀ i, (n i : ℤ) ∣ D.coweight mu i) ∧ lam₀ + mu = lam := by
  obtain ⟨lam₀, h⟩ := hD fun i => D.coweight lam i % n i
  have hpos (i : ι) : (0 : ℤ) < n i := Int.natCast_pos.2 (hn i)
  refine ⟨lam₀, fun i => ?_, lam - lam₀, fun i => ?_, add_sub_cancel _ _⟩
  · rw [h]
    exact ⟨Int.emod_nonneg _ (hpos i).ne', Int.emod_lt_of_pos _ (hpos i)⟩
  · rw [coweight_sub, h]
    exact Int.dvd_self_sub_emod

/-- The two parts of a weight are unique, if a weight `λ` is determined by the integers
`⟨λ, hᵢ⟩`. -/
theorem IsRestricted.eq_and_eq_of_add_eq_add (hD : Function.Injective D.coweight)
    {lam₀ lam₀' mu mu' : X} (h : D.IsRestricted n lam₀) (h' : D.IsRestricted n lam₀')
    (hmu : ∀ i, (n i : ℤ) ∣ D.coweight mu i) (hmu' : ∀ i, (n i : ℤ) ∣ D.coweight mu' i)
    (heq : lam₀ + mu = lam₀' + mu') : lam₀ = lam₀' ∧ mu = mu' := by
  have h0 : lam₀ = lam₀' := hD (funext fun i => by
    rw [h.coweight_eq_emod (hmu i), h'.coweight_eq_emod (hmu' i), heq])
  exact ⟨h0, add_left_cancel (h0 ▸ heq)⟩

/-! ### The decomposition `λ = λ₀ + L λ₁` -/

private theorem dvd_coweight_nsmul (mu : X) (i : ι) : (L : ℤ) ∣ D.coweight (L • mu) i := by
  rw [coweight_nsmul, nsmul_eq_mul]
  exact dvd_mul_right _ _

/-- Every weight is `λ₀ + L λ₁` with `0 ≤ ⟨λ₀, hᵢ⟩ < L` for every `i`, if every family of integers
is `(⟨λ, hᵢ⟩)ᵢ` for some weight `λ`. -/
theorem exists_isRestricted_add_nsmul (hL : 0 < L) (hD : Function.Surjective D.coweight) (lam : X) :
    ∃ lam₀ lam₁, D.IsRestricted (fun _ => L) lam₀ ∧ lam₀ + L • lam₁ = lam := by
  obtain ⟨lam₁, h₁⟩ := hD fun i => D.coweight lam i / L
  have hpos : (0 : ℤ) < L := Int.natCast_pos.2 hL
  refine ⟨lam - L • lam₁, lam₁, fun i => ?_, sub_add_cancel _ _⟩
  rw [coweight_sub, coweight_nsmul, h₁, nsmul_eq_mul, ← Int.emod_def]
  exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩

/-- **The decomposition `λ = λ₀ + L λ₁`** of a weight, with `0 ≤ ⟨λ₀, hᵢ⟩ < L` for every `i`, exists
and is unique if every family of integers is `(⟨λ, hᵢ⟩)ᵢ` for exactly one weight `λ`, as for a
simply connected semisimple root datum. -/
theorem existsUnique_isRestricted_add_nsmul (hL : 0 < L) (hD : Function.Bijective D.coweight)
    (lam : X) : ∃! p : X × X, D.IsRestricted (fun _ => L) p.1 ∧ p.1 + L • p.2 = lam := by
  obtain ⟨lam₀, lam₁, h₀, rfl⟩ := exists_isRestricted_add_nsmul hL hD.2 lam
  refine ⟨(lam₀, lam₁), ⟨h₀, rfl⟩, fun p hp => ?_⟩
  have h1 := hp.1.eq_and_eq_of_add_eq_add hD.1 h₀ (dvd_coweight_nsmul p.2)
    (dvd_coweight_nsmul lam₁) hp.2
  refine Prod.ext h1.1 (hD.1 (funext fun i => ?_))
  have h2 := congrArg (D.coweight · i) h1.2
  simp only [coweight_nsmul, nsmul_eq_mul] at h2
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 hL.ne') h2

/-- In the decomposition `λ = λ₀ + L λ₁` of a dominant weight, `λ₁` is dominant. -/
theorem IsRestricted.isDominant_of_add_nsmul {lam₀ lam₁ : X} (h : D.IsRestricted (fun _ => L) lam₀)
    (hdom : D.IsDominant (lam₀ + L • lam₁)) : D.IsDominant lam₁ :=
  D.isDominant_iff.2 fun i => by
    have h1 := D.isDominant_iff.1 (h.isDominant_of_add (dvd_coweight_nsmul lam₁) hdom) i
    rw [coweight_nsmul, nsmul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right h1 ((h i).1.trans_lt (h i).2)

/-! ### The decomposition with the modified weight lattice -/

/-- **The decomposition `λ = λ₀ + λ'`** of a weight, with `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` for every `i` and `λ'`
in the modified weight lattice, exists and is unique if every family of integers is `(⟨λ, hᵢ⟩)ᵢ` for
exactly one weight `λ`. If `L` is coprime to the symmetrizers, then `ℓᵢ = L` and `X* = L X` by
`Nondivisible.mem_modifiedWeightLattice_iff_exists_nsmul`, and this is
`existsUnique_isRestricted_add_nsmul`. -/
theorem existsUnique_isRestricted_add_mem_modifiedWeightLattice (hL : 0 < L)
    (hD : Function.Bijective D.coweight) (lam : X) :
    ∃! p : X × X, D.IsRestricted (D.frobeniusOrder L) p.1 ∧ p.2 ∈ D.modifiedWeightLattice L ∧
      p.1 + p.2 = lam := by
  obtain ⟨lam₀, h, mu, hmu, heq⟩ := exists_isRestricted_add (D.frobeniusOrder_pos hL) hD.2 lam
  refine ⟨(lam₀, mu), ⟨h, (D.mem_modifiedWeightLattice_iff_coweight L mu).2 hmu, heq⟩,
    fun p hp => ?_⟩
  have h1 := hp.1.eq_and_eq_of_add_eq_add hD.1 h
    ((D.mem_modifiedWeightLattice_iff_coweight L p.2).1 hp.2.1) hmu (hp.2.2.trans heq.symm)
  exact Prod.ext h1.1 h1.2

end CartanDatum

end TauCeti
