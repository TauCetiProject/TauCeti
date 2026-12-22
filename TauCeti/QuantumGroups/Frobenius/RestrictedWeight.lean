/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum

/-!
# Restricted weights

Let `D` be a symmetrizable Cartan datum with weight lattice `X`, let `L ≥ 1`, and let `ℓᵢ` be the
Frobenius orders. A weight `λ` is *restricted* if `0 ≤ ⟨λ, hᵢ⟩ < ℓᵢ` for every `i`. If every family
of integers is the family `(⟨λ, hᵢ⟩)ᵢ` of exactly one weight `λ`, as for a simply connected
semisimple root datum, then every weight is `λ₀ + λ'` for exactly one restricted `λ₀` and one `λ'`
in the modified weight lattice `X* = {λ' | ∀ i, ℓᵢ ∣ ⟨λ', hᵢ⟩}`, and `λ'` is dominant if `λ` is. If
moreover `L` is coprime to the symmetrizers, then `X* = L X` and `λ = λ₀ + L λ₁`.

This is the decomposition of the highest weight in the quantum Steinberg tensor product theorem.

## Main definitions

* `TauCeti.CartanDatum.IsRestricted`: restricted weights.

## Main results

* `TauCeti.CartanDatum.exists_isRestricted_add`: existence of the decomposition, if the map
  `λ ↦ (⟨λ, hᵢ⟩)ᵢ` is surjective.
* `TauCeti.CartanDatum.existsUnique_isRestricted_add`: existence and uniqueness, if it is bijective.
* `TauCeti.CartanDatum.Nondivisible.exists_isRestricted_add_nsmul`,
  `TauCeti.CartanDatum.Nondivisible.existsUnique_isRestricted_add_nsmul`: the form
  `λ = λ₀ + L λ₁`.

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

/-- A weight `λ` is **restricted**, for the parameter order `L`, if `0 ≤ ⟨λ, hᵢ⟩ < ℓᵢ` for every
simple coroot `hᵢ`. -/
def IsRestricted (L : ℕ) (lam : X) : Prop :=
  ∀ i, 0 ≤ D.coweight lam i ∧ D.coweight lam i < D.frobeniusOrder L i

theorem isRestricted_iff {L : ℕ} {lam : X} :
    D.IsRestricted L lam ↔ ∀ i, 0 ≤ D.coweight lam i ∧ D.coweight lam i < D.frobeniusOrder L i :=
  Iff.rfl

/-- The zero weight is restricted. -/
theorem isRestricted_zero {L : ℕ} (hL : 0 < L) : D.IsRestricted L 0 := fun i => by
  rw [coweight_zero]
  exact ⟨le_rfl, Int.natCast_pos.2 (D.frobeniusOrder_pos hL i)⟩

private theorem mem_modifiedWeightLattice_iff_coweight {L : ℕ} {lam : X} :
    lam ∈ D.modifiedWeightLattice L ↔ ∀ i, (D.frobeniusOrder L i : ℤ) ∣ D.coweight lam i := by
  simp only [mem_modifiedWeightLattice_iff, coweight_def]

variable {D} {L : ℕ}

/-- A restricted weight is dominant. -/
theorem IsRestricted.isDominant {lam : X} (h : D.IsRestricted L lam) : D.IsDominant lam :=
  D.isDominant_iff.2 fun i => (h i).1

/-- If `λ = λ₀ + λ'` with `λ₀` restricted and `λ' ∈ X*`, then `⟨λ₀, hᵢ⟩` is the remainder of
`⟨λ, hᵢ⟩` modulo `ℓᵢ`. -/
theorem IsRestricted.coweight_eq_emod {lam₀ mu : X} (h : D.IsRestricted L lam₀)
    (hmu : mu ∈ D.modifiedWeightLattice L) (i : ι) :
    D.coweight lam₀ i = D.coweight (lam₀ + mu) i % D.frobeniusOrder L i := by
  obtain ⟨c, hc⟩ := D.mem_modifiedWeightLattice_iff_coweight.1 hmu i
  rw [coweight_add, hc, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (h i).1 (h i).2]

/-- The part in `X*` of a dominant weight is dominant. -/
theorem IsRestricted.isDominant_of_add {lam₀ mu : X} (h : D.IsRestricted L lam₀)
    (hmu : mu ∈ D.modifiedWeightLattice L) (hdom : D.IsDominant (lam₀ + mu)) : D.IsDominant mu :=
  D.isDominant_iff.2 fun i => by
    have h1 := D.isDominant_iff.1 hdom i
    have h2 := h.coweight_eq_emod hmu i
    have h3 := Int.mul_ediv_add_emod (D.coweight (lam₀ + mu) i) (D.frobeniusOrder L i)
    have h4 : D.coweight mu i =
        D.frobeniusOrder L i * (D.coweight (lam₀ + mu) i / D.frobeniusOrder L i) := by
      rw [← h2, D.coweight_add lam₀ mu i] at h3
      rw [D.coweight_add lam₀ mu i]
      omega
    rw [h4]
    exact mul_nonneg (Int.natCast_nonneg _) (Int.ediv_nonneg h1 (Int.natCast_nonneg _))

/-- **Every weight is the sum of a restricted weight and one in the modified weight lattice**, if
every family of integers is `(⟨λ, hᵢ⟩)ᵢ` for some weight `λ`. -/
theorem exists_isRestricted_add (hL : 0 < L) (hD : Function.Surjective D.coweight) (lam : X) :
    ∃ lam₀, D.IsRestricted L lam₀ ∧ ∃ mu ∈ D.modifiedWeightLattice L, lam₀ + mu = lam := by
  obtain ⟨lam₀, h⟩ := hD fun i => D.coweight lam i % D.frobeniusOrder L i
  have hpos (i : ι) : (0 : ℤ) < D.frobeniusOrder L i :=
    Int.natCast_pos.2 (D.frobeniusOrder_pos hL i)
  refine ⟨lam₀, fun i => ?_, lam - lam₀,
    D.mem_modifiedWeightLattice_iff_coweight.2 fun i => ?_, add_sub_cancel _ _⟩
  · rw [h]
    exact ⟨Int.emod_nonneg _ (hpos i).ne', Int.emod_lt_of_pos _ (hpos i)⟩
  · rw [coweight_sub, h]
    exact Int.dvd_self_sub_emod

/-- The restricted part of a weight is unique, if a weight `λ` is determined by the integers
`⟨λ, hᵢ⟩`. -/
theorem IsRestricted.eq_of_add_eq_add (hD : Function.Injective D.coweight) {lam₀ lam₀' mu mu' : X}
    (h : D.IsRestricted L lam₀) (h' : D.IsRestricted L lam₀')
    (hmu : mu ∈ D.modifiedWeightLattice L) (hmu' : mu' ∈ D.modifiedWeightLattice L)
    (heq : lam₀ + mu = lam₀' + mu') : lam₀ = lam₀' ∧ mu = mu' := by
  have h0 : lam₀ = lam₀' := hD (funext fun i => by
    rw [h.coweight_eq_emod hmu, h'.coweight_eq_emod hmu', heq])
  exact ⟨h0, add_left_cancel (h0 ▸ heq)⟩

/-- **The decomposition `λ = λ₀ + λ'`** of a weight, with `λ₀` restricted and `λ'` in the modified
weight lattice, exists and is unique if `λ ↦ (⟨λ, hᵢ⟩)ᵢ` is a bijection. For the dominance of `λ'`
see `IsRestricted.isDominant_of_add`. -/
theorem existsUnique_isRestricted_add (hL : 0 < L) (hD : Function.Bijective D.coweight) (lam : X) :
    ∃! p : X × X, D.IsRestricted L p.1 ∧ p.2 ∈ D.modifiedWeightLattice L ∧ p.1 + p.2 = lam := by
  obtain ⟨lam₀, h, mu, hmu, heq⟩ := exists_isRestricted_add hL hD.2 lam
  refine ⟨(lam₀, mu), ⟨h, hmu, heq⟩, fun p hp => ?_⟩
  have := hp.1.eq_of_add_eq_add hD.1 h hp.2.1 hmu (hp.2.2.trans heq.symm)
  exact Prod.ext this.1 this.2

/-- If `L` is coprime to the symmetrizers and `λ ↦ (⟨λ, hᵢ⟩)ᵢ` is a bijection, then `X* = L X`. -/
theorem Nondivisible.mem_modifiedWeightLattice_iff_exists_nsmul (h : D.Nondivisible L)
    (hD : Function.Bijective D.coweight) {lam : X} :
    lam ∈ D.modifiedWeightLattice L ↔ ∃ mu, L • mu = lam := by
  refine ⟨fun hlam => ?_, ?_⟩
  · choose c hc using D.mem_modifiedWeightLattice_iff_coweight.1 hlam
    obtain ⟨mu, hmu⟩ := hD.2 c
    refine ⟨mu, hD.1 (funext fun i => ?_)⟩
    rw [coweight_nsmul, hmu, hc, h.frobeniusOrder_eq, nsmul_eq_mul]
  · rintro ⟨mu, rfl⟩
    exact D.nsmul_mem_modifiedWeightLattice L mu

/-- **Every weight is `λ₀ + L λ₁` with `λ₀` restricted**, if `L` is coprime to the symmetrizers and
every family of integers is `(⟨λ, hᵢ⟩)ᵢ` for some weight `λ`. -/
theorem Nondivisible.exists_isRestricted_add_nsmul (hL : 0 < L) (h : D.Nondivisible L)
    (hD : Function.Surjective D.coweight) (lam : X) :
    ∃ lam₀ lam₁, D.IsRestricted L lam₀ ∧ lam₀ + L • lam₁ = lam := by
  obtain ⟨lam₁, h₁⟩ := hD fun i => D.coweight lam i / L
  have hpos : (0 : ℤ) < L := Int.natCast_pos.2 hL
  refine ⟨lam - L • lam₁, lam₁, fun i => ?_, sub_add_cancel _ _⟩
  rw [coweight_sub, coweight_nsmul, h₁, h.frobeniusOrder_eq, nsmul_eq_mul, ← Int.emod_def]
  exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩

/-- **The decomposition `λ = λ₀ + L λ₁`** for `L` coprime to the symmetrizers: it exists and is
unique if `λ ↦ (⟨λ, hᵢ⟩)ᵢ` is a bijection, as for a simply connected semisimple root datum. -/
theorem Nondivisible.existsUnique_isRestricted_add_nsmul (hL : 0 < L) (h : D.Nondivisible L)
    (hD : Function.Bijective D.coweight) (lam : X) :
    ∃! p : X × X, D.IsRestricted L p.1 ∧ p.1 + L • p.2 = lam := by
  obtain ⟨lam₀, lam₁, h₀, rfl⟩ := h.exists_isRestricted_add_nsmul hL hD.2 lam
  refine ⟨(lam₀, lam₁), ⟨h₀, rfl⟩, fun p hp => ?_⟩
  have h1 := hp.1.eq_of_add_eq_add hD.1 h₀ (D.nsmul_mem_modifiedWeightLattice L _)
    (D.nsmul_mem_modifiedWeightLattice L _) hp.2
  refine Prod.ext h1.1 (hD.1 (funext fun i => ?_))
  have h2 := congrArg (D.coweight · i) h1.2
  simp only [coweight_nsmul, nsmul_eq_mul] at h2
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 hL.ne') h2

/-- In the decomposition `λ = λ₀ + L λ₁` of a dominant weight, `λ₁` is dominant. -/
theorem IsRestricted.isDominant_of_add_nsmul (hL : 0 < L) {lam₀ lam₁ : X}
    (h : D.IsRestricted L lam₀) (hdom : D.IsDominant (lam₀ + L • lam₁)) : D.IsDominant lam₁ :=
  D.isDominant_iff.2 fun i => by
    have h1 := D.isDominant_iff.1
      (h.isDominant_of_add (D.nsmul_mem_modifiedWeightLattice L lam₁) hdom) i
    rw [coweight_nsmul, nsmul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right h1 (Int.natCast_pos.2 hL)

end CartanDatum

end TauCeti
