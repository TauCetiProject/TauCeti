/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Group.Synonym
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# `ℤ`-groups

A *`ℤ`-group* (Presburger group, regularly discrete group) is an ordered abelian group `Γ`,
written multiplicatively, with a least element `ϖ > 1` such that for every `n > 0` every element
of `Γ` is `ϖ ^ k * δ ^ n` for some `k < n` and `δ : Γ`. By Robinson and Zakon these are exactly
the ordered abelian groups elementarily equivalent to `ℤ`, a theorem not proved in this file.
They are the value groups of the p-adically closed fields, as `ℤ` is that of `ℚ_p`.

The name `IsPresburgerGroup` keeps these apart from Mathlib's `IsZGroup`, a group whose Sylow
subgroups are cyclic.

## Main definitions

* `TauCeti.IsPresburgerGroup Γ`: `Γ` is a `ℤ`-group.

## Main results

* `TauCeti.isPresburgerGroup_iff_of_isLeast`: the decomposition holds for one least element
  `ϖ > 1` exactly when it holds for every one, so it may be tested at any chosen `ϖ`.
* `TauCeti.injective_mk_pow_of_isLeast`: in any ordered abelian group, the powers
  `1, ϖ, …, ϖ ^ (n - 1)` of a least element `ϖ > 1` lie in distinct cosets of the `n`-th powers.
* `TauCeti.IsPresburgerGroup.bijective_mk_pow`: in a `ℤ`-group they are a full set of coset
  representatives of `Γ ⧸ Γⁿ`, and `TauCeti.IsPresburgerGroup.index_range_powMonoidHom`:
  `[Γ : Γⁿ] = n` for every `n`.
* `TauCeti.isPresburgerGroup_iff_index`: conversely, a group with a least element `> 1` and
  `[Γ : Γⁿ] = n` for every `n` is a `ℤ`-group.
* `OrderMonoidIso.isPresburgerGroup`: being a `ℤ`-group is invariant under order isomorphism.
* `TauCeti.isPresburgerGroup_multiplicative_int`: `ℤ` is a `ℤ`-group, and
  `TauCeti.isPresburgerGroup_iff_exists_isLeast`: a mul-archimedean ordered abelian group is a
  `ℤ`-group exactly when it has a least element `> 1`.
* `TauCeti.IsPresburgerGroup.not_denselyOrdered`: a `ℤ`-group is not densely ordered, so
  `ℚ` and `ℝ` are not `ℤ`-groups.
* `TauCeti.not_isPresburgerGroup_multiplicative_int_lex_int`: `ℤ ×ₗ ℤ` is discretely ordered but
  not a `ℤ`-group, while `TauCeti.isPresburgerGroup_multiplicative_rat_lex_int`: `ℚ ×ₗ ℤ` is a
  `ℤ`-group, not order isomorphic to `ℤ` by
  `TauCeti.isEmpty_orderMonoidIso_multiplicative_rat_lex_int`.

## References

* A. Robinson and E. Zakon, *Elementary properties of ordered abelian groups*, Trans. Amer. Math.
  Soc. 96 (1960), 222–236, Definition 3.3 (regularly discrete groups).
* D. Marker, *Model Theory: An Introduction*, Springer GTM 217, §3.1 (Presburger arithmetic).
* A. Prestel and P. Roquette, *Formally p-adic fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, p.85.
-/

public section

namespace TauCeti

/-- A `ℤ`-group: an abelian group with a linear order, with a least element `ϖ > 1` such that,
for every `n > 0`, every element is `ϖ ^ k * δ ^ n` for some `k < n`. For ordered abelian groups
this says `[Γ : Γⁿ] = n` with coset representatives `1, ϖ, …, ϖ ^ (n - 1)`
(`TauCeti.IsPresburgerGroup.bijective_mk_pow`). -/
def IsPresburgerGroup (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] : Prop :=
  ∃ ϖ : Γ, 1 < ϖ ∧ (∀ γ : Γ, 1 < γ → ϖ ≤ γ) ∧
    ∀ n : ℕ, 0 < n → ∀ γ : Γ, ∃ k < n, ∃ δ : Γ, γ = ϖ ^ k * δ ^ n

section LinearOrder

variable {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] {ϖ : Γ}

/-- The defining decomposition of a `ℤ`-group may be tested at any least element `ϖ > 1`: such
an element is unique, so it is the one the definition provides. -/
theorem isPresburgerGroup_iff_of_isLeast (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) :
    IsPresburgerGroup Γ ↔ ∀ n : ℕ, 0 < n → ∀ γ : Γ, ∃ k < n, ∃ δ : Γ, γ = ϖ ^ k * δ ^ n := by
  refine ⟨?_, fun h ↦ ⟨ϖ, hϖ.1, fun γ hγ ↦ hϖ.2 hγ, h⟩⟩
  rintro ⟨ϖ', h1, hle, h⟩
  obtain rfl : ϖ' = ϖ := IsLeast.unique ⟨h1, fun γ hγ ↦ hle γ hγ⟩ hϖ
  exact h

namespace IsPresburgerGroup

/-- A `ℤ`-group has a least element greater than `1`. -/
theorem exists_isLeast (h : IsPresburgerGroup Γ) : ∃ ϖ : Γ, IsLeast {γ : Γ | 1 < γ} ϖ :=
  let ⟨ϖ, h1, hle, _⟩ := h
  ⟨ϖ, h1, fun γ hγ ↦ hle γ hγ⟩

/-- A `ℤ`-group is not densely ordered: nothing lies strictly between `1` and its least element
greater than `1`. In particular `Multiplicative ℚ` and `Multiplicative ℝ` are not `ℤ`-groups. -/
theorem not_denselyOrdered (h : IsPresburgerGroup Γ) : ¬ DenselyOrdered Γ := by
  intro _
  obtain ⟨ϖ, hϖ⟩ := h.exists_isLeast
  obtain ⟨γ, h1, hγ⟩ := exists_between hϖ.1
  exact hγ.not_ge (hϖ.2 h1)

end IsPresburgerGroup

end LinearOrder

section OrderedGroup

variable {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ] {ϖ : Γ}

/-- In an ordered abelian group, if `ϖ` is the least element greater than `1`, then a power
`ϖ ^ k` with `k < n` is an `n`-th power only for `k = 0`. -/
theorem eq_zero_of_pow_eq_pow_of_isLeast (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) {k n : ℕ}
    (hkn : k < n) {δ : Γ} (h : ϖ ^ k = δ ^ n) : k = 0 := by
  by_contra hk
  have hδ : 1 < δ := (one_lt_pow_iff (n := n) (by omega)).1 (h ▸ one_lt_pow' hϖ.1 hk)
  exact (h ▸ pow_lt_pow_right' hϖ.1 hkn).not_ge (pow_le_pow_left' (hϖ.2 hδ) n)

/-- In an ordered abelian group with least element `ϖ > 1`, the powers `1, ϖ, …, ϖ ^ (n - 1)`
lie in distinct cosets of the subgroup `Γⁿ` of `n`-th powers. -/
theorem injective_mk_pow_of_isLeast (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) (n : ℕ) :
    Function.Injective fun k : Fin n ↦
      (QuotientGroup.mk (ϖ ^ (k : ℕ)) : Γ ⧸ (powMonoidHom n : Γ →* Γ).range) := by
  have key : ∀ k l : Fin n, (k : ℕ) ≤ l →
      (QuotientGroup.mk (ϖ ^ (k : ℕ)) : Γ ⧸ (powMonoidHom n : Γ →* Γ).range) =
        QuotientGroup.mk (ϖ ^ (l : ℕ)) → k = l := by
    intro k l hkl h
    obtain ⟨δ, hδ⟩ := QuotientGroup.eq.1 h
    have hsub := eq_zero_of_pow_eq_pow_of_isLeast hϖ (k := (l : ℕ) - k) (n := n)
      (by have := l.isLt; omega) (δ := δ)
      (by rw [pow_sub ϖ hkl, mul_comm, ← hδ, powMonoidHom_apply])
    exact Fin.ext (by omega)
  intro k l h
  rcases le_total (k : ℕ) l with hkl | hlk
  · exact key k l hkl h
  · exact (key l k hlk h.symm).symm

namespace IsPresburgerGroup

/-- In a `ℤ`-group with least element `ϖ > 1`, the powers `1, ϖ, …, ϖ ^ (n - 1)` are a full set
of representatives of the cosets of the `n`-th powers, for every `n > 0`. -/
theorem bijective_mk_pow (h : IsPresburgerGroup Γ) (hϖ : IsLeast {γ : Γ | 1 < γ} ϖ) {n : ℕ}
    (hn : 0 < n) :
    Function.Bijective fun k : Fin n ↦
      (QuotientGroup.mk (ϖ ^ (k : ℕ)) : Γ ⧸ (powMonoidHom n : Γ →* Γ).range) := by
  refine ⟨injective_mk_pow_of_isLeast hϖ n, ?_⟩
  rintro ⟨γ⟩
  obtain ⟨k, hk, δ, rfl⟩ := (isPresburgerGroup_iff_of_isLeast hϖ).1 h n hn γ
  exact ⟨⟨k, hk⟩, QuotientGroup.eq.2 ⟨δ, by simp⟩⟩

/-- In a `ℤ`-group the subgroup of `n`-th powers has index `n`, for every `n`. For `n = 0` this
is the index `0` of the trivial subgroup of the infinite group `Γ`. -/
theorem index_range_powMonoidHom (h : IsPresburgerGroup Γ) (n : ℕ) :
    (powMonoidHom n : Γ →* Γ).range.index = n := by
  obtain ⟨ϖ, hϖ⟩ := h.exists_isLeast
  rcases n.eq_zero_or_pos with rfl | hn
  · have : Nontrivial Γ := ⟨⟨ϖ, 1, hϖ.1.ne'⟩⟩
    have : (powMonoidHom 0 : Γ →* Γ).range = ⊥ := by
      ext; simp [eq_comm]
    rw [this, Subgroup.index_bot, Nat.card_eq_zero_of_infinite]
  · rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective _ (h.bijective_mk_pow hϖ hn)),
      Nat.card_eq_fintype_card, Fintype.card_fin]

end IsPresburgerGroup

/-- An ordered abelian group is a `ℤ`-group exactly when it has a least element greater than `1`
and, for every `n`, the subgroup of `n`-th powers has index `n`. -/
theorem isPresburgerGroup_iff_index :
    IsPresburgerGroup Γ ↔ (∃ ϖ : Γ, IsLeast {γ : Γ | 1 < γ} ϖ) ∧
      ∀ n : ℕ, (powMonoidHom n : Γ →* Γ).range.index = n := by
  refine ⟨fun h ↦ ⟨h.exists_isLeast, h.index_range_powMonoidHom⟩, ?_⟩
  rintro ⟨⟨ϖ, hϖ⟩, hindex⟩
  refine (isPresburgerGroup_iff_of_isLeast hϖ).2 fun n hn γ ↦ ?_
  have : Finite (Γ ⧸ (powMonoidHom n : Γ →* Γ).range) :=
    Subgroup.index_ne_zero_iff_finite.1 (by rw [hindex]; omega)
  have hbij := (Nat.bijective_iff_injective_and_card _).2
    ⟨injective_mk_pow_of_isLeast hϖ n, by rw [Nat.card_fin, ← Subgroup.index_eq_card, hindex]⟩
  obtain ⟨k, hk⟩ := hbij.2 (γ : Γ ⧸ (powMonoidHom n : Γ →* Γ).range)
  obtain ⟨δ, hδ⟩ := QuotientGroup.eq.1 hk
  rw [powMonoidHom_apply] at hδ
  exact ⟨k, k.isLt, δ, by rw [hδ, mul_inv_cancel_left]⟩

end OrderedGroup

/-- A `ℤ`-group structure transfers along an isomorphism of ordered groups. -/
private theorem IsPresburgerGroup.of_orderMonoidIso {Γ Γ' : Type*} [CommGroup Γ] [LinearOrder Γ]
    [CommGroup Γ'] [LinearOrder Γ'] (e : Γ ≃*o Γ') (h : IsPresburgerGroup Γ) :
    IsPresburgerGroup Γ' := by
  obtain ⟨ϖ, h1, hle, h⟩ := h
  refine ⟨e ϖ, by simpa using e.strictMono h1, fun γ hγ ↦ ?_, fun n hn γ ↦ ?_⟩
  · simpa using e.strictMono.monotone (hle (e.symm γ) (by simpa using e.symm.strictMono hγ))
  · obtain ⟨k, hk, δ, hδ⟩ := h n hn (e.symm γ)
    exact ⟨k, hk, e δ, by simpa using congrArg e hδ⟩

/-- Being a `ℤ`-group is invariant under isomorphisms of ordered groups. -/
theorem _root_.OrderMonoidIso.isPresburgerGroup {Γ Γ' : Type*} [CommGroup Γ] [LinearOrder Γ]
    [CommGroup Γ'] [LinearOrder Γ'] (e : Γ ≃*o Γ') :
    IsPresburgerGroup Γ ↔ IsPresburgerGroup Γ' :=
  ⟨.of_orderMonoidIso e, .of_orderMonoidIso e.symm⟩

/-- The integers, as the ordered group `Multiplicative ℤ`, form a `ℤ`-group, with least element
`ofAdd 1` greater than `1`. -/
theorem isPresburgerGroup_multiplicative_int : IsPresburgerGroup (Multiplicative ℤ) := by
  refine ⟨.ofAdd 1, by simp [← ofAdd_zero], fun γ hγ ↦ ?_, fun n hn γ ↦ ?_⟩
  all_goals obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
  · rw [← ofAdd_zero, Multiplicative.ofAdd_lt] at hγ
    rw [Multiplicative.ofAdd_le]
    omega
  · refine ⟨(m % n).toNat, by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < n); omega,
      .ofAdd (m / n), Multiplicative.toAdd.injective ?_⟩
    simp only [toAdd_ofAdd, toAdd_mul, toAdd_pow, nsmul_eq_mul, mul_one,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (n : ℤ) ≠ 0))]
    exact (Int.emod_add_mul_ediv _ _).symm

/-- A mul-archimedean ordered abelian group is a `ℤ`-group exactly when it has a least element
greater than `1`; it is then order isomorphic to `Multiplicative ℤ`. -/
theorem isPresburgerGroup_iff_exists_isLeast {Γ : Type*} [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] [MulArchimedean Γ] :
    IsPresburgerGroup Γ ↔ ∃ ϖ : Γ, IsLeast {γ : Γ | 1 < γ} ϖ :=
  ⟨IsPresburgerGroup.exists_isLeast, fun ⟨_, hϖ⟩ ↦
    (LinearOrderedCommGroup.multiplicative_int_orderMonoidIso_of_isLeast_one_lt
      hϖ).isPresburgerGroup.2 isPresburgerGroup_multiplicative_int⟩

/-! ### Lexicographic products

`ℤ ×ₗ ℤ` has a least element greater than `1` but is not a `ℤ`-group, while `ℚ ×ₗ ℤ`, with `ℚ`
dominant, is a `ℤ`-group which is not archimedean, hence not order isomorphic to `ℤ`. -/

/-- In a lexicographic product `α ×ₗ ℤ`, the least element greater than `1` is `(0, 1)`. -/
private theorem isLeast_ofAdd_toLex_zero_one {α : Type*} [AddCommGroup α] [LinearOrder α] :
    IsLeast {γ : Multiplicative (α ×ₗ ℤ) | 1 < γ} (.ofAdd (toLex (0, 1))) := by
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, ← ofAdd_zero, Multiplicative.ofAdd_lt, ← toLex_zero,
      Prod.Lex.toLex_lt_toLex]
    simp
  obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
  obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective m
  rw [Set.mem_ofPred_eq, ← ofAdd_zero, Multiplicative.ofAdd_lt, ← toLex_zero,
    Prod.Lex.toLex_lt_toLex] at hγ
  rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp only [Prod.fst_zero, Prod.snd_zero] at hγ ⊢
  rcases hγ with ha | ⟨rfl, hb⟩
  · exact .inl ha
  · exact .inr ⟨rfl, hb⟩

/-- The lexicographic square `ℤ ×ₗ ℤ` is not a `ℤ`-group: `(1, 0)` is not of the form
`(0, k) + 2 • δ`. -/
theorem not_isPresburgerGroup_multiplicative_int_lex_int :
    ¬ IsPresburgerGroup (Multiplicative (ℤ ×ₗ ℤ)) := by
  intro h
  obtain ⟨k, -, δ, hδ⟩ := (isPresburgerGroup_iff_of_isLeast isLeast_ofAdd_toLex_zero_one).1 h 2
    two_pos (.ofAdd (toLex (1, 0)))
  have := congrArg (fun x : Multiplicative (ℤ ×ₗ ℤ) ↦ (ofLex (Multiplicative.toAdd x)).1) hδ
  simp at this
  omega

/-- The lexicographic product `ℚ ×ₗ ℤ`, with `ℚ` dominant, is a `ℤ`-group, with least element
`(0, 1)` greater than `1`. -/
theorem isPresburgerGroup_multiplicative_rat_lex_int :
    IsPresburgerGroup (Multiplicative (ℚ ×ₗ ℤ)) := by
  refine (isPresburgerGroup_iff_of_isLeast isLeast_ofAdd_toLex_zero_one).2 fun n hn γ ↦ ?_
  obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
  obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective m
  refine ⟨(b % n).toNat, by have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < n); omega,
    .ofAdd (toLex (a / n, b / n)), Multiplicative.toAdd.injective (ofLex.injective ?_)⟩
  have hb : (0 : ℤ) ≤ b % n := Int.emod_nonneg _ (by omega)
  have hn' : (n : ℚ) ≠ 0 := by positivity
  ext
  · simp [mul_div_cancel₀ _ hn']
  · simp [Int.toNat_of_nonneg hb, Int.emod_add_mul_ediv]

/-- The `ℤ`-group `ℚ ×ₗ ℤ` is not order isomorphic to `ℤ`: it is not archimedean, since every
power of `(0, 1)` lies below `(1, 0)`. -/
theorem isEmpty_orderMonoidIso_multiplicative_rat_lex_int :
    IsEmpty (Multiplicative (ℚ ×ₗ ℤ) ≃*o Multiplicative ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  have := MulArchimedean.comap e.toMulEquiv.toMonoidHom e.strictMono
  obtain ⟨n, hn⟩ := MulArchimedean.arch (Multiplicative.ofAdd (toLex ((1 : ℚ), (0 : ℤ))))
    isLeast_ofAdd_toLex_zero_one.1
  rw [← ofAdd_nsmul, Multiplicative.ofAdd_le] at hn
  have := Prod.Lex.monotone_fst _ _ hn
  norm_num at this

end TauCeti
