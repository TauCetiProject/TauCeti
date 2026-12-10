/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.AlternatingWalk
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Orbit
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Number

/-!
# Bipartite factorisation of the longest element of a finite Weyl group

Given a `Bool`-valued two-colouring `c` of the Dynkin diagram of a base `b` of a finite
crystallographic reduced root system, let `w_T` and `w_F` be the products of the simple reflections
of colour `true` and `false` (`CoxeterSystem.colorClassProd`), and let `u = w_T * w_F` be the
corresponding bipartite Coxeter element (`CoxeterSystem.bipartiteCoxeterElement`), of order `h`.

This file determines the inversions of each colour-class product and proves Bourbaki's alternating
expression for the longest element `TauCeti.longestElement P b` when `P` is irreducible:
* if `h` is even, `w₀ = u ^ (h / 2)`;
* if `h` is odd, `w₀ = u ^ (h / 2) * w_T = (u⁻¹) ^ (h / 2) * w_F`.

As an immediate consequence, conjugating a colour-class product `w_x` by `w₀` fixes `w_x` when `h`
is even and swaps `w_T` with `w_F` when `h` is odd; equivalently, the opposition involution
`TauCeti.oppositionPerm P b` preserves `c` when `h` is even and reverses both colours when `h` is
odd.

## Main results

* `RootPairing.inversions_colorClassProd`: the inversions of the `x`-colour-class product are the
  simple roots of colour `x`.
* `RootPairing.isPos_weylGroupToPerm_bipartiteCoxeterElement_pow`: for `i` of colour `true` and
  `2 * m < h`, `u ^ m • αᵢ` is a positive root.
* `RootPairing.longestElement_eq_bipartiteCoxeterElement_pow`: `w₀ = u ^ (h / 2)` for even `h`.
* `RootPairing.longestElement_eq_bipartiteCoxeterElement_pow_mul_colorClassProd`:
  `w₀ = u ^ (h / 2) * w_T` for odd `h`.
* `RootPairing.color_oppositionPerm_of_even` and
  `RootPairing.color_oppositionPerm_of_odd`: the effect of `TauCeti.oppositionPerm` on the
  two-colouring `c`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6, Exercise 2.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  §§3.18--3.19.
* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math.
  154 (2003), Lemma 2.1.
-/

public section

namespace RootPairing

open TauCeti

section ColorClass

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)

/-- A colour-class product negates every simple root of its colour. -/
theorem weylGroupToPerm_colorClassProd_self (x : Bool) {i : b.support} (hi : c i = x) :
    let := P.indexNeg
    P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) (i : ι) = -(i : ι) := by
  classical
  refine P.root.injective ?_
  rw [← P.weylGroup_apply_root, colorClassProd_smul, root_neg_index]
  have hsum : (∑ j : b.support, (if c j = x then P.coroot' j (P.root i) else 0) • P.root j) =
      (2 : R) • P.root i := by
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi' ↦ absurd (Finset.mem_univ i) hi')).trans (by simp [hi])
    split_ifs with hj
    · rw [P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ,
        pairingIn_eq_zero_of_color_eq P b c hji.symm (hi.trans hj.symm), map_zero, zero_smul]
    · exact zero_smul R _
  rw [hsum, two_smul, sub_add_cancel_left]

/-- The colour-class product negates every simple root in that class. -/
theorem colorClassProd_smul_root_of_color_eq (x : Bool) {i : b.support} (hi : c i = x) :
    (weylCoxeterSystem P b).colorClassProd c x • P.root (i : ι) = -P.root (i : ι) := by
  let := P.indexNeg
  rw [P.weylGroup_apply_root, weylGroupToPerm_colorClassProd_self P b c x hi, P.root_neg_index]

/-- A colour-class product sends every simple root of the opposite colour to a positive root. -/
theorem isPos_weylGroupToPerm_colorClassProd_of_ne (x : Bool) {i : b.support} (hi : c i ≠ x) :
    b.IsPos (P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) (i : ι)) := by
  classical
  refine (b.isPos_iff_root_mem_closure).mpr ?_
  rw [← P.weylGroup_apply_root, colorClassProd_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine add_mem (AddSubmonoid.subset_closure ⟨i, i.property, rfl⟩) (sum_mem fun j _ ↦ ?_)
  split_ifs with hjx
  · have hji : (j : ι) ≠ i := fun h ↦ hi (Subtype.ext h ▸ hjx)
    have hnonpos : P.pairingIn ℤ (i : ι) j ≤ 0 := by
      simpa [Base.cartanMatrixIn_def] using
        b.cartanMatrix_le_zero_of_ne i j fun h ↦ hji (congrArg Subtype.val h.symm)
    rw [P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, ← neg_smul, ← map_neg,
      ← Int.toNat_of_nonneg (neg_nonneg.mpr hnonpos)]
    push_cast
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ j.property)) _
  · simp

/-- The inversions of the `x`-colour-class product are precisely the simple roots of colour `x`. -/
theorem inversions_colorClassProd (x : Bool) :
    inversions P b ((weylCoxeterSystem P b).colorClassProd c x) =
      Subtype.val '' {i : b.support | c i = x} := by
  classical
  let := P.indexNeg
  let s : Finset b.support := Finset.univ.filter fun i ↦ c i = x
  have hword : (weylCoxeterSystem P b).colorClassProd c x = wordProd P b s.toList := by
    rw [← weylCoxeterSystem_wordProd,
      (weylCoxeterSystem P b).wordProd_eq_colorClassProd c (x := x) (Finset.nodup_toList s)
        fun i ↦ by simp [s]]
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro _ ⟨i, hi, rfl⟩
    refine (mem_inversions P b _ _).mpr ⟨b.isPos_of_mem_support i.property, ?_⟩
    rw [weylGroupToPerm_colorClassProd_self P b c x hi, Base.IsPos.neg_iff_not, not_not]
    exact b.isPos_of_mem_support i.property
  · have hle := ncard_inversions_wordProd_le_length P b s.toList
    rw [← hword, Finset.length_toList] at hle
    have hcoe : (s : Set b.support) = {i : b.support | c i = x} := by ext i; simp [s]
    rwa [← Set.ncard_coe_finset s, hcoe,
      ← Set.ncard_image_of_injective _ Subtype.val_injective] at hle

/-- Any root negated by a colour-class product is either a simple root of that colour or its
negative. -/
theorem mem_or_neg_mem_of_weylGroupToPerm_colorClassProd_eq_neg (x : Bool) {β : ι} :
    let := P.indexNeg
    P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) β = -β →
    (∃ i : b.support, c i = x ∧ (i : ι) = β) ∨
      (∃ i : b.support, c i = x ∧ -(i : ι) = β) := by
  intro _ hβ
  by_cases hpos : b.IsPos β
  · left
    have hmem : β ∈ inversions P b ((weylCoxeterSystem P b).colorClassProd c x) :=
      (mem_inversions P b _ _).mpr ⟨hpos, by rwa [hβ, Base.IsPos.neg_iff_not, not_not]⟩
    rw [inversions_colorClassProd] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    exact ⟨i, hi, rfl⟩
  · right
    have hmem : -β ∈ inversions P b ((weylCoxeterSystem P b).colorClassProd c x) := by
      refine (mem_inversions P b _ _).mpr ⟨(Base.IsPos.neg_iff_not b β).mpr hpos, ?_⟩
      rwa [weylGroupToPerm_neg, hβ, neg_neg]
    rw [inversions_colorClassProd] at hmem
    obtain ⟨i, hi, hiβ⟩ := hmem
    exact ⟨i, hi, (neg_eq_iff_eq_neg.mp hiβ.symm).symm⟩

/-- The bipartite Coxeter element sends every simple root of colour `false` to a negative root. -/
theorem isNeg_weylGroupToPerm_bipartiteCoxeterElement_of_false {i : b.support}
    (hi : c i = false) :
    ¬ b.IsPos (P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c) (i : ι)) := by
  let := P.indexNeg
  rw [CoxeterSystem.bipartiteCoxeterElement_def, map_mul, Equiv.Perm.mul_apply,
    weylGroupToPerm_colorClassProd_self P b c false hi, weylGroupToPerm_neg,
    Base.IsPos.neg_iff_not, not_not]
  exact isPos_weylGroupToPerm_colorClassProd_of_ne P b c true (by simp [hi])

/-- The inverse bipartite Coxeter element sends every simple root of colour `true` to a negative
root. -/
theorem isNeg_weylGroupToPerm_bipartiteCoxeterElement_inv_of_true {i : b.support}
    (hi : c i = true) :
    ¬ b.IsPos
      (P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ (i : ι)) := by
  let := P.indexNeg
  rw [CoxeterSystem.bipartiteCoxeterElement_inv, map_mul, Equiv.Perm.mul_apply,
    weylGroupToPerm_colorClassProd_self P b c true hi,
    weylGroupToPerm_neg, Base.IsPos.neg_iff_not, not_not]
  exact isPos_weylGroupToPerm_colorClassProd_of_ne P b c false (by simp [hi])

/-- A bipartite Coxeter element fixes only the zero vector. -/
theorem bipartiteCoxeterElement_fixed_eq_zero [P.IsRootSystem] (y : M)
    (hy : ((weylCoxeterSystem P b).bipartiteCoxeterElement c) • y = y) : y = 0 := by
  obtain ⟨l₁, l₂, -, -, hnd, hall, hprod⟩ :=
    (weylCoxeterSystem P b).exists_wordProd_eq_bipartiteCoxeterElement c
  rw [weylCoxeterSystem_wordProd] at hprod
  rw [← hprod] at hy
  exact (wordProd_smul_eq_self_iff_eq_zero b hnd hall).mp hy

end ColorClass

section IrreducibleLongest

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)
  (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)

private theorem bipartiteCoxeterElement_card_inversions :
    2 ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) ∧
      Nat.card ι = orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) *
        (inversions P b ((weylCoxeterSystem P b).bipartiteCoxeterElement c)).ncard := by
  classical
  obtain ⟨l₁, l₂, -, -, hnd, hall, hprod⟩ :=
    (weylCoxeterSystem P b).exists_wordProd_eq_bipartiteCoxeterElement c
  rw [weylCoxeterSystem_wordProd] at hprod
  have h2 : 2 ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) := by
    rw [← hprod]; exact b.two_le_orderOf_wordProd hnd hall
  have hnat : Nat.card ι =
      b.support.card * orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) := by
    rw [← hprod]; exact b.natCard_eq_card_support_mul_orderOf_wordProd hnd hall
  have hle₁ :=
    natCard_le_orderOf_mul_ncard_inversions b (bipartiteCoxeterElement_fixed_eq_zero P b c)
  have hlen : (l₁ ++ l₂).length = b.support.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : (l₁ ++ l₂).toFinset = Finset.univ := by
      ext x; exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ List.mem_toFinset.mpr (hall x)⟩
    rw [hset, Finset.card_univ, Fintype.card_coe]
  have hle₂ : (inversions P b ((weylCoxeterSystem P b).bipartiteCoxeterElement c)).ncard ≤
      b.support.card := by
    rw [← hlen, ← hprod]; exact ncard_inversions_wordProd_le_length P b (l₁ ++ l₂)
  have hmul : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) *
      (inversions P b ((weylCoxeterSystem P b).bipartiteCoxeterElement c)).ncard ≤
      orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) * b.support.card :=
    Nat.mul_le_mul_left _ hle₂
  exact ⟨h2, le_antisymm hle₁ (hmul.trans_eq (by rw [hnat, mul_comm]))⟩

private theorem bipartiteCoxeterElement_inv_pow_injective :
    Function.Injective fun p :
        Fin (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) ×
          inversions P b ((weylCoxeterSystem P b).bipartiteCoxeterElement c) ↦
      P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c ^ (p.1 : ℕ))⁻¹
        p.2.val := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨_, hcard⟩ := bipartiteCoxeterElement_card_inversions P b c
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  choose k hk hkinv using exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions b
    (bipartiteCoxeterElement_fixed_eq_zero P b c)
  let F : ι → Fin (orderOf u) × inversions P b u := fun j ↦ (⟨k j, hk j⟩, ⟨_, hkinv j⟩)
  have hFinj : Function.Injective F := fun j j' hjj' ↦ by
    simp only [F, Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at hjj'
    rw [← hjj'.1] at hjj'
    exact (P.weylGroupToPerm (u ^ k j)).injective hjj'.2
  have hFbij : Function.Bijective F := by
    let := Fintype.ofFinite (inversions P b u)
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨hFinj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin,
      Nat.card_coe_set_eq, hcard]
  intro a b' hab
  obtain ⟨ja, rfl⟩ := hFbij.surjective a
  obtain ⟨jb, rfl⟩ := hFbij.surjective b'
  have hleft (j : ι) : P.weylGroupToPerm (u ^ k j)⁻¹ (P.weylGroupToPerm (u ^ k j) j) = j := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  dsimp only [F] at hab
  rw [hleft, hleft] at hab
  rw [hab]

private theorem bipartiteCoxeterElement_notMem_inversions_pow
    {γ : ι} (hγ : γ ∈ inversions P b ((weylCoxeterSystem P b).bipartiteCoxeterElement c))
    {m : ℕ} (hm0 : 0 < m)
    (hm : m < orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c ^ m) γ ∉
      inversions P b ((weylCoxeterSystem P b).bipartiteCoxeterElement c) := by
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  have hpos : 0 < orderOf u := lt_trans hm0 hm
  intro hmem
  have hGeq : P.weylGroupToPerm (u ^ m)⁻¹ (P.weylGroupToPerm (u ^ m) γ) =
      P.weylGroupToPerm (u ^ 0)⁻¹ γ := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, pow_zero, inv_one]
  have hidx := Fin.mk.inj (Prod.mk.inj
    (bipartiteCoxeterElement_inv_pow_injective P b c
      (a₁ := (⟨m, hm⟩, ⟨_, hmem⟩)) (a₂ := (⟨0, hpos⟩, ⟨γ, hγ⟩)) hGeq)).1
  omega

private theorem bipartiteCoxeterElement_pow_injOn (j : ι) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))
    (hm₂ : m₂ < orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))
    (heq : P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c ^ m₁) j =
      P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c ^ m₂) j) :
    m₁ = m₂ := by
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  have hpos : 0 < orderOf u := lt_of_le_of_lt (Nat.zero_le _) hm₁
  choose k _ hkinv using exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions b
    (bipartiteCoxeterElement_fixed_eq_zero P b c)
  have hconj (m : ℕ) (hm : m < orderOf u) : (u ^ ((orderOf u - m) % orderOf u))⁻¹ = u ^ m := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add]
    by_cases hm0 : m = 0
    · simp [hm0]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hm.le, pow_orderOf_eq_one]
  have heqγ : P.weylGroupToPerm (u ^ m₁) (P.weylGroupToPerm (u ^ k j) j) =
      P.weylGroupToPerm (u ^ m₂) (P.weylGroupToPerm (u ^ k j) j) := by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul,
      Commute.pow_pow rfl m₁ (k j), Commute.pow_pow rfl m₂ (k j), map_mul, map_mul,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, heq]
  have hGeq : P.weylGroupToPerm (u ^ ((orderOf u - m₁) % orderOf u))⁻¹
        (P.weylGroupToPerm (u ^ k j) j) =
      P.weylGroupToPerm (u ^ ((orderOf u - m₂) % orderOf u))⁻¹
        (P.weylGroupToPerm (u ^ k j) j) := by
    rw [hconj m₁ hm₁, hconj m₂ hm₂]; exact heqγ
  have hidx := Fin.mk.inj (Prod.mk.inj (bipartiteCoxeterElement_inv_pow_injective P b c
    (a₁ := (⟨(orderOf u - m₁) % orderOf u, Nat.mod_lt _ hpos⟩, ⟨_, hkinv j⟩))
    (a₂ := (⟨(orderOf u - m₂) % orderOf u, Nat.mod_lt _ hpos⟩, ⟨_, hkinv j⟩)) hGeq)).1
  by_cases h1 : m₁ = 0 <;> by_cases h2' : m₂ = 0
  · rw [h1, h2']
  · simp only [h1, tsub_zero, Nat.mod_self] at hidx
    rw [Nat.mod_eq_of_lt (Nat.sub_lt hpos (Nat.pos_of_ne_zero h2'))] at hidx
    omega
  · simp only [h2', tsub_zero, Nat.mod_self] at hidx
    rw [Nat.mod_eq_of_lt (Nat.sub_lt hpos (Nat.pos_of_ne_zero h1))] at hidx
    omega
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt hpos (Nat.pos_of_ne_zero h1)),
      Nat.mod_eq_of_lt (Nat.sub_lt hpos (Nat.pos_of_ne_zero h2'))] at hidx
    omega

private theorem bipartiteCoxeterElement_neg_monotonicity {i : b.support} (hi : c i = true)
    {m m' : ℕ} (hm : m ≤ m')
    (hm' : m' < orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))
    (hneg : ¬ b.IsPos (P.weylGroupToPerm
      ((weylCoxeterSystem P b).bipartiteCoxeterElement c ^ m) (i : ι))) :
    ¬ b.IsPos (P.weylGroupToPerm
      ((weylCoxeterSystem P b).bipartiteCoxeterElement c ^ m') (i : ι)) := by
  let := P.indexNeg
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  have hinv : -P.weylGroupToPerm u⁻¹ (i : ι) ∈ inversions P b u := by
    refine (mem_inversions P b _ _).mpr ⟨?_, ?_⟩
    · rw [Base.IsPos.neg_iff_not]
      exact isNeg_weylGroupToPerm_bipartiteCoxeterElement_inv_of_true P b c hi
    · rw [weylGroupToPerm_neg, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Equiv.Perm.one_apply, Base.IsPos.neg_iff_not, not_not]
      exact b.isPos_of_mem_support i.property
  have hshift (t : ℕ) :
      P.weylGroupToPerm (u ^ (t + 1)) (-P.weylGroupToPerm u⁻¹ (i : ι)) =
        -P.weylGroupToPerm (u ^ t) (i : ι) := by
    rw [weylGroupToPerm_neg, ← Equiv.Perm.mul_apply, ← map_mul, pow_succ, mul_assoc, mul_inv_cancel,
      mul_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simpa using hneg
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hnotmem := bipartiteCoxeterElement_notMem_inversions_pow P b c hinv (Nat.succ_pos (m + k))
      (by omega)
    rw [mem_inversions, hshift, Base.IsPos.neg_iff_not] at hnotmem
    intro hnext
    refine hnotmem ⟨hprev, ?_⟩
    rw [weylGroupToPerm_neg, ← Equiv.Perm.mul_apply, ← map_mul, ← pow_succ',
      Base.IsPos.neg_iff_not, not_not]
    simpa only [← add_assoc] using hnext

/-- For any simple root `i` of colour `true` and `2 * m < orderOf u`, `u ^ m • αᵢ` is a positive
root. -/
theorem isPos_weylGroupToPerm_bipartiteCoxeterElement_pow {i : b.support} (hi : c i = true)
    {m : ℕ} (hm : 2 * m < orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    b.IsPos
      (P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c ^ m) (i : ι)) := by
  let := P.indexNeg
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wT := (weylCoxeterSystem P b).colorClassProd c true
  by_cases hm0 : m = 0
  · subst hm0; simpa using b.isPos_of_mem_support i.property
  by_contra hneg
  have hhmlt : orderOf u - m < orderOf u := by omega
  have hneg2 : ¬ b.IsPos (P.weylGroupToPerm (u ^ (orderOf u - m)) (i : ι)) :=
    bipartiteCoxeterElement_neg_monotonicity P b c hi (by omega) hhmlt hneg
  have hconj : wT * u ^ m = u ^ (orderOf u - m) * wT := by
    have hs := (weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c true
    rw [(hs.pow_right m).eq]
    congr 1
    rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, add_comm m, Nat.sub_add_cancel (by omega),
      pow_orderOf_eq_one]
  have hwTneg : P.weylGroupToPerm wT (P.weylGroupToPerm (u ^ m) (i : ι)) =
      -P.weylGroupToPerm (u ^ (orderOf u - m)) (i : ι) := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, hconj, map_mul, Equiv.Perm.mul_apply,
      weylGroupToPerm_colorClassProd_self P b c true hi, weylGroupToPerm_neg]
  have hwTpos : b.IsPos (P.weylGroupToPerm wT (P.weylGroupToPerm (u ^ m) (i : ι))) := by
    rwa [hwTneg, Base.IsPos.neg_iff_not]
  have hwTinv : -P.weylGroupToPerm (u ^ m) (i : ι) ∈ inversions P b wT := by
    refine (mem_inversions P b _ _).mpr ⟨(Base.IsPos.neg_iff_not b _).mpr hneg, ?_⟩
    rwa [weylGroupToPerm_neg, Base.IsPos.neg_iff_not, not_not]
  rw [inversions_colorClassProd] at hwTinv
  obtain ⟨i', hi', hi'eq⟩ := hwTinv
  have heq : P.weylGroupToPerm (u ^ m) (i : ι) =
      P.weylGroupToPerm (u ^ (orderOf u - m)) (i : ι) := by
    have h1 : P.weylGroupToPerm (u ^ m) (i : ι) = -(i' : ι) := by rw [hi'eq, neg_neg]
    rw [h1, weylGroupToPerm_neg, weylGroupToPerm_colorClassProd_self P b c true hi', neg_neg]
      at hwTneg
    rw [h1, hwTneg, neg_neg]
  have hmlt : m < orderOf u := by omega
  have hmid := bipartiteCoxeterElement_pow_injOn P b c (i : ι) hmlt hhmlt heq
  dsimp only [u] at hm hhmlt hmid
  omega

private theorem isNeg_bipartiteCoxeterElement_pow_half_of_even
    (heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)))
    (c' : (coxeterMatrixOfBase P b).graph.Coloring Bool) {s : b.support} (hc' : c' s = true)
    (hord' : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c') =
      orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    ¬ b.IsPos (P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c' ^
      (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) / 2)) (s : ι)) := by
  let := P.indexNeg
  set k := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) / 2
  have hk2 : 2 * k = orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) := by
    obtain ⟨m, hm⟩ := heven
    omega
  have h2 := (bipartiteCoxeterElement_card_inversions P b c).1
  have hkpos : 0 < k := by omega
  have hsconj : (weylCoxeterSystem P b).colorClassProd c' true *
      (weylCoxeterSystem P b).bipartiteCoxeterElement c' ^ k =
      (weylCoxeterSystem P b).bipartiteCoxeterElement c' ^ k *
        (weylCoxeterSystem P b).colorClassProd c' true := by
    have hs := (weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c' true
    rw [(hs.pow_right k).eq]
    congr 1
    rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, ← two_mul, hk2, ← hord', pow_orderOf_eq_one]
  have hneg : P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c' true)
      (P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c' ^ k) (s : ι)) =
      -P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c' ^ k) (s : ι) := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, hsconj, map_mul, Equiv.Perm.mul_apply,
      weylGroupToPerm_colorClassProd_self P b c' true hc', weylGroupToPerm_neg]
  rcases mem_or_neg_mem_of_weylGroupToPerm_colorClassProd_eq_neg P b c' true hneg with
    ⟨s', hs', hs'eq⟩ | ⟨s', -, hs'eq⟩
  · exfalso
    have hprev := isPos_weylGroupToPerm_bipartiteCoxeterElement_pow P b c' hc' (m := k - 1)
      (by rw [hord']; omega)
    have hpow : (weylCoxeterSystem P b).bipartiteCoxeterElement c' ^ (k - 1) =
        ((weylCoxeterSystem P b).bipartiteCoxeterElement c')⁻¹ *
          (weylCoxeterSystem P b).bipartiteCoxeterElement c' ^ k :=
      eq_inv_mul_iff_mul_eq.mpr (by rw [← pow_succ', Nat.sub_add_cancel hkpos])
    rw [hpow, map_mul, Equiv.Perm.mul_apply, ← hs'eq] at hprev
    exact isNeg_weylGroupToPerm_bipartiteCoxeterElement_inv_of_true P b c' hs' hprev
  · rw [← hs'eq, Base.IsPos.neg_iff_not, not_not]
    exact b.isPos_of_mem_support s'.property

/-- **Bourbaki's bipartite formula for the longest element when `h` is even**:
`w₀ = (w_T * w_F) ^ (h / 2)`. -/
theorem longestElement_eq_bipartiteCoxeterElement_pow
    (heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))) :
    longestElement P b =
      (weylCoxeterSystem P b).bipartiteCoxeterElement c ^
        (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) / 2) := by
  classical
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set k := orderOf u / 2
  have hk2 : 2 * k = orderOf u := by obtain ⟨m, hm⟩ := heven; omega
  symm
  refine eq_longestElement_of_inversions_eq_posRoots
    (inversions_eq_posRoots_of_support_subset fun i hi ↦ ?_)
  refine (mem_inversions P b _ _).mpr ⟨b.isPos_of_mem_support hi, ?_⟩
  cases hc : c ⟨i, hi⟩
  · let c' := (coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c
    have hu' : (weylCoxeterSystem P b).bipartiteCoxeterElement c' = u⁻¹ :=
      (weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot c
    have hord' : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c') = orderOf u :=
      (weylCoxeterSystem P b).orderOf_bipartiteCoxeterElement_recolorOfEquiv_boolNot c
    have hpow' : (weylCoxeterSystem P b).bipartiteCoxeterElement c' ^ k = u ^ k := by
      rw [hu', inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, ← two_mul, hk2, pow_orderOf_eq_one]
    have hs' := isNeg_bipartiteCoxeterElement_pow_half_of_even P b c heven c'
      (s := ⟨i, hi⟩) (by simp [c', hc]) hord'
    rwa [← show k = orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) / 2 from rfl,
      hpow'] at hs'
  · exact isNeg_bipartiteCoxeterElement_pow_half_of_even P b c heven c hc rfl

/-- If the bipartite Coxeter order is `2 * q`, its `q`-th power is the longest element. -/
theorem longestElement_eq_bipartiteCoxeterElement_pow_of_orderOf_eq {q : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q) :
    longestElement P b = (weylCoxeterSystem P b).bipartiteCoxeterElement c ^ q := by
  have heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :=
    ⟨q, by omega⟩
  rw [longestElement_eq_bipartiteCoxeterElement_pow P b c heven, hq,
    Nat.mul_div_right _ (by decide)]

/-- **Bourbaki's bipartite formula for the longest element when `h` is odd**:
`w₀ = (w_T * w_F) ^ (h / 2) * w_T`. -/
theorem longestElement_eq_bipartiteCoxeterElement_pow_mul_colorClassProd
    (hodd : Odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))) :
    longestElement P b =
      (weylCoxeterSystem P b).bipartiteCoxeterElement c ^
        (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) / 2) *
        (weylCoxeterSystem P b).colorClassProd c true := by
  let := P.indexNeg
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wT := (weylCoxeterSystem P b).colorClassProd c true
  set wF := (weylCoxeterSystem P b).colorClassProd c false
  set k := orderOf u / 2
  have hk2 : 2 * k + 1 = orderOf u := by obtain ⟨m, hm⟩ := hodd; omega
  have haltern : u ^ k * wT = u⁻¹ ^ k * wF := by
    have hu1 : u ^ k * u ^ k * u = 1 := by
      rw [← pow_add, ← two_mul, ← pow_succ, hk2, pow_orderOf_eq_one]
    have hs := (weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c true
    have hconj := hs.eq
    calc
      u ^ k * wT = u⁻¹ ^ k * (u ^ k * u ^ k * wT) := by
        rw [← mul_assoc, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
      _ = u⁻¹ ^ k * (u⁻¹ * wT) := by
        have h : u ^ k * u ^ k = u⁻¹ := by rw [eq_inv_iff_mul_eq_one]; exact hu1
        rw [h]
      _ = u⁻¹ ^ k * wF := by
        dsimp only [u, wT, wF]
        rw [← hconj, CoxeterSystem.colorClassProd_true_mul_bipartiteCoxeterElement]
  symm
  refine eq_longestElement_of_inversions_eq_posRoots
    (inversions_eq_posRoots_of_support_subset fun i hi ↦ ?_)
  refine (mem_inversions P b _ _).mpr ⟨b.isPos_of_mem_support hi, ?_⟩
  have hlt : 2 * k < orderOf u := by omega
  cases hc : c ⟨i, hi⟩
  · rw [haltern]
    let c' := (coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c
    have hu' : (weylCoxeterSystem P b).bipartiteCoxeterElement c' = u⁻¹ :=
      (weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot c
    have hwF' : (weylCoxeterSystem P b).colorClassProd c' true = wF :=
      (weylCoxeterSystem P b).colorClassProd_recolorOfEquiv_boolNot c true
    have hc' : c' ⟨i, hi⟩ = true := by simp [c', hc]
    rw [← hu', ← hwF', map_mul, Equiv.Perm.mul_apply,
      weylGroupToPerm_colorClassProd_self P b c' true hc', weylGroupToPerm_neg,
      Base.IsPos.neg_iff_not, not_not]
    exact isPos_weylGroupToPerm_bipartiteCoxeterElement_pow P b c' hc'
      (by simpa only [hu', orderOf_inv] using hlt)
  · rw [map_mul, Equiv.Perm.mul_apply, weylGroupToPerm_colorClassProd_self P b c true hc,
      weylGroupToPerm_neg, Base.IsPos.neg_iff_not, not_not]
    exact isPos_weylGroupToPerm_bipartiteCoxeterElement_pow P b c hc hlt

/-- The colour-swapped odd-`h` formula: `w₀ = (w_T * w_F)⁻¹ ^ (h / 2) * w_F`. -/
theorem longestElement_eq_bipartiteCoxeterElement_inv_pow_mul_colorClassProd
    (hodd : Odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))) :
    longestElement P b =
      ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^
        (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) / 2) *
        (weylCoxeterSystem P b).colorClassProd c false := by
  let c' := (coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c
  have hu' : (weylCoxeterSystem P b).bipartiteCoxeterElement c' =
      ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ :=
    (weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot c
  have hwF' : (weylCoxeterSystem P b).colorClassProd c' true =
      (weylCoxeterSystem P b).colorClassProd c false :=
    (weylCoxeterSystem P b).colorClassProd_recolorOfEquiv_boolNot c true
  have hord' : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c') =
      orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) :=
    (weylCoxeterSystem P b).orderOf_bipartiteCoxeterElement_recolorOfEquiv_boolNot c
  rw [← hu', ← hwF', ← hord']
  exact longestElement_eq_bipartiteCoxeterElement_pow_mul_colorClassProd P b c'
    (hord'.symm ▸ hodd)

/-- Conjugating a colour-class product by `w₀` fixes it when `h` is even. -/
theorem longestElement_mul_colorClassProd_mul_longestElement_of_even
    (heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))) (x : Bool) :
    longestElement P b * (weylCoxeterSystem P b).colorClassProd c x * longestElement P b =
      (weylCoxeterSystem P b).colorClassProd c x := by
  have hs := (weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c x
  rw [longestElement_eq_bipartiteCoxeterElement_pow P b c heven, mul_assoc,
    (hs.pow_right _).eq, ← mul_assoc,
    inv_pow, mul_inv_cancel, one_mul]

/-- Conjugating a colour-class product by `w₀` swaps the two colour classes when `h` is odd. -/
theorem longestElement_mul_colorClassProd_mul_longestElement_of_odd
    (hodd : Odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))) (x : Bool) :
    longestElement P b * (weylCoxeterSystem P b).colorClassProd c x * longestElement P b =
      (weylCoxeterSystem P b).colorClassProd c !x := by
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set k := orderOf u / 2
  have hk2 : 2 * k + 1 = orderOf u := by obtain ⟨m, hm⟩ := hodd; omega
  have hu2k : u ^ (2 * k) = u⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, hk2, pow_orderOf_eq_one]
  cases x
  · rw [longestElement_eq_bipartiteCoxeterElement_inv_pow_mul_colorClassProd P b c hodd]
    -- Fold the order and power into `k` and `u` to rewrite the two factors together.
    change (u⁻¹ ^ k * (weylCoxeterSystem P b).colorClassProd c false) *
      (weylCoxeterSystem P b).colorClassProd c false *
      (u⁻¹ ^ k * (weylCoxeterSystem P b).colorClassProd c false) =
      (weylCoxeterSystem P b).colorClassProd c !false
    rw [mul_assoc (u⁻¹ ^ k), CoxeterSystem.colorClassProd_mul_self, mul_one, ← mul_assoc,
      ← pow_add, ← two_mul, inv_pow, hu2k, inv_inv]
    dsimp only [u]
    rw [CoxeterSystem.bipartiteCoxeterElement_def, mul_assoc,
      CoxeterSystem.colorClassProd_mul_self, mul_one, Bool.not_false]
  · rw [longestElement_eq_bipartiteCoxeterElement_pow_mul_colorClassProd P b c hodd]
    have hs := (weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c true
    have hconj := hs.eq
    -- Fold the same abbreviations for the other colour class.
    change (u ^ k * (weylCoxeterSystem P b).colorClassProd c true) *
      (weylCoxeterSystem P b).colorClassProd c true *
      (u ^ k * (weylCoxeterSystem P b).colorClassProd c true) =
      (weylCoxeterSystem P b).colorClassProd c !true
    rw [mul_assoc (u ^ k), CoxeterSystem.colorClassProd_mul_self, mul_one, ← mul_assoc,
      ← pow_add, ← two_mul, hu2k, Bool.not_true, ← hconj, CoxeterSystem.bipartiteCoxeterElement_def,
      ← mul_assoc, CoxeterSystem.colorClassProd_mul_self, one_mul]

omit [P.IsRootSystem] [P.IsIrreducible] in
/-- Conjugating `colorClassProd c x` by `w₀` reverses colour-class membership along
`oppositionPerm`. -/
private theorem color_oppositionPerm_eq_of_conj (x y : Bool)
    (hconj : longestElement P b * (weylCoxeterSystem P b).colorClassProd c x * longestElement P b =
      (weylCoxeterSystem P b).colorClassProd c y)
    {i : b.support} (hi : c i = x) : c (oppositionPerm P b i) = y := by
  let := P.indexNeg
  have hmem : (oppositionPerm P b i : ι) ∈
      inversions P b ((weylCoxeterSystem P b).colorClassProd c y) := by
    refine (mem_inversions P b _ _).mpr ⟨b.isPos_of_mem_support (oppositionPerm P b i).property, ?_⟩
    rw [← hconj]
    have hw0 : longestElement P b • P.root (oppositionPerm P b i : ι) = -P.root (i : ι) := by
      rw [longestElement_smul_root_support, oppositionPerm_oppositionPerm]
    have hact : P.root (P.weylGroupToPerm (longestElement P b *
        (weylCoxeterSystem P b).colorClassProd c x * longestElement P b)
        (oppositionPerm P b i : ι)) = P.root (-(oppositionPerm P b i : ι)) := by
      rw [← P.weylGroup_apply_root, mul_assoc, mul_smul, mul_smul, hw0, smul_neg,
        colorClassProd_smul_root_of_color_eq P b c x hi, neg_neg,
        longestElement_smul_root_support, root_neg_index]
    rw [P.root.injective hact, Base.IsPos.neg_iff_not, not_not]
    exact b.isPos_of_mem_support (oppositionPerm P b i).property
  rw [inversions_colorClassProd] at hmem
  obtain ⟨j, hj, hjeq⟩ := hmem
  exact (Subtype.ext hjeq) ▸ hj

/-- When `h` is even, the opposition involution preserves the two-colouring of the Dynkin
diagram. -/
theorem color_oppositionPerm_of_even
    (heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)))
    (i : b.support) : c (oppositionPerm P b i) = c i :=
  color_oppositionPerm_eq_of_conj P b c (c i) (c i)
    (longestElement_mul_colorClassProd_mul_longestElement_of_even P b c heven (c i)) rfl

/-- When `h` is odd, the opposition involution reverses both colours of the Dynkin diagram. -/
theorem color_oppositionPerm_of_odd
    (hodd : Odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)))
    (i : b.support) : c (oppositionPerm P b i) = !c i :=
  color_oppositionPerm_eq_of_conj P b c (c i) (!c i)
    (longestElement_mul_colorClassProd_mul_longestElement_of_odd P b c hodd (c i)) rfl

/-- Moving a colour-class product across the longest element changes its colour according
to the parity of the bipartite Coxeter order. -/
theorem longestElement_mul_colorClassProd (x : Bool) :
    longestElement P b * (weylCoxeterSystem P b).colorClassProd c x =
      (weylCoxeterSystem P b).colorClassProd c
        (altBool x (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))) *
        longestElement P b := by
  rw [← mul_inv_eq_iff_eq_mul, longestElement_inv]
  rcases Nat.even_or_odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) with h | h
  · rw [(altBool_eq_iff_even _ _).mpr h,
      longestElement_mul_colorClassProd_mul_longestElement_of_even P b c h]
  · have hnot : altBool x (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) = !x :=
      Bool.eq_not_iff.mpr (fun he ↦ (Nat.not_even_iff_odd.mpr h) ((altBool_eq_iff_even _ _).mp he))
    rw [hnot, longestElement_mul_colorClassProd_mul_longestElement_of_odd P b c h]

/-- The colour of `oppositionPerm P b i` equals the `h`-th alternating colour starting from
`c i`. -/
theorem color_oppositionPerm_eq_altBool (i : b.support) :
    c (oppositionPerm P b i) =
      altBool (c i) (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) := by
  rcases Nat.even_or_odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) with h | h
  · rw [color_oppositionPerm_of_even P b c h, (altBool_eq_iff_even _ _).mpr h]
  · have hne : altBool (c i) (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) ≠ c i :=
      by rw [ne_eq, altBool_eq_iff_even]; exact Nat.not_even_iff_odd.mpr h
    rw [color_oppositionPerm_of_odd P b c h]; exact (Bool.eq_not_iff.mpr hne).symm

end IrreducibleLongest

end RootPairing
