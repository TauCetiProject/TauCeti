/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Embedding
public import TauCeti.Algebra.TypeAHeckeAlgebra.BaseChange

/-!
# Jucys–Murphy elements in the finite Hecke tower

The elements `jucysMurphy q i` and `additiveJucysMurphy q i`, for `i : Fin n`, live in the
finite presentation on `n` strands. They are the preimages of the corresponding infinite
Jucys–Murphy elements under the proved stage isomorphism. Their recursion, pairwise
commutation and compatibility with adding a last strand are consequently independent of any
choice of reduced words or basis.

With `Q = q²`, the additive elements satisfy `J_i = 1 + (Q - 1) L_i`. They are defined even
at `Q = 1`, without dividing by `Q - 1`. The last element centralizes the preceding stage;
these are the commuting elements used to distinguish successive branches of finite Hecke
modules. Self-adjointness for the real-parameter involution is proved in
`TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Star`.

Writing `TauCeti.TypeAHeckeAlgebra.ascendingWord q n b m` and
`TauCeti.TypeAHeckeAlgebra.descendingWord q n b m` for the words `T_b ⋯ T_(b+m-1)` and
`T_(b+m-1) ⋯ T_b`, the recursion iterates to
`J_(b+m) = T_(b+m-1) ⋯ T_b J_b T_b ⋯ T_(b+m-1)`
(`TauCeti.TypeAHeckeAlgebra.jucysMurphy_add_eq_descendingWord_mul_mul_ascendingWord`).

## References

* G. E. Murphy, *On the representation theory of the symmetric groups and associated Hecke
  algebras*, J. Algebra 152 (1992), 492–513.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999).
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

variable (q) in
/-- The normalized Jucys–Murphy element attached to strand `i`, counted from zero, in the
finite Hecke algebra. Its image in the infinite algebra is `J_i`. -/
noncomputable def jucysMurphy (i : Fin n) : TypeAHeckeAlgebra R q n :=
  (stageEquiv R q n).symm ⟨InfiniteTypeAHeckeAlgebra.jucysMurphy q i,
    InfiniteTypeAHeckeAlgebra.stage_mono (Nat.succ_le_of_lt i.isLt)
      (InfiniteTypeAHeckeAlgebra.jucysMurphy_mem_stage i)⟩

variable (q) in
/-- The additive Jucys–Murphy element attached to strand `i`, counted from zero. Unlike the
expression `(J_i - 1) / (q² - 1)`, this definition is valid also at `q² = 1`. -/
noncomputable def additiveJucysMurphy (i : Fin n) : TypeAHeckeAlgebra R q n :=
  (stageEquiv R q n).symm ⟨InfiniteTypeAHeckeAlgebra.additiveJucysMurphy q i,
    InfiniteTypeAHeckeAlgebra.stage_mono (Nat.succ_le_of_lt i.isLt)
      (InfiniteTypeAHeckeAlgebra.additiveJucysMurphy_mem_stage i)⟩

/-- Transporting the additive Jucys–Murphy element to an equal strand count casts its index. -/
theorem cast_additiveJucysMurphy {m : ℕ} (h : m = n) (i : Fin m) :
    (AlgEquiv.cast h : TypeAHeckeAlgebra R q m ≃ₐ[R] TypeAHeckeAlgebra R q n)
      (additiveJucysMurphy q i) = additiveJucysMurphy q (Fin.cast h i) := by
  subst n
  rfl

/-- The embedding in the infinite algebra preserves the normalized Jucys–Murphy elements. -/
@[simp]
theorem toInfinite_jucysMurphy (i : Fin n) :
    toInfinite R q n (jucysMurphy q i) = InfiniteTypeAHeckeAlgebra.jucysMurphy q i := by
  simp [jucysMurphy]

/-- The embedding in the infinite algebra preserves the additive Jucys–Murphy elements. -/
@[simp]
theorem toInfinite_additiveJucysMurphy (i : Fin n) :
    toInfinite R q n (additiveJucysMurphy q i) =
      InfiniteTypeAHeckeAlgebra.additiveJucysMurphy q i := by
  simp [additiveJucysMurphy]

/-- The normalized Jucys–Murphy element of the first strand is `1`. -/
@[simp]
theorem jucysMurphy_zero [NeZero n] : jucysMurphy q (0 : Fin n) = 1 := by
  apply toInfinite_injective R q n
  simp

/-- The additive Jucys–Murphy element of the first strand is `0`. -/
@[simp]
theorem additiveJucysMurphy_zero [NeZero n] : additiveJucysMurphy q (0 : Fin n) = 0 := by
  apply toInfinite_injective R q n
  simp

/-- The finite normalized recursion `J_(k+1) = T_k J_k T_k`. -/
theorem jucysMurphy_succ (k : ℕ) (hk : k + 1 < n) :
    jucysMurphy q ⟨k + 1, hk⟩ =
      T q ⟨k, by omega⟩ * jucysMurphy q ⟨k, by omega⟩ * T q ⟨k, by omega⟩ := by
  apply toInfinite_injective R q n
  simp only [map_mul, toInfinite_jucysMurphy, toInfinite_T,
    InfiniteTypeAHeckeAlgebra.jucysMurphy_succ]

/-! ### Conjugating by products of generators

The Jucys–Murphy element of strand `b + m` is the conjugate of that of strand `b` by the
ascending and descending words in the generators `T_b`, …, `T_(b+m-1)`. To write these words
without carrying bounds, the generators are indexed by natural numbers through
`TauCeti.TypeAHeckeAlgebra.natT`. -/

section Words

variable (q n) in
/-- The generator `T_i` indexed by a natural number: `T q ⟨i, h⟩` for `i < n - 1`, and `1`
otherwise. -/
noncomputable def natT (i : ℕ) : TypeAHeckeAlgebra R q n :=
  if h : i < n - 1 then T q ⟨i, h⟩ else 1

/-- Below `n - 1`, `natT q n i` is the generator `T_i`. -/
theorem natT_of_lt {i : ℕ} (h : i < n - 1) : natT q n i = T (R := R) q ⟨i, h⟩ := by
  simp [natT, h]

/-- From `n - 1` on, `natT q n i` is `1`. -/
theorem natT_of_le {i : ℕ} (h : n - 1 ≤ i) : natT (R := R) q n i = 1 := by
  simp [natT, Nat.not_lt.mpr h]

/-- At the index of a generator, `natT` is that generator. -/
@[simp]
theorem natT_val (i : Fin (n - 1)) : natT q n i = T (R := R) q i :=
  natT_of_lt i.isLt

/-- The quadratic relation for the generators indexed by natural numbers. -/
theorem natT_mul_self {i : ℕ} (h : i < n - 1) :
    natT (R := R) q n i * natT q n i = ((q : R) - ↑q⁻¹) • natT q n i + 1 := by
  simp only [natT_of_lt h, T_mul_self]

/-- The braid relation for the generators indexed by natural numbers. -/
theorem natT_braid {i : ℕ} (h : i + 1 < n - 1) :
    natT (R := R) q n i * natT q n (i + 1) * natT q n i =
      natT q n (i + 1) * natT q n i * natT q n (i + 1) := by
  rw [natT_of_lt (by omega : i < n - 1), natT_of_lt h]
  exact T_braid (Or.inl rfl)

/-- Generators indexed by natural numbers at distance at least two commute. -/
theorem commute_natT {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Commute (natT (R := R) q n i) (natT q n j) := by
  unfold natT
  split_ifs with hi hj
  · exact commute_T h
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

variable (q n) in
/-- The ascending word `T_b T_(b+1) ⋯ T_(b+m-1)`. -/
noncomputable def ascendingWord (b : ℕ) : ℕ → TypeAHeckeAlgebra R q n
  | 0 => 1
  | m + 1 => natT q n b * ascendingWord (b + 1) m

variable (q n) in
/-- The descending word `T_(b+m-1) ⋯ T_(b+1) T_b`. -/
noncomputable def descendingWord (b : ℕ) : ℕ → TypeAHeckeAlgebra R q n
  | 0 => 1
  | m + 1 => natT q n (b + m) * descendingWord b m

/-- The empty ascending word is `1`. -/
@[simp]
theorem ascendingWord_zero (b : ℕ) : ascendingWord (R := R) q n b 0 = 1 := by
  rw [ascendingWord]

/-- The ascending word starting at `T_b` is `T_b` times the ascending word starting at
`T_(b+1)`. -/
theorem ascendingWord_succ' (b m : ℕ) :
    ascendingWord (R := R) q n b (m + 1) = natT q n b * ascendingWord q n (b + 1) m := by
  rw [ascendingWord]

/-- The ascending word ending at `T_(b+m)` is the one ending at `T_(b+m-1)` times `T_(b+m)`. -/
theorem ascendingWord_succ (b m : ℕ) :
    ascendingWord (R := R) q n b (m + 1) = ascendingWord q n b m * natT q n (b + m) := by
  induction m generalizing b with
  | zero => simp [ascendingWord_succ']
  | succ m ih =>
    rw [ascendingWord_succ', ih (b + 1), ascendingWord_succ', mul_assoc,
      show b + 1 + m = b + (m + 1) by omega]

/-- The empty descending word is `1`. -/
@[simp]
theorem descendingWord_zero (b : ℕ) : descendingWord (R := R) q n b 0 = 1 := by
  rw [descendingWord]

/-- The descending word starting at `T_(b+m)` is `T_(b+m)` times the one starting at
`T_(b+m-1)`. -/
theorem descendingWord_succ (b m : ℕ) :
    descendingWord (R := R) q n b (m + 1) = natT q n (b + m) * descendingWord q n b m := by
  rw [descendingWord]

/-- A generator commutes with an ascending word whose generators are at distance at least two
from it. -/
theorem commute_natT_ascendingWord {l b : ℕ} (m : ℕ) (h : l + 2 ≤ b ∨ b + m + 1 ≤ l) :
    Commute (natT (R := R) q n l) (ascendingWord q n b m) := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [ascendingWord_succ']
    exact (commute_natT (by omega)).mul_right (ih (by omega))

/-- Moving a generator through an ascending word lowers its index by one. -/
theorem natT_mul_ascendingWord {l b : ℕ} (m : ℕ) (hl₁ : b + 1 ≤ l) (hl₂ : l + 1 ≤ b + m)
    (hn : l < n - 1) :
    natT (R := R) q n l * ascendingWord q n b m = ascendingWord q n b m * natT q n (l - 1) := by
  induction m generalizing b with
  | zero => omega
  | succ m ih =>
    rw [ascendingWord_succ']
    rcases Nat.lt_or_ge l (b + 2) with hlb | hlb
    · obtain rfl : l = b + 1 := by omega
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [ascendingWord_succ', Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc, ← natT_braid hn,
        mul_assoc, (commute_natT_ascendingWord (b := b + 1 + 1) m (Or.inl (by omega))).eq]
      simp only [mul_assoc]
    · rw [← mul_assoc, (commute_natT (by omega)).eq, mul_assoc, ih (by omega) (by omega),
        mul_assoc]

/-- The Jucys–Murphy element `J_(b+m)` is the conjugate of `J_b` by the descending and
ascending words in the generators between the strands `b` and `b + m`. -/
theorem jucysMurphy_add_eq_descendingWord_mul_mul_ascendingWord {b m : ℕ} (hbm : b + m < n) :
    jucysMurphy q ⟨b + m, hbm⟩ =
      descendingWord q n b m * jucysMurphy q ⟨b, by omega⟩ * ascendingWord (R := R) q n b m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := jucysMurphy_succ (q := q) (b + m) hbm
    rw [ih (by omega)] at h
    rw [show (⟨b + (m + 1), hbm⟩ : Fin n) = ⟨b + m + 1, hbm⟩ from rfl, h, descendingWord_succ,
      ascendingWord_succ, ← natT_of_lt (by omega : b + m < n - 1)]
    simp only [mul_assoc]

end Words

/-- Coefficient change preserves the normalized Jucys–Murphy elements, including at
singular parameters. -/
@[simp]
theorem map_jucysMurphy {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ}
    (h : algebraMap R S q = q') (i : Fin n) :
    map n h (jucysMurphy q i) = jucysMurphy q' i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    let : NeZero n := ⟨by omega⟩
    simp
  | succ i ih => simp only [jucysMurphy_succ i hi, map_mul, map_T, ih]

/-- Every finite normalized Jucys–Murphy element is a unit. -/
theorem isUnit_jucysMurphy (i : Fin n) : IsUnit (jucysMurphy q i) := by
  have hunit : ∀ k (hk : k < n), IsUnit (jucysMurphy q ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      let : NeZero n := ⟨by omega⟩
      simp
    | succ k ih =>
      intro hk
      rw [jucysMurphy_succ k hk]
      exact ((isUnit_T _).mul (ih (by omega))).mul (isUnit_T _)
  exact hunit i i.isLt

/-- The finite additive recursion, with no denominator `q² - 1`. -/
theorem additiveJucysMurphy_succ (k : ℕ) (hk : k + 1 < n) :
    additiveJucysMurphy q ⟨k + 1, hk⟩ =
      T q ⟨k, by omega⟩ * additiveJucysMurphy q ⟨k, by omega⟩ * T q ⟨k, by omega⟩ +
        (↑q⁻¹ : R) • T q ⟨k, by omega⟩ := by
  apply toInfinite_injective R q n
  simp only [map_add, map_mul, map_smul, toInfinite_additiveJucysMurphy, toInfinite_T,
    InfiniteTypeAHeckeAlgebra.additiveJucysMurphy_succ]

/-- The finite additive recursion in the normalization `g_k = q • T k`, `Q = q²`. -/
theorem additiveJucysMurphy_succ_eq_smul (k : ℕ) (hk : k + 1 < n) :
    additiveJucysMurphy q ⟨k + 1, hk⟩ =
      ((↑q⁻¹ : R) ^ 2) •
        (((q : R) • T q ⟨k, by omega⟩) * additiveJucysMurphy q ⟨k, by omega⟩ *
          ((q : R) • T q ⟨k, by omega⟩) + (q : R) • T q ⟨k, by omega⟩) := by
  apply toInfinite_injective R q n
  simpa only [map_smul, map_add, map_mul, toInfinite_additiveJucysMurphy, toInfinite_T,
    smul_add] using InfiniteTypeAHeckeAlgebra.additiveJucysMurphy_succ_eq_smul k

/-- The normalized and additive finite elements satisfy `J_i = 1 + (q² - 1) L_i`. -/
theorem jucysMurphy_eq_one_add_smul_additiveJucysMurphy (i : Fin n) :
    jucysMurphy q i = 1 + ((q : R) ^ 2 - 1) • additiveJucysMurphy q i := by
  apply toInfinite_injective R q n
  simpa only [map_add, map_one, map_smul, toInfinite_jucysMurphy,
    toInfinite_additiveJucysMurphy] using
    InfiniteTypeAHeckeAlgebra.jucysMurphy_eq_one_add_smul_additiveJucysMurphy i.val

/-- At `q² = 1` the normalized elements collapse to `1`, while the additive family remains
defined without division. -/
@[simp]
theorem jucysMurphy_eq_one_of_sq_eq_one (h : (q : R) ^ 2 = 1) (i : Fin n) :
    jucysMurphy q i = 1 := by
  rw [jucysMurphy_eq_one_add_smul_additiveJucysMurphy, h, sub_self, zero_smul, add_zero]

/-- Adding a last strand preserves the normalized Jucys–Murphy elements. -/
@[simp]
theorem strandIncl_jucysMurphy (i : Fin n) :
    strandIncl R q n (jucysMurphy q i) = jucysMurphy q i.castSucc := by
  apply toInfinite_injective R q (n + 1)
  simp

/-- Adding a last strand preserves the additive Jucys–Murphy elements. -/
@[simp]
theorem strandIncl_additiveJucysMurphy (i : Fin n) :
    strandIncl R q n (additiveJucysMurphy q i) = additiveJucysMurphy q i.castSucc := by
  apply toInfinite_injective R q (n + 1)
  simp

/-- The finite normalized Jucys–Murphy elements commute pairwise. -/
theorem commute_jucysMurphy (i j : Fin n) :
    Commute (jucysMurphy q i) (jucysMurphy q j) := by
  rw [commute_iff_eq]
  apply toInfinite_injective R q n
  simpa only [map_mul, toInfinite_jucysMurphy] using
    (InfiniteTypeAHeckeAlgebra.commute_jucysMurphy (q := q) i j).eq

/-- The finite additive Jucys–Murphy elements commute pairwise. -/
theorem commute_additiveJucysMurphy (i j : Fin n) :
    Commute (additiveJucysMurphy q i) (additiveJucysMurphy q j) := by
  rw [commute_iff_eq]
  apply toInfinite_injective R q n
  simpa only [map_mul, toInfinite_additiveJucysMurphy] using
    (InfiniteTypeAHeckeAlgebra.commute_additiveJucysMurphy (q := q) i j).eq

/-- The last additive Jucys–Murphy element centralizes the preceding finite stage. -/
theorem commute_additiveJucysMurphy_last_strandIncl (x : TypeAHeckeAlgebra R q n) :
    Commute (additiveJucysMurphy q (Fin.last n)) (strandIncl R q n x) := by
  rw [commute_iff_eq]
  apply toInfinite_injective R q (n + 1)
  have hx : toInfinite R q n x ∈ InfiniteTypeAHeckeAlgebra.stage R q n := by
    rw [← range_toInfinite]
    exact ⟨x, rfl⟩
  simpa only [map_mul, toInfinite_additiveJucysMurphy, toInfinite_strandIncl, Fin.val_last] using
    (InfiniteTypeAHeckeAlgebra.commute_additiveJucysMurphy_of_mem_stage hx).eq

/-- The last normalized Jucys–Murphy element centralizes the preceding finite stage. -/
theorem commute_jucysMurphy_last_strandIncl (x : TypeAHeckeAlgebra R q n) :
    Commute (jucysMurphy q (Fin.last n)) (strandIncl R q n x) := by
  rw [jucysMurphy_eq_one_add_smul_additiveJucysMurphy]
  exact (Commute.one_left _).add_left
    ((commute_additiveJucysMurphy_last_strandIncl x).smul_left _)

/-- A simple generator commutes with an additive element unless it crosses its strand. -/
theorem commute_T_additiveJucysMurphy {i : Fin (n - 1)} {k : Fin n}
    (h : (i : ℕ) + 1 < k ∨ (k : ℕ) < i) :
    Commute (T q i) (additiveJucysMurphy q k) := by
  apply (toInfinite_injective R q n)
  simpa only [map_mul, toInfinite_T, toInfinite_additiveJucysMurphy] using
    (InfiniteTypeAHeckeAlgebra.commute_T_additiveJucysMurphy (q := q) h).eq

/-- A simple generator commutes with the sum of the additive elements of the two strands
it crosses. -/
theorem commute_T_additiveJucysMurphy_add (i : Fin n) :
    Commute (T (n := n + 1) q i)
      (additiveJucysMurphy q i.castSucc + additiveJucysMurphy q i.succ) := by
  apply toInfinite_injective R q (n + 1)
  simpa only [map_mul, map_add, toInfinite_T, toInfinite_additiveJucysMurphy,
    Fin.val_castSucc, Fin.val_succ] using
    (InfiniteTypeAHeckeAlgebra.commute_T_additiveJucysMurphy_add (q := q) i).eq

private theorem commute_T_sum_additiveJucysMurphy (i : Fin n) :
    Commute (T (n := n + 1) q i) (∑ k : Fin (n + 1), additiveJucysMurphy q k) := by
  classical
  let s := (Finset.univ.erase i.castSucc).erase i.succ
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  have hsum : (∑ k ∈ s, additiveJucysMurphy q k) +
      (additiveJucysMurphy q i.castSucc + additiveJucysMurphy q i.succ) =
        ∑ k : Fin (n + 1), additiveJucysMurphy q k := by
    have h₁ := Finset.sum_erase_add Finset.univ (additiveJucysMurphy (R := R) q)
      (Finset.mem_univ i.castSucc)
    have h₂ := Finset.sum_erase_add (Finset.univ.erase i.castSucc)
      (additiveJucysMurphy (R := R) q) (by simp [hne.symm] :
        i.succ ∈ Finset.univ.erase i.castSucc)
    dsimp [s]
    rw [← h₁, ← h₂]
    abel
  rw [← hsum]
  refine (Commute.sum_right s _ _ fun k hk => ?_).add_right
    (commute_T_additiveJucysMurphy_add i)
  have hk := Finset.mem_erase.mp hk
  have hk' := Finset.mem_erase.mp hk.2
  exact commute_T_additiveJucysMurphy (by
    have hka : (k : ℕ) ≠ i := fun h => hk'.1 (Fin.ext h)
    have hkb : (k : ℕ) ≠ (i : ℕ) + 1 := fun h => hk.1 (Fin.ext h)
    omega)

/-- The sum of the additive Jucys–Murphy elements is central over every commutative
coefficient ring, including singular parameters. -/
theorem commute_sum_additiveJucysMurphy (x : TypeAHeckeAlgebra R q n) :
    Commute (∑ k : Fin n, additiveJucysMurphy q k) x := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (s := Set.range (T (n := n) q)) (by rw [adjoin_range_T]; trivial)
  rintro _ ⟨i, rfl⟩
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (commute_T_sum_additiveJucysMurphy i).symm

end TauCeti.TypeAHeckeAlgebra
