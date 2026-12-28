/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ChordDiagram
public import TauCeti.Combinatorics.NoncrossingPartition.PerfectMatching
public import TauCeti.Combinatorics.NoncrossingPartition.Reverse
public import TauCeti.Combinatorics.NoncrossingPartition.Rotate
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Planar matchings

A **planar matching** on `k` boundary points is a perfect matching of `Fin k` whose arcs do not
interleave: there are no `a < b < σ a < σ b`. Placing the points `0, …, k - 1` in order around a
circle, these are exactly the matchings whose arcs can be drawn disjointly inside the disc. They
are the matching part of the morphisms of the Temperley–Lieb diagram category, where a diagram
`n → m` has its `n + m` boundary points numbered counterclockwise around a rectangle.

The type `TauCeti.PlanarMatching k` is the subtype of `TauCeti.PerfectMatching (Fin k)` cut out by
`Equiv.Perm.IsNoncrossingMatching`, so that the perfect matching API (finiteness, decidability,
transport, arc restriction) applies unchanged and the forgetful map to perfect matchings is the
subtype inclusion. The same objects appear as the noncrossing partitions all of whose blocks are
pairs (`Finpartition.IsPairing`, in `TauCeti/Combinatorics/NoncrossingPartition/Catalan.lean`);
the involution encoding used here is the one in which diagrams are glued and composed.
The noncrossing condition depends only on the cyclic order of the boundary
points (`Function.Involutive.isNoncrossingMatching_permCongr_finRotate_iff`), and is preserved
by reversing that order (`Function.Involutive.isNoncrossingMatching_permCongr_revPerm_iff`).
This file packages these facts as the rotation and the reflection of planar matchings, two
permutations of `PlanarMatching k` satisfying the dihedral relations, and proves the innermost cup
lemma: on at least one boundary point, some arc joins two consecutive points.

## Main definitions

* `TauCeti.PlanarMatching k`: the planar matchings of `Fin k`.
* `TauCeti.PlanarMatching.rotate k`: rotating every arc one step around the circle,
  `{a, b} ↦ {a + 1, b + 1}` modulo `k`.
* `TauCeti.PlanarMatching.reflect k`: reflecting every arc in the order reversal `Fin.rev`.
* `TauCeti.PlanarMatching.cast h`: transport along an equality `k = k'` of the numbers of points.
* `TauCeti.PlanarMatching.nested n`: the fully nested planar matching of `n + n` points, joining
  each point `a` to `Fin.rev a`.

## Main results

* `TauCeti.PlanarMatching.exists_le_val_apply_eq_val_add_one`: every arc encloses an innermost
  arc; its corollary `TauCeti.PlanarMatching.exists_val_apply_eq_val_add_one` is the innermost cup
  lemma.
* `TauCeti.PlanarMatching.rotate_pow_self`: `rotate k ^ k = 1`.
* `TauCeti.PlanarMatching.rotate_pow_nested`: the half-turn `rotate (n + n) ^ n` fixes the fully
  nested matching.
* `TauCeti.PlanarMatching.reflect_mul_self`: `reflect k * reflect k = 1`.
* `TauCeti.PlanarMatching.reflect_mul_rotate_mul_reflect`: the dihedral relation
  `reflect k * rotate k * reflect k = (rotate k)⁻¹`, and its form
  `TauCeti.PlanarMatching.reflect_mul_rotate_pow_mul_reflect` for powers of the rotation.
* `TauCeti.PerfectMatching.noncrossingPairingEquiv_rotate`: the equivalence with noncrossing
  pair partitions intertwines `PlanarMatching.rotate` and `NoncrossingPartition.rotate`, which
  preserves the pair condition by `TauCeti.NoncrossingPartition.isPairing_rotate`.
* `TauCeti.PerfectMatching.noncrossingPairingEquiv_reflect`: the same equivalence intertwines
  `PlanarMatching.reflect` and `NoncrossingPartition.reverse`, using
  `NoncrossingPartition.isPairing_reverse_iff` to stay in the pairing subtype.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845.
-/

public section

open Equiv

namespace TauCeti

/-- A **planar matching** on `k` boundary points: a perfect matching of `Fin k`, that is, a
fixed-point-free involution `σ`, whose arcs `{a, σ a}` do not interleave in the linear order of
`Fin k`. It is a subtype of `TauCeti.PerfectMatching (Fin k)`, so that the finiteness and
decidability instances of perfect matchings carry over unchanged. -/
abbrev PlanarMatching (k : ℕ) : Type :=
  {D : PerfectMatching (Fin k) // D.val.IsNoncrossingMatching}

namespace PlanarMatching

variable {k : ℕ}

/-- Two planar matchings are equal when they match every point with the same partner. -/
@[ext]
theorem ext {x y : PlanarMatching k} (h : ∀ a, x.val.val a = y.val.val a) : x = y := by
  ext a : 2
  exact h a

/-- There is no planar matching of an odd number of points. -/
theorem isEmpty_of_not_even (hk : ¬ Even k) : IsEmpty (PlanarMatching k) :=
  have := isEmpty_perfectMatching_of_not_even (α := Fin k) (by simpa using hk)
  inferInstance

/-- No point is matched with itself, stated for the underlying natural numbers. -/
theorem coe_val_apply_ne (x : PlanarMatching k) (i : Fin k) : (x.val.val i : ℕ) ≠ i :=
  fun h => x.val.apply_ne i (Fin.ext h)

/-- There is at most one planar matching of at most two points: each point is matched with the
other one. -/
theorem subsingleton_of_le_two (hk : k ≤ 2) : Subsingleton (PlanarMatching k) :=
  ⟨fun x y => ext fun a => Fin.ext <| by
    have := x.coe_val_apply_ne a
    have := y.coe_val_apply_ne a
    have := (x.val.val a).isLt
    have := (y.val.val a).isLt
    have := a.isLt
    omega⟩

/-- **Arcs are nested.** If the point `b` lies strictly inside the arc `{a, x a}`, with `a < x a`,
then so does its partner `x b`: an arc starting inside another arc ends inside it. -/
theorem val_apply_mem_Ioo (x : PlanarMatching k) {a b : Fin k} (hab : a < b)
    (hb : b < x.val.val a) : x.val.val b ∈ Set.Ioo a (x.val.val a) :=
  x.property.apply_mem_Ioo x.val.property.involutive hab hb

/-- The number of points strictly inside an arc is even. If `i` is the larger end of its arc, then
the truncated subtraction gives `0`. -/
theorem even_val_apply_sub_sub_one (x : PlanarMatching k) (i : Fin k) :
    Even ((x.val.val i : ℕ) - i - 1) := by
  rw [← Fin.card_Ioo]
  refine x.val.prop.even_card_of_mapsTo fun j hj => ?_
  rw [Finset.mem_Ioo] at hj ⊢
  exact x.val_apply_mem_Ioo hj.1 hj.2

/-- **The two ends of an arc of a planar matching have opposite parities**: the points between them
are matched among themselves, so their number is even. -/
theorem odd_val_add_val_apply (x : PlanarMatching k) (i : Fin k) :
    Odd ((i : ℕ) + x.val.val i) := by
  rcases lt_or_gt_of_ne (x.val.apply_ne i) with h | h
  · have h' := x.even_val_apply_sub_sub_one (x.val.val i)
    rw [x.val.apply_apply] at h'
    have := Fin.lt_def.mp h
    grind
  · have h' := x.even_val_apply_sub_sub_one i
    have := Fin.lt_def.mp h
    grind

private theorem exists_le_val_apply_eq_val_add_one_aux (x : PlanarMatching k) (d : ℕ) :
    ∀ a : Fin k, (x.val.val a : ℕ) ≤ a + d → (a : ℕ) < x.val.val a →
      ∃ c : Fin k, a ≤ c ∧ (c : ℕ) + 1 ≤ x.val.val a ∧ (x.val.val c : ℕ) = c + 1 := by
  induction d with
  | zero => intro a h₁ h₂; omega
  | succ d ih =>
  intro a hd ha
  by_cases h1 : (x.val.val a : ℕ) = a + 1
  · exact ⟨a, le_rfl, by omega, h1⟩
  -- The point `a + 1` lies inside the arc `{a, x a}`, so its own arc is a shorter one inside it.
  have hb : (a : ℕ) + 1 < k := by have := (x.val.val a).isLt; omega
  let b : Fin k := ⟨a + 1, hb⟩
  have hmem := x.val_apply_mem_Ioo (a := a) (b := b) (Fin.lt_def.mpr (by simp [b]))
    (Fin.lt_def.mpr (by simp [b]; omega))
  have h₁ : (b : ℕ) < x.val.val b := by
    have h₀ := Fin.lt_def.mp hmem.1
    have hne := x.coe_val_apply_ne b
    simp only [b] at h₀ hne ⊢
    omega
  have h₂ := Fin.lt_def.mp hmem.2
  obtain ⟨c, hbc, hc, hcc⟩ := ih b (by simp only [b] at h₁ h₂ ⊢; omega) h₁
  exact ⟨c, le_trans (Fin.le_def.mpr (by simp [b])) hbc, by omega, hcc⟩

/-- **Every arc encloses an innermost arc.** If a planar matching joins `a` to a later point
`x a`, then some point `c` with `a ≤ c` and `c + 1 ≤ x a` is joined to the next point `c + 1`.
Applied to the arc at `0`, it gives the innermost cup lemma
`TauCeti.PlanarMatching.exists_val_apply_eq_val_add_one`. -/
theorem exists_le_val_apply_eq_val_add_one (x : PlanarMatching k) {a : Fin k}
    (ha : a < x.val.val a) :
    ∃ c : Fin k, a ≤ c ∧ (c : ℕ) + 1 ≤ x.val.val a ∧ (x.val.val c : ℕ) = c + 1 :=
  exists_le_val_apply_eq_val_add_one_aux x k a (by omega) ha

/-- **The innermost cup lemma.** A planar matching of at least one point joins some point `a` to
the next point `a + 1`. Equivalently, its diagram has an arc enclosing no other boundary point. -/
theorem exists_val_apply_eq_val_add_one (x : PlanarMatching k) (hk : k ≠ 0) :
    ∃ a : Fin k, (x.val.val a : ℕ) = a + 1 := by
  have h0 : (x.val.val ⟨0, Nat.pos_of_ne_zero hk⟩ : ℕ) ≠ 0 := x.coe_val_apply_ne _
  obtain ⟨c, -, -, hc⟩ := x.exists_le_val_apply_eq_val_add_one
    (a := ⟨0, Nat.pos_of_ne_zero hk⟩) (Fin.lt_def.mpr (Nat.pos_of_ne_zero h0))
  exact ⟨c, hc⟩

/-! ### Rotation -/

/-- **Rotation of planar matchings**: every arc `{a, b}` moves one step around the boundary
circle, to `{finRotate k a, finRotate k b}`, that is `{a + 1, b + 1}` modulo `k`. The result is
again planar because noninterleaving depends only on the cyclic order. -/
def rotate (k : ℕ) : Perm (PlanarMatching k) :=
  (PerfectMatching.congr (finRotate k)).subtypeEquiv fun D => by
    rw [PerfectMatching.congr_val,
      D.prop.involutive.isNoncrossingMatching_permCongr_finRotate_iff]

/-- The perfect matching underlying a rotated planar matching is the transport of the original
one along `finRotate k`. -/
@[simp]
theorem coe_rotate_apply (x : PlanarMatching k) :
    (rotate k x : PerfectMatching (Fin k)) = PerfectMatching.congr (finRotate k) x := (rfl)

/-- The perfect matching underlying the inverse rotation of a planar matching is the transport of
the original one along the inverse of `finRotate k`. -/
@[simp]
theorem coe_rotate_symm_apply (x : PlanarMatching k) :
    ((rotate k).symm x : PerfectMatching (Fin k)) =
      PerfectMatching.congr (finRotate k).symm x := by
  apply (PerfectMatching.congr (finRotate k)).injective
  rw [← coe_rotate_apply, Equiv.apply_symm_apply]
  simp

/-- Rotation moves the arc `{a, x a}` to `{finRotate k a, finRotate k (x a)}`. -/
theorem rotate_apply_val_apply (x : PlanarMatching k) (a : Fin k) :
    (rotate k x).val.val (finRotate k a) = finRotate k (x.val.val a) := by
  rw [coe_rotate_apply, PerfectMatching.congr_val_apply_apply]

/-- The perfect matching underlying the `j`-fold rotation of a planar matching is its transport
along `finRotate k ^ j`. -/
theorem coe_rotate_pow_apply (j : ℕ) (x : PlanarMatching k) :
    ((rotate k ^ j) x : PerfectMatching (Fin k)) =
      PerfectMatching.congr (finRotate k ^ j : Perm (Fin k)) x := by
  induction j with
  | zero => exact (PerfectMatching.congr_refl _).symm
  | succ j ih => simp [pow_succ', ih, Perm.mul_def]

/-- The `j`-fold rotation moves the arc `{a, x a}` to the arc joining the images of its endpoints
under `finRotate k ^ j`, that is under `a ↦ a + j` modulo `k` (`Fin.coe_finRotate_pow`). -/
theorem rotate_pow_apply_val_apply (j : ℕ) (x : PlanarMatching k) (a : Fin k) :
    ((rotate k ^ j) x).val.val ((finRotate k ^ j) a) = (finRotate k ^ j) (x.val.val a) := by
  rw [coe_rotate_pow_apply, PerfectMatching.congr_val_apply_apply]

/-- Rotating `k` times around a circle of `k` boundary points is the identity. -/
@[simp]
theorem rotate_pow_self (k : ℕ) : rotate k ^ k = 1 := by
  refine Equiv.ext fun x => Subtype.ext ?_
  rw [coe_rotate_pow_apply, Fin.finRotate_pow_self, Perm.one_apply]
  exact PerfectMatching.congr_refl _

/-- Inverse rotations add up: rotating back by `j` steps and then by `i` steps is rotating back by
`i + j` steps. -/
theorem rotate_pow_symm_rotate_pow_symm (i j : ℕ) (x : PlanarMatching k) :
    (rotate k ^ i).symm ((rotate k ^ j).symm x) = (rotate k ^ (i + j)).symm x := by
  rw [add_comm, pow_add, Perm.mul_def, Equiv.symm_trans_apply]

/-! ### Reflection -/

/-- **Reflection of planar matchings**: every arc `{a, b}` is reflected in the order reversal of
`Fin k`, to `{Fin.rev a, Fin.rev b}`. The result is again planar because reversing the order
preserves noninterleaving. -/
def reflect (k : ℕ) : Perm (PlanarMatching k) :=
  (PerfectMatching.congr Fin.revPerm).subtypeEquiv fun D => by
    rw [PerfectMatching.congr_val,
      D.prop.involutive.isNoncrossingMatching_permCongr_revPerm_iff]

/-- The perfect matching underlying a reflected planar matching is the transport of the original
one along `Fin.revPerm`. -/
@[simp]
theorem coe_reflect_apply (x : PlanarMatching k) :
    (reflect k x : PerfectMatching (Fin k)) = PerfectMatching.congr Fin.revPerm x := (rfl)

/-- Reflection moves the arc `{a, x a}` to `{Fin.rev a, Fin.rev (x a)}`. -/
theorem reflect_apply_val_apply (x : PlanarMatching k) (a : Fin k) :
    (reflect k x).val.val (Fin.rev a) = Fin.rev (x.val.val a) := by
  rw [coe_reflect_apply]
  exact PerfectMatching.congr_val_apply_apply Fin.revPerm x.val a

/-- Reflection is an involution. -/
@[simp]
theorem reflect_reflect (x : PlanarMatching k) : reflect k (reflect k x) = x := by
  ext a
  simp

/-- Reflection is its own inverse. -/
@[simp]
theorem reflect_symm (k : ℕ) : (reflect k).symm = reflect k :=
  Equiv.ext fun x => (Equiv.symm_apply_eq _).mpr (reflect_reflect x).symm

/-- Reflecting twice is the identity permutation of the planar matchings. -/
theorem reflect_mul_self (k : ℕ) : reflect k * reflect k = 1 :=
  Equiv.ext reflect_reflect

/-- **The dihedral relation**: conjugating the rotation by the reflection reverses it. -/
theorem reflect_mul_rotate_mul_reflect (k : ℕ) :
    reflect k * rotate k * reflect k = (rotate k)⁻¹ := by
  have hrev : (Fin.revPerm.trans ((finRotate k).trans Fin.revPerm) : Perm (Fin k)) =
      (finRotate k).symm := Equiv.ext fun i => by
    have := i.neZero
    simp
  refine Equiv.ext fun x => Subtype.ext ?_
  simp [Perm.inv_def, Equiv.trans_assoc, hrev]

/-- Reflecting a rotated planar matching is rotating the reflected one backwards. -/
theorem reflect_rotate (x : PlanarMatching k) :
    reflect k (rotate k x) = (rotate k).symm (reflect k x) := by
  have := congrArg (· (reflect k x)) (reflect_mul_rotate_mul_reflect k)
  simpa [Perm.mul_apply, Perm.inv_def] using this

/-- Reflecting a backward-rotated planar matching is rotating the reflected one forwards. -/
theorem reflect_rotate_symm (x : PlanarMatching k) :
    reflect k ((rotate k).symm x) = rotate k (reflect k x) := by
  have h := reflect_rotate (reflect k x)
  rw [reflect_reflect] at h
  rw [← h, reflect_reflect]

/-- The dihedral relation for powers: conjugating the `j`-th power of the rotation by the
reflection inverts it. -/
theorem reflect_mul_rotate_pow_mul_reflect (k j : ℕ) :
    reflect k * rotate k ^ j * reflect k = (rotate k ^ j)⁻¹ := by
  have h := (conj_pow (a := reflect k) (b := rotate k) (i := j)).symm
  have hs : (reflect k)⁻¹ = reflect k := reflect_symm k
  rwa [hs, reflect_mul_rotate_mul_reflect, inv_pow] at h

/-- Reflecting a planar matching rotated `j` times is rotating the reflected one `j` times
backwards. -/
theorem reflect_rotate_pow (j : ℕ) (x : PlanarMatching k) :
    reflect k ((rotate k ^ j) x) = (rotate k ^ j)⁻¹ (reflect k x) := by
  have := congrArg (· (reflect k x)) (reflect_mul_rotate_pow_mul_reflect k j)
  simpa [Perm.mul_apply] using this

/-! ### Changing the number of points -/

/-- Transport of planar matchings along an equality `k = k'` of the numbers of boundary points,
relabelling each point by `Fin.cast`. -/
def cast {k' : ℕ} (h : k = k') : PlanarMatching k ≃ PlanarMatching k' :=
  (PerfectMatching.congr (finCongr h)).subtypeEquiv fun D => by
    subst h
    simp [finCongr_refl]

variable {k' k'' : ℕ}

/-- The perfect matching underlying a transported planar matching is the transport of the
original one along `finCongr h`. -/
@[simp]
theorem coe_cast_apply (h : k = k') (x : PlanarMatching k) :
    (cast h x : PerfectMatching (Fin k')) = PerfectMatching.congr (finCongr h) x := (rfl)

/-- Transport along `k = k'` moves the arc `{a, x a}` to `{Fin.cast h a, Fin.cast h (x a)}`. -/
theorem cast_apply_val_apply (h : k = k') (x : PlanarMatching k) (a : Fin k) :
    (cast h x).val.val (Fin.cast h a) = Fin.cast h (x.val.val a) :=
  PerfectMatching.congr_val_apply_apply (finCongr h) x.val a

/-- Transport along `k = k'` keeps the partner of each point, read as a natural number. -/
theorem coe_cast_val_apply_mk (h : k = k') (x : PlanarMatching k) (i : ℕ) (hi : i < k') :
    ((cast h x).val.val ⟨i, hi⟩ : ℕ) = x.val.val ⟨i, h ▸ hi⟩ := by
  subst h
  simp

/-- Transport along an equality `k = k` is the identity. -/
@[simp]
theorem cast_refl (h : k = k) : cast h = Equiv.refl (PlanarMatching k) := by
  ext x a
  simp

/-- Transporting back along `k = k'` is transporting along `k' = k`. -/
@[simp]
theorem cast_symm (h : k = k') : (cast h).symm = cast h.symm := by
  subst h
  simp

/-- Transports compose. -/
@[simp]
theorem cast_cast (h : k = k') (h' : k' = k'') (x : PlanarMatching k) :
    cast h' (cast h x) = cast (h.trans h') x := by
  subst h h'
  simp

/-- Transport commutes with rotation. -/
theorem cast_rotate (h : k = k') (x : PlanarMatching k) :
    cast h (rotate k x) = rotate k' (cast h x) := by
  subst h
  simp

/-- Transport commutes with backward rotation. -/
theorem cast_rotate_symm (h : k = k') (x : PlanarMatching k) :
    cast h ((rotate k).symm x) = (rotate k').symm (cast h x) := by
  subst h
  simp

/-- Transport commutes with powers of the rotation. -/
theorem cast_rotate_pow (h : k = k') (j : ℕ) (x : PlanarMatching k) :
    cast h ((rotate k ^ j) x) = (rotate k' ^ j) (cast h x) := by
  subst h
  simp

/-- Transport commutes with inverse powers of the rotation. -/
theorem cast_rotate_pow_symm (h : k = k') (j : ℕ) (x : PlanarMatching k) :
    cast h ((rotate k ^ j).symm x) = (rotate k' ^ j).symm (cast h x) := by
  subst h
  simp

/-- Transport commutes with reflection. -/
theorem cast_reflect (h : k = k') (x : PlanarMatching k) :
    cast h (reflect k x) = reflect k' (cast h x) := by
  subst h
  simp

/-! ### The fully nested matching -/

/-- The **fully nested planar matching** of `n + n` points: the order reversal `Fin.rev` joins
each point `a` to the point `2n - 1 - a`, so its `n` arcs are nested one inside the next. -/
def nested (n : ℕ) : PlanarMatching (n + n) :=
  ⟨⟨Fin.revPerm, isPerfectMatching_iff.mpr ⟨Fin.rev_rev, fun a h => by
      have := congrArg Fin.val h
      simp only [Fin.revPerm_apply, Fin.val_rev] at this
      omega⟩⟩,
    Perm.isNoncrossingMatching_iff.mpr fun _ _ hab _ h => (Fin.rev_lt_rev.mp h).not_gt hab⟩

/-- The fully nested planar matching joins each point to its order reversal. -/
@[simp]
theorem nested_val (n : ℕ) : (nested n).val.val = Fin.revPerm := (rfl)

/-- The nested matching is symmetric under reflection. -/
@[simp]
theorem reflect_nested (n : ℕ) : reflect (n + n) (nested n) = nested n := by
  ext a
  simp

/-- **The half-turn fixes the fully nested matching**: rotating the `n + n` points of the fully
nested matching by `n` steps, half-way round the circle, gives it back. -/
theorem rotate_pow_nested (n : ℕ) : (rotate (n + n) ^ n) (nested n) = nested n := by
  refine ext fun b => ?_
  obtain ⟨a, rfl⟩ := (finRotate (n + n) ^ n).surjective b
  rw [rotate_pow_apply_val_apply, nested_val, Fin.revPerm_apply, Fin.revPerm_apply]
  ext
  rw [Fin.coe_finRotate_pow, Fin.val_rev, Fin.val_rev, Fin.coe_finRotate_pow]
  have ha := a.isLt
  rcases Nat.lt_or_ge (a : ℕ) n with h | h
  · rw [Nat.mod_eq_of_lt (show (a : ℕ) + n < n + n by omega),
      show n + n - (a + 1) + n = (n - 1 - a) + (n + n) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show (a : ℕ) + n = (a - n) + (n + n) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show (a : ℕ) - n < n + n by omega),
      Nat.mod_eq_of_lt (show n + n - (a + 1) + n < n + n by omega)]
    omega

/-- There is a planar matching of `k` points exactly when `k` is even: an odd number of points
has none, and an even number `j + j` has the nested one. -/
theorem nonempty_iff : Nonempty (PlanarMatching k) ↔ Even k :=
  ⟨fun ⟨x⟩ => by_contra fun hk => (isEmpty_of_not_even hk).false x,
    fun ⟨j, hj⟩ => ⟨cast hj.symm (nested j)⟩⟩

/-- The empty matching is the only planar matching of no points. -/
instance : Unique (PlanarMatching 0) where
  default := nested 0
  uniq _ := ext fun a => a.elim0

end PlanarMatching

/-- The nested matching `{0, 3}, {1, 2}` of four points is planar, while the crossing matching
`{0, 2}, {1, 3}` is a perfect matching that is not. -/
example :
    (∃ x : PlanarMatching 4,
        x.val.val = (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 : Perm (Fin 4))) ∧
      ∃ D : PerfectMatching (Fin 4),
        D.val = (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) ∧
          ¬ D.val.IsNoncrossingMatching :=
  ⟨⟨⟨⟨_, by decide⟩, by decide⟩, rfl⟩, ⟨⟨_, by decide⟩, rfl, by decide⟩⟩

/-- There are five planar matchings of six points, the Catalan number `catalan 3`. -/
example : Fintype.card (PlanarMatching 6) = 5 := by decide

/-- Rotating the nested matching `{0, 3}, {1, 2}` of four points gives the matching
`{1, 0}, {2, 3}` of consecutive points. -/
example (x : PlanarMatching 4) (hx : x.val.val = swap 0 3 * swap 1 2) :
    (PlanarMatching.rotate 4 x).val.val = swap 0 1 * swap 2 3 := by
  rw [PlanarMatching.coe_rotate_apply, PerfectMatching.congr_val, hx]
  decide

namespace PerfectMatching

/-- The equivalence `noncrossingPairingEquiv` takes rotation of a planar matching to rotation
of its noncrossing pair partition. -/
@[simp]
theorem noncrossingPairingEquiv_rotate {k : ℕ} (D : PlanarMatching k) :
    noncrossingPairingEquiv (PlanarMatching.rotate k D) =
      ⟨NoncrossingPartition.rotate k (noncrossingPairingEquiv D).val,
        NoncrossingPartition.isPairing_rotate (noncrossingPairingEquiv D).prop⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  rw [noncrossingPairingEquiv_apply_coe, PlanarMatching.coe_rotate_apply, toFinpartition_congr]
  apply Finpartition.ext
  simp only [Finpartition.parts_comap_copy_equiv, NoncrossingPartition.parts_rotate,
    noncrossingPairingEquiv_apply_coe, Equiv.symm_symm]

/-- The equivalence `noncrossingPairingEquiv` takes reflection of a planar matching to
`NoncrossingPartition.reverse` of its noncrossing pair partition. -/
@[simp]
theorem noncrossingPairingEquiv_reflect {k : ℕ} (D : PlanarMatching k) :
    noncrossingPairingEquiv (PlanarMatching.reflect k D) =
      ⟨NoncrossingPartition.reverse k (noncrossingPairingEquiv D).val,
        NoncrossingPartition.isPairing_reverse_iff.mpr (noncrossingPairingEquiv D).prop⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  rw [noncrossingPairingEquiv_apply_coe, PlanarMatching.coe_reflect_apply, toFinpartition_congr]
  apply Finpartition.ext
  simp only [Finpartition.parts_comap_copy_equiv, NoncrossingPartition.parts_reverse,
    noncrossingPairingEquiv_apply_coe, Equiv.symm_symm]

end PerfectMatching

end TauCeti
