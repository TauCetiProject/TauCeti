/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.CyclicFactor
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import TauCeti.SetTheory.Cardinal.Finite

/-!
# de Bruijn sequences

A de Bruijn sequence of order `n` on `k` letters is a word of length `kⁿ` in which every word of
length `n` occurs exactly once as a cyclic factor.

## Main definitions

* `TauCeti.IsDeBruijn k n s`: the word `s : Fin (k ^ n) → Fin k` is a de Bruijn sequence of
  order `n` on `k` letters.

## Main results

* `TauCeti.isDeBruijn_iff_bijective_cyclicFactor`: `s` is a de Bruijn sequence of order `n`
  exactly when its cyclic factors of length `n` (`TauCeti.cyclicFactor`) are the words of length
  `n`, each once.
* `TauCeti.isDeBruijn_of_forall_exists`: it suffices that every word of length `n` occurs at
  least once as a cyclic factor, since there are as many cyclic factors as words.
* `TauCeti.isDeBruijn_comp_add_right_iff`: the rotations of a de Bruijn sequence are de Bruijn
  sequences.
* `TauCeti.card_isDeBruijn_eq_pow_mul`: the de Bruijn sequences of order `n` on `k` letters are `kⁿ`
  times as many as those with a prescribed cyclic factor of length `n` at a prescribed position.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999, §5.6,
  pp. 63–65, for the comparison on two letters of all de Bruijn sequences with those beginning
  with `n` zeros.
-/

public section

namespace TauCeti

/-- A de Bruijn sequence of order `n` on `k` letters: a word of length `kⁿ` in which every
word of length `n` occurs exactly once as a cyclic factor. -/
def IsDeBruijn (k n : ℕ) (s : Fin (k ^ n) → Fin k) : Prop :=
  ∀ u : Fin n → Fin k, ∃! i : Fin (k ^ n),
    ∀ j : Fin n, s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩ = u j

theorem isDeBruijn_iff {k n : ℕ} {s : Fin (k ^ n) → Fin k} :
    IsDeBruijn k n s ↔ ∀ u : Fin n → Fin k, ∃! i : Fin (k ^ n),
      ∀ j : Fin n, s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩ = u j :=
  (Iff.rfl)

/-- A word `s` of length `kⁿ` is a de Bruijn sequence of order `n` exactly when the map sending a
position to the cyclic factor of length `n` of `s` there is a bijection onto the words of
length `n`. -/
theorem isDeBruijn_iff_bijective_cyclicFactor {k n : ℕ} {s : Fin (k ^ n) → Fin k} :
    IsDeBruijn k n s ↔ Function.Bijective (cyclicFactor s n) := by
  simp only [isDeBruijn_iff, Function.bijective_iff_existsUnique, funext_iff, cyclicFactor_apply]

/-- In a de Bruijn sequence every word of length `n` occurs exactly once as a cyclic factor. -/
theorem IsDeBruijn.existsUnique {k n : ℕ} {s : Fin (k ^ n) → Fin k} (hs : IsDeBruijn k n s)
    (u : Fin n → Fin k) : ∃! i : Fin (k ^ n),
      ∀ j : Fin n, s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩ = u j :=
  isDeBruijn_iff.mp hs u

/-- A word of length `kⁿ` in which every word of length `n` occurs at least once as a cyclic
factor is a de Bruijn sequence: it has exactly `kⁿ` cyclic factors of length `n`, one for
each of the `kⁿ` words. -/
theorem isDeBruijn_of_forall_exists {k n : ℕ} {s : Fin (k ^ n) → Fin k}
    (h : ∀ u : Fin n → Fin k, ∃ i : Fin (k ^ n),
      ∀ j : Fin n, s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩ = u j) :
    IsDeBruijn k n s := by
  let F : Fin (k ^ n) → Fin n → Fin k := fun i j ↦ s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩
  have hF : F.Bijective := (Fintype.bijective_iff_surjective_and_card F).mpr
    ⟨fun u ↦ (h u).imp fun _ hi ↦ funext hi, by simp⟩
  intro u
  obtain ⟨i, hi, huniq⟩ := hF.existsUnique u
  exact ⟨i, congrFun hi, fun i' hi' ↦ huniq i' (funext hi')⟩

/-- A word is a de Bruijn sequence exactly when any of its rotations is one. -/
@[simp]
theorem isDeBruijn_comp_add_right_iff {k n : ℕ} (s : Fin (k ^ n) → Fin k) (a : Fin (k ^ n)) :
    IsDeBruijn k n (fun i ↦ s (i + a)) ↔ IsDeBruijn k n s := by
  have : NeZero (k ^ n) := ⟨a.pos.ne'⟩
  have h : cyclicFactor (fun i ↦ s (i + a)) n = cyclicFactor s n ∘ Equiv.addRight a :=
    funext fun i ↦ cyclicFactor_comp_add_right s n a i
  rw [isDeBruijn_iff_bijective_cyclicFactor, isDeBruijn_iff_bijective_cyclicFactor, h,
    (Equiv.addRight a).bijective_comp]

/-- Rotation by `j - i` matches the de Bruijn sequences that read `u` at position `j` with those
that read `u` at position `i`. -/
private theorem card_isDeBruijn_cyclicFactor_eq_congr {k n : ℕ} (i j : Fin (k ^ n))
    (u : Fin n → Fin k) :
    Nat.card {s : Fin (k ^ n) → Fin k // IsDeBruijn k n s ∧ cyclicFactor s n j = u} =
      Nat.card {s : Fin (k ^ n) → Fin k // IsDeBruijn k n s ∧ cyclicFactor s n i = u} := by
  have : NeZero (k ^ n) := ⟨i.pos.ne'⟩
  refine Nat.card_congr
    (((Equiv.addRight (j - i)).symm.arrowCongr (Equiv.refl _)).subtypeEquiv fun s ↦ ?_)
  have h : (Equiv.addRight (j - i)).symm.arrowCongr (Equiv.refl _) s = fun l ↦ s (l + (j - i)) := by
    ext
    simp
  rw [h, isDeBruijn_comp_add_right_iff, cyclicFactor_comp_add_right, add_sub_cancel]

/-- For every position `i` and every word `u` of length `n`, the de Bruijn sequences of order `n`
on `k` letters are `kⁿ` times as many as those whose cyclic factor of length `n` at `i` is `u`:
the word `u` occurs at exactly one of the `kⁿ` positions, and by rotation each position is
equally frequent. -/
theorem card_isDeBruijn_eq_pow_mul {k n : ℕ} (u : Fin n → Fin k) (i : Fin (k ^ n)) :
    Nat.card {s : Fin (k ^ n) → Fin k // IsDeBruijn k n s} =
      k ^ n * Nat.card {s : Fin (k ^ n) → Fin k // IsDeBruijn k n s ∧ cyclicFactor s n i = u} := by
  have hu (s : {s : Fin (k ^ n) → Fin k // IsDeBruijn k n s}) :
      ∃! j, cyclicFactor s.val n j = u :=
    (isDeBruijn_iff_bijective_cyclicFactor.mp s.property).existsUnique u
  choose p hp hp' using hu
  have e (j : Fin (k ^ n)) : {s // p s = j} ≃
      {s : Fin (k ^ n) → Fin k // IsDeBruijn k n s ∧ cyclicFactor s n j = u} :=
    (Equiv.subtypeEquivRight fun s ↦ ⟨fun h ↦ h ▸ hp s, fun h ↦ (hp' s j h).symm⟩).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ fun s ↦ cyclicFactor s n j = u)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv p), Nat.card_sigma_of_forall_card_eq fun j ↦
    (Nat.card_congr (e j)).trans (card_isDeBruijn_cyclicFactor_eq_congr i j u),
    Nat.card_fin, mul_comm]

end TauCeti
