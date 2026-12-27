/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.NoncommPiCoprod.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.Algebra.BigOperators.Pi

/-!
# Words and monomials in a commuting family of endomorphisms

The submodule `Module.End.wordKer f d` consists of the vectors killed by all words of length `d`
in a family `f` of endomorphisms. If the members of a finite family commute, the words of
length `d` are the monomials `∏ i, f i ^ w i` of degree `∑ i, w i = d`, so long words in `f` contain
long words in the powers `f i ^ p`, and high powers of a single `f i`.

## Main results

* `Module.End.mem_wordKer_iff_multiIndexPow`: `wordKer` in terms of monomials.
* `Module.End.wordKer_pow_le_wordKer`: words in the `p`-th powers control words in the family.
* `Module.End.iSup_wordKer_pow_eq_top_iff`: a finite commuting family is locally nilpotent
  exactly when the family of its `p`-th powers is.
* `Module.End.exists_mem_wordKer_iff`,
  `Module.End.iSup_wordKer_eq_top_iff_forall_exists_pow_apply_eq_zero`: a finite commuting family is
  locally nilpotent exactly when each of its members is.
-/

public section

namespace Module.End

variable {M ι : Type*} [AddCommMonoid M]

variable {R : Type*} [Semiring R] [Module R M] {f : ι → Module.End R M}
  (hf : ∀ i j, Commute (f i) (f j))
include hf

/-- For a finite commuting family, a vector is killed by all words of length `d` exactly when it is
killed by all monomials of degree `d`. -/
theorem mem_wordKer_iff_multiIndexPow [Fintype ι] {d : ℕ} {x : M} :
    x ∈ wordKer f d ↔ ∀ w : ι → ℕ, ∑ i, w i = d → TauCeti.multiIndexPow f hf w x = 0 := by
  classical
  induction d generalizing x with
  | zero =>
    refine ⟨fun h w hw ↦ ?_, fun h ↦ by simpa using h 0 (by simp)⟩
    obtain rfl : w = 0 := funext fun i ↦ Finset.sum_eq_zero_iff.1 hw i (Finset.mem_univ i)
    simpa using h
  | succ d ih =>
    simp only [mem_wordKer_succ, ih]
    refine ⟨fun h w hw ↦ ?_, fun h i w hw ↦ ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.trans_ne d.succ_ne_zero)
      obtain ⟨w, rfl⟩ := Pi.exists_eq_add_single_one (Nat.pos_of_ne_zero hi)
      rw [TauCeti.multiIndexPow_add_single, _root_.mul_apply_eq_comp]
      exact h i w (by simpa [Finset.sum_add_distrib] using hw)
    · have := h (w + Pi.single i 1) (by simp [Finset.sum_add_distrib, hw])
      rwa [TauCeti.multiIndexPow_add_single, _root_.mul_apply_eq_comp] at this

omit hf in
/-- Writing `w i = p * (w i / p) + w i % p` bounds the degree of `w` by that of the quotients. -/
private theorem sum_le_mul_sum_div_add [Fintype ι] {p : ℕ} (hp : p ≠ 0) (w : ι → ℕ) :
    ∑ i, w i ≤ p * ∑ i, w i / p + Fintype.card ι * (p - 1) := by
  rw [Finset.mul_sum, ← smul_eq_mul (Fintype.card ι), ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := Nat.div_add_mod (w i) p
  have := Nat.mod_lt (w i) (Nat.pos_of_ne_zero hp)
  omega

/-- For a finite commuting family `f` and `p > 0`, a vector killed by the words of length `n` in
the `f i ^ p` is killed by the words of length `p * n + card ι * (p - 1)` in `f`: a monomial of
that degree contains `n` factors `f i ^ p`. -/
theorem wordKer_pow_le_wordKer [Fintype ι] {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    wordKer (fun i ↦ f i ^ p) n ≤ wordKer f (p * n + Fintype.card ι * (p - 1)) := by
  intro x hx
  rw [mem_wordKer_iff_multiIndexPow hf]
  intro w hw
  have hn : n ≤ ∑ i, w i / p := by
    have h := sum_le_mul_sum_div_add hp w
    exact Nat.le_of_mul_le_mul_left (by omega) (Nat.pos_of_ne_zero hp)
  have hx' := (mem_wordKer_iff_multiIndexPow fun i j ↦ (hf i j).pow_pow p p).1
    (monotone_wordKer _ hn hx) (fun i ↦ w i / p) rfl
  have hsplit : w = (fun i ↦ w i % p) + fun i ↦ p * (w i / p) :=
    funext fun i ↦ (Nat.mod_add_div (w i) p).symm
  rw [hsplit, TauCeti.multiIndexPow_add, _root_.mul_apply_eq_comp, ← TauCeti.multiIndexPow_pow,
    hx', map_zero]

/-- A finite commuting family is locally nilpotent exactly when the family of its `p`-th powers
is, for `p > 0`. -/
theorem iSup_wordKer_pow_eq_top_iff [Finite ι] {p : ℕ} (hp : p ≠ 0) :
    ⨆ d, wordKer (fun i ↦ f i ^ p) d = ⊤ ↔ ⨆ d, wordKer f d = ⊤ := by
  have := Fintype.ofFinite ι
  rw [iSup_wordKer_eq_top_iff, iSup_wordKer_eq_top_iff]
  exact ⟨fun h x ↦ (h x).imp' _ fun _ hd ↦ wordKer_pow_le_wordKer hf hp _ hd,
    fun h x ↦ (h x).imp fun _ hd ↦ wordKer_le_wordKer_pow f hp _ hd⟩

/-- For a finite commuting family, a vector is killed by all sufficiently long words exactly when it
is killed by some power of each member. -/
theorem exists_mem_wordKer_iff [Finite ι] {x : M} :
    (∃ d, x ∈ wordKer f d) ↔ ∀ i, ∃ n, (f i ^ n) x = 0 := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun ⟨d, hd⟩ i ↦ ⟨d, ?_⟩, fun h ↦ ?_⟩
  · simpa using (mem_wordKer_iff f).1 hd (List.replicate d i) (by simp)
  choose n hn using h
  refine ⟨∑ i, n i + 1, (mem_wordKer_iff_multiIndexPow hf).2 fun w hw ↦ ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := n) (g := w) (by omega)
  obtain ⟨w, rfl⟩ := Pi.exists_eq_add_single_of_le hi.le
  rw [TauCeti.multiIndexPow_add, TauCeti.multiIndexPow_single,
    _root_.mul_apply_eq_comp, hn, map_zero]

/-- A finite commuting family is locally nilpotent exactly when each of its members is. -/
theorem iSup_wordKer_eq_top_iff_forall_exists_pow_apply_eq_zero [Finite ι] :
    ⨆ d, wordKer f d = ⊤ ↔ ∀ i x, ∃ n, (f i ^ n) x = 0 := by
  rw [iSup_wordKer_eq_top_iff]
  simp only [exists_mem_wordKer_iff hf]
  exact forall_comm

end Module.End
