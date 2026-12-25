/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.LinearAlgebra.End.LocallyNilpotent

/-!
# Words and monomials in a commuting family of endomorphisms

The submodule `Module.End.wordKer f d` consists of the vectors killed by all words of length `d`
in a family `f` of endomorphisms. It does not grow when `f` is replaced by a family of linear
combinations of its members. If the members of a finite family commute, the words of length `d`
are the monomials `∏ i, f i ^ w i` of degree `∑ i, w i = d`, and long words in `f` contain long
words in the powers `f i ^ p`.

## Main results

* `Module.End.wordKer_le_wordKer_of_mem_span`: linear combinations of `f` kill `wordKer f d`.
* `Module.End.mem_wordKer_iff_noncommProd`: `wordKer` in terms of monomials.
* `Module.End.wordKer_pow_le_wordKer`: words in the `p`-th powers control words in the family.
* `Module.End.iSup_wordKer_pow_eq_top_iff`: a finite commuting family is locally nilpotent
  exactly when the family of its `p`-th powers is.
-/

public section

namespace Module.End

variable {M ι : Type*} [AddCommMonoid M]

/-- If every `g k` is a linear combination of members of `f`, then every vector killed by the words
of length `d` in `f` is killed by the words of length `d` in `g`. -/
theorem wordKer_le_wordKer_of_mem_span {R κ : Type*} [CommSemiring R] [Module R M]
    {f : ι → Module.End R M} {g : κ → Module.End R M}
    (h : ∀ k, g k ∈ Submodule.span R (Set.range f)) (d : ℕ) : wordKer f d ≤ wordKer g d := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro x hx
    rw [mem_wordKer_succ] at hx ⊢
    intro k
    have hle : Submodule.span R (Set.range f) ≤
        (wordKer f d).comap (LinearMap.applyₗ x : Module.End R M →ₗ[R] M) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hx)
    exact ih (hle (h k))

variable {R : Type*} [Semiring R] [Module R M] (f : ι → Module.End R M)

/-- Words in the positive powers `f i ^ p` kill what words of the same length in `f` kill. -/
theorem wordKer_le_wordKer_pow {p : ℕ} (hp : p ≠ 0) (d : ℕ) :
    wordKer f d ≤ wordKer (fun i ↦ f i ^ p) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro x hx
    rw [mem_wordKer_succ] at hx ⊢
    intro i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hstep : ∀ y ∈ wordKer f d, f i y ∈ wordKer f d := fun y hy ↦
      (mem_wordKer_succ f).1 (monotone_wordKer f d.le_succ hy) i
    rw [pow_succ, _root_.mul_apply_eq_comp]
    exact ih (Module.End.pow_apply_mem_of_forall_mem k hstep _ (hx i))

variable [Fintype ι] {f} (hf : Pairwise fun i j ↦ Commute (f i) (f j))
include hf

/-- For a finite commuting family, a vector is killed by all words of length `d` exactly when it is
killed by all monomials of degree `d`. -/
theorem mem_wordKer_iff_noncommProd {d : ℕ} {x : M} :
    x ∈ wordKer f d ↔ ∀ w : ι → ℕ, ∑ i, w i = d →
      Finset.univ.noncommProd (fun i ↦ f i ^ w i)
        (fun _ _ _ _ hij ↦ (hf hij).pow_pow _ _) x = 0 := by
  classical
  have key (l : List ι) (comm) :
      (l.map f).prod = Finset.univ.noncommProd (fun i ↦ f i ^ l.count i) comm := by
    induction l with
    | nil =>
      rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (by simp), one_pow, List.map_nil, List.prod_nil]
    | cons a l ih =>
      have comm' : ((Finset.univ : Finset ι) : Set ι).Pairwise
          (Function.onFun Commute fun i ↦ f i ^ l.count i) :=
        fun _ _ _ _ hij ↦ (hf hij).pow_pow _ _
      rw [List.map_cons, List.prod_cons, ih comm',
        ← Finset.mul_noncommProd_erase _ (Finset.mem_univ a) _ comm',
        ← Finset.mul_noncommProd_erase _ (Finset.mem_univ a) _ comm, ← mul_assoc,
        List.count_cons_self, pow_succ']
      congr 1
      refine Finset.noncommProd_congr rfl (fun i hi ↦ ?_) _
      rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hi).symm]
  rw [mem_wordKer_iff]
  refine ⟨fun h w hw ↦ ?_, fun h l hl ↦ ?_⟩
  · have hc (i : ι) : (∑ j, Multiset.replicate (w j) j).toList.count i = w i := by
      rw [← Multiset.coe_count, Multiset.coe_toList, Multiset.count_sum']
      simp [Multiset.count_replicate]
    have := h (∑ j, Multiset.replicate (w j) j).toList (by simp [hw])
    rw [key _ fun _ _ _ _ hij ↦ (hf hij).pow_pow _ _] at this
    simpa only [hc] using this
  · rw [key]
    exact h _ (by rw [← hl, ← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]; simp)

/-- For a finite commuting family `f` and `p > 0`, a vector killed by the words of length `n` in
the `f i ^ p` is killed by the words of length `p * n + card ι * (p - 1)` in `f`: a monomial of
that degree contains `n` factors `f i ^ p`. -/
theorem wordKer_pow_le_wordKer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    wordKer (fun i ↦ f i ^ p) n ≤ wordKer f (p * n + Fintype.card ι * (p - 1)) := by
  intro x hx
  rw [mem_wordKer_iff_noncommProd hf]
  intro w hw
  have hn : n ≤ ∑ i, w i / p := by
    have h : ∑ i, w i ≤ p * ∑ i, w i / p + Fintype.card ι * (p - 1) := by
      rw [Finset.mul_sum, ← smul_eq_mul (Fintype.card ι), ← Finset.card_univ, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := Nat.div_add_mod (w i) p
      have := Nat.mod_lt (w i) (Nat.pos_of_ne_zero hp)
      omega
    exact Nat.le_of_mul_le_mul_left (by omega) (Nat.pos_of_ne_zero hp)
  have hx' := (mem_wordKer_iff_noncommProd (f := fun i ↦ f i ^ p)
    (fun _ _ hij ↦ (hf hij).pow_pow _ _)).1 (monotone_wordKer _ hn hx) (fun i ↦ w i / p) rfl
  have hsplit : (fun i ↦ f i ^ w i) =
      (fun i ↦ f i ^ (w i % p)) * fun i ↦ (f i ^ p) ^ (w i / p) := by
    ext1 i
    rw [Pi.mul_apply, ← pow_mul, ← pow_add, Nat.mod_add_div]
  simp only [hsplit]
  rw [Finset.noncommProd_mul_distrib _ _ (fun _ _ _ _ hij ↦ (hf hij).pow_pow _ _)
    (fun _ _ _ _ hij ↦ ((hf hij).pow_pow _ _).pow_pow _ _)
    (fun _ _ _ _ hij ↦ ((hf hij).pow_pow _ _).pow_left _), _root_.mul_apply_eq_comp, hx', map_zero]

omit [Fintype ι] in
/-- A finite commuting family is locally nilpotent exactly when the family of its `p`-th powers
is, for `p > 0`. -/
theorem iSup_wordKer_pow_eq_top_iff [Finite ι] {p : ℕ} (hp : p ≠ 0) :
    ⨆ d, wordKer (fun i ↦ f i ^ p) d = ⊤ ↔ ⨆ d, wordKer f d = ⊤ := by
  have := Fintype.ofFinite ι
  rw [iSup_wordKer_eq_top_iff, iSup_wordKer_eq_top_iff]
  exact ⟨fun h x ↦ (h x).imp' _ fun _ hd ↦ wordKer_pow_le_wordKer hf hp _ hd,
    fun h x ↦ (h x).imp fun _ hd ↦ wordKer_le_wordKer_pow f hp _ hd⟩

end Module.End
