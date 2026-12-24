/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Möbius functions of complementary subposets of an Eulerian poset

A poset `P` graded by `ℕ` is *Eulerian* when `μ(s, t) = (-1)^(ρ(t) - ρ(s))` for all `s ≤ t`, where
`ρ` is the grade. Let `P` be a finite bounded Eulerian poset of rank `n ≥ 1`, let `Q` be a subset
of `P` that contains `⊥` and `⊤`, and let `Q' = (P \ Q) ∪ {⊥, ⊤}`, both with the induced order.
This file proves that `μ_Q(⊥, ⊤) = (-1)^(n + 1) μ_{Q'}(⊥, ⊤)`
(`TauCeti.mu_subposet_compl`). It is the source of the symmetry `β(S) = β([n - 1] \ S)` of the flag
h-vector of an Eulerian poset, where `Q` consists of `⊥`, `⊤` and the elements with grade in `S`.

The theorem is a statement about the interval `[⊥, ⊤]`, and it is first proved for an arbitrary
interval `[a, b]` with `a ≠ b` in a locally finite graded poset
(`TauCeti.mu_subtype_eq_neg_one_pow_mul_mu_subtype`). There `Q` and `Q'` are any two subsets that
contain `a` and `b` and are complementary in the open interval `(a, b)`.

## Main results

* `TauCeti.mu_subtype_eq_neg_one_pow_mul_mu_subtype`: complementary subposets of an Eulerian
  interval `[a, b]`.
* `TauCeti.mu_subposet_compl`: complementary subposets of a finite bounded Eulerian poset.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Proposition 3.16.5.
* The statement for bounded posets is adapted from `mu_subposet_eq_neg_one_pow_mul_mu_compl` in the
  file `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The proof there expands both
  Möbius functions over chains; the proof here compares their defining recursions.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

section Interval

variable {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α]

/-- The function `μ_Q(a, ·)` of the subposet `Q = {x // p x}`, extended by zero to `P`. -/
private noncomputable def muExtend (𝕜 : Type*) [Ring 𝕜] (p : α → Prop) [DecidablePred p]
    [LocallyFiniteOrder (Subtype p)] [DecidableEq (Subtype p)] (a : Subtype p) (y : α) : 𝕜 :=
  if h : p y then mu 𝕜 a ⟨y, h⟩ else 0

private theorem muExtend_coe {p : α → Prop} [DecidablePred p] [LocallyFiniteOrder (Subtype p)]
    [DecidableEq (Subtype p)] (a y : Subtype p) : muExtend 𝕜 p a y = mu 𝕜 a y :=
  dite_eq_left y.property

private theorem muExtend_of_not {p : α → Prop} [DecidablePred p] [LocallyFiniteOrder (Subtype p)]
    [DecidableEq (Subtype p)] (a : Subtype p) {y : α} (hy : ¬p y) : muExtend 𝕜 p a y = 0 :=
  dite_eq_right hy

variable [LocallyFiniteOrder α]

/-- A sum over an interval of a subposet, as a sum over the interval of the ambient poset. -/
private theorem sum_Icc_subtype {p : α → Prop} [DecidablePred p] [LocallyFiniteOrder (Subtype p)]
    (a b : Subtype p) (f : α → 𝕜) :
    ∑ y ∈ Icc a b, f y = ∑ y ∈ Icc (a : α) b with p y, f y := by
  rw [← sum_subtype_eq_sum_filter]
  congr 1
  ext y
  simp

/-- The partial sums of the extension by zero of `μ_Q(a, ·)` vanish at the elements of `Q` other
than `a`. -/
private theorem sum_Icc_muExtend {p : α → Prop} [DecidablePred p] [LocallyFiniteOrder (Subtype p)]
    [DecidableEq (Subtype p)] {a x : Subtype p} (hax : a ≠ x) :
    ∑ y ∈ Icc (a : α) x, muExtend 𝕜 p a y = 0 := by
  have h := sum_Icc_mu_right (𝕜 := 𝕜) a x
  simp_rw [ite_eq_right hax, ← muExtend_coe, sum_Icc_subtype] at h
  rwa [sum_filter_of_ne fun y _ => not_imp_comm.1 (muExtend_of_not a)] at h

variable [DecidableEq α] [GradeOrder ℕ α]

/-- Twisting the partial sums of `f` by the signs of the grades and summing again returns the
twist of `f`. This is Möbius inversion in an Eulerian interval `[a, x]`. -/
private theorem sum_Icc_neg_one_pow_grade_mul_sum_Icc {a x : α} (hax : a ≤ x)
    (hμ : ∀ y, a ≤ y → y ≤ x → mu 𝕜 y x = (-1) ^ (grade ℕ x - grade ℕ y)) (f : α → 𝕜) :
    ∑ y ∈ Icc a x, (-1) ^ grade ℕ y * ∑ z ∈ Icc a y, f z = (-1) ^ grade ℕ x * f x := by
  have hsign : ∀ y ∈ Icc a x, (-1) ^ grade ℕ y * ∑ z ∈ Icc a y, f z =
      (-1) ^ grade ℕ x * ∑ z ∈ Icc a y, mu 𝕜 y x * f z := by
    intro y hy
    obtain ⟨hay, hyx⟩ := mem_Icc.1 hy
    rw [← mul_sum, hμ y hay hyx, ← neg_one_pow_add_eq_sub (grade_mono hyx), add_comm, pow_add,
      mul_assoc, neg_one_pow_mul_neg_one_pow_mul]
  rw [sum_congr rfl hsign, ← mul_sum,
    sum_comm' (t' := Icc a x) (s' := fun z => Icc z x) (by grind [le_trans])]
  simp [← sum_mul, sum_Icc_mu_left, hax]

/-- The partial sums of the extension by zero of `μ_Q(a, ·)`, twisted by the signs of the grades.
In an Eulerian interval `[a, b]` with `b ∈ Q` this function vanishes on `Q \ {a}` and agrees with
`μ_{Q'}(a, ·)` on `Q' \ {b}`, where `Q'` is the complementary subposet. -/
private noncomputable def muTwist (𝕜 : Type*) [Ring 𝕜] (p : α → Prop) [DecidablePred p]
    [LocallyFiniteOrder (Subtype p)] [DecidableEq (Subtype p)] (a : Subtype p) (y : α) : 𝕜 :=
  (-1) ^ grade ℕ (a : α) * ((-1) ^ grade ℕ y * ∑ z ∈ Icc (a : α) y, muExtend 𝕜 p a z)

omit [DecidableEq α] in
private theorem muTwist_coe_of_ne {p : α → Prop} [DecidablePred p]
    [LocallyFiniteOrder (Subtype p)] [DecidableEq (Subtype p)] {a x : Subtype p} (hax : a ≠ x) :
    muTwist 𝕜 p a x = 0 := by
  rw [muTwist, sum_Icc_muExtend hax, mul_zero, mul_zero]

/-- The sums of `muTwist` over the intervals `[a, x]` of the complementary subposet `Q'`. -/
private theorem sum_Icc_muTwist {p q : α → Prop} [DecidablePred p]
    [LocallyFiniteOrder (Subtype p)] [DecidableEq (Subtype p)] [LocallyFiniteOrder (Subtype q)]
    {a b : α} (hμ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → mu 𝕜 s t = (-1) ^ (grade ℕ t - grade ℕ s))
    (hpq : ∀ x, a < x → x < b → (q x ↔ ¬p x)) (hpa : p a) (hqa : q a) (hqb : q b)
    {x : Subtype q} (hax : a ≤ x) (hxb : (x : α) ≤ b) :
    ∑ y ∈ Icc (⟨a, hqa⟩ : Subtype q) x, muTwist 𝕜 p ⟨a, hpa⟩ y =
      (-1) ^ grade ℕ a * ((-1) ^ grade ℕ (x : α) * muExtend 𝕜 p ⟨a, hpa⟩ x) := by
  classical
  rw [sum_Icc_subtype, sum_filter_of_ne]
  · simp_rw [muTwist, ← mul_sum]
    rw [sum_Icc_neg_one_pow_grade_mul_sum_Icc hax fun y hay hyx => hμ y x hay hyx hxb]
  · intro y hy hy0
    obtain ⟨hay, hyx⟩ := mem_Icc.1 hy
    by_contra hqy
    have hay' : a ≠ y := fun h => hqy (h ▸ hqa)
    have hyb : y ≠ b := fun h => hqy (h ▸ hqb)
    have hpy : p y := not_not.1 fun hpy =>
      hqy ((hpq y (hay.lt_of_ne hay') ((hyx.trans hxb).lt_of_ne hyb)).2 hpy)
    exact hy0 (muTwist_coe_of_ne (a := ⟨a, hpa⟩) (x := ⟨y, hpy⟩) (by simpa using hay'))

/-- **Complementary subposets of an Eulerian interval** [Stanley, *Enumerative Combinatorics* 1,
Proposition 3.16.5]: let `a ≠ b` be elements of a locally finite poset graded by `ℕ`, with
`μ(s, t) = (-1)^(ρ(t) - ρ(s))` for all `a ≤ s ≤ t ≤ b`, where `ρ` is the grade. If the subposets
`Q = {x // p x}` and `Q' = {x // q x}` contain `a` and `b`, and every `x` with `a < x < b` lies in
exactly one of them, then `μ_Q(a, b) = (-1)^(ρ(b) - ρ(a) + 1) μ_{Q'}(a, b)`. -/
theorem mu_subtype_eq_neg_one_pow_mul_mu_subtype {p q : α → Prop}
    [LocallyFiniteOrder (Subtype p)] [DecidableEq (Subtype p)]
    [LocallyFiniteOrder (Subtype q)] [DecidableEq (Subtype q)] {a b : α} (hab : a ≠ b)
    (hμ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → mu 𝕜 s t = (-1) ^ (grade ℕ t - grade ℕ s))
    (hpq : ∀ x, a < x → x < b → (q x ↔ ¬p x)) (hpa : p a) (hpb : p b) (hqa : q a) (hqb : q b) :
    mu 𝕜 (⟨a, hpa⟩ : Subtype p) ⟨b, hpb⟩ =
      (-1) ^ (grade ℕ b - grade ℕ a + 1) * mu 𝕜 (⟨a, hqa⟩ : Subtype q) ⟨b, hqb⟩ := by
  classical
  by_cases hle : a ≤ b
  swap
  · rw [apply_eq_zero_of_not_le (by simpa using hle), apply_eq_zero_of_not_le (by simpa using hle),
      mul_zero]
  have hle' : (⟨a, hqa⟩ : Subtype q) ≤ ⟨b, hqb⟩ := hle
  -- On `Q' \ {b}` the function `muTwist` satisfies the recursion that determines `μ_{Q'}(a, ·)`.
  have hQ' : ∀ y ∈ Ico (⟨a, hqa⟩ : Subtype q) ⟨b, hqb⟩,
      mu 𝕜 ⟨a, hqa⟩ y = muTwist 𝕜 p ⟨a, hpa⟩ y := by
    intro y hy
    obtain ⟨hay, hyb⟩ := mem_Ico.1 hy
    refine mu_eq_of_sum_Icc_eq (g := fun y : Subtype q => muTwist 𝕜 p ⟨a, hpa⟩ y) hay
      fun x hax hxy => ?_
    have hxb : (x : α) < b := hxy.trans_lt hyb
    rw [sum_Icc_muTwist hμ hpq hpa hqa hqb hax hxb.le]
    split_ifs with h
    · subst h
      rw [muExtend_coe ⟨a, hpa⟩ ⟨a, hpa⟩, mu_self, neg_one_pow_mul_neg_one_pow_mul]
    · have hax' : a < x := lt_of_le_of_ne hax fun h' => h (Subtype.ext h')
      rw [muExtend_of_not _ ((hpq x hax' hxb).1 x.property), mul_zero, mul_zero]
  -- Since `muTwist` vanishes at `b`, its sum over `[a, b]` in `Q'` is `-μ_{Q'}(a, b)`.
  have hb := sum_Icc_muTwist hμ hpq hpa hqa hqb (x := ⟨b, hqb⟩) hle le_rfl
  rw [Icc_eq_cons_Ico hle', sum_cons,
    muTwist_coe_of_ne (a := ⟨a, hpa⟩) (x := ⟨b, hpb⟩) (by simpa using hab), zero_add,
    ← sum_congr rfl hQ', muExtend_coe ⟨a, hpa⟩ ⟨b, hpb⟩] at hb
  rw [mu_eq_neg_sum_Ico_of_ne (a := (⟨a, hqa⟩ : Subtype q)) (by simpa using hab), hb,
    ← mul_assoc ((-1) ^ grade ℕ a), ← pow_add, neg_one_pow_add_eq_sub (grade_mono hle)]
  simp [pow_succ]

end Interval

/-- **Complementary subposets of an Eulerian poset** [Stanley, *Enumerative Combinatorics* 1,
Proposition 3.16.5]: let `P` be a finite bounded graded poset with `⊥ ≠ ⊤` that is Eulerian, that
is, `μ(s, t) = (-1)^(ρ(t) - ρ(s))` for all `s ≤ t`, where `ρ` is the grade, and let `n = ρ(⊤)` be
its rank. If `Q ⊆ P` contains `⊥` and `⊤`, and `Q' = (P \ Q) ∪ {⊥, ⊤}`, then
`μ_Q(⊥, ⊤) = (-1)^(n + 1) μ_{Q'}(⊥, ⊤)`. For `⊥ = ⊤` both Möbius values are `1` and `n = 0`, so the
formula would read `1 = -1`. -/
theorem mu_subposet_compl {𝕜 P : Type*} [Ring 𝕜] [PartialOrder P] [Fintype P] [DecidableEq P]
    [LocallyFiniteOrder P] [BoundedOrder P] [GradeMinOrder ℕ P]
    (hP : ∀ s t : P, s ≤ t → mu 𝕜 s t = (-1) ^ (grade ℕ t - grade ℕ s)) (hne : (⊥ : P) ≠ ⊤)
    {Q : Finset P} [LocallyFiniteOrder Q] [LocallyFiniteOrder (Qᶜ ∪ {⊥, ⊤} : Finset P)]
    (h0 : ⊥ ∈ Q) (h1 : ⊤ ∈ Q) :
    mu 𝕜 (⟨⊥, h0⟩ : Q) ⟨⊤, h1⟩ =
      (-1) ^ (grade ℕ (⊤ : P) + 1) *
        mu 𝕜 (⟨⊥, by simp⟩ : (Qᶜ ∪ {⊥, ⊤} : Finset P)) ⟨⊤, by simp⟩ := by
  have h := mu_subtype_eq_neg_one_pow_mul_mu_subtype (𝕜 := 𝕜) (p := (· ∈ Q))
    (q := (· ∈ Qᶜ ∪ {⊥, ⊤})) hne (fun s t _ hst _ => hP s t hst)
    (fun x hx hx' => by simp [hx.ne', hx'.ne]) h0 h1 (by simp) (by simp)
  have hbot : grade ℕ (⊥ : P) = 0 := grade_bot
  rwa [hbot, Nat.sub_zero] at h

end TauCeti
