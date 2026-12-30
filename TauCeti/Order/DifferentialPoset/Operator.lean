/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Defs
public import TauCeti.Order.DifferentialPoset.Basic

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.Algebra.BigOperators.Finprod

/-!
# The up and down operators of a differential poset

A function `f` on a poset `P` is the coefficient vector of a formal, possibly infinite, combination
of elements of `P`. The *up operator* `U` sends `f` to the function whose value at `t` is the sum of
`f` over the elements covered by `t`, and the *down operator* `D` sends `f` to the function whose
value at `t` is the sum of `f` over the elements covering `t`. On a basis vector `s`, the operator
`U` gives the sum of the elements covering `s`, and `D` the sum of the elements covered by `s`.

This file proves Stanley's characterization of differential posets: a graded poset with finite
principal down-sets is `r`-differential if and only if `D U - U D = r`. The values of `D U f` and
`U D f` at `t` are the sums of `f v`, weighted by the numbers of common upper covers and of common
lower covers of `t` and `v`, so the commutation relation compares these numbers.

## Main definitions

* `TauCeti.upOp`, `TauCeti.downOp`: the up and down operators on functions with values in a
  commutative additive monoid.

## Main results

* `TauCeti.downOp_upOp_apply`, `TauCeti.upOp_downOp_apply`: the two composites in terms of the
  numbers of common covers.
* `TauCeti.finsum_upOp_smul`, `TauCeti.finsum_downOp_smul`: the up and down operators are adjoint.
* `TauCeti.IsDifferential.downOp_upOp`: in an `r`-differential poset, `D (U f) = U (D f) + r • f`,
  for functions with values in any commutative additive monoid.
* `TauCeti.IsDifferential.finsum_upOp`: in an `r`-differential poset, `∑ U f = ∑ D f + r • ∑ f` for
  functions `f` with finite support.
* `TauCeti.IsDifferential.downOp_succ_of_succ_eq_upOp_add`: in an `r`-differential poset, if
  `D (w 0) = 0` and `w (n + 1) = U (w n) + E (w n)`, where `E` commutes with `D` and with natural
  multiples, then `D (w (n + 1)) = r (n + 1) w n`.
* `TauCeti.isDifferential_iff_downOp_upOp_sub`: for `r > 0`, a graded poset with finite principal
  down-sets is `r`-differential if and only if `D (U f) - U (D f) = r • f` for all functions `f`
  with values in a fixed ring of characteristic zero, such as `ℤ`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Section 3.21, Proposition 3.21.3.
* R. P. Stanley, *Differential posets*, J. Amer. Math. Soc. 1 (1988), 919–961.
-/

public section

open Function OrderDual Set

namespace TauCeti

variable {P M : Type*}

section Operators

variable [Preorder P] [AddCommMonoid M]

/-- The **up operator**: the value of `upOp f` at `t` is the sum of `f` over the elements covered
by `t`. The sum is a `finsum`, so it is meaningful when `t` has finitely many lower covers. -/
noncomputable def upOp (f : P → M) (t : P) : M :=
  ∑ᶠ s ∈ {s | s ⋖ t}, f s

/-- The **down operator**: the value of `downOp f` at `t` is the sum of `f` over the elements
covering `t`. The sum is a `finsum`, so it is meaningful when `t` has finitely many upper covers. -/
noncomputable def downOp (f : P → M) (t : P) : M :=
  ∑ᶠ u ∈ {u | t ⋖ u}, f u

/-- The value of the up operator at `t` is the sum over the lower covers of `t`. -/
theorem upOp_apply (f : P → M) (t : P) : upOp f t = ∑ᶠ s ∈ {s | s ⋖ t}, f s := (rfl)

/-- The value of the down operator at `t` is the sum over the upper covers of `t`. -/
theorem downOp_apply (f : P → M) (t : P) : downOp f t = ∑ᶠ u ∈ {u | t ⋖ u}, f u := (rfl)

/-- The up operator of the order dual is the down operator. -/
theorem upOp_comp_ofDual (f : P → M) :
    upOp (f ∘ ofDual) = downOp f ∘ ofDual := by
  funext t
  rw [comp_apply, upOp_apply, downOp_apply,
    ← finsum_comp_equiv ofDual (f := fun u ↦ ∑ᶠ _ : u ∈ {u | ofDual t ⋖ u}, f u)]
  simp [← ofDual_covBy_ofDual_iff]

/-- The down operator of the order dual is the up operator. -/
theorem downOp_comp_ofDual (f : P → M) :
    downOp (f ∘ ofDual) = upOp f ∘ ofDual := by
  funext t
  rw [comp_apply, upOp_apply, downOp_apply,
    ← finsum_comp_equiv ofDual (f := fun u ↦ ∑ᶠ _ : u ∈ {u | u ⋖ ofDual t}, f u)]
  simp [← ofDual_covBy_ofDual_iff]

@[simp]
theorem upOp_zero : upOp (0 : P → M) = 0 := by
  funext t
  simp [upOp_apply]

@[simp]
theorem downOp_zero : downOp (0 : P → M) = 0 := by
  funext t
  simp [downOp_apply]

/-- The up operator is additive when every element has finitely many lower covers. -/
theorem upOp_add (h : ∀ t : P, {s | s ⋖ t}.Finite) (f g : P → M) :
    upOp (f + g) = upOp f + upOp g :=
  funext fun t ↦ finsum_mem_add_distrib (h t)

/-- The down operator is additive when every element has finitely many upper covers. -/
theorem downOp_add (h : ∀ t : P, {u | t ⋖ u}.Finite) (f g : P → M) :
    downOp (f + g) = downOp f + downOp g :=
  funext fun t ↦ finsum_mem_add_distrib (h t)

/-- The up operator commutes with scalars when every element has finitely many lower covers. -/
theorem upOp_smul {R : Type*} [DistribSMul R M] (h : ∀ t : P, {s | s ⋖ t}.Finite) (c : R)
    (f : P → M) : upOp (c • f) = c • upOp f :=
  funext fun t ↦ (smul_finsum_mem (h t)).symm

/-- The down operator commutes with scalars when every element has finitely many upper covers. -/
theorem downOp_smul {R : Type*} [DistribSMul R M] (h : ∀ t : P, {u | t ⋖ u}.Finite) (c : R)
    (f : P → M) : downOp (c • f) = c • downOp f :=
  funext fun t ↦ (smul_finsum_mem (h t)).symm

/-- The up operator sends the basis vector at `s` to the sum of the elements covering `s`. -/
@[simp]
theorem upOp_single_apply [DecidableEq P] (s t : P) [Decidable (s ⋖ t)] (x : M) :
    upOp (Pi.single s x) t = if s ⋖ t then x else 0 := by
  rw [upOp_apply, finsum_eq_single _ s fun u hu ↦ by simp [hu]]
  simp [finsum_eq_if]

/-- The down operator sends the basis vector at `s` to the sum of the elements covered by `s`. -/
@[simp]
theorem downOp_single_apply [DecidableEq P] (s t : P) [Decidable (t ⋖ s)] (x : M) :
    downOp (Pi.single s x) t = if t ⋖ s then x else 0 := by
  rw [downOp_apply, finsum_eq_single _ s fun u hu ↦ by simp [hu]]
  simp [finsum_eq_if]

/-- The value of `U f` at a least element is `0`, since such an element covers nothing. -/
@[simp]
theorem upOp_apply_bot [OrderBot P] (f : P → M) : upOp f ⊥ = 0 := by
  simp [upOp_apply]

/-- The down operator kills the basis vector at a least element, which covers nothing. -/
@[simp]
theorem downOp_single_bot [OrderBot P] [DecidableEq P] (x : M) :
    downOp (Pi.single ⊥ x : P → M) = 0 := by
  classical
  funext t
  simp [downOp_single_apply]

/-- The value of `D U f` at `t` is the sum of the values `f v`, each weighted by the number of
common upper covers of `t` and `v`. -/
theorem downOp_upOp_apply {t : P} (ht : {u | t ⋖ u}.Finite)
    (h : ∀ u, t ⋖ u → {v | v ⋖ u}.Finite) (f : P → M) :
    downOp (upOp f) t = ∑ᶠ v, {u | t ⋖ u ∧ v ⋖ u}.ncard • f v := by
  classical
  let g (u v : P) : M := if t ⋖ u ∧ v ⋖ u then f v else 0
  have hg : HasFiniteSupport (uncurry g) := by
    refine (ht.biUnion fun u hu ↦ (h u hu).image (Prod.mk u)).subset fun x hx ↦ ?_
    obtain ⟨h₁, h₂⟩ : t ⋖ x.1 ∧ x.2 ⋖ x.1 := by
      by_contra hc
      exact hx (ite_eq_right hc)
    exact mem_biUnion h₁ ⟨x.2, h₂, rfl⟩
  calc downOp (upOp f) t = ∑ᶠ u, ∑ᶠ v, g u v := by
        refine finsum_congr fun u ↦ ?_
        by_cases hu : t ⋖ u <;> simp [g, hu, upOp_apply, finsum_eq_if]
    _ = ∑ᶠ v, ∑ᶠ u, g u v := finsum_comm hg
    _ = ∑ᶠ v, {u | t ⋖ u ∧ v ⋖ u}.ncard • f v := by
        refine finsum_congr fun v ↦ ?_
        rw [← finsum_mem_const]
        simp [g, finsum_eq_if]

/-- The value of `U D f` at `t` is the sum of the values `f v`, each weighted by the number of
common lower covers of `t` and `v`. -/
theorem upOp_downOp_apply {t : P} (ht : {u | u ⋖ t}.Finite)
    (h : ∀ u, u ⋖ t → {v | u ⋖ v}.Finite) (f : P → M) :
    upOp (downOp f) t = ∑ᶠ v, {u | u ⋖ t ∧ u ⋖ v}.ncard • f v := by
  have hdual := downOp_upOp_apply (t := toDual t) (f := f ∘ ofDual)
    ((ht.preimage ofDual.injective.injOn).subset fun u hu ↦ hu.ofDual) fun u hu ↦
      ((h (ofDual u) hu.ofDual).preimage ofDual.injective.injOn).subset
        fun v hv ↦ hv.ofDual
  rw [upOp_comp_ofDual, downOp_comp_ofDual, comp_apply, ofDual_toDual] at hdual
  rw [hdual, ← finsum_comp_equiv toDual]
  refine finsum_congr fun v ↦ ?_
  rw [← ncard_preimage_of_injective_subset_range toDual.injective (by simp)]
  simp

/-- The up operator is adjoint to the down operator: summing over the covers `s ⋖ t`, by `t` or by
`s`, gives `∑ (U f) t • g t = ∑ f s • (D g) s` when `f` has finite support and the elements of its
support have finitely many upper covers. -/
theorem finsum_upOp_smul {R : Type*} [Semiring R] [Module R M] {f : P → R}
    (hf : HasFiniteSupport f) (h : ∀ s ∈ support f, {u | s ⋖ u}.Finite) (g : P → M) :
    ∑ᶠ t, upOp f t • g t = ∑ᶠ s, f s • downOp g s := by
  classical
  let F (s t : P) : M := if s ⋖ t then f s • g t else 0
  have hF : HasFiniteSupport (uncurry F) := by
    refine (hf.biUnion fun s hs ↦ (h s hs).image (Prod.mk s)).subset fun x hx ↦ ?_
    have hx' : x.1 ⋖ x.2 := by
      by_contra hc
      exact hx (ite_eq_right hc)
    have hfx : f x.1 ≠ 0 := fun h0 ↦ hx (by simp [F, uncurry, h0])
    exact mem_biUnion hfx ⟨x.2, hx', rfl⟩
  calc ∑ᶠ t, upOp f t • g t = ∑ᶠ t, ∑ᶠ s, F s t := by
        refine finsum_congr fun t ↦ ?_
        rw [upOp_apply, finsum_mem_def, finsum_smul' <| hf.subset <|
          support_indicator.trans_subset inter_subset_right]
        exact finsum_congr fun s ↦ by by_cases hs : s ⋖ t <;> simp [F, hs]
    _ = ∑ᶠ s, ∑ᶠ t, F s t := (finsum_comm hF).symm
    _ = ∑ᶠ s, f s • downOp g s := by
        refine finsum_congr fun s ↦ ?_
        by_cases hs : f s = 0
        · simp [F, hs]
        rw [downOp_apply, smul_finsum_mem (h s hs)]
        exact finsum_congr fun t ↦ by by_cases ht : s ⋖ t <;> simp [F, ht]

/-- The down operator is adjoint to the up operator: summing over the covers `s ⋖ t`, by `s` or by
`t`, gives `∑ (D f) s • g s = ∑ f t • (U g) t` when `f` has finite support and the elements of its
support have finitely many lower covers. -/
theorem finsum_downOp_smul {R : Type*} [Semiring R] [Module R M] {f : P → R}
    (hf : HasFiniteSupport f) (h : ∀ t ∈ support f, {s | s ⋖ t}.Finite) (g : P → M) :
    ∑ᶠ s, downOp f s • g s = ∑ᶠ t, f t • upOp g t := by
  have hdual := finsum_upOp_smul (f := f ∘ ofDual) (g := g ∘ ofDual)
    ((hf.preimage ofDual.injective.injOn).subset fun _ ht ↦ ht) fun t ht ↦
      ((h (ofDual t) ht).preimage ofDual.injective.injOn).subset fun _ hu ↦ hu.ofDual
  rw [upOp_comp_ofDual, downOp_comp_ofDual] at hdual
  rw [← finsum_comp_equiv ofDual, ← finsum_comp_equiv ofDual (f := fun t ↦ f t • upOp g t)]
  exact hdual

/-- The value of `D U` at the basis vector of `s`, read at `t`, counts the common upper covers of
`s` and `t`. No finiteness is needed: both sides are `0` if there are infinitely many. -/
theorem downOp_upOp_single_apply [DecidableEq P] (s t : P) (x : M) :
    downOp (upOp (Pi.single s x)) t = {u | t ⋖ u ∧ s ⋖ u}.ncard • x := by
  classical
  rw [downOp_apply, ← finsum_mem_const]
  simp [upOp_single_apply, finsum_eq_if, ite_and]

/-- The value of `U D` at the basis vector of `s`, read at `t`, counts the common lower covers of
`s` and `t`. No finiteness is needed: both sides are `0` if there are infinitely many. -/
theorem upOp_downOp_single_apply [DecidableEq P] (s t : P) (x : M) :
    upOp (downOp (Pi.single s x)) t = {u | u ⋖ t ∧ u ⋖ s}.ncard • x := by
  classical
  rw [upOp_apply, ← finsum_mem_const]
  simp [downOp_single_apply, finsum_eq_if, ite_and]

end Operators

section Commutation

variable [PartialOrder P] [OrderBot P] {r : ℕ}

/-- **The commutation relation of a differential poset**: in an `r`-differential poset the up
operator `U` and the down operator `D` satisfy `D U = U D + r`. -/
theorem IsDifferential.downOp_upOp [AddCommMonoid M] (hP : IsDifferential P r) (f : P → M) :
    downOp (upOp f) = upOp (downOp f) + r • f := by
  classical
  funext t
  have hfin : HasFiniteSupport fun v ↦ {u | u ⋖ t ∧ u ⋖ v}.ncard • f v := by
    refine ((hP.finite_lowerCovers t).biUnion fun u _ ↦ hP.finite_upperCovers u).subset
      fun v hv ↦ ?_
    obtain ⟨u, hut, huv⟩ := nonempty_of_ncard_ne_zero (left_ne_zero_of_smul hv)
    exact mem_biUnion hut huv
  rw [Pi.add_apply, Pi.smul_apply,
    downOp_upOp_apply (hP.finite_upperCovers t) fun u _ ↦ hP.finite_lowerCovers u,
    upOp_downOp_apply (hP.finite_lowerCovers t) fun u _ ↦ hP.finite_upperCovers u,
    ← finsum_single t (r • f t),
    ← finsum_add_distrib hfin ((finite_singleton t).subset Pi.support_single_subset)]
  refine finsum_congr fun v ↦ ?_
  obtain rfl | hv := eq_or_ne v t
  · simp [hP.ncard_upperCovers, add_smul]
  · simp [hv, hP.ncard_commonUpperCovers hv.symm]

/-- In an `r`-differential poset, let `w` be a sequence of functions with `D (w 0) = 0` and
`w (n + 1) = U (w n) + E (w n)`, where `E` commutes with the down operator `D` and with natural
multiples. Then `D` lowers the sequence: `D (w (n + 1)) = r (n + 1) w n`. -/
theorem IsDifferential.downOp_succ_of_succ_eq_upOp_add [AddCommMonoid M] (hP : IsDifferential P r)
    {E : (P → M) → P → M} (hE : ∀ f, downOp (E f) = E (downOp f))
    (hE_smul : ∀ (c : ℕ) (f : P → M), E (c • f) = c • E f) {w : ℕ → P → M}
    (h₀ : downOp (w 0) = 0) (hw : ∀ n, w (n + 1) = upOp (w n) + E (w n)) (n : ℕ) :
    downOp (w (n + 1)) = (r * (n + 1)) • w n := by
  have hstep (n : ℕ) :
      downOp (w (n + 1)) = upOp (downOp (w n)) + E (downOp (w n)) + r • w n := by
    rw [hw, downOp_add hP.finite_upperCovers, hP.downOp_upOp, hE, add_right_comm]
  induction n with
  | zero =>
    have hE₀ : E 0 = 0 := by simpa using hE_smul 0 0
    simp [hstep, h₀, hE₀]
  | succ n ih =>
    calc downOp (w (n + 1 + 1))
        = upOp (downOp (w (n + 1))) + E (downOp (w (n + 1))) + r • w (n + 1) := hstep (n + 1)
      _ = (r * (n + 1)) • (upOp (w n) + E (w n)) + r • w (n + 1) := by
          rw [ih, upOp_smul hP.finite_lowerCovers, hE_smul, smul_add]
      _ = (r * (n + 1 + 1)) • w (n + 1) := by rw [← hw, ← add_smul, ← mul_add_one]

/-- In an `r`-differential poset, every element has `r` more upper covers than lower covers, so for
a function `f` with finite support the sum of the values of `U f` is the sum of the values of `D f`
plus `r` times the sum of the values of `f`. -/
theorem IsDifferential.finsum_upOp {R : Type*} [Semiring R] (hP : IsDifferential P r) {f : P → R}
    (hf : HasFiniteSupport f) :
    ∑ᶠ t, upOp f t = ∑ᶠ t, downOp f t + r • ∑ᶠ t, f t := by
  have hone (t : P) : downOp (1 : P → R) t = upOp (1 : P → R) t + r • 1 := by
    simp only [downOp_apply, upOp_apply, Pi.one_apply, finsum_mem_const, hP.ncard_upperCovers,
      add_smul]
  calc ∑ᶠ t, upOp f t
      = ∑ᶠ t, upOp f t • (1 : P → R) t := by simp
    _ = ∑ᶠ t, f t • downOp (1 : P → R) t :=
        finsum_upOp_smul hf (fun s _ ↦ hP.finite_upperCovers s) _
    _ = ∑ᶠ t, (f t • upOp (1 : P → R) t + r • f t) :=
        finsum_congr fun t ↦ by rw [hone, smul_add, smul_comm (f t) r, smul_eq_mul _ 1, mul_one]
    _ = ∑ᶠ t, f t • upOp (1 : P → R) t + ∑ᶠ t, r • f t :=
        finsum_add_distrib (hf.subset fun t ht ↦ left_ne_zero_of_smul ht)
          (hf.subset fun t ht ↦ right_ne_zero_of_smul ht)
    _ = ∑ᶠ t, downOp f t + r • ∑ᶠ t, f t := by
        rw [← finsum_downOp_smul hf fun s _ ↦ hP.finite_lowerCovers s, smul_finsum' _ hf]
        simp

/-- **Stanley's characterization of differential posets.** Let `r` be positive and let `P` be a
graded poset with a least element and finite principal down-sets. Then `P` is `r`-differential if
and only if the up operator `U` and the down operator `D` satisfy `D U - U D = r` on all functions
with values in `R`, where `R` is any additive commutative group with one of characteristic zero, for
instance `ℤ` or any ring of characteristic zero. -/
theorem isDifferential_iff_downOp_upOp_sub (R : Type*) [AddCommGroupWithOne R] [CharZero R]
    (hr : 0 < r) (hfin : ∀ t : P, (Iic t).Finite)
    (hgr : ∃ ρ : P → ℕ, ρ ⊥ = 0 ∧ ∀ a b : P, a ⋖ b → ρ b = ρ a + 1) :
    IsDifferential P r ↔ ∀ f : P → R, downOp (upOp f) - upOp (downOp f) = r • f := by
  classical
  refine ⟨fun hP f ↦ by rw [hP.downOp_upOp, add_sub_cancel_left], fun h ↦ ?_⟩
  have hlow (t : P) : {s | s ⋖ t}.Finite := (hfin t).subset fun _ hs ↦ hs.le
  -- Evaluate the relation on the basis vector at `s`.
  have key (s t : P) : {u | t ⋖ u ∧ s ⋖ u}.ncard =
      {u | u ⋖ t ∧ u ⋖ s}.ncard + if t = s then r else 0 := by
    have hst := congrFun (h (Pi.single s 1)) t
    rw [Pi.sub_apply, downOp_upOp_single_apply, upOp_downOp_single_apply, sub_eq_iff_eq_add',
      Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero] at hst
    simp only [nsmul_one] at hst
    exact mod_cast hst
  have hcard (t : P) : {u | t ⋖ u}.ncard = {s | s ⋖ t}.ncard + r := by simpa using key t t
  have hup (t : P) : {u | t ⋖ u}.Finite := finite_of_ncard_pos (by have := hcard t; lia)
  refine ⟨hr, hfin, hgr, fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · rw [← (hup t).cast_ncard_eq, ← (hlow t).cast_ncard_eq, hcard t, Nat.cast_add]
  · rw [← ((hup s).subset fun _ hu ↦ And.left hu).cast_ncard_eq,
      ← ((hlow s).subset fun _ hu ↦ And.left hu).cast_ncard_eq, key t s, ite_eq_right hst, add_zero]

end Commutation

end TauCeti
