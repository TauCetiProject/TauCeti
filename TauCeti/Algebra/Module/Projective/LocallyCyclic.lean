/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.Set.Countable

/-!
# Projective locally cyclic modules

A module `M` over a semiring `A` is *locally cyclic* when its cyclic submodules `A ∙ x` form a
directed family, that is, when every finitely generated submodule of `M` lies in a cyclic one.
For instance, a module that is the union of a chain of cyclic submodules is locally cyclic
(`Submodule.directed_span_singleton_of_iSup_eq_top`), and so is the fraction field of a
commutative domain.

Over a semiring without zero divisors, a nonzero linear functional on a locally cyclic module
vanishes at no nonzero element (`LinearMap.eq_zero_of_apply_eq_zero_of_directed`). So in a dual
basis of a projective locally cyclic module, the coordinate functionals that do not vanish at a
fixed nonzero element are the only nonzero ones. Hence the module is finitely generated, and then
cyclic (`Module.Projective.isPrincipal_top_of_directed`). Conversely, a cyclic module `A ∙ x` that
is torsion-free over a domain is free of rank at most one (`Submodule.projective_span_singleton`).
So a torsion-free locally cyclic module over a domain is projective exactly when it is cyclic
(`Module.Projective.iff_isPrincipal_top_of_directed`). This is the projective dimension `0` case
of Osofsky's computation of the projective dimension of such modules from the number of
generators they need.

## Main results

* `Submodule.directed_span_singleton_of_iSup_eq_top`: a directed union of cyclic submodules is
  locally cyclic.
* `Submodule.exists_monotone_iSup_span_singleton_eq_top_of_directed`: a countably generated
  locally cyclic module is the union of an increasing sequence of cyclic submodules.
* `LinearMap.eq_zero_of_apply_eq_zero_of_directed`: over a semiring without zero divisors, a
  linear functional on a locally cyclic module that vanishes at a nonzero element is zero.
* `Module.Projective.isPrincipal_top_of_directed`: over a semiring without zero divisors, a
  projective locally cyclic module is cyclic.
* `Module.Projective.iff_isPrincipal_top_of_directed`: a torsion-free locally cyclic module over a
  domain is projective if and only if it is cyclic.

## References

* B. L. Osofsky, *Homological dimension and the continuum hypothesis*, Trans. Amer. Math. Soc.
  132 (1968), 217–230, Lemma 7.3, p. 227, for a countable chain of cyclic submodules over a ring
  with no zero divisors.
* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Theorem 4.9, p. 438, the case `n = -1`.
-/

public section

variable {A M : Type*}

namespace Submodule

section Semiring

variable [Semiring A] [AddCommMonoid M] [Module A M]

/-- If `M` is the union of a directed family of cyclic submodules `A ∙ a i`, for instance of a
chain of them, then `M` is locally cyclic: its cyclic submodules form a directed family. -/
theorem directed_span_singleton_of_iSup_eq_top {ι : Type*} {a : ι → M}
    (hdir : Directed (· ≤ ·) fun i ↦ A ∙ a i) (htop : ⨆ i, A ∙ a i = ⊤) :
    Directed (· ≤ ·) fun x : M ↦ A ∙ x := by
  cases isEmpty_or_nonempty ι
  · -- Over an empty family `M` is zero, so any element bounds any two.
    have h0 (x : M) : x = 0 := by
      simpa using (htop ▸ mem_top : x ∈ ⨆ i, A ∙ a i)
    exact fun x y ↦ ⟨x, le_rfl, by rw [h0 x, h0 y]⟩
  have hmem (x : M) : ∃ i, x ∈ A ∙ a i :=
    (mem_iSup_of_directed _ hdir).mp (htop ▸ mem_top)
  intro x y
  obtain ⟨i, hi⟩ := hmem x
  obtain ⟨j, hj⟩ := hmem y
  obtain ⟨k, hik, hjk⟩ := hdir i j
  exact ⟨a k, (span_singleton_le_iff_mem _ _).mpr (hik hi),
    (span_singleton_le_iff_mem _ _).mpr (hjk hj)⟩

/-- A countably generated locally cyclic module is the union of an increasing sequence of cyclic
submodules. -/
theorem exists_monotone_iSup_span_singleton_eq_top_of_directed
    (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x) {s : Set M} (hs : s.Countable)
    (hspan : span A s = ⊤) :
    ∃ z : ℕ → M, Monotone (fun n ↦ A ∙ z n) ∧ ⨆ n, A ∙ z n = ⊤ := by
  obtain ⟨g, hg⟩ := (hs.insert 0).exists_eq_range (Set.insert_nonempty 0 s)
  have h' : ∀ x y : M, ∃ w, A ∙ x ≤ A ∙ w ∧ A ∙ y ≤ A ∙ w := h
  choose w hw₁ hw₂ using h'
  -- `z (n + 1)` bounds `z n` and the generator `g (n + 1)`.
  let z : ℕ → M := fun n ↦ Nat.rec (g 0) (fun n zn ↦ w zn (g (n + 1))) n
  have hz (n : ℕ) : z (n + 1) = w (z n) (g (n + 1)) := rfl
  have hg_le (n : ℕ) : A ∙ g n ≤ A ∙ z n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact hz n ▸ hw₂ _ _
  refine ⟨z, monotone_nat_of_le_succ fun n ↦ hz n ▸ hw₁ _ _,
    top_le_iff.mp (hspan ▸ span_le.mpr fun x hx ↦ ?_)⟩
  obtain ⟨n, rfl⟩ : x ∈ Set.range g := hg ▸ Set.mem_insert_of_mem 0 hx
  exact mem_iSup_of_mem n (hg_le n (mem_span_singleton_self _))

end Semiring

/-- A cyclic submodule `A ∙ x` of a torsion-free module over a domain is projective: it is zero or
isomorphic to `A`. -/
instance projective_span_singleton [Ring A] [IsDomain A] [AddCommGroup M] [Module A M]
    [Module.IsTorsionFree A M] (x : M) :
    Module.Projective A (A ∙ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [span_singleton_eq_bot.mpr rfl]
    infer_instance
  exact .of_equiv' (LinearEquiv.toSpanNonzeroSingleton A M x hx)

end Submodule

namespace LinearMap

variable [Semiring A] [AddCommMonoid M] [Module A M]

/-- Over a semiring without zero divisors, a linear functional on a locally cyclic module that
vanishes at a nonzero element is zero: a nonzero linear functional on such a module vanishes only
at zero. -/
theorem eq_zero_of_apply_eq_zero_of_directed [NoZeroDivisors A] (f : M →ₗ[A] A)
    (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x) {x : M} (hx : x ≠ 0) (hfx : f x = 0) : f = 0 := by
  ext y
  -- Write `x = a • z` and `y = b • z` for a common `z`; then `0 = f x = a * f z` with `a ≠ 0`.
  obtain ⟨z, hxz, hyz⟩ := h x y
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.span_singleton_le_iff_mem _ _).mp hxz)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.span_singleton_le_iff_mem _ _).mp hyz)
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hfz : f z = 0 := (mul_eq_zero.mp (by simpa using hfx)).resolve_left ha
  simp [hfz]

end LinearMap

namespace Module.Projective

section Semiring

variable [Semiring A] [AddCommMonoid M] [Module A M]

open Submodule in
/-- Over a semiring without zero divisors, a projective locally cyclic module is cyclic. -/
theorem isPrincipal_top_of_directed [NoZeroDivisors A] [Module.Projective A M]
    (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x) : (⊤ : Submodule A M).IsPrincipal := by
  obtain _ | _ := subsingleton_or_nontrivial M
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  classical
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹_›
  -- The coordinate functionals `y ↦ s y m` that vanish at `x` vanish identically, so every
  -- element `y = ∑ s y m • m` lies in the span of the finite support `T` of `s x`.
  let T := (s x).support
  have hT : ⊤ ≤ span A (T : Set M) := by
    intro y _
    rw [← hs y, Finsupp.linearCombination_apply]
    refine sum_mem fun m hm ↦ smul_mem _ _ (subset_span ?_)
    by_contra hmT
    have hf := (FunLike.evalLinearMap A (M →₀ A) m ∘ₗ s).eq_zero_of_apply_eq_zero_of_directed
      h hx (Finsupp.notMem_support_iff.mp hmT)
    exact Finsupp.mem_support_iff.mp hm (by simpa using LinearMap.congr_fun hf y)
  -- The finitely many elements of `T` lie in one cyclic submodule `A ∙ z`.
  obtain ⟨z, hz⟩ := h.finset_le T
  refine ⟨z, (top_le_iff.mp (hT.trans (span_le.mpr fun m hm ↦ ?_))).symm⟩
  exact hz m hm (mem_span_singleton_self m)

end Semiring

/-- A torsion-free locally cyclic module over a domain is projective if and only if it is
cyclic. -/
theorem iff_isPrincipal_top_of_directed [Ring A] [IsDomain A] [AddCommGroup M] [Module A M]
    [Module.IsTorsionFree A M]
    (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x) :
    Module.Projective A M ↔ (⊤ : Submodule A M).IsPrincipal :=
  ⟨fun _ ↦ isPrincipal_top_of_directed h, fun ⟨_, hz⟩ ↦
    .of_equiv' ((LinearEquiv.ofEq _ _ hz).symm.trans Submodule.topEquiv)⟩

end Module.Projective
