/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Pi
import TauCeti.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.StdBasis

/-!
# Concatenating independent finite families

These are the finite-tuple versions of the sum-type span and independence
criteria. They allow bases with a common initial block to be used with
Plücker coordinates, whose row indices are `Fin` types. In a product `Πⱼ U j`, a family of the
`a`th factor followed by an independent family vanishing at `a` is independent
(`TauCeti.linearIndependent_fin_append_single`).

Replacing the vector `eᵢ` of the standard basis of `Rⁿ⁺¹` by a vector `b` preserves linear
independence if and only if the coordinate `b i` is right-regular, which over a division ring means
`b i ≠ 0` (`TauCeti.linearIndependent_finCons_single_succAbove_iff`).

Over a semiring, a linear map `p` admits a family indexed by `Fin (finrank K (range p))`
whose images under `p` are independent
(`LinearMap.exists_linearIndependent_comp`, and
`LinearMap.exists_linearIndependent_comp_of_surjective` for a surjective `p`). Together with
`LinearIndependent.fin_append_of_linearIndependent_comp`, this builds independent concatenations
adapted to a linear map.
-/

public section

open Submodule Set

variable {R V : Type*} {p q : ℕ}

/-- A linear equivalence preserves and reflects linear independence of a pair. -/
@[simp] theorem LinearEquiv.linearIndependent_pair_iff [Ring R] [AddCommGroup V] [Module R V]
    {W : Type*} [AddCommGroup W] [Module R W] (A : V ≃ₗ[R] W) {u v : V} :
    LinearIndependent R ![A u, A v] ↔ LinearIndependent R ![u, v] := by
  rw [← Matrix.comp_vec2 A]
  exact A.toLinearMap.linearIndependent_iff A.ker

/-- The span of a concatenation is the sum of the two spans. -/
theorem Submodule.span_range_fin_append [Semiring R] [AddCommMonoid V] [Module R V]
    (x : Fin p → V) (y : Fin q → V) :
    span R (range (Fin.append x y)) = span R (range x) ⊔ span R (range y) := by
  rw [← EquivLike.range_comp (Fin.append x y) finSumFinEquiv]
  -- `erw` unfolds the equivalence coercion to Mathlib's sum eliminator.
  erw [Fin.append_comp_sumElim]
  rw [Sum.elim_range, span_union]

namespace TauCeti

/-- A concatenation is independent exactly when its two parts are independent
and have disjoint spans. -/
theorem linearIndependent_fin_append [Ring R] [AddCommMonoid V] [Module R V]
    {x : Fin p → V} {y : Fin q → V} :
    LinearIndependent R (Fin.append x y) ↔
      LinearIndependent R x ∧ LinearIndependent R y ∧
        Disjoint (span R (range x)) (span R (range y)) := by
  -- Over a ring, an additive commutative monoid with a module structure is a group.
  let _ := Module.addCommMonoidToAddCommGroup R (M := V)
  rw [← linearIndependent_equiv finSumFinEquiv]
  -- `erw` unfolds the equivalence coercion to Mathlib's sum eliminator.
  erw [Fin.append_comp_sumElim]
  simp only [linearIndependent_sum, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- A linearly independent family `u` of `U a`, pushed into `Πⱼ U j` by the inclusion of the `a`th
factor and followed by a linearly independent family `v` of `Πⱼ U j` vanishing at `a`, is linearly
independent: the two families lie in complementary factors. -/
theorem linearIndependent_fin_append_single [Ring R] {ι : Type*} [DecidableEq ι] {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)] {a : ι} {m N : ℕ} {u : Fin m → U a}
    (hu : LinearIndependent R u) {v : Fin N → ((i : ι) → U i)} (hv : LinearIndependent R v)
    (hva : ∀ k, v k a = 0) : LinearIndependent R (Fin.append (LinearMap.single R U a ∘ u) v) := by
  refine linearIndependent_fin_append.2 ⟨hu.map'
    _ (LinearMap.ker_eq_bot.2 fun x y hxy ↦ by simpa using congrFun hxy a), hv, ?_⟩
  -- The first block lies in the `a`th factor, the second vanishes at `a`.
  have h₁ : Submodule.span R (Set.range (LinearMap.single R U a ∘ u)) ≤
      LinearMap.range (LinearMap.single R U a) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun k ↦ LinearMap.mem_range_self _ _)
  have h₂ : Submodule.span R (Set.range v) ≤ LinearMap.ker (LinearMap.proj a) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hva)
  refine Submodule.disjoint_def.2 fun x hx hx' ↦ ?_
  obtain ⟨y, rfl⟩ := h₁ hx
  have hy : y = 0 := by simpa using h₂ hx'
  simp [hy]

/-- A vector `b` of `Rⁿ⁺¹` followed by the standard basis vectors other than `eᵢ` is a linearly
independent family if and only if the coordinate `b i` is right-regular. Over a division ring this
means that `b i ≠ 0`. -/
theorem linearIndependent_finCons_single_succAbove_iff [Ring R] {n : ℕ} {b : Fin (n + 1) → R}
    {i : Fin (n + 1)} :
    LinearIndependent R (Fin.cons b fun j ↦ Pi.single (i.succAbove j) 1 :
      Fin (n + 1) → Fin (n + 1) → R) ↔ IsRightRegular (b i) := by
  rw [isRightRegular_iff_left_eq_zero_of_mul]
  refine ⟨fun h c hc ↦ ?_, fun h ↦ .finCons' _ _ ((Pi.linearIndependent_single_one _ R).comp _
    Fin.succAbove_right_injective) fun c y hy hcy ↦ h c ?_⟩
  · -- If `c * b i = 0`, then `c • b` is a combination of the other vectors.
    refine Fintype.linearIndependent_iff.1 h (Fin.cons c fun j ↦ -(c * b (i.succAbove j))) ?_ 0
    ext k
    cases k using i.succAboveCases <;> simp [Fin.sum_univ_succ, Pi.single_apply, hc]
  · -- The standard basis vectors other than `eᵢ` vanish at `i`.
    have hle : span R (range fun j : Fin n ↦ (Pi.single (i.succAbove j) 1 : Fin (n + 1) → R)) ≤
        LinearMap.ker (LinearMap.proj i) :=
      span_le.2 (range_subset_iff.2 fun j ↦ by simp)
    have hyi : y i = 0 := hle hy
    simpa [hyi] using congrFun hcy i

end TauCeti

namespace LinearIndependent

/-- Eliminate the first vector when right multiplication by its pivot is injective. -/
theorem fin_succ_smul_sub_smul {K E : Type*} [Ring K] [AddCommGroup E]
    [Module K E] {d : ℕ} {f : Fin (d + 1) → E} (hf : LinearIndependent K f)
    (l : E →ₗ[K] K) (h : IsRightRegular (l (f 0))) :
    LinearIndependent K (fun i : Fin d ↦ l (f 0) • f i.succ - l (f i.succ) • f 0) := by
  let w : Fin (d + 1) → K := Fin.cons 1 fun _ ↦ l (f 0)
  have hw : ∀ i, IsRightRegular (w i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact isRegular_one.right
    | succ i => exact h
  let c : Fin (d + 1) → K := Fin.cons 0 fun i ↦ -l (f i.succ)
  have hi := (linearIndependent_add_smul_iff (c := c) (i := 0) (by simp [c])).2
    (hf.smul_of_isRightRegular hw)
  convert hi.comp Fin.succ (Fin.succ_injective d) using 1
  funext i
  simp [w, c, sub_eq_add_neg]

open TauCeti

/-- Restricting the right block of a concatenation along an injection preserves independence. -/
theorem fin_append_comp_right [Semiring R] [AddCommMonoid V] [Module R V] {s : ℕ}
    {x : Fin p → V} {y : Fin q → V} {g : Fin s → Fin q} (hg : Function.Injective g)
    (h : LinearIndependent R (Fin.append x y)) :
    LinearIndependent R (Fin.append x (y ∘ g)) := by
  rw [← linearIndependent_equiv' finSumFinEquiv Fin.append_comp_sumElim] at h ⊢
  simpa only [Sum.elim_comp_map, Function.comp_id] using
    h.comp (Sum.map id g) (Function.injective_id.sumMap hg)

/-- Removing the last block of an independent three-block concatenation
preserves independence. -/
theorem fin_append_left_append [Semiring R] [AddCommMonoid V] [Module R V] {r : ℕ}
    {x : Fin p → V} {y : Fin q → V} {z : Fin r → V}
    (h : LinearIndependent R (Fin.append x (Fin.append y z))) :
    LinearIndependent R (Fin.append x y) := by
  simpa [Function.comp_def] using h.fin_append_comp_right (Fin.castAdd_injective q r)

/-- Removing the middle block of an independent three-block concatenation
preserves independence. -/
theorem fin_append_right_append [Semiring R] [AddCommMonoid V] [Module R V] {r : ℕ}
    {x : Fin p → V} {y : Fin q → V} {z : Fin r → V}
    (h : LinearIndependent R (Fin.append x (Fin.append y z))) :
    LinearIndependent R (Fin.append x z) := by
  simpa [Function.comp_def] using h.fin_append_comp_right (Fin.natAdd_injective r q)

/-- A concatenation is independent when its first block is an independent family in the kernel of
a linear map `f` and the image of its second block under `f` is independent. -/
theorem fin_append_of_linearIndependent_comp [Ring R] [AddCommGroup V] [Module R V] {W : Type*}
    [AddCommGroup W] [Module R W] {x : Fin p → V} {y : Fin q → V} (hx : LinearIndependent R x)
    (f : V →ₗ[R] W) (hfx : ∀ i, f (x i) = 0) (hy : LinearIndependent R (f ∘ y)) :
    LinearIndependent R (Fin.append x y) := by
  refine TauCeti.linearIndependent_fin_append.2
    ⟨hx, hy.of_comp, Submodule.disjoint_def.2 fun z hzx hzy ↦ ?_⟩
  have hfz : f z = 0 := (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦
    LinearMap.mem_ker.2 (hfx i)) : span R (range x) ≤ LinearMap.ker f) hzx
  obtain ⟨l, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hzy
  have hl := Fintype.linearIndependent_iff.1 hy l (by simpa [map_sum, map_smul] using hfz)
  simp [hl]

end LinearIndependent

namespace LinearMap

open Module

variable {K W : Type*} [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

/-- A surjection onto `W` lifts a linearly independent family of size `finrank K W`.
When `W` has infinite rank, this family is empty. -/
theorem exists_linearIndependent_comp_of_surjective {p : V →ₗ[K] W}
    (hp : Function.Surjective p) :
    ∃ a : Fin (finrank K W) → V, LinearIndependent K (p ∘ a) := by
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := W) le_rfl
  obtain ⟨a, rfl⟩ := hp.comp_left b
  exact ⟨a, hb⟩

/-- A linear map `p` admits a family of size `finrank K (range p)` with linearly independent
images. When the range has infinite rank, this family is empty. -/
theorem exists_linearIndependent_comp (p : V →ₗ[K] W) :
    ∃ a : Fin (finrank K (range p)) → V, LinearIndependent K (p ∘ a) := by
  obtain ⟨a, ha⟩ := exists_linearIndependent_comp_of_surjective p.surjective_rangeRestrict
  exact ⟨a, ha.map_injOn (range p).subtype (Submodule.subtype_injective _).injOn⟩

end LinearMap
