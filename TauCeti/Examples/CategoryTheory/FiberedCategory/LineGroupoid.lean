/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Checks: the groupoid of lines over a field

The groupoid of one-dimensional vector spaces over a field `K` is the fibre over a point of the
stack of line bundles. It is not equivalent to a set: when `K` has an element other than `0` and
`1`, scalar multiplication by it is a nontrivial automorphism of every line, while all lines are
isomorphic, so passing to isomorphism classes (a single point) loses these automorphisms. This
is why stacks need groupoid-valued fibres rather than set-valued ones
(`TauCetiRoadmap/FunctorOfPoints/README.md` §1.3).

* `nontrivial_aut_of_finrank_eq_one`: a line has a nontrivial automorphism when `K` has an
  element other than `0` and `1`.
* `nonempty_iso_of_finrank_eq_one`: any two lines are isomorphic.
-/

public section

namespace TauCeti.Examples.LineGroupoid

open CategoryTheory Module

universe u v

variable {K : Type u} [Field K]

/-- A one-dimensional vector space has a nontrivial automorphism, scalar multiplication by `a`,
when the field has an element `a` other than `0` and `1`. -/
theorem nontrivial_aut_of_finrank_eq_one (V : ModuleCat.{v} K) (hV : finrank K V = 1)
    (h : ∃ a : K, a ≠ 0 ∧ a ≠ 1) : Nontrivial (Aut V) := by
  obtain ⟨a, ha₀, ha₁⟩ := h
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (hV ▸ Nat.one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨.of (LinearEquiv.smulOfNeZero K V a ha₀).toModuleIso, 1, fun he ↦ hv ?_⟩
  have hav : a • v = v := congrArg (fun e : Aut V ↦ e.asIso.hom v) he
  have : (a - 1) • v = 0 := by rw [sub_smul, hav, one_smul, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ha₁)

/-- Any two one-dimensional vector spaces are isomorphic, so the isomorphism classes of lines
form a single point. -/
theorem nonempty_iso_of_finrank_eq_one (V W : ModuleCat.{v} K) (hV : finrank K V = 1)
    (hW : finrank K W = 1) : Nonempty (V ≅ W) :=
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have : Module.Finite K W := Module.finite_of_finrank_eq_succ hW
  ⟨(LinearEquiv.ofFinrankEq V W (hV.trans hW.symm)).toModuleIso⟩

/-- Over `ℚ`, the line `ℚ` has a nontrivial automorphism (multiplication by `2`). -/
example : Nontrivial (Aut (ModuleCat.of ℚ ℚ)) :=
  nontrivial_aut_of_finrank_eq_one _ (finrank_self ℚ) ⟨2, two_ne_zero, by norm_num⟩

end TauCeti.Examples.LineGroupoid
