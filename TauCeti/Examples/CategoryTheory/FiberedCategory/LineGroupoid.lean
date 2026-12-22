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
stack of line bundles. When `K` has an element other than `0` and `1`, it is not equivalent to a
set: scalar multiplication by that element is a nontrivial automorphism of every line, while all
lines are isomorphic, so passing to isomorphism classes (a single point) loses these
automorphisms. This is why stacks need groupoid-valued fibres rather than set-valued ones.

* `nontrivial_aut`: a nonzero vector space has a nontrivial automorphism when `K` has an element
  other than `0` and `1`.
* `nontrivial_aut_of_finrank_eq_one`: in particular, so does a line.
* `nonempty_iso_of_finrank_eq_one`: any two lines are isomorphic.
-/

public section

namespace TauCeti.Examples.LineGroupoid

open CategoryTheory Module

universe u v

variable {K : Type u} [Field K]

/-- A nonzero vector space has a nontrivial automorphism, scalar multiplication by `a`, when the
field has an element `a` other than `0` and `1`. -/
theorem nontrivial_aut (V : ModuleCat.{v} K) [Nontrivial V] (h : ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    Nontrivial (Aut V) := by
  obtain ⟨a, ha₀, ha₁⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨.of (LinearEquiv.smulOfNeZero K V a ha₀).toModuleIso, 1, fun he ↦ ha₁ ?_⟩
  have hav : a • v = v := by
    simpa using congrArg (fun e : Aut V ↦ e.asIso.hom v) he
  exact smul_left_injective K hv (hav.trans (one_smul K v).symm)

/-- A one-dimensional vector space has a nontrivial automorphism when the field has an element
other than `0` and `1`. -/
theorem nontrivial_aut_of_finrank_eq_one (V : ModuleCat.{v} K) (hV : finrank K V = 1)
    (h : ∃ a : K, a ≠ 0 ∧ a ≠ 1) : Nontrivial (Aut V) :=
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (hV ▸ Nat.one_pos)
  nontrivial_aut V h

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
