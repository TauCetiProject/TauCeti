/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Module.ZMod
public import TauCeti.Algebra.Category.GradedModuleCat.Basic
import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded modules over algebras over `ℤ/n`

Let `A` be an algebra over `ℤ/n`. The scalars from `ℤ/n` in an `A`-module are multiples, so every
additive subgroup is stable under them. A grading of an `A`-module can therefore be given by
additive subgroups instead of `ℤ/n`-submodules, and no action of `ℤ/n` has to be specified. If the
grading of `A` is given by the degrees of generators, it suffices that the generators raise degrees
as they should: this is `TauCeti.GradedAlgebra.gradedSMul_wordSpan_zmod`.

This is the form in which modules over algebras of cohomology operations arise.

## Main definitions

* `TauCeti.GradedModuleCat.ofAddSubgroups`: the graded module given by an `A`-module with a grading
  by additive subgroups.

## Main results

* `TauCeti.GradedModuleCat.isHomogeneous_ofAddSubgroups_iff`: homogeneity in this graded module is
  homogeneity for the given grading.
-/

public section

namespace TauCeti

universe v

namespace GradedModuleCat

variable {n : ℕ} {A : Type*} [Ring A] [Algebra (ZMod n) A] (𝒜 : ℤ → Submodule (ZMod n) A)
  {M : Type v} [AddCommGroup M] [Module A M] (ℳ : ℤ → AddSubgroup M) [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul 𝒜 ℳ]

/-- The graded module over a `ℤ/n`-algebra given by a module `M` with a grading by additive
subgroups. Its underlying module is `M` by definition. -/
@[expose]
noncomputable def ofAddSubgroups : GradedModuleCat.{v} 𝒜 :=
  letI : Module (ZMod n) M := Module.restrictScalars (ZMod n) A M
  haveI : IsScalarTower (ZMod n) A M := .restrictScalars (ZMod n) A M
  { carrier := M
    grading :=
      { piece d := (ℳ d).toZModSubmodule n
        isInternal := DirectSum.isInternal_comap ℳ _ (AddMonoidHom.id M) Function.injective_id
          (fun _ _ ↦ Iff.rfl) fun _ _ ↦ ⟨_, rfl⟩ }
    gradedSMul := ⟨fun _ _ _ _ ha hx ↦ SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) ha hx⟩ }

/-- The homogeneous elements of `ofAddSubgroups 𝒜 ℳ` are those of `ℳ`. -/
@[simp]
theorem mem_ofAddSubgroups_piece_iff {d : ℤ} {x : M} :
    x ∈ (ofAddSubgroups 𝒜 ℳ).grading.piece d ↔ x ∈ ℳ d :=
  Iff.rfl

/-- The homogeneous components in `ofAddSubgroups 𝒜 ℳ` are those for the grading `ℳ`. -/
@[simp]
theorem coe_decompose_ofAddSubgroups (x : M) (d : ℤ) :
    (DirectSum.decompose (ofAddSubgroups 𝒜 ℳ).grading.piece x d : ofAddSubgroups 𝒜 ℳ) =
      (DirectSum.decompose ℳ x d : M) :=
  -- The module underlying `ofAddSubgroups 𝒜 ℳ` is `M` by definition, so the identity of `M` is a
  -- degree-preserving map into it.
  DirectSum.map_decompose_restrict (M := M) (N := ofAddSubgroups 𝒜 ℳ) ℳ
    (ofAddSubgroups 𝒜 ℳ).grading.piece (AddMonoidHom.id M : ofAddSubgroups 𝒜 ℳ →+ M)
    (fun _ _ h ↦ h) d x

/-- A subobject of `ofAddSubgroups 𝒜 ℳ` is homogeneous if and only if it is homogeneous for the
grading `ℳ`. -/
theorem isHomogeneous_ofAddSubgroups_iff {P : Type*} [SetLike P M] (U : P) :
    DirectSum.SetLike.IsHomogeneous (M := ofAddSubgroups 𝒜 ℳ)
      (ofAddSubgroups 𝒜 ℳ).grading.piece U ↔ DirectSum.SetLike.IsHomogeneous ℳ U :=
  forall_congr' fun d ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦
    iff_of_eq (congrArg (· ∈ U) (coe_decompose_ofAddSubgroups 𝒜 ℳ x d))

end GradedModuleCat

end TauCeti
