/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Module.ZMod
public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Graded modules over algebras over `ℤ/n`

Let `A` be an algebra over `ℤ/n`. The scalars from `ℤ/n` in an `A`-module are multiples, so every
additive subgroup is stable under them. A grading of an `A`-module can therefore be given by
additive subgroups instead of `ℤ/n`-submodules, and no action of `ℤ/n` has to be specified. If the
grading of `A` is given by the degrees of generators, it suffices that the generators raise degrees
as they should.

This is the form in which modules over algebras of cohomology operations arise.

## Main definitions

* `TauCeti.GradedModuleCat.ofAddSubgroups`: the graded module given by an `A`-module with a grading
  by additive subgroups.

## Main results

* `TauCeti.GradedAlgebra.gradedSMul_wordSpan_zmod`: a module is graded over the algebra as soon as
  the generators act with their degrees.
-/

public section

namespace TauCeti

universe v

/-- If each generator `e s` of a `ℤ/n`-algebra raises degrees in a module by `deg s`, then the
module is graded over the word spans. Here the homogeneous parts of the module only have to be
additive submonoids. -/
theorem GradedAlgebra.gradedSMul_wordSpan_zmod {n : ℕ} [NeZero n] {A S Γ ι M σ : Type*}
    [AddMonoid Γ] [AddAction Γ ι] [Semiring A] [Algebra (ZMod n) A] [AddCommMonoid M] [Module A M]
    [SetLike σ M] [AddSubmonoidClass σ M] {e : S → A} {deg : S → Γ} {ℳ : ι → σ}
    (h : ∀ s i, ∀ x ∈ ℳ i, e s • x ∈ ℳ (deg s +ᵥ i)) :
    SetLike.GradedSMul (wordSpan (ZMod n) e deg) ℳ :=
  letI : Module (ZMod n) M := Module.restrictScalars (ZMod n) A M
  haveI : IsScalarTower (ZMod n) A M := .restrictScalars (ZMod n) A M
  haveI : SMulMemClass σ (ZMod n) M := ⟨fun c _ hx ↦ by
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hx _⟩
  gradedSMul_wordSpan h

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

end GradedModuleCat

end TauCeti
