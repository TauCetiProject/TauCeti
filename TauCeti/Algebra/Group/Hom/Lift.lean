/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Operations
import Mathlib.GroupTheory.Congruence.Basic

/-!
# Lifting homomorphisms through injections and surjections

A multiplicative or additive homomorphism lifts through an injective homomorphism if and only if
its values lie in the range of that homomorphism, and the lift is then unique. The lift
is `MonoidHom.codLift`. This gives
coefficient descent whenever the coefficient map is injective and the values of a character
already lie in its image.

Dually, a homomorphism out of a group factors uniquely through a surjective homomorphism
if and only if it kills the kernel of that surjection. Both targets need only a multiplication
with a two-sided identity, or an addition with a two-sided zero in the additive case.

The homomorphisms that lift `φ` through a fixed `π` form the subtype `MonoidHom.LiftThrough π φ`.
-/

public section

namespace MonoidHom

variable {M N P : Type*} [MulOne M] [MulOne N] [MulOne P]

/-- A homomorphism `χ : M →* P` whose values lie in the range of an injective homomorphism
`f : N →* P`, as a homomorphism `M →* N`. -/
@[to_additive /-- An additive homomorphism `χ : M →+ P` whose values lie in the range of an
injective homomorphism `f : N →+ P`, as an additive homomorphism `M →+ N`. -/]
noncomputable def codLift
    (χ : M →* P) (f : N →* P) (hf : Function.Injective f) (h : ∀ g, χ g ∈ Set.range f) : M →* N :=
  let ψ : M → N := fun g ↦ (h g).choose
  have hψ (g : M) : f (ψ g) = χ g := (h g).choose_spec
  { toFun := ψ
    map_one' := hf (by simp [hψ])
    map_mul' := fun _ _ ↦ hf (by simp [hψ]) }

/-- Pointwise defining property of the lift through an injective homomorphism. -/
@[to_additive (attr := simp)]
theorem comp_codLift_apply
    (χ : M →* P) (f : N →* P) (hf : Function.Injective f) (h : ∀ g, χ g ∈ Set.range f)
    (g : M) : f (χ.codLift f hf h g) = χ g :=
  (h g).choose_spec

/-- Composing the lift with the injective homomorphism gives the original homomorphism. -/
@[to_additive (attr := simp)]
theorem comp_codLift
    (χ : M →* P) (f : N →* P) (hf : Function.Injective f) (h : ∀ g, χ g ∈ Set.range f) :
    f.comp (χ.codLift f hf h) = χ :=
  MonoidHom.ext fun g ↦ comp_codLift_apply χ f hf h g

/-- Uniqueness of the lift through an injective homomorphism. -/
@[to_additive]
theorem eq_codLift
    (χ : M →* P) (f : N →* P) (hf : Function.Injective f) (h : ∀ g, χ g ∈ Set.range f)
    (ψ : M →* N) (hψ : f.comp ψ = χ) : ψ = χ.codLift f hf h :=
  (MonoidHom.cancel_left hf).mp (hψ.trans (comp_codLift χ f hf h).symm)
/-- The value of `MonoidHom.codLift` at `g` is `x` exactly when `f x = χ g`. -/
@[to_additive /-- The value of `AddMonoidHom.codLift` at `g` is `x` exactly when
`f x = χ g`. -/]
theorem codLift_apply_eq_iff
    (χ : M →* P) (f : N →* P) (hf : Function.Injective f) (h : ∀ g, χ g ∈ Set.range f)
    {g : M} {x : N} : χ.codLift f hf h g = x ↔ f x = χ g := by
  rw [← hf.eq_iff, comp_codLift_apply, eq_comm]

/-- A homomorphism lifts uniquely through an injective homomorphism if and only if its values lie
in the range of that homomorphism. -/
@[to_additive /-- An additive homomorphism lifts uniquely through an injective additive
homomorphism if and only if its values lie in the range of that homomorphism. -/]
theorem existsUnique_comp_eq_iff_of_injective (χ : M →* P) (f : N →* P)
    (hf : Function.Injective f) :
    (∃! ψ : M →* N, f.comp ψ = χ) ↔ ∀ g, χ g ∈ Set.range f := by
  refine ⟨fun ⟨ψ, hψ, _⟩ g => ⟨ψ g, by rw [← hψ, comp_apply]⟩, fun hχ => ?_⟩
  exact ⟨χ.codLift f hf hχ, comp_codLift χ f hf hχ,
    fun ψ hψ ↦ eq_codLift χ f hf hχ ψ hψ⟩

/-- A homomorphism out of a group factors uniquely through a surjective homomorphism if and
only if it kills the kernel of that surjection. Neither target needs associative multiplication. -/
@[to_additive /-- An additive homomorphism out of an additive group factors uniquely through a
surjective additive homomorphism if and only if it kills the kernel of that surjection.
Neither target needs associative addition. -/]
theorem existsUnique_comp_eq_iff_ker_le {G H M : Type*} [Group G] [MulOneClass H] [MulOneClass M]
    (χ : G →* M) (f : G →* H) (hf : Function.Surjective f) :
    (∃! ψ : H →* M, ψ.comp f = χ) ↔ f.ker ≤ χ.ker := by
  refine ⟨fun ⟨ψ, hψ, _⟩ g hg ↦ by
    rw [mem_ker, ← hψ, comp_apply, mem_ker.mp hg, map_one], fun hχ ↦ ?_⟩
  have h : Con.ker f ≤ Con.ker χ := by
    intro x y hxy
    rw [Con.ker_apply] at hxy ⊢
    exact χ.eq_iff.mpr (hχ (f.eq_iff.mp hxy))
  let e := Con.quotientKerEquivOfSurjective f hf
  let ψ := ((Con.ker f).lift χ h).comp e.symm.toMonoidHom
  have hψ : ψ.comp f = χ := by
    refine MonoidHom.ext fun x ↦ ?_
    -- The forward map of the first isomorphism theorem is the kernel lift.
    have hx : e (x : (Con.ker f).Quotient) = f x := Con.kerLift_mk (f := f) x
    simp only [ψ, comp_apply, MulEquiv.coe_toMonoidHom, ← hx, MulEquiv.symm_apply_apply,
      Con.lift_coe]
  exact ⟨ψ, hψ, fun τ hτ ↦ (cancel_right hf).mp (hτ.trans hψ.symm)⟩

section LiftThrough

variable {Γ G E : Type*} [MulOne Γ] [MulOne G] [MulOne E]

/-- The homomorphisms `σ : Γ →* E` that lift `φ` through `π`, that is, with `π.comp σ = φ`. -/
abbrev LiftThrough (π : E →* G) (φ : Γ →* G) :=
  {σ : Γ →* E // π.comp σ = φ}

/-- A lift of `φ` through `π` reduces to `φ` at each point. -/
@[simp]
theorem LiftThrough.apply_coe {π : E →* G} {φ : Γ →* G} (σ : LiftThrough π φ) (γ : Γ) :
    π (σ.val γ) = φ γ :=
  DFunLike.congr_fun σ.property γ

/-- Two lifts are equal if they agree at each point. -/
@[ext]
theorem LiftThrough.ext {π : E →* G} {φ : Γ →* G} {σ τ : LiftThrough π φ}
    (h : ∀ γ, σ.val γ = τ.val γ) : σ = τ :=
  Subtype.ext (MonoidHom.ext h)

end LiftThrough

end MonoidHom
