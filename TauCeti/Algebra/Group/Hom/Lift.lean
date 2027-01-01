/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Operations

/-!
# Lifting homomorphisms through injections and surjections

A multiplicative or additive homomorphism lifts through an injective homomorphism if and only if
its values lie in the range of that homomorphism, and the lift is then unique. The lift
is `MonoidHom.codLift`. This gives
coefficient descent whenever the coefficient map is injective and the values of a character
already lie in its image.

Dually, a homomorphism out of a group factors through a surjective group homomorphism if and only
if it kills the kernel of that surjection, and the factorization is then unique. The target only
needs to be a monoid: a homomorphism out of a group lands in the units. Relative to a subgroup `S`,
a homomorphism that kills the elements of `S` in the kernel of `φ` restricts to `S` as a map that
factors uniquely through the image of `S` under `φ` (`MonoidHom.existsUnique_forall_mem_apply_eq`).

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

/-- A homomorphism out of a group factors uniquely through a surjective group homomorphism if and
only if it kills the kernel of that surjection. The target may be any monoid. -/
@[to_additive /-- An additive homomorphism out of an additive group factors uniquely through a
surjective additive group homomorphism if and only if it kills the kernel of that surjection. The
target may be any additive monoid. -/]
theorem existsUnique_comp_eq_iff_ker_le {G H M : Type*} [Group G] [Group H] [Monoid M]
    (χ : G →* M) (f : G →* H) (hf : Function.Surjective f) :
    (∃! ψ : H →* M, ψ.comp f = χ) ↔ f.ker ≤ χ.ker := by
  refine ⟨fun ⟨ψ, hψ, _⟩ g hg => by
    rw [mem_ker, ← hψ, comp_apply, (mem_ker).mp hg, map_one], fun hχ => ?_⟩
  -- `χ` lands in the units of `M`, where `f` lifts through any homomorphism killing its kernel.
  have hker : f.ker ≤ χ.toHomUnits.ker := fun g hg => by
    simpa [mem_ker, Units.ext_iff] using hχ hg
  have hcomp : ((Units.coeHom M).comp (f.liftOfSurjective hf ⟨χ.toHomUnits, hker⟩)).comp f = χ := by
    ext g
    simp
  exact ⟨_, hcomp, fun ψ hψ => (cancel_right hf).mp (hψ.trans hcomp.symm)⟩

/-- Let `φ : G →* Q` map a subgroup `S` onto `T`. If `χ` kills the elements of `S` in the kernel of
`φ`, then the restriction of `χ` to `S` factors uniquely through `S → T`: there is a unique
`ψ : T →* M` with `ψ (φ σ) = χ σ` for every `σ ∈ S`. The target may be any monoid. -/
@[to_additive /-- Let `φ : G →+ Q` map an additive subgroup `S` onto `T`. If `χ` kills the
elements of `S` in the kernel of `φ`, then the restriction of `χ` to `S` factors uniquely through
`S → T`: there is a unique `ψ : T →+ M` with `ψ (φ σ) = χ σ` for every `σ ∈ S`. The target may be
any additive monoid. -/]
theorem existsUnique_forall_mem_apply_eq {G Q M : Type*} [Group G] [Group Q] [Monoid M]
    (χ : G →* M) (φ : G →* Q) {S : Subgroup G} {T : Subgroup Q} (hST : S.map φ = T)
    (hχ : φ.ker ⊓ S ≤ χ.ker) :
    ∃! ψ : T →* M, ∀ σ (hσ : σ ∈ S), ψ ⟨φ σ, hST ▸ Subgroup.mem_map_of_mem φ hσ⟩ = χ σ := by
  -- The surjection `S → T` given by `φ`.
  let r : S →* T := (MulEquiv.subgroupCongr hST).toMonoidHom.comp (φ.subgroupMap S)
  have hr (σ : S) : r σ = ⟨φ σ, hST ▸ Subgroup.mem_map_of_mem φ σ.property⟩ := rfl
  have hrs : Function.Surjective r :=
    (MulEquiv.subgroupCongr hST).surjective.comp (φ.subgroupMap_surjective S)
  have hker : r.ker ≤ (χ.comp S.subtype).ker := fun σ hσ ↦ by
    have h1 : φ σ = 1 := by simpa [hr, Subtype.ext_iff] using hσ
    simpa using hχ ⟨h1, σ.property⟩
  obtain ⟨ψ, hψ, huniq⟩ := (existsUnique_comp_eq_iff_ker_le _ r hrs).2 hker
  refine ⟨ψ, fun σ hσ ↦ ?_, fun ψ' hψ' ↦ huniq ψ' (MonoidHom.ext fun σ ↦ ?_)⟩
  · rw [← hr ⟨σ, hσ⟩, ← comp_apply, hψ, comp_apply, Subgroup.coe_subtype]
  · rw [comp_apply, hr, comp_apply, Subgroup.coe_subtype]
    exact hψ' σ σ.property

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
