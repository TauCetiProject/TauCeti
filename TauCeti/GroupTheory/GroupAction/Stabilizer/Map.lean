/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# The homomorphism of stabilizers induced by an equivariant map

Let `σ : G →* H` be a homomorphism of groups and let `f : X → Y` be equivariant along `σ`. For
`f x = y`, `MulActionHom.stabilizerMap` is the homomorphism from the stabilizer of `x` to the
stabilizer of `y` induced by `σ`. We describe its injectivity, surjectivity and kernel, and compare
it with `MonoidHom.stabilizerMap`.

The latter restricts a homomorphism `G →* H` of groups acting on one space `X` to the stabilizers
of a point `a`. It asks for the two actions to agree along the homomorphism only at `a`, so it does
not need an equivariant map. When they agree at every point, the identity map of `X` is
equivariant, and the two homomorphisms of stabilizers coincide.

## Main results

* `MulActionHom.stabilizerMap_injective`, `MulActionHom.stabilizerMap_surjective`,
  `MulActionHom.ker_stabilizerMap`: injectivity, surjectivity and kernel of the homomorphism of
  stabilizers induced by an equivariant map.
* `MonoidHom.mulActionHom_stabilizerMap_id`: the homomorphism of stabilizers induced by the
  identity map is `MonoidHom.stabilizerMap`.
-/

public section

open MulAction

namespace MulActionHom

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y] {σ : G →* H}

/-- If `σ` is injective, so is the homomorphism of stabilizers it induces. -/
theorem stabilizerMap_injective (f : X →ₑ[σ] Y) (hσ : Function.Injective σ) {x : X} {y : Y}
    (h : f x = y) : Function.Injective (f.stabilizerMap h) := fun g g' hgg' ↦
  Subtype.ext <| hσ <| by
    rw [← f.coe_stabilizerMap_apply h g, hgg', f.coe_stabilizerMap_apply h g']

/-- If `σ` is surjective and `f` is injective on the orbit of `x`, the homomorphism of stabilizers
induced by `σ` is surjective. -/
theorem stabilizerMap_surjective (f : X →ₑ[σ] Y) (hσ : Function.Surjective σ) {x : X} {y : Y}
    (hf : Set.InjOn f (orbit G x)) (h : f x = y) : Function.Surjective (f.stabilizerMap h) := by
  subst h
  rintro ⟨k, hk⟩
  obtain ⟨g, rfl⟩ := hσ k
  have hg : g • x = x := hf (mem_orbit x g) (mem_orbit_self x) ((map_smulₛₗ f g x).trans hk)
  exact ⟨⟨g, hg⟩, Subtype.ext (f.coe_stabilizerMap_apply rfl _)⟩

/-- The kernel of the homomorphism of stabilizers induced by `σ` consists of the elements of the
stabilizer that lie in the kernel of `σ`. -/
@[simp]
theorem ker_stabilizerMap (f : X →ₑ[σ] Y) {x : X} {y : Y} (h : f x = y) :
    (f.stabilizerMap h).ker = σ.ker.subgroupOf (stabilizer G x) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff,
    f.coe_stabilizerMap_apply h g, Subgroup.coe_one]

end MulActionHom

namespace MonoidHom

variable {G H X : Type*} [Group G] [Group H] [MulAction G X] [MulAction H X]

/-- When `f` is compatible with the actions at every point, so that the identity map is equivariant
along `f`, the homomorphism of stabilizers `MulActionHom.stabilizerMap` induced by the identity map
is the restriction `MonoidHom.stabilizerMap` of `f` to the stabilizers. -/
theorem mulActionHom_stabilizerMap_id (f : G →* H) (a : X)
    (hcompat : ∀ (g : G) (x : X), f g • x = g • x) :
    MulActionHom.stabilizerMap (⟨_root_.id, fun g x ↦ (hcompat g x).symm⟩ : X →ₑ[f] X) (id_eq a) =
      f.stabilizerMap a (hcompat · a) :=
  MonoidHom.ext fun _ ↦ Subtype.ext <|
    (MulActionHom.coe_stabilizerMap_apply _ _ _).trans (stabilizerMap_apply f a _ _).symm

end MonoidHom
