/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Basic
public import TauCeti.LinearAlgebra.Reflection

/-!
# Root pairings from finite groups containing reflections

Let `M` and `N` be perfectly paired modules over a commutative ring without additive torsion, let
`α : ι → M` be an injective family, and suppose that vectors `α^∨ : ι → N` with
`⟨αᵢ, αᵢ^∨⟩ = 2` are given. If the reflections `sᵢ x = x - ⟨x, αᵢ^∨⟩ αᵢ` permute the `αᵢ` and lie
in a finite group `W` of linear automorphisms of `M`, then the `αᵢ` and `αᵢ^∨` are the roots and
coroots of a root pairing.

What has to be shown is that the `αᵢ^∨` are distinct and permuted by the dual reflections. A finite
group contains at most one reflection with a given linear form (`Module.eq_of_reflection_mem`), so
`αᵢ^∨ = αⱼ^∨` only if `αᵢ = αⱼ`. For the second statement, the conjugate `sᵢ sⱼ sᵢ` is a reflection
in the root `sᵢ αⱼ`, and a finite group contains at most one reflection in a given vector, so it is
the reflection attached to that root (`Module.Dual.sub_smul_eq_of_reflection_mem`). The family of
roots is not assumed to be finite, and the roots need not span `M`, so this applies to the character
lattice of a maximal torus of a reductive group, with `W` the Weyl group. Over a field of
characteristic zero, if a finite family of roots spans `M` and the coroots are already known to be
distinct, the group is not needed (Mathlib's `RootPairing.mk''`, which takes the coroots as an
embedding).

## Main definitions

* `RootPairing.ofFiniteReflectionGroup`: the root pairing.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter VI, §1.1.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.4.
-/

public section

open Function Module Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [IsAddTorsionFree R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] (root : ι ↪ M)
  (coroot : ι → N) (hp : ∀ i, p.flip (coroot i) (root i) = 2)
  (W : Subgroup (M ≃ₗ[R] M)) [Finite W] (hW : ∀ i, Module.reflection (hp i) ∈ W)

include hW in
private theorem injective_coroot_of_reflection_mem : Injective coroot := by
  intro i j hij
  -- The module `M` embeds into the functions `N → R`.
  have : IsAddTorsionFree M :=
    (DFunLike.coe_injective.comp (LinearMap.IsPerfPair.bijective_left p).injective).isAddTorsionFree
      (LinearMap.ltoFun R N R R ∘ₗ p).toAddMonoidHom
  exact root.injective <|
    eq_of_reflection_mem W (hp i) (hp j) (hij ▸ hp i) (hij ▸ hp j) (hW i) (hW j)

include hW in
private theorem coroot_eq_of_root_eq_reflection {i j l : ι}
    (hl : root l = Module.reflection (hp i) (root j)) :
    coroot j - p (root i) (coroot j) • coroot i = coroot l := by
  refine (LinearMap.IsPerfPair.bijective_right p).injective ?_
  rw [map_sub, map_smul, ← LinearMap.flip_apply p]
  exact Dual.sub_smul_eq_of_reflection_mem W (hp i) (hp j) (hl ▸ hp l) (hW i) (hW j)
    (by simpa only [hl] using hW l)

variable (hroot : ∀ i j, Module.reflection (hp i) (root j) ∈ range root)

omit [IsAddTorsionFree R] [p.IsPerfPair] in
include hroot in
private theorem exists_perm_root_eq_reflection (i : ι) :
    ∃ e : Equiv.Perm ι, ∀ j, root (e j) = Module.reflection (hp i) (root j) := by
  choose σ hσ using fun j ↦ mem_range.mp (hroot i j)
  have hinv : Involutive σ := fun j ↦ root.injective <| by
    rw [hσ, hσ, Module.involutive_reflection (hp i)]
  exact ⟨hinv.toPerm, fun j ↦ by rw [Involutive.coe_toPerm, hσ]⟩

/-- **A finite group containing reflections gives a root pairing.** Each coroot is the linear form
of a reflection in the corresponding root, and these reflections permute the roots and lie in the
finite group `W`. -/
noncomputable def ofFiniteReflectionGroup : RootPairing ι R M N where
  toLinearMap := p
  root := root
  coroot := ⟨coroot, injective_coroot_of_reflection_mem p root coroot hp W hW⟩
  root_coroot_two := hp
  reflectionPerm i := (exists_perm_root_eq_reflection p root coroot hp hroot i).choose
  reflectionPerm_root i j := by
    rw [(exists_perm_root_eq_reflection p root coroot hp hroot i).choose_spec,
      Module.reflection_apply, LinearMap.flip_apply, Embedding.coeFn_mk coroot]
  reflectionPerm_coroot i j := coroot_eq_of_root_eq_reflection p root coroot hp W hW
    ((exists_perm_root_eq_reflection p root coroot hp hroot i).choose_spec j)

/-- The pairing of the root pairing is the given one. -/
@[simp]
theorem ofFiniteReflectionGroup_toLinearMap :
    (ofFiniteReflectionGroup p root coroot hp W hW hroot).toLinearMap = p :=
  (rfl)

/-- The roots of the root pairing are the given ones. -/
@[simp]
theorem ofFiniteReflectionGroup_root :
    (ofFiniteReflectionGroup p root coroot hp W hW hroot).root = root :=
  (rfl)

/-- The coroots of the root pairing are the given ones. -/
@[simp]
theorem ofFiniteReflectionGroup_coroot_apply (i : ι) :
    (ofFiniteReflectionGroup p root coroot hp W hW hroot).coroot i = coroot i :=
  (rfl)

/-- The reflections of the root pairing are the given elements of the finite group. -/
@[simp]
theorem ofFiniteReflectionGroup_reflection (i : ι) :
    (ofFiniteReflectionGroup p root coroot hp W hW hroot).reflection i = Module.reflection (hp i) :=
  (rfl)

end RootPairing
