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

Let `M` and `N` be perfectly paired modules over a domain of characteristic zero, let
`α : ι → M` be a finite injective family, and suppose that vectors `α^∨ : ι → N` with
`⟨αᵢ, αᵢ^∨⟩ = 2` are given. If the reflections `sᵢ x = x - ⟨x, αᵢ^∨⟩ αᵢ` permute the `αᵢ` and lie
in a finite group `W` of linear automorphisms of `M`, then the `αᵢ` and `αᵢ^∨` are the roots and
coroots of a root pairing.

What has to be shown is that the `αᵢ^∨` are distinct and permuted by the dual reflections. The
first statement is `Module.eq_of_mapsTo_reflection_of_mem`. For the second, the conjugate `sᵢ sⱼ sᵢ`
is a reflection in the root `sᵢ αⱼ`, and a finite group contains at most one reflection in a given
vector (`Module.Dual.eq_of_reflection_mem`), so it is the reflection attached to that root. The
roots need not span `M`, so this applies to the character lattice of a maximal torus of a reductive
group, with `W` the Weyl group. If the roots span `M`, the group is not needed (Mathlib's
`RootPairing.mk''`).

## Main definitions

* `RootPairing.ofFiniteReflectionGroup`: the root pairing.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter VI, §1.1.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.4.
-/

public section

open Function Module Set

namespace RootPairing

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] (root : ι ↪ M)
  (coroot : ι → N) (hp : ∀ i, p.flip (coroot i) (root i) = 2)
  (hroot : ∀ i j, Module.reflection (hp i) (root j) ∈ range root)

include hroot in
private theorem injective_coroot_of_reflection_mem_range : Injective coroot := by
  intro i j hij
  have : IsReflexive R M := .of_isPerfPair p
  have : HasUniqueDiv M := .of_isTorsionFree R M
  have hmaps (l : ι) : MapsTo (preReflection (root l) (p.flip (coroot l))) (range root)
      (range root) := by
    rintro _ ⟨m, rfl⟩
    exact hroot l m
  exact root.injective (Module.eq_of_mapsTo_reflection_of_mem (finite_range root) (hp i) (hp j)
    (hij ▸ hp i) (hij ▸ hp j) (hmaps i) (hmaps j) (mem_range_self j))

variable (W : Subgroup (M ≃ₗ[R] M)) [Finite W] (hW : ∀ i, Module.reflection (hp i) ∈ W)

omit [Finite ι] in
include hW hroot in
private theorem mapsTo_coreflection_of_reflection_mem (i : ι) :
    MapsTo (preReflection (coroot i) (p (root i))) (range coroot) (range coroot) := by
  rintro _ ⟨j, rfl⟩
  obtain ⟨l, hl⟩ := hroot i j
  refine ⟨l, (LinearMap.IsPerfPair.bijective_right p).injective ?_⟩
  -- `sᵢ sⱼ sᵢ` is a reflection in `sᵢ αⱼ`, with the linear form `⟨·, sᵢ^∨ αⱼ^∨⟩`.
  let s := Module.reflection (hp i)
  have hs (x : M) : p.flip (preReflection (coroot i) (p (root i)) (coroot j)) x =
      p.flip (coroot j) (s x) := by
    simp [s, preReflection_apply, Module.reflection_apply, mul_comm]
  have hss (x : M) : s (s x) = x := Module.involutive_reflection (hp i) x
  have h2 : p.flip (preReflection (coroot i) (p (root i)) (coroot j)) (root l) = 2 := by
    rw [hs, hl, hss, hp]
  refine Dual.eq_of_reflection_mem W (hp l) h2 (hW l) ?_
  convert W.mul_mem (W.mul_mem (hW i) (hW j)) (hW i) using 1
  ext x
  have hj : Module.reflection (hp j) (s x) = s x - p.flip (coroot j) (s x) • root j :=
    Module.reflection_apply _ _
  rw [Module.reflection_apply, hs, hl, mul_apply_eq_comp, mul_apply_eq_comp, hj, map_sub, map_smul,
    hss]

/-- **A finite group containing reflections gives a root pairing.** The roots are a finite family,
each coroot is the linear form of a reflection in the corresponding root, and these reflections
permute the roots and lie in the finite group `W`. -/
noncomputable def ofFiniteReflectionGroup : RootPairing ι R M N :=
  .mk' p root ⟨coroot, injective_coroot_of_reflection_mem_range p root coroot hp hroot⟩ hp
    (fun i ↦ by rintro _ ⟨j, rfl⟩; exact hroot i j)
    (mapsTo_coreflection_of_reflection_mem p root coroot hp hroot W hW)

/-- The pairing of the root pairing is the given one. -/
@[simp]
theorem ofFiniteReflectionGroup_toLinearMap :
    (ofFiniteReflectionGroup p root coroot hp hroot W hW).toLinearMap = p :=
  (rfl)

/-- The roots of the root pairing are the given ones. -/
@[simp]
theorem ofFiniteReflectionGroup_root :
    (ofFiniteReflectionGroup p root coroot hp hroot W hW).root = root :=
  (rfl)

/-- The coroots of the root pairing are the given ones. -/
@[simp]
theorem ofFiniteReflectionGroup_coroot_apply (i : ι) :
    (ofFiniteReflectionGroup p root coroot hp hroot W hW).coroot i = coroot i :=
  (rfl)

/-- The reflections of the root pairing are the given elements of the finite group. -/
@[simp]
theorem ofFiniteReflectionGroup_reflection (i : ι) :
    (ofFiniteReflectionGroup p root coroot hp hroot W hW).reflection i = Module.reflection (hp i) :=
  (rfl)

end RootPairing
