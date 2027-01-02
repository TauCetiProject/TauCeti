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
`α : ι → M` be an injective family, and suppose that vectors `α^∨ : ι → N` with
`⟨αᵢ, αᵢ^∨⟩ = 2` are given. If the reflections `sᵢ x = x - ⟨x, αᵢ^∨⟩ αᵢ` permute the `αᵢ` and lie
in a finite group `W` of linear automorphisms of `M`, then the `αᵢ` and `αᵢ^∨` are the roots and
coroots of a root pairing.

What has to be shown is that the `αᵢ^∨` are distinct and permuted by the dual reflections. If
`αᵢ^∨ = αⱼ^∨`, then `sᵢ sⱼ` is the shear `x ↦ x + ⟨x, αᵢ^∨⟩ (αᵢ - αⱼ)`, which has finite order only
if `αᵢ = αⱼ`. For the second statement, the conjugate `sᵢ sⱼ sᵢ` is a reflection in the root
`sᵢ αⱼ`, and a finite group contains at most one reflection in a given vector
(`Module.Dual.eq_of_reflection_mem`), so it is the reflection attached to that root. The family of
roots is not assumed to be finite, and the roots need not span `M`, so this applies to the character
lattice of a maximal torus of a reductive group, with `W` the Weyl group. If a finite family of
roots spans `M`, the group is not needed (Mathlib's `RootPairing.mk''`).

## Main definitions

* `RootPairing.ofFiniteReflectionGroup`: the root pairing.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter VI, §1.1.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.4.
-/

public section

open Function Module Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] (root : ι ↪ M)
  (coroot : ι → N) (hp : ∀ i, p.flip (coroot i) (root i) = 2)
  (W : Subgroup (M ≃ₗ[R] M)) [Finite W] (hW : ∀ i, Module.reflection (hp i) ∈ W)

include hW in
private theorem injective_coroot_of_reflection_mem : Injective coroot := by
  intro i j hij
  have : IsReflexive R M := .of_isPerfPair p
  have hj : p.flip (coroot i) (root j) = 2 := hij ▸ hp j
  have hjW : Module.reflection hj ∈ W := by
    convert hW j using 1
    ext x
    rw [Module.reflection_apply, Module.reflection_apply, hij]
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp <| W.subtype.isOfFinOrder
    (isOfFinOrder_of_finite (⟨_, W.mul_mem (hW i) hjW⟩ : W))
  have h := reflection_reflection_iterate (hp i) hj (by rw [hj, hp]; norm_num) n
  have h1 : ((Module.reflection hj).trans (Module.reflection (hp i)))^[n] (root j) = root j :=
    (congrFun (FunLike.coe_pow_eq_iterate (Module.reflection (hp i) * Module.reflection hj) n)
      (root j)).symm.trans (LinearEquiv.congr_fun hpow (root j))
  rw [h1, left_eq_add, hj, ← smul_sub, ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_eq_zero] at h
  exact root.injective (sub_eq_zero.mp (h.resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') two_ne_zero)))

include hW in
private theorem coroot_eq_of_root_eq_reflection {i j l : ι}
    (hl : root l = Module.reflection (hp i) (root j)) :
    coroot j - p (root i) (coroot j) • coroot i = coroot l := by
  refine (LinearMap.IsPerfPair.bijective_right p).injective (Eq.symm ?_)
  -- `sᵢ sⱼ sᵢ` is a reflection in `sᵢ αⱼ`, with the linear form `⟨·, sᵢ^∨ αⱼ^∨⟩`.
  let s := Module.reflection (hp i)
  have hs (x : M) : p.flip (coroot j - p (root i) (coroot j) • coroot i) x =
      p.flip (coroot j) (s x) := by
    simp [s, Module.reflection_apply, mul_comm]
  have hss (x : M) : s (s x) = x := Module.involutive_reflection (hp i) x
  have h2 : p.flip (coroot j - p (root i) (coroot j) • coroot i) (root l) = 2 := by
    rw [hs, hl, hss, hp]
  refine Dual.eq_of_reflection_mem W (hp l) h2 (hW l) ?_
  convert W.mul_mem (W.mul_mem (hW i) (hW j)) (hW i) using 1
  ext x
  have hj : Module.reflection (hp j) (s x) = s x - p.flip (coroot j) (s x) • root j :=
    Module.reflection_apply _ _
  rw [Module.reflection_apply, hs, hl, mul_apply_eq_comp, mul_apply_eq_comp, hj, map_sub, map_smul,
    hss]

variable (hroot : ∀ i j, Module.reflection (hp i) (root j) ∈ range root)

/-- **A finite group containing reflections gives a root pairing.** Each coroot is the linear form
of a reflection in the corresponding root, and these reflections permute the roots and lie in the
finite group `W`. -/
noncomputable def ofFiniteReflectionGroup : RootPairing ι R M N where
  toLinearMap := p
  root := root
  coroot := ⟨coroot, injective_coroot_of_reflection_mem p root coroot hp W hW⟩
  root_coroot_two := hp
  reflectionPerm i := RootPairing.equiv_of_mapsTo p root
    ⟨coroot, injective_coroot_of_reflection_mem p root coroot hp W hW⟩ i
    (fun i ↦ by rintro _ ⟨j, rfl⟩; exact hroot i j) hp
  reflectionPerm_root i j := (hroot i j).choose_spec.symm
  reflectionPerm_coroot i j :=
    coroot_eq_of_root_eq_reflection p root coroot hp W hW (hroot i j).choose_spec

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
