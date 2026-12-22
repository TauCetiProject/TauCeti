/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Semidirect graph subgroups

Given groups `G` and `H`, a group homomorphism `ι : H →* G`, and a subgroup `U : Subgroup G`
normalized by the image of `ι`, the semidirect graph subgroup
`Subgroup.semidirectGraph U ι hU : Subgroup (G × H)` consists of all pairs `(g, h)` with
`(ι h)⁻¹ * g ∈ U` (equivalently `g * (ι h)⁻¹ ∈ U`,
`Subgroup.mem_semidirectGraph_iff_mul_inv_mem`).

Conjugation by `ι h` induces a group homomorphism
`Subgroup.semidirectGraphAction U ι hU : H →* MulAut U`, and `Subgroup.semidirectGraphMulEquiv`
identifies Mathlib's external semidirect product `U ⋊[U.semidirectGraphAction ι hU] H` with
`U.semidirectGraph ι hU` via `(u, h) ↦ (u * ι h, h)`. Additive counterparts (`AddSubgroup.*`) are
provided via `@[to_additive]` for the subgroup, its membership lemmas, and the action with its
value lemmas; `Subgroup.semidirectGraphAction_eq` and `Subgroup.semidirectGraphMulEquiv` (with its
apply lemmas) are multiplicative only.

## Main definitions and results

* `Subgroup.semidirectGraph`, `AddSubgroup.semidirectGraph`: the subgroup
  `{(g, h) ∈ G × H | (ι h)⁻¹ * g ∈ U}` (resp. `{(g, h) ∈ G × H | -ι h + g ∈ U}`) of `G × H`.
* `Subgroup.mem_semidirectGraph`, `Subgroup.mem_semidirectGraph_iff_mul_inv_mem` (and additive
  counterparts): membership characterizations.
* `Subgroup.semidirectGraphAction`, `AddSubgroup.semidirectGraphAction`: the conjugation action
  `H →* MulAut U` (resp. `H →+ AddAut U`), together with `Subgroup.semidirectGraphAction_eq`
  identifying it with `U.normalizerMonoidHom.comp (ι.codRestrict _ hU)`.
* `Subgroup.semidirectGraphMulEquiv`: the group isomorphism
  `U ⋊[U.semidirectGraphAction ι hU] H ≃* U.semidirectGraph ι hU`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/New/Spanning/Bessel/Average.lean` (`New.Shape.besselGraph`), generalized
here from `besselU ⋊ U(κ)` to an arbitrary subgroup `U : Subgroup G` normalized by a homomorphism
`ι : H →* G`.
-/

public section

namespace Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- The semidirect graph subgroup `{(g, h) ∈ G × H | (ι h)⁻¹ * g ∈ U}` associated to a
homomorphism `ι : H →* G` whose image normalizes `U : Subgroup G`. -/
@[to_additive /-- The additive semidirect graph subgroup `{(g, h) ∈ G × H | -ι h + g ∈ U}`
associated to a homomorphism `ι : H →+ G` whose image normalizes `U : AddSubgroup G`. -/]
def semidirectGraph (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) : Subgroup (G × H) :=
  .ofDiv {s : G × H | (ι s.2)⁻¹ * s.1 ∈ U} ⟨1, by simp⟩ fun s hs t ht ↦ by
    have hconj : ι t.2 * ((ι s.2)⁻¹ * s.1 * ((ι t.2)⁻¹ * t.1)⁻¹) * (ι t.2)⁻¹ ∈ U :=
      (Subgroup.mem_normalizer_iff.1 (hU t.2) _).1 (U.mul_mem hs (U.inv_mem ht))
    simpa [mul_assoc] using hconj

/-- Membership in `U.semidirectGraph ι hU`. -/
@[to_additive (attr := simp) /-- Membership in `U.semidirectGraph ι hU`. -/]
theorem mem_semidirectGraph {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {s : G × H} :
    s ∈ U.semidirectGraph ι hU ↔ (ι s.2)⁻¹ * s.1 ∈ U :=
  Iff.rfl

/-- Since `ι` normalizes `U`, `(g, h)` lies in `U.semidirectGraph ι hU` if and only if
`g * (ι h)⁻¹ ∈ U`. -/
@[to_additive
/-- Since `ι` normalizes `U`, `(g, h)` lies in `U.semidirectGraph ι hU` if and only if
`g + -ι h ∈ U`. -/]
theorem mem_semidirectGraph_iff_mul_inv_mem {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {s : G × H} :
    s ∈ U.semidirectGraph ι hU ↔ s.1 * (ι s.2)⁻¹ ∈ U := by
  rw [mem_semidirectGraph, Subgroup.mem_normalizer_iff.1 (hU s.2)]
  simp

/-- The conjugation action `h ↦ (u ↦ ι h * u * (ι h)⁻¹)` of `H` on `U` by automorphisms, induced
by a homomorphism `ι : H →* G` whose image lies in the normalizer of `U`. -/
@[to_additive /-- The conjugation action `h ↦ (u ↦ ι h + u + -ι h)` of `H` on `U` by additive
automorphisms, induced by a homomorphism `ι : H →+ G` whose image lies in the normalizer of
`U`. -/]
def semidirectGraphAction (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) : H →* MulAut U where
  toFun h :=
    { toFun := fun u ↦ ⟨ι h * u * (ι h)⁻¹, (Subgroup.mem_normalizer_iff.1 (hU h) u).1 u.property⟩
      invFun := fun u ↦
        ⟨ι h⁻¹ * u * (ι h⁻¹)⁻¹, (Subgroup.mem_normalizer_iff.1 (hU h⁻¹) u).1 u.property⟩
      left_inv := fun u ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun u ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun u v ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := by ext u; simp
  map_mul' := fun h₁ h₂ ↦ by ext u; simp [mul_assoc]

/-- Value of `Subgroup.semidirectGraphAction` in the ambient group `G`. -/
@[to_additive (attr := simp) /-- Value of `AddSubgroup.semidirectGraphAction` in the ambient
additive group `G`. -/]
theorem semidirectGraphAction_apply_val {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} (h : H) (u : U) :
    (U.semidirectGraphAction ι hU h u).val = ι h * u.val * (ι h)⁻¹ := by
  simp [semidirectGraphAction]

/-- Value of the inverse of `Subgroup.semidirectGraphAction` in the ambient group `G`. -/
@[to_additive (attr := simp) /-- Value of the inverse of `AddSubgroup.semidirectGraphAction` in
the ambient additive group `G`. -/]
theorem semidirectGraphAction_symm_apply_val {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} (h : H) (u : U) :
    ((U.semidirectGraphAction ι hU h).symm u).val = (ι h)⁻¹ * u.val * ι h := by
  simp [semidirectGraphAction]

/-- `Subgroup.semidirectGraphAction` agrees with Mathlib's `Subgroup.normalizerMonoidHom`
composed with `ι.codRestrict _ hU`. -/
theorem semidirectGraphAction_eq (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) :
    U.semidirectGraphAction ι hU = U.normalizerMonoidHom.comp (ι.codRestrict _ hU) := by
  ext h u
  simp

/-- Group isomorphism identifying Mathlib's `SemidirectProduct` with `U.semidirectGraph ι hU`,
sending `⟨u, h⟩` to `(u * ι h, h)`. -/
def semidirectGraphMulEquiv (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) :
    U ⋊[U.semidirectGraphAction ι hU] H ≃* U.semidirectGraph ι hU where
  toFun x := ⟨(x.left.val * ι x.right, x.right), mem_semidirectGraph_iff_mul_inv_mem.2 (by simp)⟩
  invFun s := ⟨⟨s.val.1 * (ι s.val.2)⁻¹, mem_semidirectGraph_iff_mul_inv_mem.1 s.property⟩, s.val.2⟩
  left_inv x := by ext <;> simp
  right_inv s := by ext <;> simp
  map_mul' x y := by ext <;> simp [mul_assoc]

/-- Evaluation of `Subgroup.semidirectGraphMulEquiv`. -/
@[simp]
theorem semidirectGraphMulEquiv_apply_val {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)}
    (x : U ⋊[U.semidirectGraphAction ι hU] H) :
    (U.semidirectGraphMulEquiv ι hU x).val = (x.left.val * ι x.right, x.right) := by
  simp [semidirectGraphMulEquiv]

/-- Evaluation of the inverse of `Subgroup.semidirectGraphMulEquiv`. -/
@[simp]
theorem semidirectGraphMulEquiv_symm_apply {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} (s : U.semidirectGraph ι hU) :
    (U.semidirectGraphMulEquiv ι hU).symm s =
      ⟨⟨s.val.1 * (ι s.val.2)⁻¹, mem_semidirectGraph_iff_mul_inv_mem.1 s.property⟩, s.val.2⟩ := by
  simp [semidirectGraphMulEquiv]

end Subgroup
