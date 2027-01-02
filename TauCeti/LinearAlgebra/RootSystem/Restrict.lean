/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Hom
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Restricting a root pairing to a reflection-stable set of roots

Let `P` be a root pairing with weight space `M` and coweight space `N`, and let `p` be a property of
its roots which the reflections in the roots with `p` preserve. The roots with `p` and their coroots
form a root pairing on the same spaces `M` and `N`, with the same pairing
(`RootPairing.restrictIdx`). Its roots need not span, even if those of `P` do.

Three constructions are instances of this one:

* the indivisible roots, `RootPairing.indivisible`;
* the roots of one irreducible component, `RootPairing.ambientComponentPairing`;
* the roots of a standard Levi subgroup, `RootPairing.Base.leviPairing`.

## Main definitions

* `RootPairing.restrictIdx`: the root pairing of the roots with `p`.
* `RootPairing.Equiv.restrictIdx`: the restriction of an automorphism which permutes the roots with
  `p`.
* `RootPairing.Equiv.restrictIdxHom`: the restriction of an action which permutes the roots with
  `p`.

## Main results

* `RootPairing.corootSpan_restrictIdx_le`, `RootPairing.range_reflection_restrictIdx_subset`: the
  coroot span and the reflections of the restriction are contained in those of `P`.
* `RootPairing.Equiv.restrictIdx_mul`, `RootPairing.Equiv.restrictIdx_pow`,
  `RootPairing.Equiv.inv_restrictIdx`: restriction is compatible with the group operations.
* `RootPairing.exists_weylGroup_smul_eq_restrictIdx`: the Weyl group of the restriction acts on
  the weights through elements of the Weyl group of `P`.

## References

* `TauCeti.LinearAlgebra.RootSystem.Indivisible`: the root pairing of the indivisible roots,
  `RootPairing.indivisible`, of which `RootPairing.restrictIdx` is the general form.
-/

public section

open Function

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (p : ι → Prop)
  (hp : ∀ i, p i → ∀ j, p (P.reflectionPerm i j) ↔ p j)

/-- The **restriction of a root pairing** to the roots with a property `p` which the reflections in
these roots preserve: the root pairing on the same weight and coweight spaces, with the same
pairing, whose roots are the roots with `p` and whose coroots are their coroots. -/
def restrictIdx : RootPairing {i // p i} R M N where
  toLinearMap := P.toLinearMap
  root := (Embedding.subtype _).trans P.root
  coroot := (Embedding.subtype _).trans P.coroot
  root_coroot_two i := P.root_coroot_two i
  reflectionPerm i := Equiv.Perm.subtypePerm (P.reflectionPerm i) (hp i i.property)
  reflectionPerm_root i j := P.reflectionPerm_root i j
  reflectionPerm_coroot i j := P.reflectionPerm_coroot i j

@[simp]
theorem restrictIdx_toLinearMap : (P.restrictIdx p hp).toLinearMap = P.toLinearMap :=
  (rfl)

@[simp]
theorem restrictIdx_root (i : {i // p i}) : (P.restrictIdx p hp).root i = P.root i :=
  (rfl)

@[simp]
theorem restrictIdx_coroot (i : {i // p i}) : (P.restrictIdx p hp).coroot i = P.coroot i :=
  (rfl)

@[simp]
theorem coe_restrictIdx_reflectionPerm (i j : {i // p i}) :
    ((P.restrictIdx p hp).reflectionPerm i j : ι) = P.reflectionPerm i j :=
  (rfl)

/-- Restricting the roots commutes with exchanging roots and coroots. -/
@[simp]
theorem flip_restrictIdx : (P.restrictIdx p hp).flip =
    P.flip.restrictIdx p fun i hi j ↦ by simpa using hp i hi j :=
  (rfl)

@[simp]
theorem restrictIdx_pairing (i j : {i // p i}) :
    (P.restrictIdx p hp).pairing i j = P.pairing i j :=
  (rfl)

@[simp]
theorem restrictIdx_root' (i : {i // p i}) : (P.restrictIdx p hp).root' i = P.root' i :=
  (rfl)

@[simp]
theorem restrictIdx_coroot' (i : {i // p i}) : (P.restrictIdx p hp).coroot' i = P.coroot' i :=
  (rfl)

@[simp]
theorem restrictIdx_reflection (i : {i // p i}) :
    (P.restrictIdx p hp).reflection i = P.reflection i := by
  ext x
  simp [reflection_apply]

@[simp]
theorem restrictIdx_coreflection (i : {i // p i}) :
    (P.restrictIdx p hp).coreflection i = P.coreflection i := by
  ext x
  simp [coreflection_apply]

/-- The coroot span of the restriction lies in that of `P`. -/
theorem corootSpan_restrictIdx_le (S : Type*) [CommRing S] [Module S N] :
    (P.restrictIdx p hp).corootSpan S ≤ P.corootSpan S :=
  Submodule.span_mono <| Set.range_subset_iff.mpr fun i ↦ ⟨i, (P.restrictIdx_coroot p hp i).symm⟩

/-- The reflections in the roots of the restriction are among those in the roots of `P`. -/
theorem range_reflection_restrictIdx_subset :
    Set.range (P.restrictIdx p hp).reflection ⊆ Set.range P.reflection :=
  Set.range_subset_iff.mpr fun i ↦ ⟨i, (P.restrictIdx_reflection p hp i).symm⟩

instance {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.restrictIdx p hp).IsValuedIn S :=
  ⟨fun i j ↦ by simpa using P.exists_value (S := S) i j⟩

@[simp]
theorem restrictIdx_pairingIn {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S]
    (i j : {i // p i}) : (P.restrictIdx p hp).pairingIn S i j = P.pairingIn S i j :=
  (rfl)

instance [P.IsReduced] : (P.restrictIdx p hp).IsReduced :=
  ⟨fun i j hij ↦ IsReduced.eq_or_eq_neg (P := P) i j (by simpa using hij)⟩

instance [P.flip.IsReduced] : (P.restrictIdx p hp).flip.IsReduced := by
  rw [flip_restrictIdx]
  infer_instance

/-! ### The Weyl group -/

/-- **The Weyl group of the restriction of a root pairing** to the roots with `p` acts on the
weights through elements of the Weyl group of `P`. -/
theorem exists_weylGroup_smul_eq_restrictIdx (v : (P.restrictIdx p hp).weylGroup) :
    ∃ w : P.weylGroup, ∀ x : M, w • x = v • x := by
  have hv : Equiv.weightHom _ v.val ∈ ((Equiv.weightHom P).domRestrict P.weylGroup).range := by
    rw [range_weylGroup_weightHom]
    have hsub : Set.range (P.restrictIdx p hp).reflection ⊆ Set.range P.reflection :=
      Set.range_subset_iff.mpr fun i ↦ ⟨i, (P.restrictIdx_reflection p hp i).symm⟩
    refine Subgroup.closure_mono hsub ?_
    rw [← range_weylGroup_weightHom]
    exact ⟨v, MonoidHom.domRestrict_apply ..⟩
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, fun x ↦ ?_⟩
  rw [Subgroup.smul_def, Subgroup.smul_def, ← Equiv.weightHom_apply_eq_smul,
    ← Equiv.weightHom_apply_eq_smul, ← hw, MonoidHom.domRestrict_apply]

/-! ### Automorphisms -/

namespace Equiv

variable {P p} {g : P.Aut} (hg : ∀ i, p (g.indexEquiv i) ↔ p i)

/-- **The restriction of an automorphism** of `P` which permutes the roots with `p` to the root
pairing of these roots. It acts as before on the weight and coweight spaces. -/
def restrictIdx : (P.restrictIdx p hp).Aut where
  weightMap := g.weightMap
  coweightMap := g.coweightMap
  indexEquiv := _root_.Equiv.Perm.subtypePerm g.indexEquiv hg
  weight_coweight_transpose := LinearMap.ext₂ fun x y ↦ by
    simpa using congr($(g.weight_coweight_transpose) x y)
  root_weightMap := funext fun i ↦ by simpa using congrFun g.root_weightMap i
  coroot_coweightMap := funext fun i ↦ by
    simpa [← _root_.Equiv.Perm.inv_def, _root_.Equiv.Perm.inv_subtypePerm] using
      congrFun g.coroot_coweightMap i
  bijective_weightMap := g.bijective_weightMap
  bijective_coweightMap := g.bijective_coweightMap

@[simp]
theorem weightMap_restrictIdx : (restrictIdx hp hg).weightMap = g.weightMap :=
  (rfl)

@[simp]
theorem coweightMap_restrictIdx : (restrictIdx hp hg).coweightMap = g.coweightMap :=
  (rfl)

@[simp]
theorem weightEquiv_restrictIdx : (restrictIdx hp hg).weightEquiv = g.weightEquiv :=
  LinearEquiv.ext fun _ ↦ (rfl)

@[simp]
theorem coweightEquiv_restrictIdx : (restrictIdx hp hg).coweightEquiv = g.coweightEquiv :=
  LinearEquiv.ext fun _ ↦ (rfl)

@[simp]
theorem coe_restrictIdx_indexEquiv (i : {i // p i}) :
    ((restrictIdx hp hg).indexEquiv i : ι) = g.indexEquiv i :=
  (rfl)

@[simp]
theorem coe_restrictIdx_indexEquiv_symm (i : {i // p i}) :
    ((restrictIdx hp hg).indexEquiv.symm i : ι) = g.indexEquiv.symm i :=
  (rfl)

private theorem weightHom_restrictIdx :
    weightHom _ (restrictIdx hp hg) = weightHom P g := by
  rw [weightHom_apply, weightEquiv_restrictIdx, weightHom_apply]

/-- The identity restricts to the identity. -/
@[simp]
theorem restrictIdx_one : restrictIdx (g := 1) hp (fun _ ↦ by simp) = 1 :=
  weightHom_injective _ <| by rw [weightHom_restrictIdx, map_one, map_one]

/-- Restriction to the roots with `p` is multiplicative.

Not a `simp` lemma: `RootPairing.Equiv.mul_eq_comp` rewrites the product first, and
`RootPairing.Equiv.restrictIdx_comp_restrictIdx` then applies. -/
theorem restrictIdx_mul {h : P.Aut} (hh : ∀ i, p (h.indexEquiv i) ↔ p i) :
    restrictIdx hp hg * restrictIdx hp hh =
      restrictIdx (g := g * h) hp fun i ↦ by simpa using (hg _).trans (hh i) :=
  weightHom_injective _ <| by
    rw [map_mul, weightHom_restrictIdx, weightHom_restrictIdx, weightHom_restrictIdx, map_mul]

/-- Restriction to the roots with `p` is multiplicative, stated with `RootPairing.Equiv.comp`, the
`simp` normal form of products of automorphisms. -/
@[simp]
theorem restrictIdx_comp_restrictIdx {h : P.Aut} (hh : ∀ i, p (h.indexEquiv i) ↔ p i) :
    (restrictIdx hp hg).comp (restrictIdx hp hh) =
      restrictIdx (g := g.comp h) hp fun i ↦ by simpa using (hg _).trans (hh i) := by
  simpa only [mul_eq_comp] using restrictIdx_mul hp hg hh

/-- Restriction to the roots with `p` is compatible with powers. -/
@[simp]
theorem restrictIdx_pow (n : ℕ) :
    restrictIdx hp hg ^ n = restrictIdx (g := g ^ n) hp fun i ↦ by
      simpa using _root_.Equiv.Perm.zpow_apply_iff_of_apply_iff g.indexEquiv hg n i :=
  weightHom_injective _ <| by
    rw [map_pow, weightHom_restrictIdx, weightHom_restrictIdx, map_pow]

/-- Restriction to the roots with `p` is compatible with inverses. -/
@[simp]
theorem inv_restrictIdx :
    (restrictIdx hp hg)⁻¹ = restrictIdx (g := g⁻¹) hp fun i ↦ by
      simpa using _root_.Equiv.Perm.zpow_apply_iff_of_apply_iff g.indexEquiv hg (-1) i :=
  weightHom_injective _ <| by
    rw [map_inv, weightHom_restrictIdx, weightHom_restrictIdx, map_inv]

/-- An automorphism of finite order restricts to one of finite order. -/
theorem isOfFinOrder_restrictIdx (h : IsOfFinOrder g) : IsOfFinOrder (restrictIdx hp hg) := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  simp only [restrictIdx_pow, h, restrictIdx_one]

section Action

variable {Γ : Type*} [MulOneClass Γ] {μ : Γ →* P.Aut}
  (hμ : ∀ γ i, p ((μ γ).indexEquiv i) ↔ p i)

/-- **The restriction of an action** `μ` of `Γ` on `P`, under which every element permutes the roots
with `p`, to the root pairing of these roots. -/
def restrictIdxHom : Γ →* (P.restrictIdx p hp).Aut where
  toFun γ := restrictIdx hp (hμ γ)
  map_one' := by simp only [map_one, restrictIdx_one]
  map_mul' γ γ' := by simp only [map_mul, restrictIdx_mul]

/-- An element of `Γ` acts on the restriction by the restriction of its action on `P`. -/
@[simp]
theorem restrictIdxHom_apply (γ : Γ) : restrictIdxHom hp hμ γ = restrictIdx hp (hμ γ) :=
  (rfl)

/-- If `γ` acts on `P` as a power of `φ`, it does so on the restriction. -/
theorem restrictIdxHom_mem_zpowers {φ γ : Γ} (hφ : μ γ ∈ Subgroup.zpowers (μ φ)) :
    restrictIdxHom hp hμ γ ∈ Subgroup.zpowers (restrictIdxHom hp hμ φ) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hφ
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, weightHom_injective _ ?_⟩
  rw [map_zpow, restrictIdxHom_apply, restrictIdxHom_apply, weightHom_restrictIdx,
    weightHom_restrictIdx, ← map_zpow, hk]

end Action

end Equiv

end RootPairing
