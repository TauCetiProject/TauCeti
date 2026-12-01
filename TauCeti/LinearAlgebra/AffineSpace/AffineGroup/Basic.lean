/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.GroupTheory.GroupAction.Regular.Basic

/-!
# The affine group as a permutation group

For a ring `K`, a `K`-module `V` and an affine space `P` over `V`, the group `P ≃ᵃ[K] P` of affine
automorphisms of `P` acts on `P` by evaluation. This file records that action and the part played
in it by the translations `AffineEquiv.constVAdd K P v`.

The action is faithful. The translations are the kernel of the linear part
`AffineEquiv.linearHom`, so they form a normal subgroup, and conjugation by `g` carries the
translation by `v` to the translation by `g.linear v`. They act regularly on `P`, that is,
transitively and freely, and so they are a complement of the stabilizer of each point: the affine
group is a group with a regular normal subgroup in the sense of Cameron, §1.7, and Dixon and
Mortimer, §7.2.

Taking linear parts identifies the stabilizer of a point `a` with `V ≃ₗ[K] V`: the affine
automorphisms fixing `a` are the maps `AffineEquiv.ofLinearEquiv e a a`. When `P` is the module `V`
itself and `a = 0`, these are the linear automorphisms `e.toAffineEquiv`.

## Main definitions

* `AffineEquiv.applyMulAction`: the action of `P ≃ᵃ[K] P` on `P` by evaluation, with
  `AffineEquiv.smul_def`.
* `AffineEquiv.stabilizerMulEquiv`: the isomorphism from the stabilizer of a point in
  `P ≃ᵃ[K] P` to `V ≃ₗ[K] V`.

## Main results

* `AffineEquiv.applyFaithfulSMul`: the action is faithful.
* `AffineEquiv.constVAddHom_injective`, `AffineEquiv.ker_linearHom`: the translations form a copy
  of `V`, which is the kernel of the linear part.
* `AffineEquiv.mul_constVAdd_mul_inv`: conjugation acts on the translations through the linear
  part.
* The instances `MulAction.IsPretransitive (AffineEquiv.constVAddHom K P).range P` and
  `IsCancelSMul (AffineEquiv.constVAddHom K P).range P`: the translations act regularly.
* `AffineEquiv.isComplement'_range_constVAddHom_stabilizer`: the translations and the stabilizer
  of a point are complements.
* `AffineEquiv.linearHom_surjective`: every linear automorphism is a linear part.
* `AffineEquiv.ofLinearEquiv_linear_eq_self_iff`, `AffineEquiv.toAffineEquiv_linear_eq_self_iff`:
  an affine automorphism fixes a point exactly when it is determined there by its linear part.
* `AffineEquiv.coe_stabilizer_zero`: the stabilizer of `0` in `V ≃ᵃ[K] V` is the range of
  `LinearEquiv.toAffineEquiv`.
* `AffineEquiv.fixingSubgroup_eq`: `AffineEquiv.fixingSubgroup` is the pointwise fixer
  `fixingSubgroup` of the action.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

open MulAction

namespace AffineEquiv

section Torsor

variable {K V P : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- The group `P ≃ᵃ[K] P` of affine automorphisms of an affine space `P` acts on `P` by
evaluation. -/
instance applyMulAction : MulAction (P ≃ᵃ[K] P) P where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- An affine automorphism `g` of `P` acts on a point `x` by `g • x = g x`. -/
@[simp]
theorem smul_def (g : P ≃ᵃ[K] P) (x : P) : g • x = g x := (rfl)

/-- `AffineEquiv.applyMulAction` is faithful. -/
instance applyFaithfulSMul : FaithfulSMul (P ≃ᵃ[K] P) P where
  eq_of_smul_eq_smul h := AffineEquiv.ext h

variable (K) in
/-- The subgroup `AffineEquiv.fixingSubgroup K s` of affine automorphisms of `P` fixing each
point of a set `s` is the pointwise fixer `fixingSubgroup (P ≃ᵃ[K] P) s` of `s` under the action
of `P ≃ᵃ[K] P` on `P` by evaluation. -/
theorem fixingSubgroup_eq (s : Set P) :
    fixingSubgroup K s = _root_.fixingSubgroup (P ≃ᵃ[K] P) s := by
  ext g
  simp [_root_.mem_fixingSubgroup_iff]

variable (K P)

/-- The homomorphism `AffineEquiv.constVAddHom K P` sending a vector `v` to the translation of
the affine space `P` by `v` is injective. -/
theorem constVAddHom_injective : Function.Injective (constVAddHom K P) := by
  intro v w h
  obtain ⟨x⟩ := AddTorsor.nonempty (G := V) (P := P)
  have hx : v.toAdd +ᵥ x = w.toAdd +ᵥ x := by
    simpa only [constVAddHom_apply, constVAdd_apply] using DFunLike.congr_fun h x
  exact Multiplicative.toAdd.injective (vadd_right_cancel x hx)

/-- The kernel of the linear part `AffineEquiv.linearHom` on the affine automorphisms of an
affine space `P` is the group of translations, the range of `AffineEquiv.constVAddHom K P`. -/
theorem ker_linearHom :
    (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V).ker = (constVAddHom K P).range := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, linearHom_apply]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
    refine ⟨Multiplicative.ofAdd (g a -ᵥ a), AffineEquiv.ext fun x ↦ ?_⟩
    have hx : g x = (x -ᵥ a) +ᵥ g a := by
      simpa [hg] using g.map_vadd a (x -ᵥ a)
    rw [constVAddHom_apply, toAdd_ofAdd, constVAdd_apply, hx, eq_vadd_iff_vsub_eq,
      vadd_vsub_assoc, add_comm, vsub_add_vsub_cancel]
  · rintro ⟨v, rfl⟩
    simp [LinearEquiv.one_eq_refl]

/-- The translations form a normal subgroup of the group of affine automorphisms of an affine
space. -/
instance : (constVAddHom K P).range.Normal :=
  ker_linearHom K P ▸ MonoidHom.normal_ker _

/-- The translations act transitively on an affine space. -/
instance : IsPretransitive (constVAddHom K P).range P where
  exists_smul_eq x y :=
    ⟨⟨constVAdd K P (y -ᵥ x), Multiplicative.ofAdd (y -ᵥ x), rfl⟩, vsub_vadd y x⟩

/-- The group of affine automorphisms of an affine space acts transitively on it. -/
instance : IsPretransitive (P ≃ᵃ[K] P) P :=
  IsPretransitive.of_smul_eq (M := (constVAddHom K P).range) Subtype.val rfl

/-- The translations act freely on an affine space: a translation fixing a point is the
identity. -/
instance : IsCancelSMul (constVAddHom K P).range P :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr <| by
    rintro ⟨_, v, rfl⟩ x h
    have hx : v.toAdd +ᵥ x = (0 : V) +ᵥ x := by
      simpa only [Subgroup.mk_smul, smul_def, constVAddHom_apply, constVAdd_apply, zero_vadd]
        using h
    have hv : v = 1 := Multiplicative.toAdd.injective (vadd_right_cancel x hx)
    exact Subtype.ext ((congrArg (constVAddHom K P) hv).trans (map_one _))

variable {K P} in
/-- Conjugating the translation by `v` by an affine automorphism `g` of an affine space gives the
translation by `g.linear v`. -/
theorem mul_constVAdd_mul_inv (g : P ≃ᵃ[K] P) (v : V) :
    g * constVAdd K P v * g⁻¹ = constVAdd K P (g.linear v) := by
  ext x
  simp [inv_def]

/-- Every linear automorphism of `V` is the linear part of an affine automorphism of an affine
space `P` over `V`. -/
theorem linearHom_surjective :
    Function.Surjective (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V) := fun e ↦ by
  obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
  exact ⟨ofLinearEquiv e a a, linear_ofLinearEquiv e a a⟩

variable {P} in
/-- In the group of affine automorphisms of an affine space `P`, the translations and the
stabilizer of a point `a` are complements. -/
theorem isComplement'_range_constVAddHom_stabilizer (a : P) :
    (constVAddHom K P).range.IsComplement' (stabilizer (P ≃ᵃ[K] P) a) :=
  (constVAddHom K P).range.isComplement'_stabilizer_of_regular a

variable {K P} in
/-- An affine automorphism `g` of an affine space fixes a point `a` if and only if it is the
affine automorphism with linear part `g.linear` fixing `a`. -/
theorem ofLinearEquiv_linear_eq_self_iff {g : P ≃ᵃ[K] P} {a : P} :
    ofLinearEquiv g.linear a a = g ↔ g a = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ AffineEquiv.ext fun x ↦ ?_⟩
  · rw [← h]
    simp
  · simpa [h] using (g.map_vadd a (x -ᵥ a)).symm

variable {P} in
/-- Taking linear parts is an isomorphism from the stabilizer of a point `a` in the group of
affine automorphisms of an affine space `P` over `V` onto the group of linear automorphisms of
`V`. Its inverse sends `e` to `AffineEquiv.ofLinearEquiv e a a`, the affine automorphism with
linear part `e` fixing `a`. -/
def stabilizerMulEquiv (a : P) : stabilizer (P ≃ᵃ[K] P) a ≃* (V ≃ₗ[K] V) where
  toFun g := g.val.linear
  invFun e := ⟨ofLinearEquiv e a a, by simp [mem_stabilizer_iff]⟩
  left_inv g := Subtype.ext (ofLinearEquiv_linear_eq_self_iff.mpr g.property)
  right_inv e := linear_ofLinearEquiv e a a
  map_mul' _ _ := rfl

variable {K P}

/-- `AffineEquiv.stabilizerMulEquiv` sends an affine automorphism fixing `a` to its linear
part. -/
@[simp]
theorem stabilizerMulEquiv_apply {a : P} (g : stabilizer (P ≃ᵃ[K] P) a) :
    stabilizerMulEquiv K a g = (g : P ≃ᵃ[K] P).linear := (rfl)

/-- The inverse of `AffineEquiv.stabilizerMulEquiv` sends a linear automorphism `e` to the affine
automorphism `AffineEquiv.ofLinearEquiv e a a`. -/
@[simp]
theorem coe_stabilizerMulEquiv_symm_apply (a : P) (e : V ≃ₗ[K] V) :
    ((stabilizerMulEquiv K a).symm e : P ≃ᵃ[K] P) = ofLinearEquiv e a a := (rfl)

end Torsor

section Module

variable {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- For a module as an affine space over itself, the affine automorphism with linear part `e`
fixing `0` is `e.toAffineEquiv`. -/
@[simp]
theorem ofLinearEquiv_zero_zero (e : V ≃ₗ[K] V) :
    ofLinearEquiv e (0 : V) 0 = e.toAffineEquiv := by
  ext x
  simp

/-- An affine automorphism `g` of a module is the affine map of its linear part if and only if it
fixes `0`. -/
theorem toAffineEquiv_linear_eq_self_iff {g : V ≃ᵃ[K] V} :
    g.linear.toAffineEquiv = g ↔ g 0 = 0 := by
  rw [← ofLinearEquiv_zero_zero, ofLinearEquiv_linear_eq_self_iff]

/-- For a module `V`, the inverse of `AffineEquiv.stabilizerMulEquiv K (0 : V)` sends a linear
automorphism `e` to `e.toAffineEquiv`. -/
theorem coe_stabilizerMulEquiv_zero_symm_apply (e : V ≃ₗ[K] V) :
    ((stabilizerMulEquiv K (0 : V)).symm e : V ≃ᵃ[K] V) = e.toAffineEquiv := by
  simp

variable (K V) in
/-- The stabilizer of `0` in the group of affine automorphisms of a module `V` consists of the
linear automorphisms of `V`: it is the range of `LinearEquiv.toAffineEquiv`. -/
theorem coe_stabilizer_zero :
    (stabilizer (V ≃ᵃ[K] V) (0 : V) : Set (V ≃ᵃ[K] V)) = Set.range LinearEquiv.toAffineEquiv := by
  ext g
  rw [SetLike.mem_coe, mem_stabilizer_iff, smul_def]
  refine ⟨fun h ↦ ⟨g.linear, toAffineEquiv_linear_eq_self_iff.mpr h⟩, ?_⟩
  rintro ⟨e, rfl⟩
  exact e.map_zero

end Module

end AffineEquiv
