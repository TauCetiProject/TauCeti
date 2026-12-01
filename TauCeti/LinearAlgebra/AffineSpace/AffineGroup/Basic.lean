/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.GroupTheory.GroupAction.Regular.Basic

/-!
# The affine group as a permutation group with a regular normal subgroup

For a ring `K`, a `K`-module `V` and an affine space `P` over `V`, the group `P ≃ᵃ[K] P` of affine
automorphisms of `P` acts on `P` by evaluation (`AffineEquiv.applyMulAction`). This file describes
that action through the translations and the point stabilizers.

The translations, the range of `AffineEquiv.constVAddHom K P`, are a normal subgroup. They act
regularly on `P`, that is, transitively and freely, and so they are a complement of the stabilizer
of each point: the affine group is a group with a regular normal subgroup in the sense of Cameron,
§1.7, and Dixon and Mortimer, §7.2.

An affine automorphism `g` fixes a point `a` exactly when `g = AffineEquiv.ofLinearEquiv g.linear
a a` (`AffineEquiv.ofLinearEquiv_linear_eq_self_iff`). So the stabilizer of `a` consists of the
maps `AffineEquiv.ofLinearEquiv e a a` for `e : V ≃ₗ[K] V`, and taking linear parts identifies it
with `V ≃ₗ[K] V`. When `P` is the module `V` itself and `a = 0`, the map
`AffineEquiv.ofLinearEquiv e 0 0` is `e.toAffineEquiv`, and the stabilizer of `0` consists of the
linear automorphisms.

## Main definitions

* `TauCeti.affineEquivStabilizerMulEquiv`: the isomorphism from the stabilizer of a point in
  `P ≃ᵃ[K] P` to `V ≃ₗ[K] V`.

## Main results

* The instances `MulAction.IsPretransitive (AffineEquiv.constVAddHom K P).range P` and
  `IsCancelSMul (AffineEquiv.constVAddHom K P).range P`: the translations act regularly.
* `TauCeti.isComplement'_range_constVAddHom_stabilizer`: the translations and the stabilizer of a
  point are complements.
* `TauCeti.coe_stabilizer_affineEquiv`: the stabilizer of `a` in `P ≃ᵃ[K] P` is the range of
  `e ↦ AffineEquiv.ofLinearEquiv e a a`.
* `TauCeti.coe_stabilizer_affineEquiv_zero`: the stabilizer of `0` in `V ≃ᵃ[K] V` is the range of
  `LinearEquiv.toAffineEquiv`.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

open MulAction AffineEquiv

namespace TauCeti

section Torsor

variable (K : Type*) {V : Type*} (P : Type*) [Ring K] [AddCommGroup V] [Module K V]
  [AddTorsor V P]

/-- The translations act transitively on an affine space. -/
instance : IsPretransitive (constVAddHom K P).range P where
  exists_smul_eq x y :=
    ⟨⟨constVAddHom K P (Multiplicative.ofAdd (y -ᵥ x)), MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩, by
      simp only [Subgroup.mk_smul, smul_def, constVAddHom_apply, constVAdd_apply, toAdd_ofAdd,
        vsub_vadd]⟩

/-- The translations act freely on an affine space: a translation fixing a point is the
identity. -/
instance : IsCancelSMul (constVAddHom K P).range P :=
  isCancelSMul_of_isMulCommutative

variable {P}

/-- In the group of affine automorphisms of an affine space `P`, the translations and the
stabilizer of a point `a` are complements. -/
theorem isComplement'_range_constVAddHom_stabilizer (a : P) :
    (constVAddHom K P).range.IsComplement' (stabilizer (P ≃ᵃ[K] P) a) :=
  (constVAddHom K P).range.isComplement'_stabilizer_of_regular a

/-- Taking linear parts is an isomorphism from the stabilizer of a point `a` in the group of
affine automorphisms of an affine space `P` over `V` onto the group of linear automorphisms of
`V`. Its inverse sends `e` to `AffineEquiv.ofLinearEquiv e a a`, the affine automorphism with
linear part `e` fixing `a`. -/
def affineEquivStabilizerMulEquiv (a : P) : stabilizer (P ≃ᵃ[K] P) a ≃* (V ≃ₗ[K] V) where
  toFun g := (g : P ≃ᵃ[K] P).linear
  invFun e := ⟨ofLinearEquiv e a a, by
    rw [mem_stabilizer_iff, smul_def, ofLinearEquiv_apply, vsub_self, map_zero, zero_vadd]⟩
  left_inv g := Subtype.ext <| ofLinearEquiv_linear_eq_self_iff.mpr <| by
    simpa only [mem_stabilizer_iff, smul_def] using g.property
  right_inv e := linear_ofLinearEquiv e a a
  map_mul' g h := by
    simpa only [Subgroup.coe_mul, linearHom_apply] using map_mul linearHom (g : P ≃ᵃ[K] P) h

variable {K}

/-- `TauCeti.affineEquivStabilizerMulEquiv` sends an affine automorphism fixing `a` to its linear
part. -/
@[simp]
theorem affineEquivStabilizerMulEquiv_apply {a : P} (g : stabilizer (P ≃ᵃ[K] P) a) :
    affineEquivStabilizerMulEquiv K a g = (g : P ≃ᵃ[K] P).linear := (rfl)

/-- The inverse of `TauCeti.affineEquivStabilizerMulEquiv` sends a linear automorphism `e` to the
affine automorphism `AffineEquiv.ofLinearEquiv e a a`. -/
@[simp]
theorem coe_affineEquivStabilizerMulEquiv_symm_apply (a : P) (e : V ≃ₗ[K] V) :
    ((affineEquivStabilizerMulEquiv K a).symm e : P ≃ᵃ[K] P) = ofLinearEquiv e a a := (rfl)

variable (K) in
/-- The stabilizer of a point `a` in the group of affine automorphisms of an affine space `P`
over `V` consists of the maps `AffineEquiv.ofLinearEquiv e a a` for `e` a linear automorphism of
`V`. -/
theorem coe_stabilizer_affineEquiv (a : P) :
    (stabilizer (P ≃ᵃ[K] P) a : Set (P ≃ᵃ[K] P)) =
      Set.range fun e : V ≃ₗ[K] V ↦ ofLinearEquiv e a a := by
  ext g
  rw [SetLike.mem_coe, mem_stabilizer_iff, smul_def, Set.mem_range]
  refine ⟨fun h ↦ ⟨g.linear, ofLinearEquiv_linear_eq_self_iff.mpr h⟩, ?_⟩
  rintro ⟨e, rfl⟩
  rw [ofLinearEquiv_apply, vsub_self, map_zero, zero_vadd]

end Torsor

/-- The stabilizer of `0` in the group of affine automorphisms of a module `V` consists of the
linear automorphisms of `V`: it is the range of `LinearEquiv.toAffineEquiv`. -/
theorem coe_stabilizer_affineEquiv_zero (K V : Type*) [Ring K] [AddCommGroup V] [Module K V] :
    (stabilizer (V ≃ᵃ[K] V) (0 : V) : Set (V ≃ᵃ[K] V)) = Set.range LinearEquiv.toAffineEquiv := by
  simp only [coe_stabilizer_affineEquiv, LinearEquiv.ofLinearEquiv_zero_zero]

end TauCeti
