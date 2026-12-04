/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Units
import Mathlib.GroupTheory.IndexNormal
public import TauCeti.GroupTheory.Index.Two

/-!
# The sign group of a linearly ordered ring

For a linearly ordered ring, the positive units `Units.posSubgroup R` form an index-`2` subgroup, so
it has finite index. Together with the general finite-index-preimage instance
(`Subgroup.instFiniteIndexComap`), this yields the finiteness of the totally positive units of a
number field, hence of its narrow class group.

Being of index `2`, the quotient `Rˣ ⧸ Units.posSubgroup R` is *the* two-element sign group;
`Units.signEquiv` identifies it with `ℤˣ`, which is how a sign is usually presented concretely.

## Main definitions and results

* `Units.instFiniteIndexPosSubgroup`: the positive units have finite index.
* `Units.instHasUniqueRootsPosSubgroup`: the positive units have unique roots, so a
  homomorphism into them is determined by its values up to positive multiples.
* `Units.signEquiv`: the sign isomorphism `Rˣ ⧸ Units.posSubgroup R ≃* ℤˣ`, with
  `Units.signEquiv_mk_eq_one_iff` and `Units.signEquiv_mk_eq_neg_one_iff` reading its two values
  off the sign of a unit.
* `Units.signAddHom`: the same sign written additively, `Additive Rˣ →+ ZMod 2`, sending negative
  units to `1` and positive units to `0` (`Units.signAddHom_ofMul`).
-/

public section

namespace Units

/-- The underlying set of positive units is the preimage of the positive interval under `val`. -/
@[simp]
theorem coe_posSubgroup (R : Type*) [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] :
    (Units.posSubgroup R : Set Rˣ) = Units.val ⁻¹' Set.Ioi (0 : R) :=
  (rfl)

/-- The positive units of a linearly ordered ring form an index-`2`, hence finite-index,
subgroup. -/
instance instFiniteIndexPosSubgroup (R : Type*) [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    (Units.posSubgroup R).FiniteIndex :=
  ⟨by rw [Units.index_posSubgroup]; decide⟩

/-- The positive units of a linearly ordered semiring are torsion-free: a positive element is
determined by any of its nonzero powers. -/
instance instHasUniqueRootsPosSubgroup (R : Type*) [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] : HasUniqueRoots (Units.posSubgroup R) where
  pow_left_injective _ hn x y h := Subtype.ext <| Units.ext <|
    (pow_left_inj₀ ((Units.mem_posSubgroup _).1 x.property).le
        ((Units.mem_posSubgroup _).1 y.property).le
      hn).1 (by simpa using congrArg (fun z : Units.posSubgroup R ↦ ((z : Rˣ) : R)) h)

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

local instance : (Units.posSubgroup R).Normal :=
  Subgroup.normal_of_index_eq_two (Units.index_posSubgroup R)

variable (R) in
/-- **The sign isomorphism of a linearly ordered ring.** The units of `R` modulo the
positive ones form the two-element sign group `ℤˣ`, the class of a unit being its sign.

It is the sign indicator `Subgroup.signIndicatorHom` of the index-two subgroup of positive units,
descended to the quotient. The class of a positive unit is sent to `1` and the class of a negative
unit to `-1`; these two values are read off by `Units.signEquiv_mk_eq_one_iff` and
`Units.signEquiv_mk_eq_neg_one_iff`. -/
noncomputable def signEquiv : Rˣ ⧸ Units.posSubgroup R ≃* ℤˣ :=
  QuotientGroup.liftEquiv _
    (((Units.posSubgroup R).signIndicatorHom_surjective_iff_index_eq_two _).2
      (Units.index_posSubgroup R))
    ((Units.posSubgroup R).ker_signIndicatorHom (Units.index_posSubgroup R ▸ dvd_rfl)).symm

-- Not a `simp` lemma: the simp set already reaches this statement through
-- `EmbeddingLike.map_eq_one_iff` and `QuotientGroup.eq_one_iff`, so tagging it fails `simpNF`.
/-- The sign of a unit is `1` exactly when the unit is positive. -/
theorem signEquiv_mk_eq_one_iff (u : Rˣ) :
    signEquiv R (QuotientGroup.mk u) = 1 ↔ (0 : R) < u := by
  rw [map_eq_one_iff _ (signEquiv R).injective, QuotientGroup.eq_one_iff, Units.mem_posSubgroup]

/-- The sign of a unit is `-1` exactly when the unit is negative. -/
@[simp] theorem signEquiv_mk_eq_neg_one_iff (u : Rˣ) :
    signEquiv R (QuotientGroup.mk u) = -1 ↔ (u : R) < 0 := by
  simp [signEquiv, u.ne_zero.le_iff_lt]

variable (R) in
/-- **The additive sign of a linearly ordered ring**, with values in `ZMod 2`: `1` on negative
units and `0` on positive units. It is the character `Subgroup.indexTwoCharacter` of the
index-two subgroup `Units.posSubgroup R` of positive units, written additively. -/
noncomputable def signAddHom : Additive Rˣ →+ ZMod 2 :=
  MonoidHom.toAdditiveLeft ((Units.posSubgroup R).indexTwoCharacter (Units.index_posSubgroup R))

@[simp]
theorem signAddHom_ofMul (u : Rˣ) :
    signAddHom R (Additive.ofMul u) = if (u : R) < 0 then 1 else 0 := by
  rcases lt_or_gt_of_ne u.ne_zero with hu | hu <;> simp [signAddHom, hu, hu.not_gt]

end Units
