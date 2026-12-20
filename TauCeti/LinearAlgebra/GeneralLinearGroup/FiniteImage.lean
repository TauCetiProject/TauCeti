/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.GroupTheory.Subgroup.FiniteImage
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# Semisimplicity through a normal subgroup with finite image

Let `π` be a homomorphism from a group `G` to the general linear group of a finite-dimensional
vector space over a field of characteristic zero. Suppose that a normal subgroup `N` has finite
image and that every element of `G` lies in a coset `φ ^ k • N` of an integer power of one
element `φ`. If `π φ` is semisimple, then `π w` is semisimple for every `w`.

A power `φ ^ d` has an image that commutes with the image of `N`
(`MonoidHom.exists_zpow_commute_of_finite_image`). For `w` in the coset
of `φ ^ k`, the power `w ^ d` is the product of `φ ^ (k * d)` and an element of `N`. The two
factors have commuting semisimple images, and a power of a linear automorphism is semisimple
exactly when the automorphism is.

## Main results

* `MonoidHom.isSemisimple_apply_of_finite_image`: the semisimplicity statement above for a
  homomorphism into the general linear group.
* `Representation.isSemisimple_apply_of_finite_image`: the same statement for a linear
  representation.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.
-/

public section

open LinearMap.GeneralLinearGroup

namespace MonoidHom

variable {K V G : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group G]

/-- **Semisimplicity passes through a normal subgroup with finite image.** Let `N` be a normal
subgroup of `G` with finite image under `π`, and let `φ` be such that every `w` lies in a coset
`φ ^ k • N`. If `π φ` is semisimple, then `π w` is semisimple for every `w`. -/
theorem isSemisimple_apply_of_finite_image (π : G →* LinearMap.GeneralLinearGroup K V)
    (N : Subgroup G) [N.Normal] (hN : (π '' (N : Set G)).Finite) {φ : G}
    (hφ : ∀ w, ∃ k : ℤ, (φ ^ k)⁻¹ * w ∈ N) (hs : IsSemisimple (π φ)) (w : G) :
    IsSemisimple (π w) := by
  obtain ⟨d, hd, hcomm⟩ := π.exists_zpow_commute_of_finite_image N hN φ
  obtain ⟨k, hk⟩ := hφ w
  -- `w ^ d` and `φ ^ (k * d)` have the same image in the quotient `G ⧸ N`.
  have hq : ((w ^ d : G) : G ⧸ N) = ((φ ^ (k * d) : G) : G ⧸ N) :=
    calc ((w ^ d : G) : G ⧸ N) = (w : G ⧸ N) ^ d := QuotientGroup.mk_zpow _ _ _
      _ = ((φ ^ k : G) : G ⧸ N) ^ d := by rw [← QuotientGroup.eq.mpr hk]
      _ = ((φ ^ (k * d) : G) : G ⧸ N) := by rw [← QuotientGroup.mk_zpow, ← zpow_mul]
  have hjN : (φ ^ (k * d))⁻¹ * w ^ d ∈ N := QuotientGroup.eq.mp hq.symm
  set j : G := (φ ^ (k * d))⁻¹ * w ^ d
  have hwj : w ^ d = φ ^ (k * d) * j := (mul_inv_cancel_left _ _).symm
  -- The image of `j` has finite order, hence is semisimple in characteristic zero.
  have hfin : (N.map π : Set (LinearMap.GeneralLinearGroup K V)).Finite := by
    rwa [Subgroup.coe_map]
  have : Finite (N.map π) := hfin.to_subtype
  obtain ⟨n, hn, hpow⟩ :=
    (isOfFinOrder_of_finite (⟨π j, Subgroup.mem_map_of_mem π hjN⟩ : N.map π)).exists_pow_eq_one
  have hjpow : π j ^ n = 1 := by simpa using congrArg Subtype.val hpow
  have hB : IsSemisimple (π j) := (isSemisimple_def _).mpr
    (Module.End.isSemisimple_of_pow_eq_one (n := n) (Nat.cast_ne_zero.mpr hn.ne')
      (by rw [← Units.val_pow_eq_pow_val, hjpow, Units.val_one]))
  have hA : IsSemisimple (π φ ^ (k * d)) := hs.zpow _
  have hc : Commute (π φ ^ (k * d)) (π j) := by
    have h := (hcomm j hjN).zpow_left k
    rwa [map_zpow, ← zpow_mul'] at h
  have hwd : IsSemisimple (π w ^ d) := by
    rw [← map_zpow, hwj, map_mul, map_zpow]
    exact hA.mul_of_commute hB hc
  exact (isSemisimple_zpow_iff (Int.cast_ne_zero.mpr hd) (π w)).mp hwd

end MonoidHom

namespace Representation

variable {K V G : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group G]

/-- **Semisimplicity passes through a normal subgroup with finite image**, for a linear
representation `ρ`: if `ρ φ` is semisimple, `N` is normal with finite image, and every `w` lies
in a coset `φ ^ k • N`, then `ρ w` is semisimple for every `w`. -/
theorem isSemisimple_apply_of_finite_image (ρ : Representation K G V) (N : Subgroup G)
    [N.Normal] (hN : (ρ '' (N : Set G)).Finite) {φ : G}
    (hφ : ∀ w, ∃ k : ℤ, (φ ^ k)⁻¹ * w ∈ N) (hs : Module.End.IsSemisimple (ρ φ)) (w : G) :
    Module.End.IsSemisimple (ρ w) := by
  have hU : (ρ.toHomUnits '' (N : Set G)).Finite := by
    refine Set.Finite.of_finite_image (f := Units.val) ?_ Units.val_injective.injOn
    rw [Set.image_image]
    simpa only [MonoidHom.coe_toHomUnits] using hN
  have hs' : IsSemisimple (ρ.toHomUnits φ) := by
    rw [isSemisimple_def, MonoidHom.coe_toHomUnits]
    exact hs
  have h := ρ.toHomUnits.isSemisimple_apply_of_finite_image N hU hφ hs' w
  rwa [isSemisimple_def, MonoidHom.coe_toHomUnits] at h

end Representation
