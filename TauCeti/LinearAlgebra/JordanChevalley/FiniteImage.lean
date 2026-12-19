/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# Semisimplicity through a normal subgroup with finite image

Let `π` be a homomorphism from a group `G` to the general linear group of a finite-dimensional
vector space over a field of characteristic zero. Suppose that a normal subgroup `N` has finite
image and that every element of `G` lies in a coset `φ ^ k • N` of an integer power of one
element `φ`. If `π φ` is semisimple, then `π w` is semisimple for every `w`.

The proof finds a power `φ ^ d` whose image commutes with the image of `N`. For `w` in the coset
of `φ ^ k`, the power `w ^ d` is the product of `φ ^ (k * d)` and an element of `N`. The two
factors have commuting semisimple images, and a power of a linear automorphism is semisimple
exactly when the automorphism is.

## Main results

* `MonoidHom.exists_zpow_commute_of_finite_image`: a nonzero power of `φ` has an image that
  commutes with the finite image of a normal subgroup.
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

/-- **A power of `φ` commuting with a finite normal image.** If `N` is a normal subgroup whose
image under `π` is finite, then for each `φ` some nonzero integer power `φ ^ d` has an image
that commutes with `π i` for every `i ∈ N`. -/
theorem exists_zpow_commute_of_finite_image {G H : Type*} [Group G] [Group H] (π : G →* H)
    (N : Subgroup G) [N.Normal] (hN : (π '' (N : Set G)).Finite) (φ : G) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ i ∈ N, Commute (π (φ ^ d)) (π i) := by
  have : Finite (π '' (N : Set G)) := hN.to_subtype
  let f : ℤ → π '' (N : Set G) → π '' (N : Set G) := fun n s ↦
    ⟨π (φ ^ n) * s * π (φ ^ n)⁻¹, by
      obtain ⟨i, hi, hs⟩ := s.property
      refine ⟨φ ^ n * i * (φ ^ n)⁻¹, ‹N.Normal›.conj_mem i hi _, ?_⟩
      rw [map_mul, map_mul, hs]⟩
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨n₂ - n₁, sub_ne_zero.mpr hne.symm, fun i hi ↦ ?_⟩
  have h := congrArg Subtype.val (congrFun heq ⟨π i, i, hi, rfl⟩)
  simp only [f, ← map_mul] at h
  refine (commute_iff_eq _ _).mpr ?_
  calc π (φ ^ (n₂ - n₁)) * π i
      = π (φ ^ (-n₁)) * π (φ ^ n₂ * i * (φ ^ n₂)⁻¹) * π (φ ^ n₂) := by
        simp only [← map_mul]
        congr 1
        group
    _ = π (φ ^ (-n₁)) * π (φ ^ n₁ * i * (φ ^ n₁)⁻¹) * π (φ ^ n₂) := by rw [h]
    _ = π i * π (φ ^ (n₂ - n₁)) := by
        simp only [← map_mul]
        congr 1
        group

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
