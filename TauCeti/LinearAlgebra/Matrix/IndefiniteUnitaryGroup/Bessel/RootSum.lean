/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.LevelDilation

/-!
# Change of coordinates for the Bessel simple-root sum

Conjugating by the level dilation with parameter `t` scales the sum of the adjacent frame entries
by `t⁻¹` (`TauCeti.sum_inv_levelDilation_mul_mul_apply_besselFrame`). At a principal congruence
level `g` the quotient of the simple-root sum by `g` is integral
(`TauCeti.inv_mul_besselSimpleRootSum_mem_of_mem_besselCongruenceSubgroup`), and so is the
quotient of the difference of the simple-root sums of two Bessel elements that agree modulo the
level after conjugation (`TauCeti.inv_mul_sub_besselSimpleRootSum_mem_of_conj_congruent`).
Membership in `Q_l`, such as `besselS`, and the simple-root sum are compatible with entrywise
ring maps (`TauCeti.mem_besselS_of_coe_eq_map`, `TauCeti.besselSimpleRootSum_eq_of_coe_eq_map`).
Together these let the same simple-root sum be compared across a ring map and a level.

## References

* The dilation follows `New.Filling.simpleRootSum_adelicToInf` and the conjugated congruence
  follows `New.Filling.unipotentChar_eq_of_mem_principalLevel` in grh-lean
  (https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), in the file
  `grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean`. The ring-map lemmas follow
  `New.Filling.ratToFin_mem_besselU_iff` and `New.Filling.simpleRootSum_ratToAdelic` there. All
  are generalised to `besselS` and arbitrary ring maps.
* Adapted from [Tau Ceti PR #51784](https://github.com/TauCetiProject/TauCeti/pull/51784)
  by sqrt-of-2.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The sum of adjacent frame entries of the image of `u` under a ring map, conjugated by the
level dilation with parameter `t`, is the image of the simple-root sum of `u` times `t⁻¹`. The
parameter `t` need not be self-adjoint. -/
theorem sum_inv_levelDilation_mul_mul_apply_besselFrame (u : unitaryGroupOf (splitGram ϱ T))
    {S : Type*} [CommRing S] (f : R →+* S) (t : Sˣ) :
    ∑ a : Fin ϱ,
      ((((levelDilation ϱ (κ ⊕ Unit) t)⁻¹ : GL (BesselIndex ϱ κ) S) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) *
        ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f *
        levelDilation ϱ (κ ⊕ Unit) t) (besselFrame a.castSucc) (besselFrame a.succ) =
      (↑t⁻¹ : S) * f (besselSimpleRootSum u) := by
  rw [besselSimpleRootSum_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inv_levelDilation_mul_mul_apply, splitLevel_besselFrame, splitLevel_besselFrame]
  simp

/-- For an element of the principal congruence subgroup of level `g` over `𝒪`, dividing its
simple-root sum by `g` gives an element of `𝒪`. -/
theorem inv_mul_besselSimpleRootSum_mem_of_mem_besselCongruenceSubgroup
    {𝒪 : Subring R} {g : Rˣ} {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselCongruenceSubgroup ϱ T 𝒪 g) : (↑g⁻¹ : R) * besselSimpleRootSum u ∈ 𝒪 := by
  have h := (mem_subringCongruenceSubgroup.mp (mem_besselCongruenceSubgroup.mp hu)).2.2
  rw [besselSimpleRootSum_def, Finset.mul_sum]
  refine sum_mem fun a _ ↦ ?_
  have hne := besselFrame_injective (ϱ := ϱ) (κ := κ) |>.ne (Fin.castSucc_lt_succ (i := a)).ne
  have hentry := (Set.mem_matrix.mp h) (besselFrame a.castSucc) (besselFrame a.succ)
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, one_apply_ne hne, sub_zero,
    SetLike.mem_coe, Subsemiring.mem_toAddSubmonoid, Subring.mem_toSubsemiring] using hentry

/-- The simple-root sum modulo the level is unchanged if two Bessel elements agree modulo the
principal congruence subgroup after conjugation by a Bessel element. The conjugating element
need not itself be integral. -/
theorem inv_mul_sub_besselSimpleRootSum_mem_of_conj_congruent
    {𝒪 : Subring R} {g : Rˣ} {u k h : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselS ϱ T) (hk : k ∈ besselS ϱ T) (hh : h ∈ besselS ϱ T)
    (hcong : k⁻¹ * (h⁻¹ * u * h) ∈ besselCongruenceSubgroup ϱ T 𝒪 g) :
    (↑g⁻¹ : R) * (besselSimpleRootSum u - besselSimpleRootSum k) ∈ 𝒪 := by
  have hσ : besselSimpleRootSum (k⁻¹ * (h⁻¹ * u * h)) =
      besselSimpleRootSum u - besselSimpleRootSum k := by
    simp only [besselSimpleRootSum_mul (inv_mem hk) (mul_mem (mul_mem (inv_mem hh) hu) hh),
      besselSimpleRootSum_mul (mul_mem (inv_mem hh) hu) hh,
      besselSimpleRootSum_mul (inv_mem hh) hu, besselSimpleRootSum_inv hk,
      besselSimpleRootSum_inv hh]
    abel
  simpa only [hσ] using inv_mul_besselSimpleRootSum_mem_of_mem_besselCongruenceSubgroup hcong

section map

variable {S : Type*} [CommRing S] [StarRing S] {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) S}
  {f : R →+* S} {γ : unitaryGroupOf (splitGram ϱ T)} {u : unitaryGroupOf (splitGram ϱ T')}

/-- An isometry whose matrix is the entrywise image of an element of `Q_l` under a ring map lies
in `Q_l`. -/
theorem mem_partialUnitriangularSubgroup_of_coe_eq_map {l : ℕ}
    (hmat : ((u : GL (BesselIndex ϱ κ) S) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) =
      ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f)
    (hγ : γ ∈ partialUnitriangularSubgroup ϱ T l) : u ∈ partialUnitriangularSubgroup ϱ T' l := by
  refine mem_partialUnitriangularSubgroup.mpr fun i j hji hj ↦ ?_
  rw [hmat, Matrix.map_apply, mem_partialUnitriangularSubgroup.mp hγ i j hji hj]
  simp [Matrix.one_apply]

/-- An isometry whose matrix is the entrywise image of a Bessel element under a ring map is a
Bessel element. -/
theorem mem_besselS_of_coe_eq_map
    (hmat : ((u : GL (BesselIndex ϱ κ) S) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) =
      ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f)
    (hγ : γ ∈ besselS ϱ T) : u ∈ besselS ϱ T' :=
  mem_partialUnitriangularSubgroup_of_coe_eq_map hmat hγ

/-- The simple-root sum of an isometry whose matrix is the entrywise image of that of `γ` under a
ring map is the image of the simple-root sum of `γ`. -/
theorem besselSimpleRootSum_eq_of_coe_eq_map
    (hmat : ((u : GL (BesselIndex ϱ κ) S) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) =
      ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f) :
    besselSimpleRootSum u = f (besselSimpleRootSum γ) := by
  simp only [besselSimpleRootSum_def, map_sum, hmat, Matrix.map_apply]

end map

end TauCeti
