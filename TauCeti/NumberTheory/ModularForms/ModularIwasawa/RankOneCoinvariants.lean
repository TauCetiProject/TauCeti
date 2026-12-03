/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.LinearAlgebra.Unimodular
import TauCeti.RingTheory.LocalRing.Module

/-!
# Rank-one coinvariants of unipotent endomorphisms

`HasRankOneCoinvariants` means that the quotient by the image of the endomorphism minus
the identity is linearly equivalent to the coefficient ring. The theorem
`hasRankOneCoinvariants_of_primitive_unipotent` states that a free rank-two module over a
commutative local ring has rank-one coinvariants for an endomorphism whose difference from
the identity is square-zero and has primitive image.
-/

public section

open Module

namespace TauCeti.ModularIwasawa

variable {O T : Type*} [CommRing O] [AddCommGroup T] [Module O T]

/-- An endomorphism `u` has free rank-one coinvariants if the quotient by the range of
`u - 1` is `O`-linearly equivalent to `O`. -/
def HasRankOneCoinvariants (u : Module.End O T) : Prop :=
  Nonempty ((T ⧸ LinearMap.range (u - 1)) ≃ₗ[O] O)

/-- `HasRankOneCoinvariants` is witnessed by an equivalence from the quotient by the range
of `u - 1` to the coefficient ring. -/
@[simp]
theorem hasRankOneCoinvariants_iff {u : Module.End O T} :
    HasRankOneCoinvariants u ↔ Nonempty ((T ⧸ LinearMap.range (u - 1)) ≃ₗ[O] O) :=
  Iff.rfl

/-- An endomorphism `u` of a free rank-two module over a commutative local ring has free
rank-one coinvariants if `u - 1` is square-zero and its range is not contained in the maximal
ideal times the module. In particular this applies over a discrete valuation ring. -/
theorem hasRankOneCoinvariants_of_primitive_unipotent [IsLocalRing O] [Free O T]
    {u : Module.End O T} (hrank : finrank O T = 2) (hsq : (u - 1) ^ 2 = 0)
    (hprim : ¬ LinearMap.range (u - 1) ≤ IsLocalRing.maximalIdeal O • (⊤ : Submodule O T)) :
    HasRankOneCoinvariants u := by
  let d : End O T := u - 1
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := not_le_iff_exists_mem_notMem.mp hprim
  have hx' : IsUnimodular O (d x) := isUnimodular_iff_notMem_jacobson_smul_top.mpr
    (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])
  obtain ⟨b, hb⟩ := hx'.exists_basis_zero_eq hrank
  have hd0 : d (b 0) = 0 := by
    rw [hb]
    simpa only [pow_two, mul_apply_eq_comp, LinearMap.zero_apply] using
      DFunLike.congr_fun hsq x
  have expand (y : T) : b.coord 0 y • b 0 + b.coord 1 y • b 1 = y := by
    simpa only [Fin.sum_univ_two, Basis.coord_apply] using b.sum_repr y
  have hd (y : T) : d y = b.coord 1 y • d (b 1) := by
    simpa only [map_add, map_smul, hd0, smul_zero, zero_add] using
      (congrArg d (expand y)).symm
  -- The second coordinate of the preimage of `b 0` is a unit.
  have he : b.coord 1 x • d (b 1) = b 0 := (hd x).symm.trans hb.symm
  have hunit : IsUnit (b.coord 1 x) := isUnit_iff_exists_inv.mpr
    ⟨b.coord 0 (d (b 1)), by simpa using congrArg (b.coord 0) he⟩
  have hd1 : b.coord 1 (d (b 1)) = 0 := by
    apply hunit.mul_left_cancel
    simpa using congrArg (b.coord 1) he
  have hker : LinearMap.range d = LinearMap.ker (b.coord 1) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      simp only [LinearMap.mem_ker, hd y, map_smul, hd1, smul_zero]
    · intro y hy
      have hy0 : b.coord 1 y = 0 := LinearMap.mem_ker.mp hy
      refine ⟨b.coord 0 y • x, ?_⟩
      simpa only [map_smul, ← hb, hy0, zero_smul, add_zero] using expand y
  have hsurj : Function.Surjective (b.coord 1) := by
    intro a
    exact ⟨a • b 1, by simp⟩
  exact hasRankOneCoinvariants_iff.mpr
    ⟨(Submodule.quotEquivOfEq _ _ hker).trans ((b.coord 1).quotKerEquivOfSurjective hsurj)⟩

end TauCeti.ModularIwasawa
