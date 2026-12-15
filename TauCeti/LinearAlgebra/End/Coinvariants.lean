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

public import Mathlib.LinearAlgebra.Unimodular
import TauCeti.RingTheory.LocalRing.Module

/-!
# Rank-one coinvariants of unipotent endomorphisms

`HasRankOneCoinvariants` means that the quotient by the image of the endomorphism minus
the identity is linearly equivalent to the coefficient ring. `hasRankOneCoinvariants_congr_iff`
shows that this property is invariant under an intertwining linear equivalence.
On a free rank-two module,
`hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular` gives rank-one coinvariants when
`u - 1` is square-zero and its image contains a unimodular vector. Over a local ring,
`hasRankOneCoinvariants_of_primitive_unipotent` expresses primitivity as the image not being
contained in the maximal ideal times the module. These criteria apply, for example, to the
coinvariants of a primitive unipotent monodromy operator on a rank-two lattice.
-/

public section

open Module

namespace Module.End

section Ring

variable {O T : Type*} [Ring O] [AddCommGroup T] [Module O T]

/-- An endomorphism `u` has free rank-one coinvariants if the quotient by the range of
`u - 1` is `O`-linearly equivalent to `O`. -/
def HasRankOneCoinvariants (u : Module.End O T) : Prop :=
  Nonempty ((T ⧸ LinearMap.range (u - 1)) ≃ₗ[O] O)

/-- `HasRankOneCoinvariants` is witnessed by an equivalence from the quotient by the range
of `u - 1` to the coefficient ring. This is not a simp lemma so that simplification
preserves the named predicate. -/
theorem hasRankOneCoinvariants_iff {u : Module.End O T} :
    HasRankOneCoinvariants u ↔ Nonempty ((T ⧸ LinearMap.range (u - 1)) ≃ₗ[O] O) :=
  Iff.rfl

-- Not a simp lemma: the target endomorphism is not determined by the left-hand side.
/-- Intertwining linear equivalences preserve free rank-one coinvariants. -/
theorem hasRankOneCoinvariants_congr_iff {T₂ : Type*} [AddCommGroup T₂] [Module O T₂]
    {u : End O T} {v : End O T₂} (e : T ≃ₗ[O] T₂)
    (h : e.toLinearMap.comp u = v.comp e.toLinearMap) :
    HasRankOneCoinvariants u ↔ HasRankOneCoinvariants v := by
  have hd : e.toLinearMap.comp (u - 1) = (v - 1).comp e.toLinearMap := by
    simpa only [LinearMap.comp_sub, LinearMap.sub_comp, one_eq_id, LinearMap.comp_id,
      LinearMap.id_comp] using congrArg (fun f ↦ f - e.toLinearMap) h
  have hrange : (LinearMap.range (u - 1)).map e.toLinearMap = LinearMap.range (v - 1) := by
    rw [← LinearMap.range_comp, hd, e.range_comp]
  let q := Submodule.Quotient.equiv _ _ e hrange
  rw [hasRankOneCoinvariants_iff, hasRankOneCoinvariants_iff]
  exact ⟨fun ⟨a⟩ ↦ ⟨q.symm.trans a⟩, fun ⟨a⟩ ↦ ⟨q.trans a⟩⟩

end Ring

variable {O T : Type*} [CommRing O] [AddCommGroup T] [Module O T]

/-- An endomorphism `u` of a free rank-two module has free rank-one coinvariants if
`u - 1` is square-zero and takes some vector `x` to a unimodular vector. -/
theorem hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular [Free O T]
    {u : End O T} (hrank : finrank O T = 2) (hsq : (u - 1) ^ 2 = 0)
    {x : T} (hx : IsUnimodular O ((u - 1) x)) : HasRankOneCoinvariants u := by
  let d : End O T := u - 1
  have hxD : IsUnimodular O (d x) := hx
  obtain ⟨b, hb⟩ := hxD.exists_basis_zero_eq hrank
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

/-- Over a commutative local ring, a free rank-two module has free rank-one coinvariants
for `u` if `u - 1` is square-zero and its range is not contained in the maximal ideal
times the module. -/
theorem hasRankOneCoinvariants_of_primitive_unipotent [IsLocalRing O] [Free O T]
    {u : End O T} (hrank : finrank O T = 2) (hsq : (u - 1) ^ 2 = 0)
    (hprim : ¬ LinearMap.range (u - 1) ≤ IsLocalRing.maximalIdeal O • (⊤ : Submodule O T)) :
    HasRankOneCoinvariants u := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := not_le_iff_exists_mem_notMem.mp hprim
  exact hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular hrank hsq
    (x := x) (isUnimodular_iff_notMem_maximalIdeal_smul_top.mpr hx)

end Module.End
