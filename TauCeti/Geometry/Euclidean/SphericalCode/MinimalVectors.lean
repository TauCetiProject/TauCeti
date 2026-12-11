/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.RealModel
public import TauCeti.Geometry.Euclidean.SphericalCode.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum

/-!
# The minimal vectors of a lattice form a spherical code

Let `L` be a positive definite integral lattice on a rational vector space `V` of dimension `n`,
with minimum `m = min L`. Two distinct minimal vectors `x, y` have difference a nonzero lattice
vector, so `m ≤ B(x - y, x - y) = 2m - 2B(x, y)`, that is `B(x, y) ≤ m / 2`
(`TauCeti.IntegralLattice.IsPosSemidef.two_mul_form_le_minimum`). Realised in `ℝⁿ` through the
real model of `L` and rescaled by `1 / √m`, the minimal vectors therefore form a spherical code
with inner-product bound `1 / 2`, with as many points as the kissing number of `L`. In rank zero
the kissing number is `0` and the code is empty.

## Main statements

* `TauCeti.IntegralLattice.exists_isSphericalCode_card_eq_kissingNumber`: a positive definite
  integral lattice of rank `n` gives a spherical code in `ℝⁿ` with bound `1 / 2` and
  `L.kissingNumber` points.

## References

* Henry Cohn, *Packing, coding, and ground states*, lecture notes (PCMI 2014), arXiv:1603.05202.
-/

public section

open Module
open scoped InnerProductSpace

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **The minimal vectors of a lattice form a spherical code.** For a positive definite integral
lattice `L` of rank `n` there is a spherical code in `ℝⁿ` with inner-product bound `1 / 2` whose
size is the kissing number of `L`: the nonzero minimal vectors of `L`, realised isometrically in
`ℝⁿ` and rescaled to unit length. The statement asserts only the existence of such a code. -/
theorem exists_isSphericalCode_card_eq_kissingNumber (L : IntegralLattice V) (hL : L.IsPosDef)
    {n : ℕ} (hn : finrank ℚ V = n) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphericalCode C (1 / 2) ∧
      C.card = L.kissingNumber := by
  rcases subsingleton_or_nontrivial L with hL0 | hL0
  · exact ⟨∅, isSphericalCode_empty _, by simp⟩
  have hm : (0 : ℝ) < L.minimum := by exact_mod_cast hL.minimum_pos
  have hE : finrank ℝ (L.RealModelSpace hL) = n := by
    rw [RealModelSpace.finrank_eq, finrank_carrier, hn]
  let e := ((stdOrthonormalBasis ℝ (L.RealModelSpace hL)).reindex (finCongr hE)).repr
  -- The realisation of `V` in `ℝⁿ`, rescaled by `1 / √m`.
  let f : V → EuclideanSpace ℝ (Fin n) := fun x ↦ (√(L.minimum : ℝ))⁻¹ • e (L.realModelMap hL x)
  have hf : Function.Injective f := fun x y hxy ↦ L.realModelMap_injective hL <| e.injective <|
    smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.mpr hm).ne') hxy
  have hinner (x y : V) : ⟪f x, f y⟫_ℝ = L.form x y / L.minimum := by
    simp only [f, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
      inner_realModelMap]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hm.le, div_eq_inv_mul]
  have hS : (L.vectorsOfNorm L.minimum \ {0}).Finite := (hL.finite_vectorsOfNorm _).sdiff
  refine ⟨hS.toFinset.image fun x : L ↦ f x, isSphericalCode_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [Finset.forall_mem_image, Set.Finite.mem_toFinset, Set.mem_sdiff,
      mem_vectorsOfNorm, Set.mem_singleton_iff]
    rintro x ⟨hx, -⟩
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
      hinner, ← norm_apply, hx, Rat.cast_natCast, div_self hm.ne']
  · simp only [Finset.forall_mem_image, Set.Finite.mem_toFinset, Set.mem_sdiff,
      Set.mem_singleton_iff, hf.ne_iff, Subtype.coe_ne_coe]
    rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    have h2 : 2 * (L.form x y : ℝ) ≤ L.minimum := by
      exact_mod_cast hL.isPosSemidef.two_mul_form_le_minimum hx hy hxy
    rw [hinner, div_le_iff₀ hm]
    linarith
  · rw [Finset.card_image_of_injective _ fun x y hxy ↦ Subtype.val_injective (hf hxy),
      ← Set.ncard_eq_toFinset_card _ hS, kissingNumber_def]

end TauCeti.IntegralLattice
