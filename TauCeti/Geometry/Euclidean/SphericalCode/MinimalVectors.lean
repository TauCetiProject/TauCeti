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

* `TauCeti.IntegralLattice.IsPosDef.isSphericalCode_image_of_inner_eq`: for every map `f` from `L`
  to `ℝⁿ` with `⟪f x, f y⟫ = B(x, y) / m`, the images of the nonzero minimal vectors form a
  spherical code with bound `1 / 2`.
* `TauCeti.IntegralLattice.IsPosDef.exists_isSphericalCode_forall_ncard_eq_card_filter`: a
  positive definite integral lattice of rank `n` gives a spherical code in `ℝⁿ` with bound `1 / 2`
  and `L.kissingNumber` points, in which the nonzero minimal vectors `w` with `B(v, w) = t` are
  counted by the points with inner product `t / m` with the point of `v`.
* `TauCeti.IntegralLattice.exists_isSphericalCode_card_eq_kissingNumber`: the existence of such a
  code with `L.kissingNumber` points.

## References

* Henry Cohn, *Packing, coding, and ground states*, lecture notes (PCMI 2014), arXiv:1603.05202.
-/

public section

open Module
open scoped InnerProductSpace

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **The minimal vectors of a lattice form a spherical code, in every realisation.** Let `L` be
a positive definite integral lattice with minimum `m`, and let `f` be a map from `L` to `ℝⁿ` with
`⟪f x, f y⟫ = B(x, y) / m` for the form `B` of `L`. Then the images under `f` of any finite set
of nonzero minimal vectors of `L` form a spherical code with inner-product bound `1 / 2`. -/
theorem IsPosDef.isSphericalCode_image_of_inner_eq {L : IntegralLattice V} (hL : L.IsPosDef) {n : ℕ}
    {f : L → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x y, ⟪f x, f y⟫_ℝ = L.integralForm x y / L.minimum) {s : Finset L}
    (hs : ∀ x ∈ s, x ∈ L.vectorsOfNorm L.minimum \ {0}) :
    IsSphericalCode (s.image f) (1 / 2) := by
  -- The minimum is the norm of a nonzero vector, so it is positive when `s` has a point.
  have hm {x : L} (hx : x ∈ s) : (0 : ℝ) < L.minimum := by
    have h := hL.posDef_integralNorm x (hs x hx).2
    rw [L.mem_vectorsOfNorm_natCast.mp (hs x hx).1] at h
    exact_mod_cast h
  refine isSphericalCode_iff.mpr ⟨?_, ?_⟩ <;> simp only [Finset.forall_mem_image]
  · intro x hx
    have h1 : ⟪f x, f x⟫_ℝ = 1 := by
      rw [hf, ← integralNorm_apply, L.mem_vectorsOfNorm_natCast.mp (hs x hx).1, Int.cast_natCast,
        div_self (hm hx).ne']
    rwa [real_inner_self_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h1
  · intro x hx y hy hxy
    have h2 : 2 * (L.integralForm x y : ℝ) ≤ L.minimum := by
      have h := hL.isPosSemidef.two_mul_form_le_minimum (hs x hx).1 (hs y hy).1
        fun h ↦ hxy (by rw [h])
      rw [← L.integralForm_cast] at h
      exact_mod_cast h
    rw [hf, div_le_iff₀ (hm hx)]
    linarith

/-- **The minimal vectors of a lattice form a spherical code, with their inner products.** For a
positive definite integral lattice `L` of rank `n` with minimum `m` there is a spherical code `C`
in `ℝⁿ` with inner-product bound `1 / 2` and `L.kissingNumber` points, in which every nonzero
minimal vector `v` of `L` has a point `p` such that, for every integer `t`, the nonzero minimal
vectors `w` with `B(v, w) = t` are as many as the points of `C` whose inner product with `p` is
`t / m`. -/
theorem IsPosDef.exists_isSphericalCode_forall_ncard_eq_card_filter {L : IntegralLattice V}
    (hL : L.IsPosDef) {n : ℕ} (hn : finrank ℚ V = n) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphericalCode C (1 / 2) ∧
      C.card = L.kissingNumber ∧ ∀ v ∈ L.vectorsOfNorm L.minimum \ {0}, ∃ p ∈ C, ∀ t : ℤ,
        {w ∈ L.vectorsOfNorm L.minimum \ {0} | L.integralForm v w = t}.ncard =
          (C.filter fun y ↦ ⟪p, y⟫_ℝ = t / L.minimum).card := by
  rcases subsingleton_or_nontrivial L with hL0 | hL0
  · exact ⟨∅, isSphericalCode_empty _, by simp, fun v hv ↦ (hv.2 (Subsingleton.elim v 0)).elim⟩
  have hm : (0 : ℝ) < L.minimum := by exact_mod_cast hL.minimum_pos
  have hE : finrank ℝ (L.RealModelSpace hL) = n := by
    rw [RealModelSpace.finrank_eq, finrank_carrier, hn]
  let e := ((stdOrthonormalBasis ℝ (L.RealModelSpace hL)).reindex (finCongr hE)).repr
  -- The realisation of `L` in `ℝⁿ`, rescaled by `1 / √m`.
  let f : L → EuclideanSpace ℝ (Fin n) := fun x ↦ (√(L.minimum : ℝ))⁻¹ • e (L.realModelMap hL x)
  have hf : Function.Injective f := fun x y hxy ↦ Subtype.val_injective <|
    L.realModelMap_injective hL <| e.injective <|
      smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.mpr hm).ne') hxy
  have hinner (x y : L) : ⟪f x, f y⟫_ℝ = L.integralForm x y / L.minimum := by
    simp only [f, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
      inner_realModelMap, ← L.integralForm_cast, Rat.cast_intCast]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hm.le, div_eq_inv_mul]
  have hS : (L.vectorsOfNorm L.minimum \ {0}).Finite := (hL.finite_vectorsOfNorm _).sdiff
  refine ⟨hS.toFinset.image f,
    hL.isSphericalCode_image_of_inner_eq hinner fun x hx ↦ hS.mem_toFinset.mp hx, ?_,
    fun v hv ↦ ⟨f v, Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hv), fun t ↦ ?_⟩⟩
  · rw [Finset.card_image_of_injective _ hf, ← Set.ncard_eq_toFinset_card _ hS, kissingNumber_def]
  · -- The points with inner product `t / m` with `f v` are the images of the `w` with
    -- `B(v, w) = t`.
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun w ↦ ?_)
    simp only [Set.mem_sep_iff, Finset.coe_filter, Set.Finite.mem_toFinset, hinner,
      div_left_inj₀ hm.ne', Int.cast_inj]

/-- **The minimal vectors of a lattice form a spherical code.** For a positive definite integral
lattice `L` of rank `n` there is a spherical code in `ℝⁿ` with inner-product bound `1 / 2` whose
size is the kissing number of `L`: the nonzero minimal vectors of `L`, realised isometrically in
`ℝⁿ` and rescaled to unit length. The statement asserts only the existence of such a code. -/
theorem exists_isSphericalCode_card_eq_kissingNumber (L : IntegralLattice V) (hL : L.IsPosDef)
    {n : ℕ} (hn : finrank ℚ V = n) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphericalCode C (1 / 2) ∧
      C.card = L.kissingNumber :=
  let ⟨C, hC, hcard, _⟩ := hL.exists_isSphericalCode_forall_ncard_eq_card_filter hn
  ⟨C, hC, hcard⟩

end TauCeti.IntegralLattice
