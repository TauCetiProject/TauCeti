/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic

/-!
# Covering by adelic balls: the lattice of a family of balls

Let `K` be a number field of degree `r` with discriminant `d_K`. Take at every finite place `v`
the closed ball of `K_v` of centre `c_v` and radius `‖t_v‖`, for a finite adele `c` and a finite
idele `t`, and at every infinite place `w` the closed ball of `K_w` of centre `c'_w` and radius
`R'_w > 0`. Strong approximation with explicit radii says that some element of `K` lies in every
ball once `r ^ r |d_K| ≤ ∏_v ‖t_v‖ · ∏_w R'_w ^ mult w`. This file reduces it to the covering
radius of one lattice and bounds the dual of that lattice.

The elements of `K` in all the finite balls form a coset `y₀ + 𝔟` of the fractional ideal `𝔟` of
`t` (`NumberField.FiniteAdeleRing.exists_forall_norm_sub_le`,
`NumberField.FiniteAdeleRing.forall_norm_sub_le_iff_sub_mem`). Scale the lattice `σ(𝔟)` of the
mixed space by `R'⁻¹`, so that the infinite balls become balls of radius `1`, and call the result
`L`. If every point of the mixed space lies within Euclidean distance `1` of `L`, then the point
`R'⁻¹ (c' - σ(y₀))` does, and the corresponding `y₀ + b`, `b ∈ 𝔟`, lies in every ball
(`TauCeti.GlobalNumberFields.exists_forall_norm_sub_le_of_forall_exists_mixedInner_sub_le_one`).

Under the hypothesis on the radii, every nonzero vector of the Euclidean dual of `L` has squared
length at least `r ^ 3` (`TauCeti.GlobalNumberFields.finrank_pow_three_le_mixedInner_self`). This
is the bound on the dual of a scaled ideal lattice
(`TauCeti.NumberField.mixedEmbedding.finrank_mul_rpow_le_mixedInner_self_of_mem_mixedDual`), with
`N(𝔟) = (∏_v ‖t_v‖)⁻¹`. A covering transference theorem, which bounds the covering radius of a
lattice of dimension `r` by `r / λ₁` for the length `λ₁` of the shortest nonzero dual vector, then
gives the covering radius `r / r ^ (3 / 2) ≤ 1` that the reduction asks for.

## Main results

* `TauCeti.GlobalNumberFields.finrank_pow_three_le_mixedInner_self`: the nonzero vectors of the dual
  of `L` have squared Euclidean length at least `r ^ 3`.
* `TauCeti.GlobalNumberFields.exists_forall_norm_sub_le_of_forall_exists_mixedInner_sub_le_one`: if
  `L` has covering radius at most `1`, some element of `K` lies in every ball.

## References

* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Lemma 16.3 (p. 78, proof
  pp. 78–79), which uses Banaszczyk's covering bound; not peer reviewed.
* W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*, Math. Ann.
  296 (1993), 625–635.
-/

public section

open Module IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.FiniteAdeleRing TauCeti.NumberField.mixedEmbedding
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- **The dual of the lattice of a family of balls has no short vectors.** Let `t` be a finite
idele and `R'` radii at the infinite places with
`r ^ r |d_K| ≤ ∏_v ‖t_v‖ · ∏_w R'_w ^ mult w`, where `r = [K : ℚ]` and `d_K` is the discriminant.
Every nonzero vector of the Euclidean dual of the lattice `R'⁻¹ σ(𝔟)`, for the fractional ideal `𝔟`
of `t`, has squared Euclidean length at least `r ^ 3`. -/
theorem finrank_pow_three_le_mixedInner_self {t : 𝔸ᶠ[K]ˣ} {R' : InfinitePlace K → ℝ}
    (h : (finrank ℚ K : ℝ) ^ finrank ℚ K * |(discr K : ℝ)| ≤
      (∏ᶠ v, ‖(t : 𝔸ᶠ[K]) v‖) * ∏ w, R' w ^ w.mult)
    {y : mixedSpace K}
    (hy : y ∈ mixedDual K ((idealLattice K (toFractionalIdeal t)).map
      (LinearMap.mulLeft ℤ (mixedSpaceOfRealSpace R'⁻¹))))
    (hy₀ : y ≠ 0) :
    (finrank ℚ K : ℝ) ^ 3 ≤ mixedInner K y y := by
  set r : ℕ := finrank ℚ K
  set A : ℝ := ∏ᶠ v, ‖(t : 𝔸ᶠ[K]) v‖
  set B : ℝ := ∏ w, R' w ^ w.mult
  have hr : (0 : ℝ) < r := by exact_mod_cast finrank_pos
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  -- the fractional ideal of `t` has absolute norm `A⁻¹`
  have hN : (FractionalIdeal.absNorm (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      A⁻¹ := by
    rw [← genIndex_units, genIndex_units_eq_inv_norm, norm_eq_finprod_of_unit]
  have hA : 0 < A := by
    rw [← inv_pos, ← hN, ← genIndex_units]
    exact_mod_cast genIndex_units_pos t
  have hB : 0 < B :=
    lt_of_mul_lt_mul_left (by rw [mul_zero]; exact (by positivity : (0 : ℝ) < _).trans_le h) hA.le
  have hP : ∏ w, R'⁻¹ w ^ w.mult = B⁻¹ := by
    simp [B, inv_pow, Finset.prod_inv_distrib]
  refine le_trans ?_ (finrank_mul_rpow_le_mixedInner_self_of_mem_mixedDual hy hy₀)
  rw [hN, hP]
  -- `r ^ 3 = r * ((r ^ 2) ^ r) ^ (1 / r)` and `(r ^ 2) ^ r = (r ^ r) ^ 2 ≤ (A B / |d_K|) ^ 2`
  have hrr : (r : ℝ) ^ r ≤ A * B / |(discr K : ℝ)| := (le_div_iff₀ hd).mpr h
  calc (r : ℝ) ^ 3 = r * (((r : ℝ) ^ 2) ^ r) ^ (r : ℝ)⁻¹ := by
        rw [Real.pow_rpow_inv_natCast (by positivity) finrank_pos.ne']
        ring
    _ ≤ r * (4 ^ nrComplexPlaces K / (|(discr K : ℝ)| * A⁻¹ * B⁻¹) ^ 2) ^ (r : ℝ)⁻¹ := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
        hr.le
      calc ((r : ℝ) ^ 2) ^ r = ((r : ℝ) ^ r) ^ 2 := by ring
        _ ≤ (A * B / |(discr K : ℝ)|) ^ 2 := by gcongr
        _ ≤ 4 ^ nrComplexPlaces K * (A * B / |(discr K : ℝ)|) ^ 2 :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ = 4 ^ nrComplexPlaces K / (|(discr K : ℝ)| * A⁻¹ * B⁻¹) ^ 2 := by
          field_simp

open scoped Classical in
/-- **Reduction of strong approximation with explicit radii to a covering radius.** Let `c` be a
finite adele, `c'` an infinite adele, `t` a finite idele and `R'` positive radii at the infinite
places. Suppose that every point of the mixed space lies within Euclidean distance `1` of the
lattice `R'⁻¹ σ(𝔟)`, for the fractional ideal `𝔟` of `t`. Then some `y ∈ K` has
`‖y - c_v‖_v ≤ ‖t_v‖` at every finite place `v` and `‖y - c'_w‖_w ≤ R'_w` at every infinite place
`w`. -/
theorem exists_forall_norm_sub_le_of_forall_exists_mixedInner_sub_le_one (c : 𝔸ᶠ[K]) (c' : K∞)
    (t : 𝔸ᶠ[K]ˣ) {R' : InfinitePlace K → ℝ} (hR' : ∀ w, 0 < R' w)
    (hcov : ∀ x : mixedSpace K, ∃ ℓ ∈ (idealLattice K (toFractionalIdeal t)).map
      (LinearMap.mulLeft ℤ (mixedSpaceOfRealSpace R'⁻¹)), mixedInner K (x - ℓ) (x - ℓ) ≤ 1) :
    ∃ y : K, (∀ v, ‖(y : v.adicCompletion K) - c v‖ ≤ ‖(t : 𝔸ᶠ[K]) v‖) ∧
      ∀ w, ‖(y : w.Completion) - c' w‖ ≤ R' w := by
  obtain ⟨y₀, hy₀⟩ := exists_forall_norm_sub_le c t
  obtain ⟨_, ⟨z, hz, rfl⟩, hxℓ⟩ :=
    hcov (mixedSpaceOfRealSpace R'⁻¹ * (InfiniteAdeleRing.ringEquiv_mixedSpace K c' -
      mixedEmbedding K y₀))
  obtain ⟨b, hb, rfl⟩ := (mem_idealLattice K _).mp hz
  refine ⟨y₀ + b, (forall_norm_sub_le_iff_sub_mem hy₀).mpr (by simpa using hb), fun w ↦ ?_⟩
  -- the point and its lattice vector differ by `R'⁻¹ (c' - σ(y₀ + b))`
  have hdiff : mixedSpaceOfRealSpace R'⁻¹ * (InfiniteAdeleRing.ringEquiv_mixedSpace K c' -
      mixedEmbedding K y₀) - LinearMap.mulLeft ℤ (mixedSpaceOfRealSpace R'⁻¹)
        (mixedEmbedding K b) = mixedSpaceOfRealSpace R'⁻¹ *
          InfiniteAdeleRing.ringEquiv_mixedSpace K (c' - algebraMap K K∞ (y₀ + b)) := by
    rw [LinearMap.mulLeft_apply, ← mul_sub, map_sub,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, map_add, sub_sub]
  rw [hdiff] at hxℓ
  have hw : normAtPlace w (mixedSpaceOfRealSpace R'⁻¹ *
      InfiniteAdeleRing.ringEquiv_mixedSpace K (c' - algebraMap K K∞ (y₀ + b))) ≤ 1 := by
    refine (sq_le_one_iff₀ (normAtPlace_nonneg _ _)).mp ((Finset.single_le_sum
      (fun v _ ↦ sq_nonneg (normAtPlace v _)) (Finset.mem_univ w)).trans ?_)
    rwa [← mixedInner_self_eq_sum]
  have hcoord : (c' - algebraMap K K∞ (y₀ + b)) w = c' w - ((y₀ + b : K) : w.Completion) := by
    rw [Pi.sub_apply, InfiniteAdeleRing.algebraMap_apply]
  rw [norm_sub_rev, ← hcoord]
  simpa [↓map_mul, abs_of_pos (hR' w), inv_mul_le_iff₀ (hR' w)] using hw

end TauCeti.GlobalNumberFields
