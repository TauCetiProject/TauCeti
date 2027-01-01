/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Normed.Algebra.Completion
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# Square-summability of the monomials in commuting elements

Let `T_j`, for `j` in a finite type `J`, be commuting elements of a complex normed algebra, and let
`T^m = ∏_j T_j ^ m j` for `m : J → ℕ`. Such a family is the same as a homomorphism `Φ` from the free
commutative monoid `J → ℕ` with `Φ m = T^m`. If `d j` are real numbers such that the square of the
spectral radius of `T_j` is less than `d j`, then

`∑_m ∏_j (d j)^{-m j} ‖T^m‖²`

converges, because `‖T_j ^ k‖` is at most a multiple of `r ^ k` for some `r` with `r ^ 2 < d j`. For
endomorphisms of a finite-dimensional vector space the condition is that `|μ|² < d j` for the
eigenvalues `μ` of `T_j`, and the coefficients `l (T^m v)` are square-summable with the same
weights.

## Main results

* `TauCeti.norm_map_ofAdd_le`: `‖Φ m‖ ≤ ‖1‖ ∏_j ‖T_j ^ m j‖`.
* `TauCeti.summable_inv_prod_pow_mul_norm_sq`: the case of a normed algebra.
* `TauCeti.summable_inv_prod_pow_mul_norm_apply_sq`: the case of endomorphisms of a
  finite-dimensional vector space.
-/

public section

open Module

namespace TauCeti

/-- A homomorphism from the free commutative monoid `J → ℕ` to a seminormed ring is bounded by the
product of the norms of the powers of the images of the generators. -/
theorem norm_map_ofAdd_le {A J : Type*} [SeminormedRing A] [Fintype J] [DecidableEq J]
    (Φ : Multiplicative (J → ℕ) →* A) (m : J → ℕ) :
    ‖Φ (.ofAdd m)‖ ≤ ‖(1 : A)‖ * ∏ j, ‖Φ (.ofAdd (Pi.single j 1)) ^ m j‖ := by
  have key (s : Finset J) : ‖Φ (.ofAdd (∑ j ∈ s, Pi.single j (m j)))‖ ≤
      ‖(1 : A)‖ * ∏ j ∈ s, ‖Φ (.ofAdd (Pi.single j 1)) ^ m j‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have hsingle : Pi.single j (m j) = m j • (Pi.single j 1 : J → ℕ) := by
        ext; simp [Pi.single_apply]
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ofAdd_add, hsingle, ofAdd_nsmul, map_mul,
        map_pow, mul_left_comm]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  have h := key Finset.univ
  rwa [Finset.univ_sum_single] at h

/-- **Weighted square-summability of the monomials in commuting elements.** Let `Φ` be a
homomorphism from `J → ℕ` to a complex normed algebra, and let `d j` be real numbers such that
`|z|² < d j` for all `z` in the spectrum of the image of the `j`-th generator. Then
`∑_m ∏_j (d j)^{-m j} ‖Φ m‖²` converges. -/
theorem summable_inv_prod_pow_mul_norm_sq {A J : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [Fintype J] [DecidableEq J] (Φ : Multiplicative (J → ℕ) →* A) {d : J → ℝ}
    (hΦ : ∀ j, ∀ z ∈ spectrum ℂ (Φ (.ofAdd (Pi.single j 1))), ‖z‖ ^ 2 < d j) :
    Summable fun m : J → ℕ ↦ (∏ j, d j ^ m j)⁻¹ * ‖Φ (.ofAdd m)‖ ^ 2 := by
  obtain _ | _ := subsingleton_or_nontrivial (UniformSpace.Completion A)
  · have h0 (x : A) : ‖x‖ = 0 := by
      rw [← UniformSpace.Completion.norm_coe, Subsingleton.elim (x : UniformSpace.Completion A) 0,
        norm_zero]
    simp [h0]
  have hd (j : J) : 0 < d j := by
    obtain ⟨z, hz⟩ := Complex.nonempty_spectrum
      (Φ (.ofAdd (Pi.single j 1)) : UniformSpace.Completion A)
    exact (sq_nonneg _).trans_lt (hΦ j z (UniformSpace.Completion.spectrum_coe_subset ℂ _ hz))
  have hsum (j : J) :
      Summable fun k : ℕ ↦ (d j ^ k)⁻¹ * ‖Φ (.ofAdd (Pi.single j 1)) ^ k‖ ^ 2 := by
    obtain ⟨C, r, hr, hrd, hT⟩ := exists_norm_pow_le_mul_pow_of_forall_norm_lt
      (Real.sqrt_pos.2 (hd j)) fun z hz ↦ Real.lt_sqrt_of_sq_lt (hΦ j z hz)
    have hq : r ^ 2 / d j < 1 := (div_lt_one (hd j)).2 ((Real.lt_sqrt hr).1 hrd)
    refine ((summable_geometric_of_lt_one (div_nonneg (sq_nonneg r) (hd j).le) hq).mul_left
      (C ^ 2)).of_nonneg_of_le (fun k ↦ by have := hd j; positivity) fun k ↦ ?_
    calc _ ≤ (d j ^ k)⁻¹ * (C * r ^ k) ^ 2 := by
          have := hd j
          gcongr
          exact hT k
      _ = _ := by rw [div_pow, div_eq_mul_inv]; ring
  have hprod := Summable.prod_pi_of_nonneg hsum
    fun j k ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg (hd j).le _)) (sq_nonneg _)
  have hdm (m : J → ℕ) : 0 ≤ (∏ j, d j ^ m j)⁻¹ :=
    inv_nonneg.2 (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hd j).le _)
  refine (hprod.mul_left (‖(1 : A)‖ ^ 2)).of_nonneg_of_le
    (fun m ↦ mul_nonneg (hdm m) (sq_nonneg _)) fun m ↦ ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_map_ofAdd_le Φ m) 2) (hdm m)).trans_eq ?_
  rw [mul_pow, mul_left_comm, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib]

/-- **Weighted square-summability of the coefficients of commuting endomorphisms.** Let `Φ` be a
homomorphism from `J → ℕ` to the endomorphisms of a finite-dimensional complex vector space, and let
`d j` be real numbers such that `|μ|² < d j` for every eigenvalue `μ` of the image of the `j`-th
generator. Then `∑_m ∏_j (d j)^{-m j} |l (Φ m v)|²` converges for every linear form `l` and every
vector `v`. -/
theorem summable_inv_prod_pow_mul_norm_apply_sq {E J : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Fintype J] [DecidableEq J]
    (Φ : Multiplicative (J → ℕ) →* End ℂ E) {d : J → ℝ}
    (hΦ : ∀ j μ, (Φ (.ofAdd (Pi.single j 1))).HasEigenvalue μ → ‖μ‖ ^ 2 < d j)
    (l : Dual ℂ E) (v : E) :
    Summable fun m : J → ℕ ↦ (∏ j, d j ^ m j)⁻¹ * ‖l (Φ (.ofAdd m) v)‖ ^ 2 := by
  obtain _ | _ := subsingleton_or_nontrivial E
  · simp [Subsingleton.elim (Φ _ v) 0]
  have hd (j : J) : 0 < d j :=
    have ⟨μ, hμ⟩ := End.exists_eigenvalue (Φ (.ofAdd (Pi.single j 1)))
    (sq_nonneg _).trans_lt (hΦ j μ hμ)
  -- Choose a norm on `E`.
  let e := (finBasis ℂ E).equivFun
  let _ : NormedAddCommGroup E := .induced E _ e.toLinearMap e.injective
  let _ : NormedSpace ℂ E := .induced ℂ E _ e.toLinearMap
  let T := End.toContinuousLinearMap (𝕜 := ℂ) E
  have h := summable_inv_prod_pow_mul_norm_sq ((T : End ℂ E →* (E →L[ℂ] E)).comp Φ)
    fun j z hz ↦ hΦ j z <| End.hasEigenvalue_iff_mem_spectrum.2 <| by
      rwa [MonoidHom.comp_apply, MonoidHom.coe_ofClass, AlgEquiv.spectrum_eq] at hz
  let L : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap l
  have hdm (m : J → ℕ) : 0 ≤ (∏ j, d j ^ m j)⁻¹ :=
    inv_nonneg.2 (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hd j).le _)
  refine (h.mul_left ((‖L‖ * ‖v‖) ^ 2)).of_nonneg_of_le
    (fun m ↦ mul_nonneg (hdm m) (sq_nonneg _)) fun m ↦ ?_
  have h1 : ‖l (Φ (.ofAdd m) v)‖ ≤ ‖L‖ * ‖v‖ * ‖T (Φ (.ofAdd m))‖ :=
    (L.le_opNorm_of_le ((T (Φ (.ofAdd m))).le_opNorm v)).trans_eq (by ring)
  calc _ ≤ (∏ j, d j ^ m j)⁻¹ * (‖L‖ * ‖v‖ * ‖T (Φ (.ofAdd m))‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (hdm m)
    _ = _ := by rw [mul_pow, mul_left_comm, MonoidHom.comp_apply]; rfl

end TauCeti
