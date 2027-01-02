/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Normed.Algebra.Completion
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# Summability of the monomials in commuting elements

Let `T_j`, for `j` in a finite type `J`, be commuting elements of a complex seminormed algebra, and
let `T^m = ∏_j T_j ^ m j` for `m : J → ℕ`. Such a family is the same as a homomorphism `Φ` from the
free commutative monoid `J → ℕ` with `Φ m = T^m`. If `s j` are real numbers such that the spectral
radius of `T_j` is less than `s j`, then

`∑_m ∏_j (s j)^{-m j} ‖T^m‖`

converges, because `‖T_j ^ k‖` is at most a multiple of `r ^ k` for some `r < s j`. For
endomorphisms of a finite-dimensional vector space the condition is that `|μ| < s j` for the
eigenvalues `μ` of `T_j`, and the coefficients `l (T^m v)` are summable with the same weights.

## Main results

* `MonoidHom.summable_inv_prod_pow_mul_norm`: the case of a seminormed algebra.
* `MonoidHom.summable_inv_prod_pow_mul_norm_apply`: the case of endomorphisms of a
  finite-dimensional vector space.
-/

public section

open Module

namespace MonoidHom

open TauCeti

/-- **Weighted summability of the monomials in commuting elements.** Let `Φ` be a homomorphism from
`J → ℕ` to a complex seminormed algebra, and let `s j` be real numbers such that `|z| < s j` for all
`z` in the spectrum of the image of the `j`-th generator. Then `∑_m ∏_j (s j)^{-m j} ‖Φ m‖`
converges. -/
theorem summable_inv_prod_pow_mul_norm {A J : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    [Fintype J] [DecidableEq J] (Φ : Multiplicative (J → ℕ) →* A) {s : J → ℝ}
    (hΦ : ∀ j, ∀ z ∈ spectrum ℂ (Φ (.ofAdd (Pi.single j 1))), ‖z‖ < s j) :
    Summable fun m : J → ℕ ↦ (∏ j, s j ^ m j)⁻¹ * ‖Φ (.ofAdd m)‖ := by
  obtain _ | _ := subsingleton_or_nontrivial (UniformSpace.Completion A)
  · have h0 (x : A) : ‖x‖ = 0 := by
      rw [← UniformSpace.Completion.norm_coe, Subsingleton.elim (x : UniformSpace.Completion A) 0,
        norm_zero]
    simp [h0]
  have hs (j : J) : 0 < s j := by
    obtain ⟨z, hz⟩ := Complex.nonempty_spectrum
      (Φ (.ofAdd (Pi.single j 1)) : UniformSpace.Completion A)
    exact (norm_nonneg _).trans_lt (hΦ j z (UniformSpace.Completion.spectrum_coe_subset ℂ _ hz))
  have hsum (j : J) : Summable fun k : ℕ ↦ (s j ^ k)⁻¹ * ‖Φ (.ofAdd (Pi.single j 1)) ^ k‖ := by
    have := hs j
    obtain ⟨C, r, hr, hrs, hT⟩ := exists_norm_pow_le_mul_pow_of_forall_norm_lt (hs j) (hΦ j)
    refine ((summable_geometric_of_lt_one (div_nonneg hr (hs j).le)
      ((div_lt_one (hs j)).2 hrs)).mul_left C).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    calc _ ≤ (s j ^ k)⁻¹ * (C * r ^ k) := by
          gcongr
          exact hT k
      _ = _ := by rw [div_pow, div_eq_mul_inv]; ring
  have hprod := Summable.prod_pi_of_nonneg hsum
    fun j k ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg (hs j).le _)) (norm_nonneg _)
  have hsm (m : J → ℕ) : 0 ≤ (∏ j, s j ^ m j)⁻¹ :=
    inv_nonneg.2 (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).le _)
  refine (hprod.mul_left ‖(1 : A)‖).of_nonneg_of_le
    (fun m ↦ mul_nonneg (hsm m) (norm_nonneg _)) fun m ↦ ?_
  refine (mul_le_mul_of_nonneg_left (norm_map_ofAdd_le Φ m) (hsm m)).trans_eq ?_
  rw [mul_left_comm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

/-- **Weighted summability of the coefficients of commuting endomorphisms.** Let `Φ` be a
homomorphism from `J → ℕ` to the endomorphisms of a finite-dimensional complex vector space, and let
`s j` be real numbers such that `|μ| < s j` for every eigenvalue `μ` of the image of the `j`-th
generator. Then `∑_m ∏_j (s j)^{-m j} |l (Φ m v)|` converges for every linear form `l` and every
vector `v`. -/
theorem summable_inv_prod_pow_mul_norm_apply {E J : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Fintype J] [DecidableEq J]
    (Φ : Multiplicative (J → ℕ) →* End ℂ E) {s : J → ℝ}
    (hΦ : ∀ j μ, (Φ (.ofAdd (Pi.single j 1))).HasEigenvalue μ → ‖μ‖ < s j)
    (l : Dual ℂ E) (v : E) :
    Summable fun m : J → ℕ ↦ (∏ j, s j ^ m j)⁻¹ * ‖l (Φ (.ofAdd m) v)‖ := by
  obtain _ | _ := subsingleton_or_nontrivial E
  · simp [Subsingleton.elim (Φ _ v) 0]
  have hs (j : J) : 0 < s j :=
    have ⟨μ, hμ⟩ := End.exists_eigenvalue (Φ (.ofAdd (Pi.single j 1)))
    (norm_nonneg _).trans_lt (hΦ j μ hμ)
  -- Choose a norm on `E`.
  let e := (finBasis ℂ E).equivFun
  let _ : NormedAddCommGroup E := .induced E _ e.toLinearMap e.injective
  let _ : NormedSpace ℂ E := .induced ℂ E _ e.toLinearMap
  let T := End.toContinuousLinearMap (𝕜 := ℂ) E
  have h := summable_inv_prod_pow_mul_norm ((T : End ℂ E →* (E →L[ℂ] E)).comp Φ)
    fun j z hz ↦ hΦ j z <| End.hasEigenvalue_iff_mem_spectrum.2 <| by
      rwa [MonoidHom.comp_apply, MonoidHom.coe_ofClass, AlgEquiv.spectrum_eq] at hz
  let L : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap l
  have hL (x : E) : L x = l x := congrFun (LinearMap.coe_toContinuousLinearMap' l) x
  -- Mathlib defines the algebra equivalence `T` as `LinearMap.toContinuousLinearMap`.
  have hT (f : End ℂ E) (x : E) : T f x = f x :=
    congrFun (LinearMap.coe_toContinuousLinearMap' f) x
  have hsm (m : J → ℕ) : 0 ≤ (∏ j, s j ^ m j)⁻¹ :=
    inv_nonneg.2 (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).le _)
  refine (h.mul_left (‖L‖ * ‖v‖)).of_nonneg_of_le
    (fun m ↦ mul_nonneg (hsm m) (norm_nonneg _)) fun m ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, ← hL, ← hT, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((L.le_opNorm_of_le ((T (Φ (.ofAdd m))).le_opNorm v)).trans_eq (by ring)) (hsm m)

end MonoidHom
