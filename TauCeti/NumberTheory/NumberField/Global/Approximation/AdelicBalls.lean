/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Covering
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteNorm
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex

/-!
# Covering by adelic balls

Let `K` be a number field of degree `r` with discriminant `d_K` and `r₂` complex places. Take at
every finite place `v` the closed ball of `K_v` of centre `c_v` and radius `‖t_v‖`, for a finite
adele `c` and a finite idele `t`, and at every infinite place `w` the closed ball of `K_w` of centre
`c'_w` and radius `R'_w > 0`. Strong approximation with explicit radii says that some element of `K`
lies in every ball once `√r ^ r |d_K| ≤ 2 ^ r₂ ∏_v ‖t_v‖ · ∏_w R'_w ^ mult w`. This file proves it,
in the form with centres `c v` and radii `R v` given place by place, the finite balls being the
rings of integers at almost all places (`TauCeti.GlobalNumberFields.exists_mem_closedBalls`): it
reduces the statement to the covering radius of one lattice, bounds the dual of that lattice, and
applies a covering transference theorem.

The elements of `K` in all the finite balls form a coset `y₀ + 𝔟` of the fractional ideal `𝔟` of
`t` (`NumberField.FiniteAdeleRing.exists_forall_norm_sub_le`,
`NumberField.FiniteAdeleRing.forall_norm_sub_le_iff_sub_mem`). Scale the lattice `σ(𝔟)` of the
mixed space by `R'⁻¹`, so that the infinite balls become balls of radius `1`, and call the result
`L`. If every point of the mixed space lies within Euclidean distance `1` of `L`, then the point
`R'⁻¹ (c' - σ(y₀))` does, and the corresponding `y₀ + b`, `b ∈ 𝔟`, lies in every ball
(`TauCeti.GlobalNumberFields.exists_forall_norm_sub_le_of_forall_exists_mixedInner_sub_le_one`).

Under the hypothesis on the radii, every nonzero vector of the Euclidean dual of `L` has squared
length at least `r ^ 2`
(`TauCeti.GlobalNumberFields.finrank_sq_le_mixedInner_self_of_mem_mixedDual`). This is the
bound on the dual of a scaled ideal lattice
(`TauCeti.NumberField.mixedEmbedding.finrank_mul_rpow_le_mixedInner_self_of_mem_mixedDual`), with
`N(𝔟) = (∏_v ‖t_v‖)⁻¹`. Regev's covering transference theorem bounds the distance from any point
to a lattice of dimension `r` by `r / ρ` when the nonzero dual vectors have length at least `ρ`
(`Submodule.exists_mem_norm_sub_le_finrank_div_of_le_norm_dual`); read in the mixed space
(`TauCeti.NumberField.mixedEmbedding.exists_mem_mixedInner_sub_le_of_forall_mixedDual`) it gives
the covering radius `r / r = 1` that the reduction asks for.

## Main results

* `NumberField.FiniteAdeleRing.exists_forall_norm_sub_le`,
  `NumberField.FiniteAdeleRing.forall_norm_sub_le_iff_sub_mem`: the elements `a` of `K` with
  `‖a - c_v‖_v ≤ ‖t_v‖` at every finite place, for a finite adele `c` and a finite idele `t`, form a
  nonempty coset of the fractional ideal of `t`.
* `TauCeti.GlobalNumberFields.finrank_sq_le_mixedInner_self_of_mem_mixedDual`: the nonzero vectors
  of the dual of `L` have squared Euclidean length at least `r ^ 2`.
* `TauCeti.GlobalNumberFields.exists_forall_norm_sub_le_of_forall_exists_mixedInner_sub_le_one`: if
  `L` has covering radius at most `1`, some element of `K` lies in every ball.
* `TauCeti.GlobalNumberFields.exists_mem_closedBalls`: covering by adelic balls.

## References

* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Lemma 16.3 (p. 78, proof
  pp. 78–79), which uses Banaszczyk's covering bound and assumes the stronger inequality
  `r ^ r |d_K| ≤ ∏_v ‖t_v‖ · ∏_w R'_w ^ mult w`; not peer reviewed.
* W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*, Math. Ann.
  296 (1993), 625–635.
* O. Regev, *Transference theorems*, Lecture 11 of *Lattices in Computer Science* (2004),
  Theorem 4, whose covering bound is used here in place of Banaszczyk's.
-/

public section

open Module IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.FiniteAdeleRing TauCeti.NumberField.mixedEmbedding
open scoped NumberField.AdeleRing nonZeroDivisors

namespace NumberField.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The finite balls of a finite adele meet `K`.** For a finite adele `c` and a finite idele `t`,
some `y ∈ K` has `‖y - c_v‖_v ≤ ‖t_v‖` at every finite place `v`. -/
theorem exists_forall_norm_sub_le (c : 𝔸ᶠ[R, K]) (t : 𝔸ᶠ[R, K]ˣ) :
    ∃ y : K, ∀ v : HeightOneSpectrum R,
      ‖(y : v.adicCompletion K) - c v‖ ≤ ‖(t : 𝔸ᶠ[R, K]) v‖ := by
  -- `K` is dense in the finite adeles
  obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_finiteAdelicIdeal (toFractionalIdeal t) c
  refine ⟨y, fun v ↦ ?_⟩
  simpa only [IsDedekindDomain.FiniteAdeleRing.sub_apply, algebraMap_apply, norm_sub_rev] using
    (mem_finiteAdelicIdeal_iff_forall_norm_le t).mp hy v

/-- **The finite balls of a finite adele cut out a coset.** Let `c` be a finite adele, `t` a
finite idele and `y₀ ∈ K` with `‖y₀ - c_v‖_v ≤ ‖t_v‖` at every finite place `v`. Then `a ∈ K` has
`‖a - c_v‖_v ≤ ‖t_v‖` at every finite place exactly when `a - y₀` lies in the fractional ideal of
`t`. -/
theorem forall_norm_sub_le_iff_sub_mem {c : 𝔸ᶠ[R, K]} {t : 𝔸ᶠ[R, K]ˣ} {y₀ : K}
    (hy₀ : ∀ v : HeightOneSpectrum R, ‖(y₀ : v.adicCompletion K) - c v‖ ≤ ‖(t : 𝔸ᶠ[R, K]) v‖)
    {a : K} :
    (∀ v : HeightOneSpectrum R, ‖(a : v.adicCompletion K) - c v‖ ≤ ‖(t : 𝔸ᶠ[R, K]) v‖) ↔
      a - y₀ ∈ (toFractionalIdeal t : FractionalIdeal R⁰ K) := by
  rw [mem_toFractionalIdeal_iff_forall_norm_le]
  refine forall_congr' fun v ↦ ?_
  have hcoe (b : K) : algebraMap K (v.adicCompletion K) b = b := by
    simp [HeightOneSpectrum.algebraMap_adicCompletion]
  have hsub : ((a - y₀ : K) : v.adicCompletion K) = (a : v.adicCompletion K) - y₀ := by
    rw [← hcoe, map_sub, hcoe, hcoe]
  rw [hsub]
  -- an ultrametric ball is centred at each of its points
  simpa only [Metric.mem_closedBall, dist_eq_norm] using Set.ext_iff.mp
    (IsUltrametricDist.closedBall_eq_of_mem (mem_closedBall_iff_norm.mpr (hy₀ v)))
    (a : v.adicCompletion K)

end NumberField.FiniteAdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- **The dual of the lattice of a family of balls has no short vectors.** Let `t` be a finite
idele and `R'` radii at the infinite places with
`√r ^ r |d_K| ≤ 2 ^ r₂ ∏_v ‖t_v‖ · ∏_w R'_w ^ mult w`, where `r = [K : ℚ]`, `d_K` is the
discriminant and `r₂` the number of complex places. Every nonzero vector of the Euclidean dual of
the lattice `R'⁻¹ σ(𝔟)`, for the fractional ideal `𝔟` of `t`, has squared Euclidean length at least
`r ^ 2`. -/
theorem finrank_sq_le_mixedInner_self_of_mem_mixedDual {t : 𝔸ᶠ[K]ˣ}
    {R' : InfinitePlace K → ℝ}
    (h : √(finrank ℚ K : ℝ) ^ finrank ℚ K * |(discr K : ℝ)| ≤
      2 ^ nrComplexPlaces K * ((∏ᶠ v, ‖(t : 𝔸ᶠ[K]) v‖) * ∏ w, R' w ^ w.mult))
    {y : mixedSpace K}
    (hy : y ∈ mixedDual K ((idealLattice K (toFractionalIdeal t)).map
      (LinearMap.mulLeft ℤ (mixedSpaceOfRealSpace R'⁻¹))))
    (hy₀ : y ≠ 0) :
    (finrank ℚ K : ℝ) ^ 2 ≤ mixedInner K y y := by
  set r : ℕ := finrank ℚ K
  set A : ℝ := ∏ᶠ v, ‖(t : 𝔸ᶠ[K]) v‖
  set B : ℝ := ∏ w, R' w ^ w.mult
  have hr : (0 : ℝ) < r := by exact_mod_cast finrank_pos
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hA : 0 < A := finprod_norm_units_pos t
  have hB : 0 < B :=
    pos_of_mul_pos_right (pos_of_mul_pos_right ((by positivity : (0 : ℝ) < _).trans_le h)
      (by positivity)) hA.le
  have hP : ∏ w, R'⁻¹ w ^ w.mult = B⁻¹ := by
    simp [B, inv_pow, Finset.prod_inv_distrib]
  refine le_trans ?_ (finrank_mul_rpow_le_mixedInner_self_of_mem_mixedDual hy hy₀)
  rw [absNorm_toFractionalIdeal_eq_inv_finprod_norm, hP]
  -- `r ^ 2 = r * (r ^ r) ^ (1 / r)` and `r ^ r = (√r ^ r) ^ 2 ≤ (2 ^ r₂ A B / |d_K|) ^ 2`
  have hrr : √(r : ℝ) ^ r ≤ 2 ^ nrComplexPlaces K * (A * B) / |(discr K : ℝ)| :=
    (le_div_iff₀ hd).mpr h
  calc (r : ℝ) ^ 2 = r * ((r : ℝ) ^ r) ^ (r : ℝ)⁻¹ := by
        rw [Real.pow_rpow_inv_natCast hr.le finrank_pos.ne', sq]
    _ ≤ r * (4 ^ nrComplexPlaces K / (|(discr K : ℝ)| * A⁻¹ * B⁻¹) ^ 2) ^ (r : ℝ)⁻¹ := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
        hr.le
      calc (r : ℝ) ^ r = (√(r : ℝ) ^ r) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr.le]
        _ ≤ (2 ^ nrComplexPlaces K * (A * B) / |(discr K : ℝ)|) ^ 2 := by gcongr
        _ = 4 ^ nrComplexPlaces K / (|(discr K : ℝ)| * A⁻¹ * B⁻¹) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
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
      InfiniteAdeleRing.ringEquiv_mixedSpace K (c' - algebraMap K K∞ (y₀ + b))) ≤ 1 :=
    (normAtPlace_le_norm w _).trans
      ((sq_le_one_iff₀ (norm_nonneg _)).mp ((norm_sq_le_mixedInner_self K _).trans hxℓ))
  have hcoord : (c' - algebraMap K K∞ (y₀ + b)) w = c' w - ((y₀ + b : K) : w.Completion) := by
    rw [Pi.sub_apply, InfiniteAdeleRing.algebraMap_apply]
  rw [norm_sub_rev, ← hcoord]
  simpa [↓map_mul, abs_of_pos (hR' w), inv_mul_le_iff₀ (hR' w)] using hw

open scoped Classical in
/-- **Covering by adelic balls.** Let `K` be a number field of degree `r` with discriminant `d_K`
and `r₂` complex places. Take at every finite place `v` the closed ball of `K_v` of centre `c v` and
radius `R v`, a nonzero value of the norm of `K_v`, the ball being the ring of integers of `K_v`
(`R v = 1` and `‖c v‖ ≤ 1`) at all but finitely many `v`, and at every infinite place `w` the closed
ball of `K_w` of centre `c' w` and radius `R' w > 0`. If
`√r ^ r |d_K| ≤ 2 ^ r₂ ∏_v R v · ∏_w (R' w) ^ (mult w)`, some `y ∈ K` lies in every ball. -/
theorem exists_mem_closedBalls (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K)
    (c' : ∀ w : InfinitePlace K, w.Completion)
    (R : HeightOneSpectrum (𝓞 K) → ℝ) (R' : InfinitePlace K → ℝ)
    (hR : ∀ v, ∃ y : v.adicCompletion K, y ≠ 0 ∧ ‖y‖ = R v) (hR' : ∀ w, 0 < R' w)
    (hcof : ∀ᶠ v in Filter.cofinite, R v = 1 ∧ ‖c v‖ ≤ 1)
    (hρ : √(finrank ℚ K : ℝ) ^ finrank ℚ K * |(discr K : ℝ)| ≤
      2 ^ nrComplexPlaces K * ((∏ᶠ v, R v) * ∏ w, R' w ^ w.mult)) :
    ∃ y : K, (∀ v, ‖(y : v.adicCompletion K) - c v‖ ≤ R v) ∧
      ∀ w, ‖(y : w.Completion) - c' w‖ ≤ R' w := by
  set r : ℕ := finrank ℚ K
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr finrank_pos
  -- the centres at the finite places form a finite adele
  have hc : ∀ᶠ v in Filter.cofinite, c v ∈ v.adicCompletionIntegers K := hcof.mono fun v hv ↦ by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff]
    exact hv.2
  let a : 𝔸ᶠ[K] := RestrictedProduct.mk c hc
  have ha (v : HeightOneSpectrum (𝓞 K)) : a v = c v := RestrictedProduct.mk_apply (i := v) ..
  -- a finite idele with the radii at the finite places as the norms of its components
  obtain ⟨t, ht⟩ := exists_units_forall_norm_apply_eq hR (hcof.mono fun _ h ↦ h.1)
  -- `R'⁻¹` is a unit of the mixed space
  have hinv : mixedSpaceOfRealSpace R' * mixedSpaceOfRealSpace R'⁻¹ = 1 := by
    ext w <;> simp [mixedSpaceOfRealSpace_apply, (hR' _).ne']
  obtain ⟨u, hu⟩ : IsUnit (mixedSpaceOfRealSpace R'⁻¹) := .of_mul_eq_one_right _ hinv
  set L := (idealLattice K (toFractionalIdeal t)).map
    (LinearMap.mulLeft ℤ (mixedSpaceOfRealSpace R'⁻¹))
  -- `L` is the preimage of the discrete lattice `σ(𝔟)` under multiplication by `u⁻¹`,
  -- a continuous linear equivalence
  have hL : L = ZLattice.comap ℝ (idealLattice K (toFractionalIdeal t))
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := mixedSpace K) u⁻¹).toLinearMap := by
    ext x
    simp [L, ← hu, ZLattice.mem_comap, Submodule.mem_map, Units.smul_def,
      ← Units.eq_inv_mul_iff_mul_eq]
  have : DiscreteTopology L := by
    rw [hL]
    infer_instance
  -- the nonzero vectors of the dual of `L` have squared length at least `r ^ 2`
  have hdual (y : mixedSpace K) (hy : y ∈ mixedDual K L) (hy0 : y ≠ 0) :
      (r : ℝ) ^ 2 ≤ mixedInner K y y :=
    finrank_sq_le_mixedInner_self_of_mem_mixedDual (by rwa [finprod_congr ht]) hy hy0
  -- so every point lies within squared distance `r ^ 2 / r ^ 2 = 1` of `L`
  obtain ⟨y, hfin, hinf⟩ := exists_forall_norm_sub_le_of_forall_exists_mixedInner_sub_le_one
    a c' t hR' fun x ↦ by
      obtain ⟨ℓ, hℓ, h⟩ :=
        exists_mem_mixedInner_sub_le_of_forall_mixedDual L (by positivity) hdual x
      exact ⟨ℓ, hℓ, h.trans_eq (div_self (by positivity))⟩
  exact ⟨y, fun v ↦ by simpa only [ha, ht] using hfin v, hinf⟩

end TauCeti.GlobalNumberFields
