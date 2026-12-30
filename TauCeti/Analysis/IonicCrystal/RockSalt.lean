/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.IonicCrystal.Energy
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.Fourier.Poisson.CauchyLattice
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.PSeries.Alternating
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.ImaginaryAxis

/-!
# The rock-salt charge distribution

The rock-salt distribution of a basis `b` puts the charge `(-1) ^ (m₁ + ⋯ + m_d)` on the lattice
point with coordinates `m₁, …, m_d`; on `ℤ` it is the alternating distribution `(-1) ^ x`. In
positive rank it is admissible with period `2`. All its site energies agree, so its energy per site
is a single alternating lattice sum. For the Gaussian interaction `r ↦ exp (-(t * r))` with `t > 0`
on an orthonormal lattice of rank `d` this is `θ₄(0 | it/π) ^ d - 1`, and on `ℤ` the interactions
`1 / r` and `1 / (r + 1)` give `-π² / 6` and `π / sinh π - 1`.

## Main definitions and statements

* `Module.Basis.rockSalt`, `Module.Basis.isAdmissibleCharge_rockSalt`: the distribution, and its
  admissibility with period `2` in positive rank.
* `Module.Basis.ionicEnergy_rockSalt`: its energy per site as one lattice sum.
* `Module.Basis.ionicEnergy_exp_rockSalt`,
  `Module.Basis.ionicEnergy_exp_rockSalt_of_orthonormal`: the Gaussian energies, for
  `t > 0`, in terms of Jacobi's `θ₄`.
* `Module.Basis.ionicEnergy_one_div_rockSalt_int`,
  `Module.Basis.ionicEnergy_one_div_add_one_rockSalt_int`: the energies on `ℤ` for `1 / r` and
  `1 / (r + 1)`.

As a check of `Module.Basis.ionicEnergy_eq_integral`, writing `1 / r` as a mixture of Gaussians
gives `∫₀^∞ (θ₄(0 | is/π) - 1) ds = -π² / 6`.

## References

* L. Bétermin, M. Faulhuber, S. Steinerberger, *A variational principle for Gaussian lattice sums*,
  Forum Math. Pi 14 (2026), arXiv:2110.06008v2, Appendix A.4.
-/

public section

open Module Real

namespace Module.Basis

open TauCeti

section Charge

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

/-- The rock-salt charge distribution of a basis `b`: the charge at the point with coordinates `m i`
is `(-1) ^ ∑ i, m i`. -/
noncomputable def rockSalt (b : Basis ι ℤ G) (x : G) : ℝ :=
  (-1) ^ ∑ i, b.repr x i

/-- The defining formula of the rock-salt distribution. -/
theorem rockSalt_apply (b : Basis ι ℤ G) (x : G) : b.rockSalt x = (-1) ^ ∑ i, b.repr x i := by
  rw [rockSalt]

/-- The rock-salt distribution is a product over the coordinates. -/
theorem rockSalt_eq_prod (b : Basis ι ℤ G) (x : G) :
    b.rockSalt x = ∏ i, (-1 : ℝ) ^ b.repr x i := by
  rw [rockSalt_apply,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ isUnit_one.neg]

/-- The charge at the origin is `1`. -/
@[simp]
theorem rockSalt_zero (b : Basis ι ℤ G) : b.rockSalt 0 = 1 := by
  simp [rockSalt_apply]

/-- The rock-salt distribution is multiplicative. -/
theorem rockSalt_add (b : Basis ι ℤ G) (x y : G) :
    b.rockSalt (x + y) = b.rockSalt x * b.rockSalt y := by
  simp [rockSalt_apply, Finset.sum_add_distrib, zpow_add₀]

/-- The product of a charge of the rock-salt distribution with itself is `1`. -/
@[simp]
theorem rockSalt_mul_self (b : Basis ι ℤ G) (x : G) : b.rockSalt x * b.rockSalt x = 1 := by
  rw [rockSalt_apply, neg_one_zpow_mul_neg_one_zpow]

/-- Every charge of the rock-salt distribution has square `1`. -/
@[simp]
theorem rockSalt_sq (b : Basis ι ℤ G) (x : G) : b.rockSalt x ^ 2 = 1 := by
  rw [sq, rockSalt_mul_self]

/-- The charge at a difference of two sites is the product of their charges. -/
theorem rockSalt_sub (b : Basis ι ℤ G) (x y : G) :
    b.rockSalt (x - y) = b.rockSalt x * b.rockSalt y := by
  simp only [rockSalt_apply, map_sub, sub_apply, Finset.sum_sub_distrib, neg_one_zpow_sub]

/-- Opposite sites have the same charge. -/
@[simp]
theorem rockSalt_neg (b : Basis ι ℤ G) (x : G) : b.rockSalt (-x) = b.rockSalt x := by
  rw [← zero_sub, rockSalt_sub, rockSalt_zero, one_mul]

/-- Every vector of the basis has charge `-1`. -/
@[simp]
theorem rockSalt_self (b : Basis ι ℤ G) (i : ι) : b.rockSalt (b i) = -1 := by
  classical simp [rockSalt_apply, Finsupp.single_apply]

/-- The rock-salt distribution is `2`-periodic. -/
@[simp]
theorem isPeriodicCharge_rockSalt (b : Basis ι ℤ G) : IsPeriodicCharge 2 b.rockSalt :=
  TauCeti.isPeriodicCharge_iff.mpr fun z x ↦ by
    rw [two_nsmul, rockSalt_add, rockSalt_add, rockSalt_mul_self, mul_one]

/-- In positive rank the rock-salt distribution is admissible with period `2`. -/
@[simp]
theorem isAdmissibleCharge_rockSalt [Nonempty ι] (b : Basis ι ℤ G) :
    b.IsAdmissibleCharge 2 b.rockSalt where
  isPeriodicCharge := isPeriodicCharge_rockSalt b
  sum_eq_zero := by
    -- A translation by a basis vector preserves the sum and changes its sign.
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := b.sum_periodCell_comp_add b (isPeriodicCharge_rockSalt b).periodic (b i)
    simp only [rockSalt_add, rockSalt_self, mul_neg_one, Finset.sum_neg_distrib] at h
    linarith
  sum_sq_eq := by simp

end Charge

section Energy

variable {Λ ι : Type*} [NormedAddCommGroup Λ] [Fintype ι]

/-- All the site energies of the rock-salt distribution are equal to the one at the origin. -/
theorem siteEnergy_rockSalt (b : Basis ι ℤ Λ) (p : ℝ → ℝ) (y : Λ) :
    siteEnergy p b.rockSalt y = ∑' x : {x : Λ // x ≠ 0}, b.rockSalt x * p (‖(x : Λ)‖ ^ 2) := by
  rw [← zero_add y, ← siteEnergy_comp_add_right, siteEnergy_def]
  refine tsum_congr fun x ↦ ?_
  rw [rockSalt_add, zero_add, mul_assoc (b.rockSalt x), rockSalt_mul_self, mul_one, sub_zero]

/-- The energy per site of the rock-salt distribution, for any nonzero `N`, is the sum over the
nonzero lattice points `x` of `b.rockSalt x * p (‖x‖²)`. -/
theorem ionicEnergy_rockSalt (b : Basis ι ℤ Λ) (N : ℕ) [NeZero N] (p : ℝ → ℝ) :
    b.ionicEnergy N p b.rockSalt =
      ∑' x : {x : Λ // x ≠ 0}, b.rockSalt x * p (‖(x : Λ)‖ ^ 2) := by
  simp only [ionicEnergy_def, siteEnergy_rockSalt, Finset.sum_const, b.card_periodCell,
    nsmul_eq_mul, Nat.cast_pow]
  exact inv_mul_cancel_left₀ (pow_ne_zero _ (NeZero.ne _)) _

/-- If the sum of `b.rockSalt x * p (‖x‖²)` over the whole lattice is `s`, the energy per site of
the rock-salt distribution is `s - p 0`. -/
theorem ionicEnergy_rockSalt_eq_of_hasSum (b : Basis ι ℤ Λ) (N : ℕ) [NeZero N] {p : ℝ → ℝ} {s : ℝ}
    (h : HasSum (fun x ↦ b.rockSalt x * p (‖x‖ ^ 2)) s) :
    b.ionicEnergy N p b.rockSalt = s - p 0 := by
  rw [ionicEnergy_rockSalt, ← siteEnergy_rockSalt b p 0,
    HasSum.siteEnergy_eq_sub (s := s) (by simpa using h)]
  simp

/-- If the sum of `b.rockSalt x * p (‖x‖²)` over the lattice converges absolutely, so do the site
energies of the rock-salt distribution. -/
theorem _root_.Summable.rockSalt_mul_rockSalt_mul_sub {b : Basis ι ℤ Λ} {p : ℝ → ℝ}
    (h : Summable fun x ↦ b.rockSalt x * p (‖x‖ ^ 2)) (y : Λ) :
    Summable fun x : {x : Λ // x ≠ y} ↦
      b.rockSalt x * b.rockSalt y * p (‖(x : Λ) - y‖ ^ 2) := by
  refine Summable.subtype (f := fun x ↦ b.rockSalt x * b.rockSalt y * p (‖x - y‖ ^ 2)) ?_ _
  simpa only [Function.comp_def, Equiv.subRight_apply, rockSalt_sub] using
    (Equiv.subRight y).summable_iff.mpr h

/-- If the coordinates in `b` are orthonormal, the energy per site of the rock-salt distribution for
the Gaussian interaction `r ↦ exp (-(t * r))` with `t > 0` is `θ₄(0 | it/π) ^ d - 1`, where `d` is
the rank. The theta value is real, and is written as its real part. -/
theorem ionicEnergy_exp_rockSalt (b : Basis ι ℤ Λ) (N : ℕ) [NeZero N]
    (hb : ∀ x, ‖x‖ ^ 2 = ∑ i, (b.repr x i : ℝ) ^ 2) {t : ℝ} (ht : 0 < t) :
    b.ionicEnergy N (fun r ↦ exp (-(t * r))) b.rockSalt =
      (jacobiThetaFour 0 (Complex.I * (t / π : ℝ))).re ^ Fintype.card ι - 1 := by
  have h := hasSum_int_jacobiThetaFour_zero_I_mul_re (div_pos ht pi_pos)
  have hprod := hasSum_prod_of_summable_norm (ι := ι) (fun _ ↦ h) fun _ ↦ h.summable.norm
  rw [Finset.prod_const, Finset.card_univ, ← b.equivFun.toEquiv.hasSum_iff] at hprod
  convert ionicEnergy_rockSalt_eq_of_hasSum b N (p := fun r ↦ exp (-(t * r)))
    (hprod.congr_fun fun x ↦ ?_) using 2
  · simp
  · rw [rockSalt_eq_prod, hb, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum,
      ← Finset.prod_mul_distrib]
    simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, Basis.equivFun_apply,
      mul_div_cancel₀ t pi_ne_zero]

/-- For a lattice in an inner product space with an orthonormal basis, the energy per site of the
rock-salt distribution for the Gaussian interaction `r ↦ exp (-(t * r))` with `t > 0` is
`θ₄(0 | it/π) ^ d - 1`, where `d` is the rank. -/
theorem ionicEnergy_exp_rockSalt_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (b : Basis ι ℤ L)
    (hb : Orthonormal ℝ fun i ↦ (b i : E)) (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t) :
    b.ionicEnergy N (fun r ↦ exp (-(t * r))) b.rockSalt =
      (jacobiThetaFour 0 (Complex.I * (t / π : ℝ))).re ^ Fintype.card ι - 1 := by
  refine ionicEnergy_exp_rockSalt b N (fun x ↦ ?_) ht
  have hx : (x : E) = ∑ i, (b.repr x i : ℝ) • (b i : E) := by
    simpa only [map_sum, map_zsmul, Submodule.subtype_apply, Int.cast_smul_eq_zsmul] using
      (congrArg L.subtype (b.sum_repr x)).symm
  rw [← Submodule.norm_coe, ← real_inner_self_eq_norm_sq, hx, hb.inner_sum]
  simp [sq]

/-- On the square lattice `ℤ² ⊆ ℝ²` the energy per site of the rock-salt distribution for the
Gaussian interaction `r ↦ exp (-(t * r))` with `t > 0` is `θ₄(0 | it/π) ^ 2 - 1`. -/
example (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.restrictScalars ℤ
    b.ionicEnergy N (fun r ↦ exp (-(t * r))) b.rockSalt =
      (jacobiThetaFour 0 (Complex.I * (t / π : ℝ))).re ^ 2 - 1 := by
  simpa using ionicEnergy_exp_rockSalt_of_orthonormal
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.restrictScalars ℤ)
    (by
      simp_rw [Basis.restrictScalars_apply, OrthonormalBasis.coe_toBasis]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal) N ht

end Energy

section Integers

variable (N : ℕ) [NeZero N]

/-- On `ℤ` the rock-salt distribution is the alternating distribution `(-1) ^ x`. -/
@[simp]
theorem rockSalt_singleton (x : ℤ) : (Basis.singleton Unit ℤ).rockSalt x = (-1) ^ x := by
  simp [rockSalt_apply]

/-- On `ℤ` the energy per site of the alternating distribution for the Gaussian interaction
`r ↦ exp (-(t * r))` with `t > 0` is `θ₄(0 | it/π) - 1`, whichever nonzero `N` computes it. -/
theorem ionicEnergy_exp_rockSalt_int {t : ℝ} (ht : 0 < t) :
    (Basis.singleton Unit ℤ).ionicEnergy N (fun r ↦ exp (-(t * r)))
        (Basis.singleton Unit ℤ).rockSalt =
      (jacobiThetaFour 0 (Complex.I * (t / π : ℝ))).re - 1 := by
  simpa using ionicEnergy_exp_rockSalt (Basis.singleton Unit ℤ) N (by simp [Int.norm_eq_abs]) ht

/-- On `ℤ` the energy per site of the alternating distribution for the interaction `1 / r` is
`∑_{k ≠ 0} (-1) ^ k / k ^ 2 = -π ^ 2 / 6`. -/
theorem ionicEnergy_one_div_rockSalt_int :
    (Basis.singleton Unit ℤ).ionicEnergy N (fun r ↦ 1 / r)
      (Basis.singleton Unit ℤ).rockSalt = -(π ^ 2 / 6) := by
  rw [ionicEnergy_rockSalt_eq_of_hasSum _ N (s := -(π ^ 2 / 6))
    (hasSum_int_neg_one_zpow_div_sq.congr_fun fun n ↦ ?_)]
  · simp
  · simp [Int.norm_eq_abs, div_eq_mul_inv]

/-- On `ℤ` the energy per site of the alternating distribution for the interaction `1 / (r + 1)` is
`∑_{k ≠ 0} (-1) ^ k / (k ^ 2 + 1) = π / sinh π - 1`. -/
theorem ionicEnergy_one_div_add_one_rockSalt_int :
    (Basis.singleton Unit ℤ).ionicEnergy N (fun r ↦ 1 / (r + 1))
      (Basis.singleton Unit ℤ).rockSalt = π / sinh π - 1 := by
  rw [ionicEnergy_rockSalt_eq_of_hasSum _ N (s := π / sinh π)]
  · simp
  · have h := hasSum_int_neg_one_zpow_mul_inv_sq_add_sq one_ne_zero
    rw [one_mul, mul_one] at h
    exact h.congr_fun fun n ↦ by simp [Int.norm_eq_abs, add_comm]

end Integers

end Module.Basis

namespace TauCeti

/-- The interaction `1 / r` is the mixture of the Gaussian interactions `r ↦ exp (-(s * r))` with
respect to Lebesgue measure on `(0, ∞)`. For the alternating distribution on `ℤ` this gives
`∫₀^∞ (θ₄(0 | is/π) - 1) ds = -π² / 6`. -/
example :
    ∫ s in Set.Ioi (0 : ℝ), ((jacobiThetaFour 0 (Complex.I * (s / π : ℝ))).re - 1) =
      -(π ^ 2 / 6) := by
  have hsum : Summable fun x : ℤ ↦ (Basis.singleton Unit ℤ).rockSalt x * (1 / ‖x‖ ^ 2) :=
    (hasSum_int_neg_one_zpow_div_sq.congr_fun fun n ↦ by
      simp [Int.norm_eq_abs, div_eq_mul_inv]).summable
  have hp := fun y (_ : y ∈ (Basis.singleton Unit ℤ).periodCell 1) ↦
    hsum.rockSalt_mul_rockSalt_mul_sub (p := fun r ↦ 1 / r) y
  rw [← Basis.ionicEnergy_one_div_rockSalt_int 1,
    Basis.ionicEnergy_eq_integral _ representsLaplaceOnIoi_one_div hp,
    MeasureTheory.integral_map measurable_real_toNNReal.aemeasurable
      (Basis.integrable_ionicEnergy _ representsLaplaceOnIoi_one_div hp).aestronglyMeasurable]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [Real.coe_toNNReal s (le_of_lt hs), Basis.ionicEnergy_exp_rockSalt_int 1 hs]

end TauCeti
