/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Mass
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# The Gaussian characteristic function of a lattice

For a lattice `L` in a real inner product space, the *Gaussian characteristic function*
`ZLattice.gaussianCharacteristic L u` is the average of `cos (2π⟪x, u⟫)` over the vectors `x`
of `L`, weighted by the unit-scale Gaussian `exp (-π‖x‖²)`. It is the characteristic function
of the discrete Gaussian distribution on `L`. It equals `1` at `u = 0` and is periodic under
the dual lattice. By Poisson summation it is the ratio
`ρ(Lᵛ + u) / ρ(Lᵛ)` of the Gaussian masses of a translate of the dual lattice and of the dual
lattice itself (`ZLattice.gaussianCharacteristic_eq_div`).

A vector `u` orthogonal to all short vectors of `L` has characteristic value close to `1`,
since only the long vectors of `L` can contribute negative cosines
(`ZLattice.one_sub_le_gaussianCharacteristic`). A vector `u` orthogonal to all short vectors of
the dual lattice moves the short dual vectors perpendicularly away from the origin, so the
dual translate has small Gaussian mass (`ZLattice.gaussianSum_le_of_forall_inner_eq_zero`).
Comparing the two estimates is the core of Banaszczyk's transference theorem.

## References

* W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*,
  Math. Ann. 296 (1993), equation (1.2) and the proof of Theorem 2.1.
-/

public noncomputable section

open Complex Module
open scoped Real RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)

/-- The Gaussian characteristic function of `L` at `u`: the average of `cos (2π⟪x, u⟫)` over
the vectors `x` of `L`, weighted by the unit-scale Gaussian `exp (-π‖x‖²)`. -/
def gaussianCharacteristic (u : E) : ℝ :=
  (∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) * Real.cos (2 * π * ⟪(x : E), u⟫)) /
    gaussianSum L 1 0

/-- The Gaussian characteristic function is a cosine sum divided by the unshifted mass. -/
theorem gaussianCharacteristic_def (u : E) :
    gaussianCharacteristic L u =
      (∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) * Real.cos (2 * π * ⟪(x : E), u⟫)) /
        gaussianSum L 1 0 :=
  (rfl)

omit [InnerProductSpace ℝ E] in
/-- The unit-scale Gaussian mass of the unshifted lattice, written with the plain weights. -/
private theorem gaussianSum_one_zero :
    gaussianSum L 1 0 = ∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) := by
  simp only [gaussianSum_def, one_pow, div_one, zero_add]

/-- The Gaussian characteristic function is invariant under translation by the dual lattice. -/
theorem gaussianCharacteristic_add_of_mem_dual {y : E} (hy : y ∈ dual L) (u : E) :
    gaussianCharacteristic L (u + y) = gaussianCharacteristic L u := by
  rw [gaussianCharacteristic_def, gaussianCharacteristic_def]
  congr 1
  refine tsum_congr fun x ↦ ?_
  obtain ⟨m, hm⟩ := mem_dual.mp hy x x.property
  rw [inner_add_right, real_inner_comm y, hm, mul_add,
    show 2 * π * (m : ℝ) = m * (2 * π) by ring, Real.cos_add_int_mul_two_pi]

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- The Gaussian characteristic function of a discrete lattice is `1` at the origin. -/
@[simp]
theorem gaussianCharacteristic_zero : gaussianCharacteristic L 0 = 1 := by
  rw [gaussianCharacteristic_def]
  simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one]
  rw [← gaussianSum_one_zero]
  exact div_self (zero_lt_one.trans_le (one_le_gaussianSum_zero L one_ne_zero)).ne'

/-- The cosine-weighted Gaussian sum is absolutely summable. -/
private theorem summable_exp_mul_cos (u : E) :
    Summable fun x : L ↦ Real.exp (-π * ‖(x : E)‖ ^ 2) * Real.cos (2 * π * ⟪(x : E), u⟫) := by
  have hs : Summable fun x : L ↦ Real.exp (-π * ‖(x : E)‖ ^ 2) := by
    simpa only [zero_add] using summable_exp_neg_mul_norm_add_sq L Real.pi_pos 0
  refine hs.of_norm_bounded fun x ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)

variable [IsZLattice ℝ L]

/-- **Poisson summation in cosine form.** The unit-scale Gaussian mass of the translate
`u + L` is the cosine-weighted Gaussian sum over the dual lattice, divided by the covolume. -/
theorem gaussianSum_one_eq_tsum_dual_cos [MeasurableSpace E] [BorelSpace E] (u : E) :
    gaussianSum L 1 u = (covolume L)⁻¹ *
      ∑' y : dual L, Real.exp (-π * ‖(y : E)‖ ^ 2) * Real.cos (2 * π * ⟪(y : E), u⟫) := by
  have h := congrArg Complex.re (gaussianSum_eq_tsum_dual L zero_lt_one u)
  have hsum : Summable fun y : dual L ↦
      (Real.exp (-(π / (1 : ℝ)⁻¹ ^ 2) * ‖(y : E)‖ ^ 2) : ℂ) *
        Complex.exp (2 * π * I * ⟪u, (y : E)⟫) := by
    refine (summable_exp_neg_mul_norm_add_sq (dual L) Real.pi_pos 0).of_norm_bounded
      fun y ↦ le_of_eq ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      show 2 * (π : ℂ) * I * ⟪u, (y : E)⟫ = ((2 * π * ⟪u, (y : E)⟫ : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    simp
  simp only [ofReal_re, one_pow, ofReal_one, mul_one, ← ofReal_inv, re_ofReal_mul,
    re_tsum hsum] at h
  rw [h]
  congr 1
  refine tsum_congr fun y ↦ ?_
  rw [show 2 * (π : ℂ) * I * ⟪u, (y : E)⟫ = ((2 * π * ⟪(y : E), u⟫ : ℝ) : ℂ) * I by
      rw [real_inner_comm]; push_cast; ring,
    exp_ofReal_mul_I_re, inv_one, one_pow, div_one, neg_mul]

/-- **Poisson summation for the characteristic function.** The Gaussian characteristic function
of `L` at `u` is the Gaussian mass of the dual translate `u + Lᵛ` relative to that of `Lᵛ`. -/
theorem gaussianCharacteristic_eq_div (u : E) :
    gaussianCharacteristic L u = gaussianSum (dual L) 1 u / gaussianSum (dual L) 1 0 := by
  borelize E
  have hu := gaussianSum_one_eq_tsum_dual_cos (dual L) u
  have h0 := gaussianSum_one_eq_tsum_dual_cos (dual L) 0
  rw [dual_dual] at hu h0
  simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one] at h0
  have hvol : (covolume (dual L) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (covolume_pos (dual L)).ne'
  rw [hu, h0, mul_div_mul_left _ _ hvol, gaussianCharacteristic_def, gaussianSum_one_zero]

/-- If `u` is orthogonal to every vector of `L` of norm less than `r`, the Gaussian
characteristic function at `u` is at least `1 - 2σⁿ exp(-π(1 - 1/σ²)r²)` for every `σ ≥ 1`:
only the vectors of norm at least `r` can have cosine below `1`, and their Gaussian mass is
bounded by the tail estimate. -/
theorem one_sub_le_gaussianCharacteristic {r σ : ℝ} (hσ : 1 ≤ σ) (hr : 0 ≤ r) {u : E}
    (hu : ∀ x ∈ L, ‖x‖ < r → ⟪x, u⟫ = 0) :
    1 - 2 * (Real.exp (-(π - π / σ ^ 2) * r ^ 2) * σ ^ finrank ℝ E) ≤
      gaussianCharacteristic L u := by
  classical
  set A : Set L := {x | r ≤ ‖0 + (x : E)‖}
  let g (x : L) : ℝ := Real.exp (-π * ‖(x : E)‖ ^ 2)
  have hg : Summable g := by
    simpa only [zero_add] using summable_exp_neg_mul_norm_add_sq L Real.pi_pos 0
  have hρ : 0 < gaussianSum L 1 0 := zero_lt_one.trans_le (one_le_gaussianSum_zero L one_ne_zero)
  -- The Gaussian mass of the long vectors.
  have htail : ∑' x : L, A.indicator g x ≤
      Real.exp (-(π - π / σ ^ 2) * r ^ 2) * σ ^ finrank ℝ E * gaussianSum L 1 0 := by
    rw [← tsum_subtype A g, mul_assoc]
    refine le_of_eq_of_le (tsum_congr fun x ↦ ?_) (tsum_gaussian_outside_le L hσ hr 0)
    simp only [g, zero_add]
  -- Pointwise, the cosine term is at least the Gaussian weight minus twice its tail part.
  have hpt (x : L) : g x - 2 * A.indicator g x ≤
      Real.exp (-π * ‖(x : E)‖ ^ 2) * Real.cos (2 * π * ⟪(x : E), u⟫) := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have := Real.neg_one_le_cos (2 * π * ⟪(x : E), u⟫)
      have hgx : 0 ≤ g x := Real.exp_nonneg _
      nlinarith only [this, hgx]
    · have hx : ‖(x : E)‖ < r := by simpa only [A, Set.mem_ofPred_eq, zero_add, not_le] using hx
      rw [Set.indicator_of_notMem (by simpa only [A, Set.mem_ofPred_eq, zero_add, not_le]),
        hu x x.property hx, mul_zero, mul_zero, Real.cos_zero]
      simp [g]
  have hsum := (hg.sub ((hg.indicator A).mul_left 2)).tsum_le_tsum hpt (summable_exp_mul_cos L u)
  rw [hg.tsum_sub ((hg.indicator A).mul_left 2), tsum_mul_left, ← gaussianSum_one_zero] at hsum
  rw [gaussianCharacteristic_def, le_div_iff₀ hρ]
  nlinarith only [hsum, htail]

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- A translate by a vector orthogonal to `x` moves `x` perpendicularly away from the origin. -/
private theorem exp_neg_pi_mul_norm_add_sq_of_inner_eq_zero {u x : E} (h : ⟪x, u⟫ = 0) :
    Real.exp (-π * ‖u + x‖ ^ 2) = Real.exp (-π * ‖u‖ ^ 2) * Real.exp (-π * ‖x‖ ^ 2) := by
  rw [← Real.exp_add, norm_add_sq_real, real_inner_comm, h]
  ring_nf

/-- If `u` has norm at most `r` and is orthogonal to every vector of `L` of norm less than `r`,
then for every `σ ≥ 1` the Gaussian mass of `u + L` is at most
`exp(-π‖u‖²) + σⁿ exp(-π(1 - 1/σ²)(r - ‖u‖)²)` times the mass of `L`. The short vectors are
moved perpendicularly by `u`, and the long ones stay outside the ball of radius `r - ‖u‖`. -/
theorem gaussianSum_le_of_forall_inner_eq_zero {r σ : ℝ} (hσ : 1 ≤ σ) {u : E} (hur : ‖u‖ ≤ r)
    (hu : ∀ x ∈ L, ‖x‖ < r → ⟪x, u⟫ = 0) :
    gaussianSum L 1 u ≤ (Real.exp (-π * ‖u‖ ^ 2) +
      Real.exp (-(π - π / σ ^ 2) * (r - ‖u‖) ^ 2) * σ ^ finrank ℝ E) * gaussianSum L 1 0 := by
  classical
  set S : Set L := {x | ‖(x : E)‖ < r}
  let f (x : L) : ℝ := Real.exp (-π * ‖u + (x : E)‖ ^ 2)
  let g (x : L) : ℝ := Real.exp (-π * ‖(x : E)‖ ^ 2)
  have hf : Summable f := summable_exp_neg_mul_norm_add_sq L Real.pi_pos u
  have hg : Summable g := by
    simpa only [zero_add] using summable_exp_neg_mul_norm_add_sq L Real.pi_pos 0
  have hmass : gaussianSum L 1 u = ∑' x : L, f x := by
    simp only [gaussianSum_def, one_pow, div_one, f]
  -- Short vectors: the translate is perpendicular.
  have hshort : ∑' x : L, S.indicator f x ≤ Real.exp (-π * ‖u‖ ^ 2) * gaussianSum L 1 0 := by
    rw [gaussianSum_one_zero, ← tsum_mul_left]
    refine (hf.indicator S).tsum_le_tsum (fun x ↦ ?_) (hg.mul_left _)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact (exp_neg_pi_mul_norm_add_sq_of_inner_eq_zero (hu x x.property hx)).le
    · rw [Set.indicator_of_notMem hx]
      positivity
  -- Long vectors: their translates avoid the ball of radius `r - ‖u‖`.
  have hlong : ∑' x : L, Sᶜ.indicator f x ≤
      Real.exp (-(π - π / σ ^ 2) * (r - ‖u‖) ^ 2) * σ ^ finrank ℝ E * gaussianSum L 1 0 := by
    let T : Set L := {x | r - ‖u‖ ≤ ‖u + (x : E)‖}
    have hST : Sᶜ ⊆ T := fun x hx ↦ by
      have hx : r ≤ ‖(x : E)‖ := not_lt.mp hx
      have := norm_sub_norm_le (x : E) (-u)
      rw [sub_neg_eq_add, norm_neg, add_comm] at this
      simp only [T, Set.mem_ofPred_eq]
      linarith
    calc
      _ ≤ ∑' x : L, T.indicator f x :=
        (hf.indicator _).tsum_le_tsum (Set.indicator_le_indicator_of_subset hST
          fun _ ↦ Real.exp_nonneg _) (hf.indicator _)
      _ = ∑' x : T, f x := (tsum_subtype T f).symm
      _ ≤ _ := by
        rw [mul_assoc]
        exact tsum_gaussian_outside_le L hσ (sub_nonneg.mpr hur) u
  rw [hmass, ← hf.tsum_subtype_add_tsum_subtype_compl S, tsum_subtype, tsum_subtype, add_mul]
  linarith

end ZLattice
