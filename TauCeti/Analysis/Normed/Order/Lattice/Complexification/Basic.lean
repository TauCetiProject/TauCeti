/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.Analysis.Normed.Order.Lattice.Power
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Algebra.Order.Module.Lattice
import TauCeti.Analysis.Convex.Zonotope
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic

/-!
# The Taylor norm and the lattice modulus

Let `E` be a real normed lattice and `z = x + i y` an element of its complexification
`TauCeti.Complexification E`, which carries the Taylor norm `‖z‖ = sup_{|w| = 1} ‖Re (w z)‖`. When
the lattice `ℓ²` sum `u = (|x|² + |y|²)^(1/2)` of the two coordinates exists
(`TauCeti.LatticePower 2 ![x, y] u`), it is the modulus of `z` that defines the lattice norm of a
complex Banach lattice, and the two norms are equivalent:
`‖z‖ ≤ ‖u‖ ≤ (π / 2) ‖z‖`.

The lower bound holds because every rotated real part `Re (w z) = a x + b y`, with `a² + b² = 1`,
lies between `-u` and `u`. For the upper bound we average the moduli of `n` rotated real parts
`ℓⱼ = cos θⱼ x + sin θⱼ y` at the equally spaced angles `θⱼ = jπ / n`. The zonotope
`∑ j, [-e^{iθⱼ}, e^{iθⱼ}]` contains the disc of radius `r = 2n / π - π`, because its support
function `∑ j, |cos (θⱼ - t)|` is a Riemann sum of `|cos|`. So every unit coefficient vector `β` is
a combination `r β = ∑ j, cⱼ e^{iθⱼ}` with `|cⱼ| ≤ 1`, which gives the lattice inequality
`β.re • x + β.im • y ≤ r⁻¹ ∑ j, |ℓⱼ|` and hence `u ≤ r⁻¹ ∑ j, |ℓⱼ|`. Taking norms gives
`‖u‖ ≤ (n / r) ‖z‖`, and `n / r → π / 2`. The argument uses no representation of the lattice by
functions and no completeness.

The constant `π / 2` is attained in the real `L¹` space of the uniform phase law, see
`TauCeti.Analysis.Normed.Order.Lattice.Complexification.PhaseLaw`.

## Main results

* `TauCeti.latticePower_two_fin_two_iff`: the lattice `ℓ²` sum of `x` and `y` is the least upper
  bound of the combinations `β.re • x + β.im • y` over the closed unit disc.
* `TauCeti.Complexification.norm_le_norm_of_latticePower`: `‖x + i y‖ ≤ ‖u‖`.
* `TauCeti.Complexification.norm_le_pi_div_two_mul_norm_of_latticePower`:
  `‖u‖ ≤ (π / 2) ‖x + i y‖`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume II,
  Appendix F.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ENNReal Real ComplexConjugate

namespace TauCeti

variable {E : Type*}

/-- The Euclidean norm of a real pair is the modulus of the complex number with these
coordinates. -/
private theorem norm_toLp_two_fin_two (b : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 b‖ = ‖(b 0 : ℂ) + b 1 * I‖ := by
  rw [← Complex.orthonormalBasisOneI.repr.symm.norm_map]
  simp

section Defs

variable [AddCommGroup E] [Module ℝ E] [PartialOrder E]

/-- The lattice `ℓ²` sum of a pair `x, y` is the least upper bound of the combinations
`β.re • x + β.im • y` with complex coefficients `β` in the closed unit disc. -/
theorem latticePower_two_fin_two_iff {x y u : E} :
    LatticePower 2 ![x, y] u ↔
      IsLUB ((fun β : ℂ ↦ β.re • x + β.im • y) '' Metric.closedBall 0 1) u := by
  have hS (v : E) : (∀ b : Fin 2 → ℝ, ‖WithLp.toLp (2 : ℝ≥0∞).conjExponent b‖ ≤ 1 →
      ∑ i, b i • ![x, y] i ≤ v) ↔
        v ∈ upperBounds ((fun β : ℂ ↦ β.re • x + β.im • y) '' Metric.closedBall 0 1) := by
    rw [ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2), upperBounds,
      Set.mem_ofPred_eq, Set.forall_mem_image]
    constructor
    · intro h β hβ
      simpa [Fin.sum_univ_two] using h ![β.re, β.im] (by
        rw [norm_toLp_two_fin_two]
        simpa [Complex.re_add_im] using hβ)
    · intro h b hb
      simpa [Fin.sum_univ_two] using h (x := b 0 + b 1 * I)
        (by rwa [mem_closedBall_zero_iff, ← norm_toLp_two_fin_two])
  simp_rw [latticePower_iff, hS]
  exact Iff.rfl

end Defs

/-- The `n` unit vectors `e^{ijπ/n}`, `j < n`, at equally spaced angles in `[0, π)`. -/
private def halfCircle (n : ℕ) (j : Fin n) : ℂ := exp (((j : ℕ) * (π / n) : ℝ) * I)

/-- The zonotope of the `n` equally spaced unit vectors `e^{ijπ/n}` has support function at least
`(n / π) (2 - π² / n)` in every unit direction: it contains the disc of that radius. -/
private theorem mul_norm_le_sum_abs_halfCircle (n : ℕ) (f : StrongDual ℝ ℂ) :
    n / π * (2 - π ^ 2 / n) * ‖f‖ ≤ ∑ j, |f (halfCircle n j)| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- `f` is the real part of multiplication by the conjugate of `a = f 1 + f I * I`
  set a : ℂ := f 1 + f I * I with ha
  have hfa (z : ℂ) : f z = (z * conj a).re := by
    have hz : z = z.re • (1 : ℂ) + z.im • I := by simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ha, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring
  -- hence `‖f‖ ≤ ‖a‖`
  have hfn : ‖f‖ ≤ ‖a‖ := f.opNorm_le_bound (norm_nonneg a) fun z ↦ by
    rw [hfa, Real.norm_eq_abs, mul_comm ‖a‖, ← Complex.norm_conj a, ← norm_mul]
    exact Complex.abs_re_le_norm _
  -- and `f (e^{iθ}) = ‖a‖ cos (θ - arg a) = ‖a‖ sin (π / 2 - arg a + θ)`
  have hfe (j : Fin n) : f (halfCircle n j) =
      ‖a‖ * Real.sin (π / 2 - arg a + (j : ℕ) * (π / n)) := by
    rw [hfa, halfCircle]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_left_comm, ← Complex.exp_add,
      Complex.re_ofReal_mul]
    congr 1
    rw [show (((j : ℕ) * (π / n) : ℝ) : ℂ) * I + conj ((arg a : ℂ) * I) =
        (((j : ℕ) * (π / n) - arg a : ℝ) : ℂ) * I by
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring,
      Complex.exp_ofReal_mul_I_re, ← Real.cos_sub_pi_div_two]
    ring_nf
  have hsum := two_sub_pi_sq_div_le_mul_sum_abs_sin_add hn (π / 2 - arg a)
  have hsum' : n / π * (2 - π ^ 2 / n) ≤ ∑ j ∈ Finset.range n,
      |Real.sin (π / 2 - arg a + j * (π / n))| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    calc n * (2 - π ^ 2 / n) ≤ n * (π / n * ∑ j ∈ Finset.range n,
          |Real.sin (π / 2 - arg a + j * (π / n))|) :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
      _ = _ := by field_simp
  simp_rw [hfe, abs_mul, abs_norm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ |Real.sin (π / 2 - arg a + j * (π / n))|) n]
  rcases le_or_gt 0 (n / π * (2 - π ^ 2 / n)) with hr | hr
  · calc n / π * (2 - π ^ 2 / n) * ‖f‖ ≤ n / π * (2 - π ^ 2 / n) * ‖a‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; gcongr
  · exact (mul_nonpos_of_nonpos_of_nonneg hr.le (norm_nonneg f)).trans (by positivity)

section Lattice

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [IsOrderedModule ℝ E]

/-- The lattice inequality behind the upper bound: every unit combination `β.re • x + β.im • y` is
at most `r⁻¹ ∑ j, |ℓⱼ|`, where `ℓⱼ` are the combinations with the coefficients `e^{ijπ/n}` and
`r = (n / π) (2 - π² / n)` is the radius of a disc inside their zonotope. -/
private theorem re_smul_add_im_smul_le_inv_smul_sum_abs {n : ℕ}
    (hr : 0 < n / π * (2 - π ^ 2 / n)) (x y : E) {β : ℂ} (hβ : ‖β‖ ≤ 1) :
    β.re • x + β.im • y ≤ (n / π * (2 - π ^ 2 / n))⁻¹ •
      ∑ j, |(halfCircle n j).re • x + (halfCircle n j).im • y| := by
  set r := n / π * (2 - π ^ 2 / n)
  set ℓ : Fin n → E := fun j ↦ (halfCircle n j).re • x + (halfCircle n j).im • y with hℓ_def
  -- write `r β` as a combination of the `e^{ijπ/n}` with coefficients in `[-1, 1]`
  obtain ⟨c, hc, hce⟩ := exists_sum_smul_eq_of_forall_mul_norm_le_sum_abs (halfCircle n)
    (mul_norm_le_sum_abs_halfCircle n) (v := r • β) (by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hβ)
  have hre : ∑ j, c j * (halfCircle n j).re = r * β.re := by
    simpa using congrArg Complex.re hce
  have him : ∑ j, c j * (halfCircle n j).im = r * β.im := by
    simpa using congrArg Complex.im hce
  have key : r • (β.re • x + β.im • y) = ∑ j, c j • ℓ j := by
    simp only [hℓ_def, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, hre, him]
  have hle : ∑ j, c j • ℓ j ≤ ∑ j, |ℓ j| := Finset.sum_le_sum fun j _ ↦ by
    calc c j • ℓ j ≤ |c j • ℓ j| := le_abs_self _
      _ = |c j| • |ℓ j| := TauCeti.abs_smul _ _
      _ ≤ (1 : ℝ) • |ℓ j| := smul_le_smul_of_nonneg_right (hc j) (abs_nonneg _)
      _ = |ℓ j| := one_smul ℝ _
  calc β.re • x + β.im • y = r⁻¹ • r • (β.re • x + β.im • y) := (inv_smul_smul₀ hr.ne' _).symm
    _ ≤ r⁻¹ • ∑ j, |ℓ j| := by
        rw [key]
        exact smul_le_smul_of_nonneg_left hle (inv_nonneg.2 hr.le)

end Lattice

namespace Complexification

variable [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E]

/-- **The Taylor norm is at most the lattice norm.** If `u` is the lattice `ℓ²` sum of the
coordinates of `z = x + i y`, then `‖z‖ ≤ ‖u‖`: every rotated real part of `z` lies between `-u`
and `u`. -/
theorem norm_le_norm_of_latticePower {z : Complexification E} {u : E}
    (hu : LatticePower 2 ![z.re, z.im] u) : ‖z‖ ≤ ‖u‖ := by
  have hub := (latticePower_two_fin_two_iff.1 hu).1
  refine norm_le_iff.2 fun w ↦ norm_le_norm_of_abs_le_abs ?_
  rw [abs_of_nonneg hu.nonneg]
  -- `Re (w z)` is the combination with coefficient `conj w`, of modulus one
  have hw : ((w : ℂ) • z).re = (conj (w : ℂ)).re • z.re + (conj (w : ℂ)).im • z.im := by
    simp [sub_eq_add_neg]
  have hβ (β : ℂ) (hβ : ‖β‖ = 1) : β.re • z.re + β.im • z.im ≤ u :=
    hub ⟨β, by simp [hβ], rfl⟩
  rw [hw]
  refine abs_le'.2 ⟨hβ _ (by simp), ?_⟩
  have h := hβ (-conj (w : ℂ)) (by simp)
  rwa [Complex.neg_re, Complex.neg_im, neg_smul, neg_smul, ← neg_add] at h

variable [IsOrderedModule ℝ E]

/-- The quantitative form of the upper bound: for `n > π² / 2`, averaging the moduli of the real
parts of `z` rotated to the angles `jπ / n` gives `‖u‖ ≤ π / (2 - π² / n) ‖z‖`. -/
private theorem norm_le_mul_norm_of_latticePower_of_lt {z : Complexification E} {u : E}
    (hu : LatticePower 2 ![z.re, z.im] u) {n : ℕ} (hn : π ^ 2 / 2 < n) :
    ‖u‖ ≤ π / (2 - π ^ 2 / n) * ‖z‖ := by
  have hn' : (0 : ℝ) < n := (by positivity : (0 : ℝ) < π ^ 2 / 2).trans hn
  have hd : 0 < 2 - π ^ 2 / n := by
    rw [sub_pos, div_lt_iff₀ hn']
    linarith
  set r := n / π * (2 - π ^ 2 / n) with hr_def
  have hr : 0 < r := by positivity
  -- the real parts of `z` rotated to the angles `jπ / n`
  set ℓ : Fin n → E := fun j ↦ (halfCircle n j).re • z.re + (halfCircle n j).im • z.im with hℓ_def
  have hℓ (j : Fin n) : ‖ℓ j‖ ≤ ‖z‖ := by
    have : ℓ j = (conj (halfCircle n j) • z).re := by simp [hℓ_def, sub_eq_add_neg]
    rw [this]
    refine (norm_smul_re_le _ z).trans_eq ?_
    rw [Complex.norm_conj, halfCircle, Complex.norm_exp_ofReal_mul_I, one_mul]
  set V := r⁻¹ • ∑ j, |ℓ j| with hV_def
  have hV0 : 0 ≤ V := smul_nonneg (inv_nonneg.2 hr.le) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  -- every unit combination of the coordinates is below `V`
  have huV : u ≤ V := (latticePower_two_fin_two_iff.1 hu).2 <| by
    rintro _ ⟨β, hβ, rfl⟩
    exact re_smul_add_im_smul_le_inv_smul_sum_abs hr z.re z.im (mem_closedBall_zero_iff.1 hβ)
  calc ‖u‖ ≤ ‖V‖ := norm_le_norm_of_abs_le_abs (by
        rwa [abs_of_nonneg hu.nonneg, abs_of_nonneg hV0])
    _ ≤ r⁻¹ * ∑ j, ‖ℓ j‖ := by
        rw [hV_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        gcongr
        exact (norm_sum_le _ _).trans_eq (by simp only [norm_abs_eq_norm])
    _ ≤ r⁻¹ * (n * ‖z‖) := by
        gcongr
        simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hℓ j
    _ = π / (2 - π ^ 2 / n) * ‖z‖ := by
        rw [hr_def]
        field_simp

/-- **The lattice norm is at most `π / 2` times the Taylor norm.** If `u` is the lattice `ℓ²` sum
of the coordinates of `z = x + i y`, then `‖u‖ ≤ (π / 2) ‖z‖`. -/
theorem norm_le_pi_div_two_mul_norm_of_latticePower {z : Complexification E} {u : E}
    (hu : LatticePower 2 ![z.re, z.im] u) : ‖u‖ ≤ π / 2 * ‖z‖ := by
  have hlim : Tendsto (fun n : ℕ ↦ π / (2 - π ^ 2 / n) * ‖z‖) atTop (𝓝 (π / 2 * ‖z‖)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (π ^ 2)).const_sub 2
    rw [sub_zero] at h
    exact ((tendsto_const_nhds.div h two_ne_zero).mul_const ‖z‖)
  exact ge_of_tendsto hlim ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (π ^ 2 / 2)).mono
    fun n hn ↦ norm_le_mul_norm_of_latticePower_of_lt hu hn)

end Complexification

end TauCeti
