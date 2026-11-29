/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.ShortVectorSpan
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Poisson.Lattice

/-!
# The lattice Gaussian characteristic function

The real characteristic function of the unit-scale lattice Gaussian is a normalized Gaussian
sum on a translate of the reciprocal lattice. For a direction perpendicular to short vectors,
its deficit from one is controlled by the unshifted tail. In a direction perpendicular to
short reciprocal vectors, the translated reciprocal sum is instead bounded by a Gaussian
factor plus a shifted tail. These are the two estimates used in Euclidean transference.

The comparison follows W. Banaszczyk, *New bounds in some transference theorems in the
geometry of numbers*, Math. Ann. 296 (1993), equation (1.2) and the proof of Theorem 2.1.
-/

public section

open scoped FourierTransform Real RealInnerProductSpace

open ZLattice

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real characteristic function of the Gaussian on `L`, with phase `2π⟪x,u⟫` and weights
`exp(-π‖x‖²)` normalized to total mass one for a discrete lattice in finite dimension. -/
noncomputable def gaussianCharacteristic (L : Submodule ℤ E) (u : E) : ℝ :=
  (∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) * Real.cos (2 * π * ⟪(x : E), u⟫)) /
    ∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2)

/-- The characteristic function as a normalized cosine sum. -/
theorem gaussianCharacteristic_def (L : Submodule ℤ E) (u : E) :
    L.gaussianCharacteristic u =
      (∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) * Real.cos (2 * π * ⟪(x : E), u⟫)) /
        ∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) := (rfl)

/-- Translation in a reciprocal-lattice direction leaves every cosine phase unchanged. -/
theorem gaussianCharacteristic_add_of_mem_dual (L : Submodule ℤ E) (u : E) {v : E}
    (hv : v ∈ dual L) : L.gaussianCharacteristic (u + v) = L.gaussianCharacteristic u := by
  rw [gaussianCharacteristic_def, gaussianCharacteristic_def]
  congr 1
  refine tsum_congr fun x ↦ ?_
  obtain ⟨m, hm⟩ := mem_dual.mp hv x x.property
  rw [inner_add_right, real_inner_comm v (x : E), hm, mul_add, mul_comm (2 * π) (m : ℝ),
    Real.cos_add_int_mul_two_pi]

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]

/-- The normalized Gaussian cosine sum takes the value one at zero. -/
@[simp] theorem gaussianCharacteristic_zero : L.gaussianCharacteristic 0 = 1 := by
  have hs := summable_exp_neg_mul_norm_add_sq L Real.pi_pos 0
  have hpos : 0 < ∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) := by
    simpa only [zero_add] using hs.tsum_pos (fun _ ↦ Real.exp_nonneg _) (0 : L) (Real.exp_pos _)
  rw [gaussianCharacteristic_def]
  simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one]
  exact div_self hpos.ne'

/-- Poisson summation expresses the normalized cosine sum as the ratio of shifted and unshifted
Gaussian masses on the reciprocal lattice. -/
theorem gaussianCharacteristic_eq_tsum_dual_div [IsZLattice ℝ L] (u : E) :
    L.gaussianCharacteristic u =
      (∑' x : dual L, Real.exp (-π * ‖u + (x : E)‖ ^ 2)) /
        ∑' x : dual L, Real.exp (-π * ‖(x : E)‖ ^ 2) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hπ : 0 < (π : ℂ).re := Real.pi_pos
  let g : SchwartzMap E ℂ := SchwartzMap.gaussian hπ
  have hg : (g : E → ℂ) = fun x ↦ (Real.exp (-π * ‖x‖ ^ 2) : ℂ) := by
    simpa only [neg_mul] using SchwartzMap.coe_gaussian_ofReal (V := E) hπ
  have hF (x : E) : 𝓕 (g : E → ℂ) x = (Real.exp (-π * ‖x‖ ^ 2) : ℂ) := by
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold g
    rw [SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hπ, div_self hp,
      Complex.one_cpow, one_mul, Complex.ofReal_exp]
    push_cast
    congr 1
    field_simp
  have hp (v : E) :
      (∑' x : dual L, Real.exp (-π * ‖v + (x : E)‖ ^ 2)) =
        (covolume (dual L))⁻¹ *
          ∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) * Real.cos (2 * π * ⟪(x : E), v⟫) := by
    -- Apply Poisson to the reciprocal lattice, then take the real part of each phase.
    have h := congrArg Complex.re (g.tsum_eq_tsum_dual_fourier (dual L) v)
    have hleft : Summable fun x : dual L ↦ g (v + (x : E)) :=
      summable_poisson_left (dual L) g v
    have hright := summable_poisson_right (dual L) g v
    simp only [Complex.re_tsum hleft, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_tsum hright] at h
    simp only [hF, Complex.re_ofReal_mul] at h
    simp only [hg, Complex.ofReal_re] at h
    rw [dual_dual] at h
    refine h.trans (congrArg _ (tsum_congr fun x ↦ ?_))
    rw [real_inner_comm (x : E) v, ← Complex.exp_ofReal_mul_I_re]
    push_cast
    ring_nf
  rw [gaussianCharacteristic_def, hp u]
  have h₀ := hp (0 : E)
  simp only [zero_add, inner_zero_right, mul_zero, Real.cos_zero, mul_one] at h₀
  rw [h₀, mul_div_mul_left _ _ (inv_ne_zero (covolume_pos (dual L) MeasureTheory.volume).ne')]

/-- In a direction perpendicular to the vectors of norm less than `r`, the characteristic
function loses at most twice the fraction of the Gaussian mass at norms at least `r`. -/
theorem one_sub_gaussianCharacteristic_le_of_mem_orthogonal_shortVectorSpan {u : E} {r : ℝ}
    (hu : u ∈ (shortVectorSpan L r)ᗮ) :
    1 - L.gaussianCharacteristic u ≤
      2 * (∑' x : {x : L // r ≤ ‖(x : E)‖}, Real.exp (-π * ‖(x.val : E)‖ ^ 2)) /
        ∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) := by
  let w (x : L) := Real.exp (-π * ‖(x : E)‖ ^ 2)
  let phase (x : L) := Real.cos (2 * π * ⟪(x : E), u⟫)
  have hw : Summable w := by
    simpa only [w, zero_add] using summable_exp_neg_mul_norm_add_sq L Real.pi_pos 0
  have hwpos (x : L) : 0 < w x := Real.exp_pos _
  have hpos := hw.tsum_pos (fun x ↦ (hwpos x).le) 0 (hwpos 0)
  have hphase : Summable (fun x ↦ w x * phase x) :=
    hw.of_norm_bounded fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hwpos x).le]
      exact mul_le_of_le_one_right (hwpos x).le (Real.abs_cos_le_one _)
  let A : Set L := {x | r ≤ ‖(x : E)‖}
  have htail := hw.indicator A
  have heq : (∑' x : {x : L // r ≤ ‖(x : E)‖}, w x.val) = ∑' x, A.indicator w x :=
    tsum_subtype A w
  rw [gaussianCharacteristic_def, ← div_self hpos.ne', ← sub_div]
  simp only [w] at heq
  rw [heq]
  refine (div_le_div_iff_of_pos_right hpos).mpr ?_
  rw [← hw.tsum_sub hphase, ← tsum_mul_left]
  refine (hw.sub hphase).tsum_le_tsum (fun x ↦ ?_) (htail.mul_left 2)
  by_cases hx : r ≤ ‖(x : E)‖
  · rw [Set.indicator_of_mem (s := A) hx]
    have hcos : 0 ≤ 1 + phase x := by
      linarith [Real.neg_one_le_cos (2 * π * ⟪(x : E), u⟫)]
    nlinarith [mul_nonneg (hwpos x).le hcos]
  · have hinner := mem_orthogonal_shortVectorSpan_iff.mp hu x x.property (lt_of_not_ge hx)
    simp [A, hx, phase, hinner]

/-- If `u` is perpendicular to reciprocal vectors of norm less than `s`, their translated
Gaussian weights have a common factor `exp(-π‖u‖²)`. All other translated vectors have norm
at least `R` provided `R + ‖u‖ ≤ s`, so their contribution is bounded by the shifted tail. -/
theorem gaussianCharacteristic_le_of_mem_orthogonal_shortVectorSpan_dual [IsZLattice ℝ L]
    {u : E} {s R : ℝ} (hu : u ∈ (shortVectorSpan (dual L) s)ᗮ) (hR : R + ‖u‖ ≤ s) :
    L.gaussianCharacteristic u ≤ Real.exp (-π * ‖u‖ ^ 2) +
      (∑' x : {x : dual L // R ≤ ‖u + (x : E)‖}, Real.exp (-π * ‖u + (x.val : E)‖ ^ 2)) /
        ∑' x : dual L, Real.exp (-π * ‖(x : E)‖ ^ 2) := by
  let w (x : dual L) := Real.exp (-π * ‖(x : E)‖ ^ 2)
  let w' (x : dual L) := Real.exp (-π * ‖u + (x : E)‖ ^ 2)
  let c := Real.exp (-π * ‖u‖ ^ 2)
  let A : Set (dual L) := {x | R ≤ ‖u + (x : E)‖}
  have hw : Summable w := by
    simpa only [w, zero_add] using summable_exp_neg_mul_norm_add_sq (dual L) Real.pi_pos 0
  have hw' : Summable w' := summable_exp_neg_mul_norm_add_sq (dual L) Real.pi_pos u
  have hwpos (x : dual L) : 0 < w x := Real.exp_pos _
  have hpos := hw.tsum_pos (fun x ↦ (hwpos x).le) 0 (hwpos 0)
  have htail := hw'.indicator A
  have hbound (x : dual L) : w' x ≤ c * w x + A.indicator w' x := by
    by_cases hx : ‖(x : E)‖ < s
    · have hinner := mem_orthogonal_shortVectorSpan_iff.mp hu x x.property hx
      have hnorm : ‖u + (x : E)‖ ^ 2 = ‖u‖ ^ 2 + ‖(x : E)‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_comm (x : E) u, hinner]
        ring
      have hterm : w' x = c * w x := by
        simp only [w', w, c, hnorm, ← Real.exp_add, mul_add]
      rw [hterm]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (s := A) (f := w')
        (fun _ _ ↦ (Real.exp_pos _).le) x)
    · have htri : ‖(x : E)‖ ≤ ‖u + (x : E)‖ + ‖u‖ := by
        simpa only [add_sub_cancel_left] using
          (norm_sub_le (u + (x : E)) u)
      have hx' : R ≤ ‖u + (x : E)‖ := by linarith [le_of_not_gt hx]
      rw [Set.indicator_of_mem (s := A) hx']
      exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (hwpos x).le)
  have heq : (∑' x : {x : dual L // R ≤ ‖u + (x : E)‖}, w' x.val) = ∑' x, A.indicator w' x :=
    tsum_subtype A w'
  simp only [w'] at heq
  rw [gaussianCharacteristic_eq_tsum_dual_div, heq]
  refine (div_le_iff₀ hpos).mpr ?_
  have hsum := hw'.tsum_le_tsum hbound ((hw.mul_left c).add htail)
  rw [(hw.mul_left c).tsum_add htail, tsum_mul_left] at hsum
  rw [add_mul, div_mul_cancel₀ _ hpos.ne']
  exact hsum

end Submodule
