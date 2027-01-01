/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MvPolynomial.Homogeneous.Dilation
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Line.Derivation
import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields

/-!
# Evaluating a polynomial gradient

`MvPolynomial.evalGradient` evaluates the formal partial derivatives in Euclidean
coordinates. For real and complex coefficients in finitely many variables this gives the
Euclidean norm on gradients. The coordinate equations work over any commutative semiring.

* `MvPolynomial.IsHomogeneous.eval_eq_zero_of_evalGradient_eq_zero` applies Euler's
  identity at a critical point.
* `MvPolynomial.tendsto_pow_inv_smul_evalGradient_smul` computes the rescaled gradient limit
  from the degree-`d + 1` component for polynomials of degree at most `d + 1`.
-/

public section

open Filter Topology Bornology

namespace MvPolynomial

variable {ι : Type*}

section

variable {R : Type*} [CommSemiring R] {f : MvPolynomial ι R}

/-- The formal gradient evaluated at a point, with the Euclidean norm. Over the complex
numbers its entries are the complex partial derivatives, without conjugation. -/
noncomputable def evalGradient (f : MvPolynomial ι R) (z : ι → R) : EuclideanSpace R ι :=
  WithLp.toLp 2 fun i ↦ eval z (TauCeti.polyGradient f i)

@[simp]
theorem evalGradient_apply (f : MvPolynomial ι R) (z : ι → R) (i : ι) :
    f.evalGradient z i = eval z (pderiv i f) := by
  simp [evalGradient]

@[fun_prop]
theorem continuous_evalGradient [TopologicalSpace R] [IsTopologicalSemiring R]
    (f : MvPolynomial ι R) : Continuous f.evalGradient :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_eval (TauCeti.polyGradient f i))

/-- The gradient of an affine polynomial is constant. -/
theorem evalGradient_eq_of_totalDegree_le_one (hf : f.totalDegree ≤ 1) (x y : ι → R) :
    f.evalGradient x = f.evalGradient y := by
  refine PiLp.ext fun i ↦ ?_
  have hi : (pderiv i f).totalDegree = 0 := by
    have := totalDegree_pderiv_le i f
    omega
  rw [evalGradient_apply, evalGradient_apply, totalDegree_eq_zero_iff_eq_C.mp hi, eval_C, eval_C]

end

section

variable {R : Type*} [CommRing R] {f : MvPolynomial ι R}

@[simp]
theorem evalGradient_sub_C (f : MvPolynomial ι R) (a : R) :
    (f - C a).evalGradient = f.evalGradient := by
  ext z i
  simp

/-- A point is critical precisely when every partial derivative vanishes there. -/
theorem evalGradient_eq_zero_iff (f : MvPolynomial ι R) (z : ι → R) :
    f.evalGradient z = 0 ↔ ∀ i, eval z (pderiv i f) = 0 := by
  simp only [PiLp.ext_iff, WithLp.ofLp_zero, Pi.zero_apply, evalGradient_apply]

/-- The constant gradient of a degree-one polynomial is everywhere nonzero. -/
theorem evalGradient_ne_zero_of_totalDegree_eq_one (hf : f.totalDegree = 1) (z : ι → R) :
    f.evalGradient z ≠ 0 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨i, hi⟩ := (homogeneousComponent_isHomogeneous 1 f).exists_coeff_single_ne_zero
    (hf ▸ homogeneousComponent_totalDegree_ne_zero f hf0)
  simp only [coeff_homogeneousComponent, Finsupp.degree_single, ↓reduceIte] at hi
  rw [evalGradient_eq_of_totalDegree_le_one hf.le z 0, Ne, evalGradient_eq_zero_iff]
  intro h
  apply hi
  simpa [eval_zero, constantCoeff_eq, coeff_pderiv] using h i

/-- Over an additively torsion-free ring (`HasUniqueDiv R`), every critical point of a
homogeneous polynomial of positive degree lies on its zero fibre. -/
theorem IsHomogeneous.eval_eq_zero_of_evalGradient_eq_zero [HasUniqueDiv R] {d : ℕ}
    (hf : f.IsHomogeneous d) (hd : 0 < d) {z : ι → R} (hz : f.evalGradient z = 0) :
    eval z f = 0 := by
  have he := hf.eval_lineDerivation_self z
  rw [lineDerivation_apply_of_vars_subset z (Finset.Subset.refl f.vars)] at he
  apply nsmul_right_injective hd.ne'
  simpa [map_sum, (evalGradient_eq_zero_iff f z).mp hz, smul_eval, nsmul_eq_mul] using he.symm

end

variable {𝕜 : Type*} [NormedField 𝕜] {f : MvPolynomial ι 𝕜}

/-- Under dilation with varying direction, the rescaled gradient tends to the gradient of
the degree-`d + 1` component at the limiting direction. This limit is zero for lower degrees. -/
theorem tendsto_pow_inv_smul_evalGradient_smul {d : ℕ} (hd : f.totalDegree ≤ d + 1)
    {α : Type*} {l : Filter α} {r : α → 𝕜} {u : α → ι → 𝕜} {b : ι → 𝕜}
    (hr : Tendsto r l (cobounded 𝕜)) (hu : Tendsto u l (𝓝 b)) :
    Tendsto (fun x ↦ (r x ^ d)⁻¹ • f.evalGradient (r x • u x)) l
      (𝓝 ((homogeneousComponent (d + 1) f).evalGradient b)) := by
  apply (PiLp.homeomorph 2 (fun _ : ι ↦ 𝕜)).isInducing.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hi : (pderiv i f).totalDegree ≤ d :=
    (totalDegree_pderiv_le i f).trans (Nat.sub_le_iff_le_add.mpr hd)
  -- The homeomorphism forgets the norm tag, so scalar multiplication acts coordinatewise.
  simpa [Function.comp_def, PiLp.homeomorph, div_eq_inv_mul, homogeneousComponent_pderiv] using
    tendsto_eval_add_smul_div_pow hi hr (tendsto_const_nhds (x := (0 : ι → 𝕜))) hu

end MvPolynomial
