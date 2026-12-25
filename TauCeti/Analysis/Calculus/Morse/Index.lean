/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.LinearAlgebra.Matrix.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Analysis.Calculus.FDeriv.QuadraticMap
import TauCeti.Analysis.Matrix.Hermitian.Signature.Continuity
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The Morse index

This file defines the Hessian quadratic form of a real-valued function on a real normed space and,
in finite dimensions, its **Morse index**: the negative index of inertia of the Hessian.  Thus the
index is the maximal dimension of a subspace on which the Hessian is negative-definite.

The Hessian quadratic form used here is

`v ↦ fderiv ℝ (fderiv ℝ f) x v v`.

Some statements of the Morse lemma put a factor `2⁻¹` in front of this form.  That positive factor
does not change its negative index, by
`QuadraticForm.sigNeg_smul_of_pos`.  In particular the convention agrees with the normal
form in `TauCeti.Analysis.Calculus.Morse.NormalForm`.

The definition is made at every point, not only at a critical point, since the index of the Hessian
is meaningful there and this keeps regularity and criticality hypotheses on the results that use
them. It follows Mathlib's total `sigNeg`, whose value is defined to be zero outside finite
dimensions; most results below that interpret the value as a Morse-theoretic index assume finite
dimension. At a nondegenerate critical point the Hessian quadratic form is nondegenerate, so its
positive and negative indices add to the dimension. Consequently index zero is equivalent to a
positive-definite Hessian. In finite dimensions, full index is equivalent to a negative-definite
Hessian at every point, with no nondegeneracy hypothesis. A nonnegative, in particular
positive-definite, Hessian forces index zero at every point, in any dimension (by convention in
infinite dimensions).

The index depends only on the germ of the function and is invariant under a twice continuously
differentiable change of coordinates with invertible derivative.  Finally, Sylvester's law of
inertia puts the Hessian into a diagonal normal form with weights `±1`; the number of negative
weights is exactly the Morse index.  This is the integer grading of critical points used by the
Morse complex.

## Main declarations

* `TauCeti.hessianQuadraticForm`: the quadratic form defined by the Hessian at a point.
* `TauCeti.morseIndex`: the negative index of inertia of the Hessian quadratic form.
* `TauCeti.morseIndex_comp`, `TauCeti.morseIndex_comp_of_surjective`: invariance under a change of
  coordinates, and more generally under precomposition with a submersion at a critical point.
* `TauCeti.hessianQuadraticForm_sum_mul_of_eq_zero`: the Hessian of `Σ i, u i * v i` at a common
  zero of the `u i` and `v i` is `w ↦ 2 Σ i, du_i(w) dv_i(w)`.
* `TauCeti.finrank_add_morseIndex_le`: a subspace on which the Hessian is positive semidefinite has
  dimension at most the dimension of the space minus the Morse index.
* `TauCeti.hessianQuadraticForm_eq_prod_slice_right`, `TauCeti.morseIndex_slice_right`: along a
  critical zero section of a function on a product, the Hessian is the vertical Hessian and the
  Morse index is the index of the restriction to the fibre.
* `TauCeti.eventually_morseIndex_le`: the Morse index of a `C²` function is lower
  semicontinuous, also at degenerate and noncritical points.
* `TauCeti.span_range_hessianQuadraticForm_comp_left`, `TauCeti.span_range_hessianQuadraticForm_pi`,
  `TauCeti.span_range_hessianQuadraticForm_prod`, `TauCeti.range_hessianQuadraticForm_comp`: the
  space spanned by the Hessians of the functions `ℓ ∘ φ`, for `ℓ` a continuous linear functional,
  computed from a spanning family of functionals, from the components of `φ`, and after composing
  `φ` at a critical point with a map whose differential is injective.
* `TauCeti.hessianQuadraticForm_quadraticForm`: the Hessian of a quadratic form `Q` is `2 Q` at
  every point.
* `TauCeti.span_range_hessianQuadraticForm_comp_quadraticForm`,
  `TauCeti.span_range_hessianQuadraticForm_prod_quadraticForm`: the Hessians of the functions
  `ℓ ∘ Q` span the line of a quadratic form `Q`, and those of the functions `ℓ ∘ (Q₀, Q₁)` span
  the plane of `Q₀` and `Q₁`.
* `TauCeti.IsNondegenerateCriticalPoint.hessianQuadraticForm_nondegenerate`: the Hessian
  quadratic form at a nondegenerate critical point is nondegenerate.
* `TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate`: in finite
  dimensions, the converse.
* `TauCeti.IsNondegenerateCriticalPoint.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero`:
  index zero characterizes a positive-definite Hessian at a nondegenerate critical point.
* `TauCeti.morseIndex_eq_zero_of_nonneg`: a nonnegative Hessian forces index zero.
* `TauCeti.morseIndex_eq_zero_of_posDef`: a positive-definite Hessian forces index zero.
* `TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank`: in finite dimensions, full
  index characterizes a negative-definite Hessian at every point.
* `TauCeti.isHermitian_toMatrix_toBilinForm_fderiv_fderiv`,
  `TauCeti.IsNondegenerateCriticalPoint.isUnit_det_toMatrix_toBilinForm_fderiv_fderiv` and
  `TauCeti.IsNondegenerateCriticalPoint.signature_toMatrix_toBilinForm_fderiv_fderiv`: in any
  basis, the Hessian matrix is symmetric, and at a nondegenerate critical point it is invertible
  with signature `dim E - 2 ind_x(f)`.
* `TauCeti.IsNondegenerateCriticalPoint.exists_hessianQuadraticForm_equivalent_weightedSumSquares`:
  the Hessian has a diagonal `±1` normal form.
* `TauCeti.exists_continuousLinearEquiv_inv_two_mul_fderiv_fderiv_eq_sum`: an invertible Hessian
  is, in Euclidean coordinates, twice the signed sum of squares of the Morse index, with the
  negative squares first.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1.
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §2.
-/

public section

open Filter Function Module Set Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → ℝ} {x : E}

/-- The **Hessian quadratic form** of `f` at `x`, sending `v` to the second derivative of `f` at
`x` evaluated twice on `v`.  The definition uses Mathlib's totalized Fréchet derivative, so no
regularity hypothesis is needed to form it. -/
noncomputable def hessianQuadraticForm (f : E → ℝ) (x : E) : QuadraticForm ℝ E :=
  (fderiv ℝ (fderiv ℝ f) x).toBilinForm.toQuadraticMap

/-- The Hessian quadratic form evaluates the second derivative twice on the same vector. -/
@[simp]
theorem hessianQuadraticForm_apply (f : E → ℝ) (x v : E) :
    hessianQuadraticForm f x v = fderiv ℝ (fderiv ℝ f) x v v := by
  simp only [hessianQuadraticForm, LinearMap.BilinMap.toQuadraticMap_apply,
    ContinuousLinearMap.toBilinForm_apply]

/-- The Hessian quadratic form is the quadratic form of the second derivative. -/
theorem hessianQuadraticForm_def (f : E → ℝ) (x : E) :
    hessianQuadraticForm f x = (fderiv ℝ (fderiv ℝ f) x).toBilinForm.toQuadraticMap :=
  (rfl)

/-- For a twice continuously differentiable function, the bilinear form associated to its
Hessian quadratic form is its second derivative. -/
@[simp]
theorem associated_hessianQuadraticForm (hf : ContDiffAt ℝ 2 f x) :
    QuadraticMap.associated (R := ℝ) (hessianQuadraticForm f x) =
      (fderiv ℝ (fderiv ℝ f) x).toBilinForm := by
  let B := (fderiv ℝ (fderiv ℝ f) x).toBilinForm
  have hsymm : B.IsSymm := ⟨hf.isSymmSndFDerivAt (by norm_num)⟩
  simpa only [hessianQuadraticForm, B] using
    QuadraticMap.associated_left_inverse (S := ℝ) hsymm.eq

/-- The Hessian quadratic form depends only on the germ of the function at the point. -/
theorem hessianQuadraticForm_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    hessianQuadraticForm f x = hessianQuadraticForm g x := by
  rw [hessianQuadraticForm, hessianQuadraticForm, hfg.fderiv.fderiv_eq]

/-- The Hessian quadratic form is additive on functions which are `C²` at the point. -/
theorem hessianQuadraticForm_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessianQuadraticForm (f + g) x = hessianQuadraticForm f x + hessianQuadraticForm g x := by
  ext v
  simpa [iteratedFDeriv_two_apply] using
    congr($(iteratedFDeriv_add_apply (i := 2) hf hg) ![v, v])

/-- Adding a constant to a function does not change its Hessian quadratic form. -/
@[simp]
theorem hessianQuadraticForm_const_add (c : ℝ) (f : E → ℝ) (x : E) :
    hessianQuadraticForm (fun y ↦ c + f y) x = hessianQuadraticForm f x := by
  rw [hessianQuadraticForm, hessianQuadraticForm,
    funext fun y ↦ (fderiv_const_add c : fderiv ℝ (fun z ↦ c + f z) y = _)]

/-- Adding a constant to a function does not change its Hessian quadratic form. -/
@[simp]
theorem hessianQuadraticForm_add_const (f : E → ℝ) (c : ℝ) (x : E) :
    hessianQuadraticForm (fun y ↦ f y + c) x = hessianQuadraticForm f x := by
  rw [hessianQuadraticForm, hessianQuadraticForm,
    funext fun y ↦ (fderiv_add_const c : fderiv ℝ (fun z ↦ f z + c) y = _)]

/-- Negating a function negates its Hessian quadratic form. -/
@[simp]
theorem hessianQuadraticForm_neg (f : E → ℝ) (x : E) :
    hessianQuadraticForm (-f) x = -hessianQuadraticForm f x := by
  ext v
  have hfd : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  simp only [hessianQuadraticForm_apply, neg_apply]
  rw [hfd, fderiv_neg]
  rfl

/-- Scaling a function by a real constant scales its Hessian quadratic form. -/
@[simp]
theorem hessianQuadraticForm_smul (a : ℝ) (f : E → ℝ) (x : E) :
    hessianQuadraticForm (a • f) x = a • hessianQuadraticForm f x := by
  ext v
  simp [fderiv_fderiv_const_smul]

/-- **The Hessian of a sum of products at a common zero.** If the functions `u i` and `v i` are
`C²` at `x` and vanish there, the Hessian of `Σ i, u i * v i` at `x` is
`w ↦ 2 Σ i, du_i(w) dv_i(w)`. -/
theorem hessianQuadraticForm_sum_mul_of_eq_zero {ι : Type*} {s : Finset ι} {u v : ι → E → ℝ}
    (hu : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) x) (hv : ∀ i ∈ s, ContDiffAt ℝ 2 (v i) x)
    (hu0 : ∀ i ∈ s, u i x = 0) (hv0 : ∀ i ∈ s, v i x = 0) (w : E) :
    hessianQuadraticForm (fun y ↦ ∑ i ∈ s, u i y * v i y) x w =
      2 * ∑ i ∈ s, fderiv ℝ (u i) x w * fderiv ℝ (v i) x w := by
  have hfun : (fun y ↦ ∑ i ∈ s, u i y * v i y) = ∑ i ∈ s, (u i * v i) := by
    funext y
    simp
  rw [hessianQuadraticForm_apply, hfun,
    fderiv_fderiv_sum (u := fun i ↦ u i * v i) fun i hi ↦ (hu i hi).mul (hv i hi),
    Finset.mul_sum]
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [fderiv_fderiv_mul_apply (hu i hi) (hv i hi), hu0 i hi, hv0 i hi]
  ring

/-- **The Hessian of a sum of products of centred components.** For a map `m` from `E` into the
continuous dual of `F`, `C²` at `x`, the Hessian at `x` of
`y ↦ Σ i, (m y - m x)(X i) (m y - m x)(Y i)` is `w ↦ 2 Σ i, dm_x(w)(X i) dm_x(w)(Y i)`. -/
theorem hessianQuadraticForm_sum_mul_apply_sub {ι : Type*} [Fintype ι] {m : E → StrongDual ℝ F}
    (hm : ContDiffAt ℝ 2 m x) (X Y : ι → F) (w : E) :
    hessianQuadraticForm (fun y ↦ ∑ i, (m y (X i) - m x (X i)) * (m y (Y i) - m x (Y i))) x w =
      2 * ∑ i, fderiv ℝ m x w (X i) * fderiv ℝ m x w (Y i) := by
  have hderiv (A : F) : HasFDerivAt (fun y ↦ m y A - m x A)
      ((ContinuousLinearMap.apply ℝ ℝ A).comp (fderiv ℝ m x)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ A).hasFDerivAt.comp _
      (hm.differentiableAt (by simp)).hasFDerivAt).sub_const _
  have hC (A : F) : ContDiffAt ℝ 2 (fun y ↦ m y A - m x A) x :=
    (hm.clm_apply contDiffAt_const).sub contDiffAt_const
  rw [hessianQuadraticForm_sum_mul_of_eq_zero (s := Finset.univ) (fun i _ ↦ hC (X i))
    (fun i _ ↦ hC (Y i)) (fun i _ ↦ sub_self _) (fun i _ ↦ sub_self _)]
  simp only [(hderiv _).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

/-- At a critical point the Hessian quadratic form pulls back along the derivative of a `C²`
change of variables. -/
theorem hessianQuadraticForm_comp {φ : F → E} {b : F} (hf : ContDiffAt ℝ 2 f (φ b))
    (hφ : ContDiffAt ℝ 2 φ b) (hcrit : fderiv ℝ f (φ b) = 0) :
    hessianQuadraticForm (f ∘ φ) b =
      (hessianQuadraticForm f (φ b)).comp (fderiv ℝ φ b).toLinearMap := by
  ext v
  simp only [hessianQuadraticForm_apply, QuadraticMap.comp_apply]
  rw [fderiv_fderiv_comp_apply_of_fderiv_eq_zero hf hφ hcrit]
  simp only [ContinuousLinearMap.coe_coe]

/-- The Hessian quadratic form pulls back along a continuous linear map. -/
theorem _root_.ContinuousLinearMap.hessianQuadraticForm_comp (L : F →L[ℝ] E) {b : F}
    (hf : ContDiffAt ℝ 2 f (L b)) :
    hessianQuadraticForm (f ∘ L) b = (hessianQuadraticForm f (L b)).comp L.toLinearMap := by
  ext v
  simp only [hessianQuadraticForm_apply, QuadraticMap.comp_apply]
  have hf1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (L b)) (L b) :=
    ContDiffAt.hasFDerivAt_fderiv hf le_rfl
  have hA : HasFDerivAt (fun y ↦ fderiv ℝ f (L y))
      ((fderiv ℝ (fderiv ℝ f) (L b)).comp L) b := hf1.comp b L.hasFDerivAt
  have hL : HasFDerivAt (fun _ : F ↦ L) 0 b := hasFDerivAt_const (𝕜 := ℝ) L b
  have hev : ∀ᶠ y in 𝓝 b, fderiv ℝ (f ∘ L) y = (fderiv ℝ f (L y)).comp L := by
    have hdiff : ∀ᶠ y in 𝓝 b, DifferentiableAt ℝ f (L y) :=
      L.continuous.continuousAt.eventually
        (((hf.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
          hy.differentiableAt one_ne_zero)
    filter_upwards [hdiff] with y hy
    simpa only [L.hasFDerivAt.fderiv] using fderiv_comp (x := y) hy L.differentiableAt
  rw [((hA.clm_comp hL).congr_of_eventuallyEq hev).fderiv]
  simp

/-- The Hessian quadratic form pulls back along a continuous linear equivalence, with no
regularity hypothesis: both sides use the totalized derivative. -/
theorem _root_.ContinuousLinearEquiv.hessianQuadraticForm_comp (L : F ≃L[ℝ] E) (f : E → ℝ)
    (b : F) :
    hessianQuadraticForm (f ∘ L) b = (hessianQuadraticForm f (L b)).comp L.toLinearMap := by
  ext v
  simp only [hessianQuadraticForm_apply, QuadraticMap.comp_apply]
  let Φ : (E →L[ℝ] ℝ) ≃L[ℝ] (F →L[ℝ] ℝ) :=
    ContinuousLinearEquiv.arrowCongr L.symm (ContinuousLinearEquiv.refl ℝ ℝ)
  have h1 : fderiv ℝ (f ∘ L) = Φ ∘ (fderiv ℝ f ∘ L) := funext fun y ↦ L.comp_right_fderiv
  rw [h1, Φ.comp_fderiv, L.comp_right_fderiv]
  rfl

/-- The Hessian of `ℓ ∘ φ`, for a continuous linear functional `ℓ`, is `ℓ` applied to the second
derivative of `φ`. -/
theorem _root_.ContinuousLinearMap.hessianQuadraticForm_comp_left_apply (ℓ : F →L[ℝ] ℝ)
    {φ : E → F} (hφ : ContDiffAt ℝ 2 φ x) (v : E) :
    hessianQuadraticForm (ℓ ∘ φ) x v = ℓ (fderiv ℝ (fderiv ℝ φ) x v v) := by
  have hℓ : fderiv ℝ ℓ = fun _ ↦ ℓ := funext fun _ ↦ ℓ.fderiv
  rw [hessianQuadraticForm_apply, fderiv_fderiv_comp_apply ℓ.contDiff.contDiffAt hφ]
  simp [hℓ]

/-- Along the kernel of the differential of a `C²` map `φ` at `x`, the Hessian of `h ∘ φ` only
involves the differential of `h` at `φ x`: on a vector `v` with `Dφ(x) v = 0` it agrees with the
Hessian of `Dh(φ x) ∘ φ`. -/
theorem hessianQuadraticForm_comp_apply_of_fderiv_apply_eq_zero {h : F → ℝ} {φ : E → F}
    (hh : ContDiffAt ℝ 2 h (φ x)) (hφ : ContDiffAt ℝ 2 φ x) {v : E} (hv : fderiv ℝ φ x v = 0) :
    hessianQuadraticForm (h ∘ φ) x v = hessianQuadraticForm (fderiv ℝ h (φ x) ∘ φ) x v := by
  rw [ContinuousLinearMap.hessianQuadraticForm_comp_left_apply _ hφ, hessianQuadraticForm_apply,
    fderiv_fderiv_comp_apply hh hφ, hv]
  simp

/-- Along the kernel of the differential of a `C²` map `φ` at `x`, the Hessian of `ℓ ∘ g ∘ φ`, for
a `C²` map `g` and a continuous linear functional `ℓ`, only involves the differential of `g` at
`φ x`: on a vector `v` with `Dφ(x) v = 0` it agrees with the Hessian of `(ℓ ∘ Dg(φ x)) ∘ φ`. -/
theorem _root_.ContinuousLinearMap.hessianQuadraticForm_comp_comp_apply_of_fderiv_apply_eq_zero
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (ℓ : G →L[ℝ] ℝ) {g : F → G} {φ : E → F}
    (hg : ContDiffAt ℝ 2 g (φ x)) (hφ : ContDiffAt ℝ 2 φ x) {v : E} (hv : fderiv ℝ φ x v = 0) :
    hessianQuadraticForm (ℓ ∘ g ∘ φ) x v =
      hessianQuadraticForm (ℓ.comp (fderiv ℝ g (φ x)) ∘ φ) x v := by
  rw [← Function.comp_assoc, hessianQuadraticForm_comp_apply_of_fderiv_apply_eq_zero
    (ℓ.contDiff.contDiffAt.comp _ hg) hφ hv, fderiv_comp _ ℓ.differentiableAt
    (hg.differentiableAt (by norm_num)), ℓ.fderiv]

/-- At a point `φ x` where `ℓ ∘ g` is critical, for a `C²` map `g` and a continuous linear
functional `ℓ` with `ℓ ∘ Dg(φ x) = 0`, the Hessian of `ℓ ∘ g ∘ φ` at `x` is the Hessian of `ℓ ∘ g`
at `φ x` pulled back along `Dφ(x)`. -/
theorem _root_.ContinuousLinearMap.hessianQuadraticForm_comp_comp_of_comp_fderiv_eq_zero
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (ℓ : G →L[ℝ] ℝ) {g : F → G} {φ : E → F}
    (hg : ContDiffAt ℝ 2 g (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (hℓ : ℓ.comp (fderiv ℝ g (φ x)) = 0) :
    hessianQuadraticForm (ℓ ∘ g ∘ φ) x =
      (hessianQuadraticForm (ℓ ∘ g) (φ x)).comp (fderiv ℝ φ x).toLinearMap := by
  rw [← Function.comp_assoc, hessianQuadraticForm_comp (ℓ.contDiff.contDiffAt.comp _ hg) hφ]
  -- `ℓ ∘ g` is critical at `φ x`, since its differential there is `ℓ ∘ Dg(φ x) = 0`.
  rw [fderiv_comp _ ℓ.differentiableAt (hg.differentiableAt two_ne_zero), ℓ.fderiv, hℓ]

/-- At a critical point `x` of a `C²` map `φ`, the Hessian of `h ∘ φ` only involves the
differential of `h` at `φ x`: it is the Hessian of `Dh(φ x) ∘ φ`. -/
theorem hessianQuadraticForm_comp_eq_fderiv_comp {h : F → ℝ} {φ : E → F}
    (hh : ContDiffAt ℝ 2 h (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (hc : fderiv ℝ φ x = 0) :
    hessianQuadraticForm (h ∘ φ) x = hessianQuadraticForm (fderiv ℝ h (φ x) ∘ φ) x := by
  ext v
  exact hessianQuadraticForm_comp_apply_of_fderiv_apply_eq_zero hh hφ (by simp [hc])

/-- At a `C²` point of `φ`, the Hessians of all the functions `ℓ ∘ φ`, for `ℓ` a continuous linear
functional, span the same space as the Hessians of the `L i ∘ φ`, for any family `L` spanning the
functionals. -/
theorem span_range_hessianQuadraticForm_comp_left {ι : Type*} {φ : E → F}
    (hφ : ContDiffAt ℝ 2 φ x) {L : ι → F →L[ℝ] ℝ} (hL : Submodule.span ℝ (range L) = ⊤) :
    Submodule.span ℝ (range fun ℓ : F →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ φ) x) =
      Submodule.span ℝ (range fun i ↦ hessianQuadraticForm (L i ∘ φ) x) := by
  -- `ℓ ↦ Hess (ℓ ∘ φ)` is linear, so it maps the span of `L` onto its range.
  let Λ : (F →L[ℝ] ℝ) →ₗ[ℝ] QuadraticForm ℝ E :=
    { toFun ℓ := hessianQuadraticForm (ℓ ∘ φ) x
      map_add' ℓ₁ ℓ₂ := by
        ext v
        rw [add_apply]
        simp only [ContinuousLinearMap.hessianQuadraticForm_comp_left_apply _ hφ,
          add_apply]
      map_smul' c ℓ := by
        ext v
        rw [smul_apply]
        simp only [ContinuousLinearMap.hessianQuadraticForm_comp_left_apply _ hφ,
          smul_apply, RingHom.id_apply] }
  have hΛ : ⇑Λ = fun ℓ : F →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ φ) x := by
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hΛ, ← LinearMap.coe_range, Submodule.span_eq, LinearMap.range_eq_map, ← hL,
    Submodule.map_span, ← range_comp, hΛ, Function.comp_def]

/-- For a `C²` map into `ι → ℝ`, the Hessians of the functions `ℓ ∘ φ` span the same space as the
Hessians of the components of `φ`. -/
theorem span_range_hessianQuadraticForm_pi {ι : Type*} [Fintype ι] {φ : E → ι → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) :
    Submodule.span ℝ (range fun ℓ : (ι → ℝ) →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ φ) x) =
      Submodule.span ℝ (range fun i ↦ hessianQuadraticForm (fun y ↦ φ y i) x) := by
  classical
  refine span_range_hessianQuadraticForm_comp_left hφ
    (L := fun i ↦ ContinuousLinearMap.proj i) (eq_top_iff.2 fun ℓ _ ↦ ?_)
  -- Every functional on `ι → ℝ` is a combination of the coordinate projections.
  have hℓ : ℓ = ∑ i, ℓ (fun j ↦ if i = j then 1 else 0) • ContinuousLinearMap.proj i := by
    ext v
    rw [← ℓ.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [hℓ]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- For a `C²` map into `ℝ × ℝ`, the Hessians of the functions `ℓ ∘ φ` span the same space as the
Hessians of the two components of `φ`. -/
theorem span_range_hessianQuadraticForm_prod {φ : E → ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    Submodule.span ℝ (range fun ℓ : ℝ × ℝ →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ φ) x) =
      Submodule.span ℝ (range ![hessianQuadraticForm (fun y ↦ (φ y).1) x,
        hessianQuadraticForm (fun y ↦ (φ y).2) x]) := by
  rw [span_range_hessianQuadraticForm_comp_left hφ
    (L := ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ])
    -- Every functional on `ℝ × ℝ` is a combination of the two coordinate projections.
    (eq_top_iff.2 fun ℓ _ ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨![ℓ (1, 0), ℓ (0, 1)], by ext <;> simp⟩)]
  congr 2
  funext i
  fin_cases i <;> simp [Function.comp_def]

section QuadraticForm

variable [FiniteDimensional ℝ E]

/-- The Hessian of a quadratic form `Q` is `2 Q` at every point, so that `Q` is the quadratic
Taylor term `½ Hess Q(x)` of the function `Q`. -/
@[simp]
theorem hessianQuadraticForm_quadraticForm (Q : QuadraticForm ℝ E) (x : E) :
    hessianQuadraticForm Q x = (2 : ℝ) • Q := by
  ext v
  simp [Q.fderiv_fderiv_apply, QuadraticMap.polar_self, two_mul]

/-- The Hessians of the functions `ℓ ∘ Q`, for `ℓ` a functional on `ℝ`, span the line of the
quadratic form `Q`. -/
theorem span_range_hessianQuadraticForm_comp_quadraticForm (Q : QuadraticForm ℝ E) (x : E) :
    Submodule.span ℝ (range fun ℓ : ℝ →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ Q) x) =
      Submodule.span ℝ (range fun _ : Unit ↦ Q) := by
  -- Every functional on `ℝ` is a multiple of the identity.
  have hL : Submodule.span ℝ (range fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ) = ⊤ := by
    rw [range_const, eq_top_iff]
    exact fun ℓ _ ↦ Submodule.mem_span_singleton.2 ⟨ℓ 1, ContinuousLinearMap.ext_ring (by simp)⟩
  have hQ : (fun _ : Unit ↦ hessianQuadraticForm (ContinuousLinearMap.id ℝ ℝ ∘ Q) x) =
      fun _ ↦ (2 : ℝ) • Q :=
    funext fun _ ↦ hessianQuadraticForm_quadraticForm Q x
  rw [span_range_hessianQuadraticForm_comp_left (by fun_prop) hL, hQ, range_const, range_const]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : ℝ) two_ne_zero) Q

/-- The Hessians of the functions `ℓ ∘ (Q₀, Q₁)`, for `ℓ` a functional on `ℝ × ℝ`, span the plane
of the quadratic forms `Q₀` and `Q₁`. -/
theorem span_range_hessianQuadraticForm_prod_quadraticForm (Q : Fin 2 → QuadraticForm ℝ E)
    (x : E) :
    Submodule.span ℝ
        (range fun ℓ : ℝ × ℝ →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ fun y ↦ (Q 0 y, Q 1 y)) x) =
      Submodule.span ℝ (range Q) := by
  have hQ : ![hessianQuadraticForm (Q 0) x, hessianQuadraticForm (Q 1) x] = (2 : ℝ) • Q := by
    ext i : 1
    fin_cases i <;> simp
  rw [span_range_hessianQuadraticForm_prod (by fun_prop)]
  rw [hQ, Pi.smul_def, range_smul,
    Submodule.span_smul_eq_of_isUnit _ _ (IsUnit.mk0 (2 : ℝ) two_ne_zero)]

end QuadraticForm

/-- At a critical point of `φ`, the Hessians of the functions `ℓ ∘ g ∘ φ` are the Hessians of the
functions `ℓ ∘ φ`, provided the differential of `g` at `φ x` is injective. -/
theorem range_hessianQuadraticForm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {g : F → G} {φ : E → F} (hg : ContDiffAt ℝ 2 g (φ x))
    (hinj : Function.Injective (fderiv ℝ g (φ x))) (hφ : ContDiffAt ℝ 2 φ x)
    (hc : fderiv ℝ φ x = 0) :
    range (fun ℓ : G →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ g ∘ φ) x) =
      range fun ℓ : F →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ φ) x := by
  -- The Hessian of `ℓ ∘ g ∘ φ` is that of `(ℓ ∘ Dg) ∘ φ`, and every functional on `F` is of the
  -- form `ℓ ∘ Dg`.
  have hℓ : ∀ ℓ : G →L[ℝ] ℝ, hessianQuadraticForm (ℓ ∘ g ∘ φ) x =
      hessianQuadraticForm ((ℓ.comp (fderiv ℝ g (φ x))) ∘ φ) x := fun ℓ ↦ by
    ext v
    exact ℓ.hessianQuadraticForm_comp_comp_apply_of_fderiv_apply_eq_zero hg hφ (by simp [hc])
  simp only [hℓ]
  rw [← (ContinuousLinearMap.surjective_compL_flip_of_injective hinj).range_comp
    fun ℓ : F →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ φ) x]
  simp only [Function.comp_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]

/-- The **Morse index** of `f` at `x` is the negative index of inertia of its Hessian quadratic
form.  In finite dimensions it is equivalently the maximal dimension of a subspace on which the
Hessian is negative-definite.  Following Mathlib's `sigNeg`, its value is defined to be zero in
infinite dimensions; most of the Morse-theoretic results below assume finite dimension. -/
noncomputable def morseIndex (f : E → ℝ) (x : E) : ℕ :=
  sigNeg (hessianQuadraticForm f x)

/-- The Morse index is the negative index of inertia of the Hessian quadratic form. -/
theorem morseIndex_def : morseIndex f x = sigNeg (hessianQuadraticForm f x) := by
  simp [morseIndex]

/-- The Morse index depends only on the germ of the function at the point. -/
theorem morseIndex_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    morseIndex f x = morseIndex g x := by
  rw [morseIndex_def, morseIndex_def, hessianQuadraticForm_congr_of_eventuallyEq hfg]

/-- Adding a constant to a function does not change its Morse index. -/
@[simp]
theorem morseIndex_const_add (c : ℝ) (f : E → ℝ) (x : E) :
    morseIndex (fun y ↦ c + f y) x = morseIndex f x := by
  rw [morseIndex_def, morseIndex_def, hessianQuadraticForm_const_add]

/-- Scaling a function by a positive constant does not change its Morse index. -/
theorem morseIndex_smul_of_pos {a : ℝ} (ha : 0 < a) (f : E → ℝ) (x : E) :
    morseIndex (a • f) x = morseIndex f x := by
  rw [morseIndex_def, morseIndex_def, hessianQuadraticForm_smul,
    QuadraticForm.sigNeg_smul_of_pos _ ha]

/-- Scaling a function by a negative constant gives the Morse index of its negation. -/
theorem morseIndex_smul_of_neg {a : ℝ} (ha : a < 0) (f : E → ℝ) (x : E) :
    morseIndex (a • f) x = morseIndex (-f) x := by
  rw [morseIndex_def, morseIndex_def, hessianQuadraticForm_smul, hessianQuadraticForm_neg,
    QuadraticForm.sigNeg_smul_of_neg _ ha, sigNeg_neg]

/-- The Morse index is invariant under precomposition with a `C²` map whose derivative is
surjective, such as a submersion onto the variables of a local model. At a critical point the
Hessian of `f ∘ φ` is that of `f` pulled back along the derivative of `φ`, and pulling a quadratic
form back along a surjective linear map preserves its negative index. -/
theorem morseIndex_comp_of_surjective [FiniteDimensional ℝ F] {φ : F → E} {b : F}
    (hf : ContDiffAt ℝ 2 f (φ b))
    (hφ : ContDiffAt ℝ 2 φ b) (hcrit : fderiv ℝ f (φ b) = 0)
    (hsurj : Surjective (fderiv ℝ φ b)) :
    morseIndex (f ∘ φ) b = morseIndex f (φ b) := by
  rw [morseIndex_def, morseIndex_def, hessianQuadraticForm_comp hf hφ hcrit]
  exact QuadraticForm.sigNeg_comp_of_surjective _ hsurj

/-- The Morse index is invariant under a `C²` change of coordinates with invertible derivative.
Criticality is needed because it removes the first-order term from the second-order chain rule. -/
theorem morseIndex_comp {φ : F → E} {b : F} (hf : ContDiffAt ℝ 2 f (φ b))
    (hφ : ContDiffAt ℝ 2 φ b)
    (hcrit : fderiv ℝ f (φ b) = 0) (hinv : (fderiv ℝ φ b).IsInvertible) :
    morseIndex (f ∘ φ) b = morseIndex f (φ b) := by
  obtain ⟨e, he⟩ := hinv
  rw [morseIndex_def, morseIndex_def, hessianQuadraticForm_comp hf hφ hcrit, ← he]
  exact (QuadraticMap.Equivalent.sigNeg_eq
    ⟨QuadraticMap.isometryEquivOfCompLinearEquiv
      (hessianQuadraticForm f (φ b)) e.toLinearEquiv⟩).symm

/-- **The Hessian along a critical zero section is the vertical Hessian.** If `f` is `C²` at
`(a, 0)` and every point `(b, 0)` with `b` near `a` is critical, then the Hessian quadratic form of
`f` at `(a, 0)` is that of the fibre restriction `v ↦ f (a, v)` at `0`, read on the second
component: the base directions are null for the Hessian and orthogonal to the fibre directions. -/
theorem hessianQuadraticForm_eq_prod_slice_right {f : E × F → ℝ} {a : E}
    (hf : ContDiffAt ℝ 2 f (a, 0)) (hcrit : ∀ᶠ b in 𝓝 a, fderiv ℝ f (b, 0) = 0) :
    hessianQuadraticForm f (a, 0) =
      (0 : QuadraticForm ℝ E).prod (hessianQuadraticForm (fun v ↦ f (a, v)) 0) := by
  ext ⟨u, v⟩
  have hu : fderiv ℝ (fderiv ℝ f) (a, 0) (u, 0) = 0 := fderiv_fderiv_apply_inl_eq_zero hf hcrit u
  have hvu : fderiv ℝ (fderiv ℝ f) (a, 0) (0, v) (u, 0) = 0 := by
    rw [hf.isSymmSndFDerivAt (by simp) (0, v) (u, 0), hu]
    rfl
  have hsplit : ((u, v) : E × F) = (u, 0) + (0, v) := by simp
  have h1 : fderiv ℝ (fderiv ℝ f) (a, 0) (u, v) = fderiv ℝ (fderiv ℝ f) (a, 0) (0, v) := by
    rw [hsplit, map_add, hu, zero_add]
  have h2 : fderiv ℝ (fderiv ℝ f) (a, 0) (0, v) (u, v) =
      fderiv ℝ (fderiv ℝ f) (a, 0) (0, v) (0, v) := by
    rw [hsplit, map_add, hvu, zero_add]
  simp only [hessianQuadraticForm_apply, QuadraticMap.prod_apply, h1, h2]
  rw [fderiv_fderiv_slice_right_apply hf]
  simp

/-- **The Morse index along a critical zero section is the index of the vertical Hessian.** If
`f` is `C²` at `(a, 0)` and every point `(b, 0)` with `b` near `a` is critical, then the Morse
index of `f` at `(a, 0)` is the Morse index at `0` of the fibre restriction `v ↦ f (a, v)`: the
base directions are null for the Hessian at `(a, 0)` and orthogonal to the fibre directions. -/
theorem morseIndex_slice_right [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : E × F → ℝ}
    {a : E} (hf : ContDiffAt ℝ 2 f (a, 0))
    (hcrit : ∀ᶠ b in 𝓝 a, fderiv ℝ f (b, 0) = 0) :
    morseIndex (fun v ↦ f (a, v)) 0 = morseIndex f (a, 0) := by
  rw [morseIndex_def, morseIndex_def, hessianQuadraticForm_eq_prod_slice_right hf hcrit,
    QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_zero, zero_add]

/-- **The Morse index on a complement of a null line of the Hessian.** If the Hessian of `φ` at `x`
has kernel `ℝ v` and `ℓ v = 1`, then the Morse index of `φ` at `x` is the Morse index at `0` of the
restriction `w ↦ φ (x + w)` to the kernel of `ℓ`: the line `ℝ v` is null for the Hessian and
orthogonal to the kernel of `ℓ`. -/
theorem morseIndex_comp_add_coe_ker [FiniteDimensional ℝ E] {φ : E → ℝ} {x v : E}
    {ℓ : StrongDual ℝ E} (hφ : ContDiffAt ℝ 2 φ x)
    (hker : (fderiv ℝ (fderiv ℝ φ) x).ker = ℝ ∙ v) (hℓ : ℓ v = 1) :
    morseIndex (fun w : ℓ.ker ↦ φ (x + w)) 0 = morseIndex φ x := by
  set K := ℓ.ker
  set H := fderiv ℝ (fderiv ℝ φ) x
  have hsymm : ∀ u w, H u w = H w u := hφ.isSymmSndFDerivAt (by simp)
  have hv : H v = 0 := H.apply_eq_zero_of_ker_eq_span_singleton hker
  -- The Hessian of the restriction is the restriction of the Hessian.
  have hcomp : hessianQuadraticForm (fun w : K ↦ φ (x + w)) 0 =
      (hessianQuadraticForm φ x).comp K.subtype := by
    ext w
    simpa using fderiv_fderiv_comp_add_coe_apply (y := (0 : K)) (by simpa using hφ) w w
  -- The splitting `E ≃ ℝ × K`, `(a, w) ↦ a • v + w`.
  let e : (ℝ × K) ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap
    ((LinearMap.toSpanSingleton ℝ E v).coprod K.subtype)
    ((ℓ : E →ₗ[ℝ] ℝ).prod (LinearMap.codRestrict K
      (LinearMap.id - (LinearMap.toSpanSingleton ℝ E v).comp (ℓ : E →ₗ[ℝ] ℝ))
      fun y ↦ by simp [K, hℓ]))
    (by ext y; simp)
    (by
      refine LinearMap.ext fun ⟨a, ⟨w, hw⟩⟩ ↦ ?_
      have hw' : ℓ w = 0 := LinearMap.mem_ker.1 hw
      ext <;> simp [hℓ, hw'])
  have he : (hessianQuadraticForm φ x).comp (e : ℝ × K →ₗ[ℝ] E) =
      (0 : QuadraticForm ℝ ℝ).prod ((hessianQuadraticForm φ x).comp K.subtype) := by
    ext ⟨a, w⟩
    simp only [QuadraticMap.comp_apply, QuadraticMap.prod_apply, hessianQuadraticForm_apply,
      zero_apply, zero_add, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap, e,
      LinearEquiv.coe_ofLinearMap, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
    have hHa : H (a • v + w) = H w := by rw [map_add, map_smul, hv, smul_zero, zero_add]
    rw [hHa, map_add, map_smul, hsymm (w : E) v, hv]
    simp [H]
  rw [morseIndex_def, morseIndex_def, hcomp,
    (QuadraticMap.Equivalent.sigNeg_eq
      ⟨QuadraticMap.isometryEquivOfCompLinearEquiv (hessianQuadraticForm φ x) e⟩), he,
    QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_zero, zero_add]

/-- **The Hessian on a complement of a null line is invertible.** If the Hessian of `φ` at `x` has
kernel `ℝ v` and `ℓ v = 1`, then the Hessian at `0` of the restriction `w ↦ φ (x + w)` to the
kernel of `ℓ` is invertible. -/
theorem isInvertible_fderiv_fderiv_comp_add_coe_ker [FiniteDimensional ℝ E] {φ : E → ℝ}
    {x v : E} {ℓ : StrongDual ℝ E} (hφ : ContDiffAt ℝ 2 φ x)
    (hker : (fderiv ℝ (fderiv ℝ φ) x).ker = ℝ ∙ v) (hℓ : ℓ v = 1) :
    (fderiv ℝ (fderiv ℝ fun w : ℓ.ker ↦ φ (x + w)) 0).IsInvertible := by
  have hcomp (u w : ℓ.ker) : fderiv ℝ (fderiv ℝ fun w : ℓ.ker ↦ φ (x + w)) 0 u w =
      fderiv ℝ (fderiv ℝ φ) x u w := by
    simpa using fderiv_fderiv_comp_add_coe_apply (y := (0 : ℓ.ker)) (by simpa using hφ) u w
  refine ContinuousLinearMap.isInvertible_of_injective
    ((injective_iff_map_eq_zero _).2 fun u hu ↦ Subtype.ext ?_)
  refine ContinuousLinearMap.eq_zero_of_forall_apply_eq_zero_of_ker_eq_span_singleton
    (hφ.isSymmSndFDerivAt (by simp)) hker hℓ u.property fun w hw ↦ ?_
  rw [← hcomp u ⟨w, hw⟩, hu, zero_apply]

/-- **The Morse index is lower semicontinuous.** If `f` is `C²` at `x`, then at every point near
`x` the Morse index of `f` is at least its Morse index at `x`. The point `x` need not be critical,
nor nondegenerate: a degenerate Hessian can acquire new negative directions under perturbation,
but negative directions are never lost. In infinite dimensions every Morse index is `0` by
convention. -/
theorem eventually_morseIndex_le (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, morseIndex f x ≤ morseIndex f y := by
  have hc : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)
  simpa only [morseIndex_def, hessianQuadraticForm_def] using
    ContinuousLinearMap.eventually_sigNeg_toBilinForm_le_of_continuousAt hc

/-- At a nondegenerate critical point, the Hessian quadratic form is nondegenerate. -/
theorem IsNondegenerateCriticalPoint.hessianQuadraticForm_nondegenerate
    (h : IsNondegenerateCriticalPoint f x) : (hessianQuadraticForm f x).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot,
    QuadraticMap.radical_eq_ker_associated, associated_hessianQuadraticForm h.contDiffAt]
  exact LinearMap.separatingLeft_iff_ker_eq_bot.mp h.separatingLeft

/-- In finite dimensions, a nondegenerate critical point is exactly a `C²` critical point whose
Hessian quadratic form is nondegenerate. -/
theorem isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate
    [FiniteDimensional ℝ E] :
    IsNondegenerateCriticalPoint f x ↔
      ContDiffAt ℝ 2 f x ∧ fderiv ℝ f x = 0 ∧ (hessianQuadraticForm f x).Nondegenerate := by
  rw [isNondegenerateCriticalPoint_iff_separatingLeft]
  refine and_congr_right fun hf ↦ and_congr_right fun _ ↦ ?_
  rw [← QuadraticMap.nondegenerate_associated_iff, associated_hessianQuadraticForm hf,
    LinearMap.IsRefl.nondegenerate_iff_separatingLeft]
  exact LinearMap.BilinForm.IsSymm.isRefl ⟨hf.isSymmSndFDerivAt (by norm_num)⟩

/-- The Morse index is at most the dimension of the ambient space. -/
theorem morseIndex_le_finrank : morseIndex f x ≤ Module.finrank ℝ E := by
  simpa only [morseIndex_def, sigPos_neg] using sigPos_le_finrank (-hessianQuadraticForm f x)

/-- **Subspaces on which the Hessian is positive semidefinite.** Such a subspace meets every
subspace on which the Hessian is negative definite only in `0`, so its dimension is at most the
dimension of the space minus the Morse index. A subspace attaining this bound is a maximal one on
which the Hessian is positive semidefinite. -/
theorem finrank_add_morseIndex_le [FiniteDimensional ℝ E] {V : Submodule ℝ E}
    (hV : ∀ v ∈ V, 0 ≤ hessianQuadraticForm f x v) :
    Module.finrank ℝ V + morseIndex f x ≤ Module.finrank ℝ E := by
  have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := -hessianQuadraticForm f x) (V := V) fun v hv ↦ by simpa using hV v hv
  rw [sigPos_neg] at h
  rw [morseIndex_def]
  omega

/-- In an infinite-dimensional space the Morse index is `0`, by the convention `finrank = 0`. -/
theorem morseIndex_eq_zero_of_not_finiteDimensional (hE : ¬FiniteDimensional ℝ E) :
    morseIndex f x = 0 := by
  have h := morseIndex_le_finrank (f := f) (x := x)
  rw [Module.finrank_of_not_finite hE] at h
  omega

/-- A point at which the Hessian quadratic form is nonnegative has Morse index `0`. In infinite
dimension the index is `0` by convention, whatever the Hessian is. -/
theorem morseIndex_eq_zero_of_nonneg (h : ∀ v, 0 ≤ hessianQuadraticForm f x v) :
    morseIndex f x = 0 := by
  by_cases hE : FiniteDimensional ℝ E
  · rwa [morseIndex_def, ← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
  · exact morseIndex_eq_zero_of_not_finiteDimensional hE

/-- A constant function has Morse index `0` at every point, since its Hessian vanishes. -/
@[simp]
theorem morseIndex_const (c : ℝ) : morseIndex (fun _ : E ↦ c) x = 0 :=
  morseIndex_eq_zero_of_nonneg (by simp)

/-- If the Hessian is nondegenerate, the Morse indices of a function and its negation add to the
dimension of the ambient space. In an infinite-dimensional space both indices and the dimension
are `0` by convention. -/
theorem morseIndex_neg_add_morseIndex_eq_finrank
    (h : (hessianQuadraticForm f x).Nondegenerate) :
    morseIndex (-f) x + morseIndex f x = Module.finrank ℝ E := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · rw [morseIndex_eq_zero_of_not_finiteDimensional hE,
      morseIndex_eq_zero_of_not_finiteDimensional hE, Module.finrank_of_not_finite hE]
  simpa only [morseIndex_def, hessianQuadraticForm_neg, sigNeg_neg] using
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (hessianQuadraticForm f x) h

/-- At a nondegenerate critical point, the positive index of the Hessian and the Morse index add
to the dimension of the ambient space. For a space that is not finite both sides are `0` by
convention. -/
theorem IsNondegenerateCriticalPoint.sigPos_hessianQuadraticForm_add_morseIndex_eq_finrank
    (h : IsNondegenerateCriticalPoint f x) :
    sigPos (hessianQuadraticForm f x) + morseIndex f x = Module.finrank ℝ E := by
  simpa only [morseIndex_def] using
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ h.hessianQuadraticForm_nondegenerate

/-- At a nondegenerate critical point, the Morse indices of a function and its negation add to
the dimension of the ambient space. For a space that is not finite both sides are `0` by
convention. -/
theorem IsNondegenerateCriticalPoint.morseIndex_neg_add_morseIndex_eq_finrank
    (h : IsNondegenerateCriticalPoint f x) :
    morseIndex (-f) x + morseIndex f x = Module.finrank ℝ E := by
  exact TauCeti.morseIndex_neg_add_morseIndex_eq_finrank h.hessianQuadraticForm_nondegenerate

/-- At a nondegenerate critical point, the Hessian is positive-definite exactly when the Morse
index is zero. -/
theorem IsNondegenerateCriticalPoint.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero
    [FiniteDimensional ℝ E] (h : IsNondegenerateCriticalPoint f x) :
    (hessianQuadraticForm f x).PosDef ↔ morseIndex f x = 0 := by
  rw [QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot,
    h.hessianQuadraticForm_nondegenerate.radical_eq_bot, morseIndex_def]
  simp only [eq_self, and_true]

/-- A positive-definite Hessian quadratic form forces the Morse index to be `0`. In infinite
dimension the index is `0` by convention, whatever the Hessian is. -/
theorem morseIndex_eq_zero_of_posDef
    (h : (hessianQuadraticForm f x).PosDef) : morseIndex f x = 0 :=
  morseIndex_eq_zero_of_nonneg h.nonneg

/-- The negated Hessian is positive-definite exactly when the Morse index is the dimension of the
ambient space. -/
theorem neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank [FiniteDimensional ℝ E] :
    (-hessianQuadraticForm f x).PosDef ↔ morseIndex f x = Module.finrank ℝ E := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := hessianQuadraticForm f x)
  rw [QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot, QuadraticMap.radical_neg,
    sigNeg_neg, ← Submodule.finrank_eq_zero (R := ℝ), morseIndex_def]
  omega

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In any basis, the matrix of the second derivative of a function which is `C²` at `x` is
symmetric. -/
theorem isHermitian_toMatrix_toBilinForm_fderiv_fderiv (b : Basis ι ℝ E)
    (hf : ContDiffAt ℝ 2 f x) :
    (LinearMap.BilinForm.toMatrix b (fderiv ℝ (fderiv ℝ f) x).toBilinForm).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 <| (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).2 <|
    ContinuousLinearMap.isSymm_toBilinForm_iff.2 (hf.isSymmSndFDerivAt (by norm_num))

/-- At a nondegenerate critical point, the matrix of the second derivative in any basis is
invertible. -/
theorem IsNondegenerateCriticalPoint.isUnit_det_toMatrix_toBilinForm_fderiv_fderiv
    (b : Basis ι ℝ E) (h : IsNondegenerateCriticalPoint f x) :
    IsUnit (LinearMap.BilinForm.toMatrix b (fderiv ℝ (fderiv ℝ f) x).toBilinForm).det := by
  have := Module.Finite.of_basis b
  exact isUnit_iff_ne_zero.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1
    (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft h.separatingLeft))

/-- At a nondegenerate critical point, the matrix of the second derivative in any basis has
signature `dim E - 2 ind_x(f)`, since the positive index of the Hessian and the Morse index add up
to the dimension. -/
theorem IsNondegenerateCriticalPoint.signature_toMatrix_toBilinForm_fderiv_fderiv
    (b : Basis ι ℝ E) (h : IsNondegenerateCriticalPoint f x) :
    Matrix.signature (LinearMap.BilinForm.toMatrix b (fderiv ℝ (fderiv ℝ f) x).toBilinForm) =
      Module.finrank ℝ E - 2 * morseIndex f x := by
  have hsum := h.sigPos_hessianQuadraticForm_add_morseIndex_eq_finrank
  rw [LinearMap.BilinForm.signature_toMatrix, ← hessianQuadraticForm_def, ← morseIndex_def]
  omega

end Matrix

/-- At a nondegenerate critical point, the Hessian quadratic form has a diagonal normal form with
every weight equal to `-1` or `1`.  The returned equivalence can be passed to
`QuadraticForm.sigNeg_of_equiv_weightedSumSquares` to count the negative weights by the Morse
index, after rewriting with `morseIndex_def`.  This is Sylvester's law of inertia applied to the
Hessian. -/
theorem IsNondegenerateCriticalPoint.exists_hessianQuadraticForm_equivalent_weightedSumSquares
    [FiniteDimensional ℝ E] (h : IsNondegenerateCriticalPoint f x) :
    ∃ w : Fin (Module.finrank ℝ E) → ℝ,
      (∀ i, w i = -1 ∨ w i = 1) ∧
        QuadraticMap.Equivalent (hessianQuadraticForm f x)
          (QuadraticMap.weightedSumSquares ℝ w) := by
  have hassoc : (QuadraticMap.associated (R := ℝ) (hessianQuadraticForm f x)).SeparatingLeft := by
    rw [associated_hessianQuadraticForm h.contDiffAt]
    exact h.separatingLeft
  exact QuadraticForm.equivalent_one_neg_one_weighted_sum_squared
    (hessianQuadraticForm f x) hassoc

/-- **Sylvester coordinates for an invertible Hessian.** If `f` is `C²` at `x` and its second
derivative there is invertible, then in suitable linear coordinates `T` on `E`, with values in
Euclidean space of dimension `dim E`, half the Hessian is the signed sum of squares of the Morse
index: `½ D²f(x)(u, u) = - Σ_{i < λ} (T u)ᵢ² + Σ_{i ≥ λ} (T u)ᵢ²`, where `λ = morseIndex f x`.
These are the linear coordinates of a normalized Morse chart. -/
theorem exists_continuousLinearEquiv_inv_two_mul_fderiv_fderiv_eq_sum [FiniteDimensional ℝ E]
    (hf : ContDiffAt ℝ 2 f x) (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) :
    ∃ T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ∀ u,
      (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) x u u =
        ∑ i, (if i.val < morseIndex f x then -1 else 1) * T u i ^ 2 := by
  have hQ : (hessianQuadraticForm f x).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_associated,
      associated_hessianQuadraticForm hf]
    exact LinearMap.separatingLeft_iff_ker_eq_bot.mp
      (ContinuousLinearMap.isInvertible_iff_separatingLeft.mp hH)
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_ite_lt_sigNeg _ hQ
  -- Divide the Sylvester coordinates by `√2` to absorb the factor `½`.
  refine ⟨(e.toLinearEquiv.trans ((LinearEquiv.smulOfNeZero ℝ _ (√2)⁻¹ (by positivity)).trans
    (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv)).toContinuousLinearEquiv, fun u ↦ ?_⟩
  rw [← hessianQuadraticForm_apply, ← e.map_app, QuadraticMap.weightedSumSquares_apply,
    Finset.mul_sum, morseIndex_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_pow, Real.sq_sqrt zero_le_two]
  split_ifs <;> ring

end TauCeti
