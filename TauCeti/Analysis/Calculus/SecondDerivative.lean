/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.ExactPullback
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The second derivative as a derivative

The second derivative `fderiv 𝕜 (fderiv 𝕜 g) x` of a map between normed spaces is, by definition,
the derivative at `x` of the map `fderiv 𝕜 g`. Mathlib supplies the differentiability of
`fderiv 𝕜 g` at a twice continuously differentiable point through `ContDiffAt.fderiv_right`; this
file packages that into the single `HasFDerivAt` statement that second-order arguments use, so
that the identification is made once rather than at each use, and records the continuity of the
second derivative at such a point.

An invertible second derivative therefore lets the differential avoid any prescribed value `c`
on some punctured neighbourhood of the point, the neighbourhood being allowed to depend on `c`.
That fixed-value avoidance is the local rigidity behind the isolation of nondegenerate critical
points, and it asks nothing of the value taken.

The file also records that on an open set the second directional derivative
`x ↦ D(Dg(·) v)(x) v` of a `C²` map is continuous, and the second-order chain rule
`D²(f ∘ φ)(v, w) = D²f(Dφ v, Dφ w) + Df(D²φ(v, w))`. At a point where the differential of the outer
function vanishes the first-order term drops out, so the second derivative of a composition is the
second derivative of the outer function evaluated on the images of the differential of the inner
one, i.e. the second derivative transforms as a bilinear form. The second derivative of a
separated sum `φ ∘ Prod.fst + ψ ∘ Prod.snd` on a product is the block-diagonal map built from the
second derivatives of the summands, and the second derivative of a separated sum
`z ↦ ∑ i, φ i (z i)` of functions of one variable on `ι → 𝕜` is diagonal. Finally, the second
derivative of a directional derivative
`y ↦ Dg(y) v` is the third derivative of `g` evaluated at `v`, and differentiating the symmetry
of the second derivative shows that the third derivative is symmetric in its last two
directions. Contracting a second derivative with an antisymmetric matrix gives zero, and so does
the double divergence `∑ᵢⱼ ∂ᵢ∂ⱼ Kᵢⱼ` of an antisymmetric matrix field. The file also gives the
second-order product rule for scalar-valued maps, together
with a form valid at every point when both factors are `C²` on an open set containing the support
of one of them (a cutoff), the second-order chain rule through a function of one variable, and
the comparison of second derivatives over a field and over a larger field. Along a curve the
second-order chain rule reads `(f ∘ γ)'' = D²f(γ', γ') + Df(γ'')`, so a line along which a map is
affine is isotropic for its second derivative. For scalar-valued `f` and `φ`, post-composition
with `φ` preserves vanishing of the differential when `φ′ ≠ 0`; at a point where `Df = 0`, it
multiplies the second derivative by `φ′`. These derivative identities are independent of the
Morse-theoretic definitions that use them.

## Main results

* `ContDiffAt.hasFDerivAt_fderiv`: at a twice continuously differentiable point,
  `fderiv 𝕜 g` is differentiable, with derivative the second derivative of `g`.
* `ContDiffAt.hasFDerivAt_fderiv_apply`: at a twice continuously differentiable point, the
  directional derivative `y ↦ Dg(y) v` has derivative `u ↦ D²g(x)(u, v)`.
* `ContDiffOn.continuousOn_fderiv_fderiv_apply`: on an open set, the second directional
  derivative of a `C²` map in a fixed direction is continuous.
* `ContDiff.continuous_fderiv_fderiv_apply`: the second derivative of a `C^n` map, `2 ≤ n`, in
  two fixed directions is continuous.
* `TauCeti.fderiv_sum_comp_fderiv_apply`: the derivative of `y ↦ ∑ᵢ Lᵢ (Dω(y) bᵢ)` for fixed
  continuous linear maps `Lᵢ`, where the derivative of `ω` is differentiable.
* `TauCeti.fderiv_sum_comp_smul_fderiv_add_mul_fderiv_smul_apply`: the product rule for frame
  sums `y ↦ ∑ᵢ Lᵢ (c ∂ᵢφ(y) + t ∂ᵢf(y) φ(y))`, the shape of the summands of Witten's operators.
* `ContDiffOn.hasFDerivWithinAt_fderiv_and_fderiv_fderiv`: the first and second derivatives of a
  map that is `C²` on an open set `U ⊇ s`, as derivatives within `s`.
* `TauCeti.fderiv_fderiv_of_notMem_tsupport`: the second derivative vanishes off the support.
* `TauCeti.eventually_fderiv_ne`: where the second derivative is invertible, the differential
  avoids any prescribed value on a punctured neighbourhood of the point.
* `TauCeti.fderiv_clm_comp_fderiv`: the derivative of the pullback `z ↦ ψ (φ z) ∘ Dφ(z)` of a
  one-form `ψ`.
* `TauCeti.fderiv_fderiv_comp_apply`: the second-order chain rule for `C²` maps.
* `TauCeti.fderiv_fderiv_comp`: the second-order chain rule as an identity of bilinear maps.
* `TauCeti.norm_fderiv_fderiv_comp_le`: the resulting bound
  `‖D²(f ∘ φ)‖ ≤ ‖D²f‖ ‖Dφ‖² + ‖Df‖ ‖D²φ‖`.
* `TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero`: for `C²` maps, where the differential of
  the outer function vanishes, the second derivative of a composition is the pullback of the
  second derivative along the differential of the inner function.
* `TauCeti.fderiv_apply_fderiv_fderiv_of_eventually_comp_eq`: if `f ∘ φ` is locally constant, then
  `Df(D²φ(v, w)) = -D²f(Dφ v, Dφ w)`.
* `TauCeti.fderiv_fderiv_slice_left_apply`, `TauCeti.fderiv_fderiv_slice_right_apply`: the second
  derivative of a slice of a map on a product is its second derivative on directions in the
  corresponding factor.
* `TauCeti.contDiffAt_fderiv_fderiv_slice_right`: the fibre second derivatives of a `C^{n+2}`
  map on a product form a `C^n` family over the base.
* `TauCeti.eventually_isInvertible_fderiv_fderiv_slice_right`: if the fibre second derivative
  of a `C²` map on a product is invertible over `a`, it is invertible over every point near `a`.
* `TauCeti.fderiv_fderiv_apply_inl_eq_zero`: along a critical zero section of a map on a
  product, the second derivative vanishes on base directions.
* `TauCeti.fderiv_fderiv_comp_fst_add_comp_snd`: the second derivative of a separated sum on a
  product is block diagonal.
* `TauCeti.fderiv_fderiv_sum_comp_eval_apply`: the second derivative of a separated sum of
  functions of one variable is diagonal.
* `TauCeti.fderiv_fderiv_fderiv_apply`: the second derivative of a directional derivative of a
  `C³` map is its third derivative.
* `TauCeti.fderiv_fderiv_apply_comm`: mixed directional derivatives of a `C²` map commute.
* `TauCeti.norm_fderiv_fderiv_apply_le`: a second directional derivative is bounded by the norm
  of the second iterated derivative.
* `TauCeti.fderiv_eq_zero_or_isSymmSndFDerivAt`: over `ℝ` or `ℂ`, at every point, the derivative
  vanishes or the second derivative is symmetric.
* `TauCeti.sum_sum_smul_fderiv_fderiv_apply_eq_zero_of_transpose_eq_neg`: contracting the second
  derivative of a `C²` map with an antisymmetric matrix gives zero.
* `TauCeti.sum_fderiv_sum_fderiv_apply_eq_zero_of_transpose_eq_neg`: the double divergence
  `∑ᵢⱼ ∂ᵢ∂ⱼ Kᵢⱼ` of a `C²` antisymmetric matrix field vanishes.
* `TauCeti.eqOn_sum_sum_smul_fderiv_fderiv_apply`: the operator `∑ᵢⱼ aᵢⱼ D²g(vᵢ, vⱼ)` only sees
  the coefficients where the second derivative of `g` is nonzero.
* `TauCeti.sum_smul_fderiv_fderiv_smul_coefficients`: the operator `∑ᵢⱼ aᵢⱼ D²g(vᵢ, vⱼ)` is
  homogeneous in its coefficients.
* `TauCeti.fderiv_fderiv_fderiv_apply_comm`: the third derivative of a sufficiently smooth map is
  symmetric in its last two directions.
* `TauCeti.fderiv_sum_fderiv_fderiv_apply`: the derivative of a trace `∑ᵢ D²g(uᵢ, uᵢ)` of the
  second derivative is the same trace of the second derivative of the directional derivative.
* `TauCeti.fderiv_sum_fderiv_apply_apply`: the derivative of a divergence `∑ᵢ (Dg(uᵢ)) wᵢ` of a
  field `g` of continuous linear maps is the divergence of the directional derivative.
* `TauCeti.contDiffAt_const_smul_of_imp`: a constant multiple `c • u` is `Cⁿ` at `x` when
  `u` is, or when `c = 0`.
* `TauCeti.fderiv_fderiv_const_smul`: the second derivative of a constant multiple.
* `TauCeti.fderiv_fderiv_comp_add_right`: the second derivative of a translate is the translate
  of the second derivative.
* `TauCeti.fderiv_fderiv_smul_const_apply`: the second derivative of `y ↦ P y • v` is that of the
  scalar function `P`, times `v`.
* `TauCeti.fderiv_fderiv_sub_clm`: subtracting a continuous linear map does not change the second
  derivative.
* `TauCeti.fderiv_fderiv_add`, `TauCeti.fderiv_fderiv_sum`, `TauCeti.fderiv_fderiv_sub`,
  `TauCeti.fderiv_fderiv_fderiv_add`, `TauCeti.fderiv_fderiv_fderiv_sub` and
  `TauCeti.fderiv_fderiv_fderiv_const_smul`: the second and third derivatives of sums, finite sums,
  differences and constant multiples.
* `ContinuousLinearMap.fderiv_fderiv` and `ContinuousLinearMap.fderiv_fderiv_fderiv`: the second
  and third derivatives of a continuous linear map vanish.
* `ContinuousLinearMap.fderiv_fderiv_comp_apply`: the second derivative of `y ↦ L (φ y)` is `L`
  applied to that of `φ`.
* `TauCeti.fderiv_fderiv_smul_apply`: the second-order product rule for a scalar multiple, with
  `TauCeti.fderiv_fderiv_fun_smul_apply` its form for `fun y ↦ f y • g y`, and
  `TauCeti.fderiv_fderiv_mul_apply` (and `TauCeti.fderiv_fderiv_fun_mul_apply`) its case of a
  product of maps into a commutative algebra.
* `ContinuousLinearMap.fderiv_fderiv_fderiv_pow_three_apply`: the third derivative of the cube of
  a linear functional.
* `TauCeti.sum_mul_fderiv_apply_eq_zero_of_sum_sq_eventuallyEq_const` and
  `TauCeti.sum_mul_fderiv_fderiv_apply_add_fderiv_apply_mul_eq_zero_of_sum_sq_eventuallyEq_const`:
  the first and second derivatives of a partition of unity by squares, `∑ₐ Jₐ²` constant.
* `TauCeti.fderiv_fderiv_mul_apply_of_tsupport_subset`: the second-order product rule with a
  cutoff, at every point; `TauCeti.fderiv_fderiv_mul_apply_of_mem_or_notMem_tsupport` is its
  pointwise form, at points where both factors are `C²` or outside the support of the cutoff.
* `TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv`: in one variable the second derivative is
  the second iterated derivative, and `TauCeti.fderiv_fderiv_fderiv_apply_eq_smul_iteratedDeriv`
  is the same statement for the third derivative.
* `TauCeti.isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero`: in one variable the second
  derivative is invertible exactly when the second iterated derivative is nonzero.
  `TauCeti.isInvertible_fderiv_fderiv_iff_deriv_deriv_ne_zero` is the same criterion for the
  iterated `deriv`.
* `TauCeti.fderiv_scalar_comp_eq_zero_iff`: post-composition with a scalar function whose
  derivative is nonzero preserves vanishing of the differential.
* `TauCeti.fderiv_fderiv_scalar_comp_apply`: the second-order chain rule through a function of
  one variable.
* `TauCeti.fderiv_fderiv_scalar_comp_of_fderiv_eq_zero`: where the inner differential vanishes,
  scalar post-composition multiplies the second derivative by the outer derivative.
* `TauCeti.iteratedDeriv_two_comp`: the second derivative of a map along a curve.
* `ContDiffAt.deriv_and_deriv_deriv_comp_quadratic_prod`: the first two derivatives along a
  quadratic curve with a fixed second coordinate.
* `ContDiffAt.hasDerivAt_comp_and_fderiv_apply`,
  `ContDiffAt.fderiv_and_second_deriv_comp_of_eventuallyEq_affine`,
  `ContDiffAt.hasDerivAt_comp_add_smul_and_fderiv_apply`: first and second derivatives along twice
  differentiable curves and lines, and the affine-along-a-curve consequence.
* `TauCeti.fderiv_fderiv_apply_self_eq_zero_of_eventually_eq_add_smul`: a line along which a map
  is affine is isotropic for its second derivative.
* `ContDiffAt.fderiv_fderiv_restrictScalars_apply`: the second derivative of a map which is `C²`
  over a larger field does not depend on the field.
* `TauCeti.fderiv_fderiv_re_apply`: the real second derivative of the real part of a holomorphic
  function is the real part of its complex second derivative.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Negating a map negates its second derivative, including at points where the totalized
first or second derivative is zero because differentiability fails. -/
theorem fderiv_fderiv_neg {f : E → F} {x : E} :
    fderiv 𝕜 (fderiv 𝕜 (-f)) x = -fderiv 𝕜 (fderiv 𝕜 f) x := by
  have hneg : fderiv 𝕜 (-f) = -fderiv 𝕜 f := funext fun _ ↦ fderiv_neg
  rw [hneg, fderiv_neg]

/-- At a twice continuously differentiable point, `fderiv 𝕜 g` is differentiable, with derivative
the second derivative of `g`. -/
theorem _root_.ContDiffAt.hasFDerivAt_fderiv {n : WithTop ℕ∞} {g : E → F} {x : E}
    (h : ContDiffAt 𝕜 n g x) (hn : 2 ≤ n) :
    HasFDerivAt (fderiv 𝕜 g) (fderiv 𝕜 (fderiv 𝕜 g) x) x :=
  ((h.fderiv_right (m := 1) (by exact_mod_cast hn)).differentiableAt one_ne_zero).hasFDerivAt

/-- At a twice continuously differentiable point, the second derivative `fderiv 𝕜 (fderiv 𝕜 g)` is
continuous. -/
theorem _root_.ContDiffAt.continuousAt_fderiv_fderiv {n : WithTop ℕ∞} {g : E → F} {x : E}
    (h : ContDiffAt 𝕜 n g x) (hn : 2 ≤ n) : ContinuousAt (fderiv 𝕜 (fderiv 𝕜 g)) x :=
  (h.fderiv_right (m := 1) (by exact_mod_cast hn)).continuousAt_fderiv one_ne_zero

/-- The second derivative `x ↦ D²g(x)(v, w)` of a `C^n` map, `2 ≤ n`, in two fixed directions is
continuous. -/
theorem _root_.ContDiff.continuous_fderiv_fderiv_apply {n : WithTop ℕ∞} {g : E → F}
    (hg : ContDiff 𝕜 n g) (hn : 2 ≤ n) (v w : E) :
    Continuous fun x ↦ fderiv 𝕜 (fderiv 𝕜 g) x v w :=
  (((hg.fderiv_right (m := 1) (by exact_mod_cast hn)).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const

/-- Off the topological support of `g`, the second derivative of `g` vanishes. -/
theorem fderiv_fderiv_of_notMem_tsupport {g : E → F} {x : E} (hx : x ∉ tsupport g) :
    fderiv 𝕜 (fderiv 𝕜 g) x = 0 :=
  fderiv_of_notMem_tsupport 𝕜 fun h ↦ hx (tsupport_fderiv_subset 𝕜 h)

/-- At a twice continuously differentiable point, the directional derivative `y ↦ Dg(y) v` is
differentiable, with derivative `u ↦ D²g(x)(u, v)`. -/
theorem _root_.ContDiffAt.hasFDerivAt_fderiv_apply {n : WithTop ℕ∞} {g : E → F} {x : E}
    (h : ContDiffAt 𝕜 n g x) (hn : 2 ≤ n) (v : E) :
    HasFDerivAt (fun y ↦ fderiv 𝕜 g y v) ((fderiv 𝕜 (fderiv 𝕜 g) x).flip v) x :=
  (ContinuousLinearMap.apply 𝕜 F v).hasFDerivAt.comp x (h.hasFDerivAt_fderiv hn)

/-- On an open set `s`, the second directional derivative `x ↦ D(Dg(·) v)(x) v` of a `C²` map `g`
in a fixed direction `v` is continuous. -/
theorem _root_.ContDiffOn.continuousOn_fderiv_fderiv_apply {g : E → F} {s : Set E}
    (hg : ContDiffOn 𝕜 2 g s) (hs : IsOpen s) (v : E) :
    ContinuousOn (fun x ↦ fderiv 𝕜 (fun y ↦ fderiv 𝕜 g y v) x v) s :=
  (((hg.fderiv_of_isOpen hs (by norm_num)).clm_apply contDiffOn_const).continuousOn_fderiv_of_isOpen
    hs le_rfl).clm_apply continuousOn_const

/-- The derivative of `y ↦ ∑ᵢ Lᵢ (Dω(y) bᵢ)` for fixed continuous linear maps `Lᵢ` and directions
`bᵢ`, when the derivative of `ω` is differentiable at `x`: it is `w ↦ ∑ᵢ Lᵢ (D²ω(x)(w, bᵢ))`. -/
theorem fderiv_sum_comp_fderiv_apply {ι : Type*} [Fintype ι] (L : ι → F →L[𝕜] G) (b : ι → E)
    {ω : E → F} {x : E} (hω : DifferentiableAt 𝕜 (fderiv 𝕜 ω) x) (w : E) :
    fderiv 𝕜 (fun y ↦ ∑ i, L i (fderiv 𝕜 ω y (b i))) x w =
      ∑ i, L i (fderiv 𝕜 (fderiv 𝕜 ω) x w (b i)) := by
  have h (i : ι) : HasFDerivAt (fun y ↦ L i (fderiv 𝕜 ω y (b i)))
      ((L i).comp ((ContinuousLinearMap.apply 𝕜 F (b i)).comp (fderiv 𝕜 (fderiv 𝕜 ω) x))) x :=
    (L i).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply 𝕜 F (b i)).hasFDerivAt.comp x hω.hasFDerivAt)
  rw [(HasFDerivAt.fun_sum fun i _ ↦ h i).fderiv]
  simp

/-- **The derivative of a frame sum of Witten summands**, by the product rule: for continuous
linear maps `Lᵢ` and vectors `bᵢ`, with `∂ᵢ` the derivative in the direction `bᵢ`, the
derivative of `y ↦ ∑ᵢ Lᵢ (c ∂ᵢφ + t ∂ᵢf φ)` at `x` in the direction `w` is
`∑ᵢ Lᵢ (c ∂_w ∂ᵢφ + t ∂_w ∂ᵢf φ + t ∂ᵢf ∂_w φ)`, for `f` and `φ` that are `C²` at `x`. -/
theorem fderiv_sum_comp_smul_fderiv_add_mul_fderiv_smul_apply {κ : Type*} [Fintype κ]
    (L : κ → F →L[𝕜] G) (b : κ → E) {f : E → 𝕜} {φ : E → F} {x : E} (hf : ContDiffAt 𝕜 2 f x)
    (hφ : ContDiffAt 𝕜 2 φ x) (t c : 𝕜) (w : E) :
    fderiv 𝕜 (fun y ↦ ∑ i, L i (c • fderiv 𝕜 φ y (b i) + (t * fderiv 𝕜 f y (b i)) • φ y)) x w =
      ∑ i, L i (c • fderiv 𝕜 (fderiv 𝕜 φ) x w (b i) + (t * fderiv 𝕜 (fderiv 𝕜 f) x w (b i)) • φ x +
        (t * fderiv 𝕜 f x (b i)) • fderiv 𝕜 φ x w) := by
  have h (i : κ) : HasFDerivAt
      (fun y ↦ L i (c • fderiv 𝕜 φ y (b i) + (t * fderiv 𝕜 f y (b i)) • φ y))
      ((L i).comp (c • (fderiv 𝕜 (fderiv 𝕜 φ) x).flip (b i) +
        ((t * fderiv 𝕜 f x (b i)) • fderiv 𝕜 φ x +
          (t • (fderiv 𝕜 (fderiv 𝕜 f) x).flip (b i)).smulRight (φ x)))) x :=
    (L i).hasFDerivAt.comp x (((hφ.hasFDerivAt_fderiv_apply le_rfl (b i)).const_smul c).add
      (((hf.hasFDerivAt_fderiv_apply le_rfl (b i)).const_mul t).smul
        (hφ.differentiableAt (by norm_num)).hasFDerivAt))
  rw [(HasFDerivAt.fun_sum fun i _ ↦ h i).fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  abel

/-- The first and second derivatives of a map that is `C²` on an open set `U ⊇ s`, as
derivatives within `s`: `g` has derivative `fderiv 𝕜 g` and `fderiv 𝕜 g` has derivative
`fderiv 𝕜 (fderiv 𝕜 g)` within `s` at every point of `s`. -/
theorem _root_.ContDiffOn.hasFDerivWithinAt_fderiv_and_fderiv_fderiv {U s : Set E} {g : E → F}
    (hg : ContDiffOn 𝕜 2 g U) (hU : IsOpen U) (hsU : s ⊆ U) :
    (∀ y ∈ s, HasFDerivWithinAt g (fderiv 𝕜 g y) s y) ∧
      ∀ y ∈ s, HasFDerivWithinAt (fderiv 𝕜 g) (fderiv 𝕜 (fderiv 𝕜 g) y) s y :=
  ⟨fun y hy => ((hg.contDiffAt (hU.mem_nhds (hsU hy))).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt,
    fun y hy =>
      ((hg.contDiffAt (hU.mem_nhds (hsU hy))).hasFDerivAt_fderiv le_rfl).hasFDerivWithinAt⟩

/-- **Where the second derivative is invertible, the differential avoids any prescribed value near
the point.** Nothing is assumed about the value `c`, and in particular the differential need not
vanish at `x`. The punctured neighbourhood on which `c` is avoided may depend on `c`, so this is
avoidance of one fixed value rather than local injectivity of `fderiv 𝕜 g`. -/
theorem eventually_fderiv_ne {g : E → F} {x : E} {c : E →L[𝕜] F} (hg : ContDiffAt 𝕜 2 g x)
    (hinv : (fderiv 𝕜 (fderiv 𝕜 g) x).IsInvertible) :
    ∀ᶠ y in 𝓝[≠] x, fderiv 𝕜 g y ≠ c := by
  obtain ⟨e, he⟩ := hinv
  have hd : HasFDerivAt (fderiv 𝕜 g) (e : E →L[𝕜] E →L[𝕜] F) x := by
    rw [he]
    exact ContDiffAt.hasFDerivAt_fderiv hg le_rfl
  exact hd.eventually_ne ⟨_, e.antilipschitzWith⟩

/-- **The derivative of the pullback of a one-form.** If `ψ` is differentiable at `φ b`, and `φ` and
its derivative are differentiable at `b`, then the derivative at `b` of the pullback
`z ↦ ψ (φ z) ∘ Dφ(z)` is `(v, w) ↦ Dψ(φ b)(Dφ v)(Dφ w) + ψ(φ b)(D²φ(v, w))`. For `ψ = Df` this is
the second-order chain rule `TauCeti.fderiv_fderiv_comp`. -/
theorem fderiv_clm_comp_fderiv {ψ : E → E →L[𝕜] G} {φ : F → E} {b : F}
    (hψ : DifferentiableAt 𝕜 ψ (φ b)) (hφ : DifferentiableAt 𝕜 φ b)
    (hφ' : DifferentiableAt 𝕜 (fderiv 𝕜 φ) b) :
    fderiv 𝕜 (fun z ↦ ψ (φ z) ∘L fderiv 𝕜 φ z) b =
      (fderiv 𝕜 ψ (φ b)).bilinearComp (fderiv 𝕜 φ b) (fderiv 𝕜 φ b) +
        ContinuousLinearMap.compL 𝕜 F E G (ψ (φ b)) ∘L fderiv 𝕜 (fderiv 𝕜 φ) b :=
  (hψ.hasFDerivAt.comp_clm_comp_fderiv hφ hφ').fderiv

/-- **The second-order chain rule.** If `f` is `C²` at `φ b` and `φ` is `C²` at `b`, then the
second derivative of `f ∘ φ` at `b` is `D²f(φ b)(Dφ v, Dφ w) + Df(φ b)(D²φ(v, w))`. -/
theorem fderiv_fderiv_comp_apply {f : E → G} {φ : F → E} {b : F}
    (hf : ContDiffAt 𝕜 2 f (φ b)) (hφ : ContDiffAt 𝕜 2 φ b) (v w : F) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ φ)) b v w =
      fderiv 𝕜 (fderiv 𝕜 f) (φ b) (fderiv 𝕜 φ b v) (fderiv 𝕜 φ b w) +
        fderiv 𝕜 f (φ b) (fderiv 𝕜 (fderiv 𝕜 φ) b v w) := by
  have hev : fderiv 𝕜 (f ∘ φ) =ᶠ[𝓝 b] fun y ↦ (fderiv 𝕜 f (φ y)).comp (fderiv 𝕜 φ y) := by
    have h1 : ∀ᶠ y in 𝓝 b, DifferentiableAt 𝕜 φ y :=
      ((hφ.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
        hy.differentiableAt one_ne_zero
    have h2 : ∀ᶠ y in 𝓝 b, DifferentiableAt 𝕜 f (φ y) :=
      hφ.continuousAt.eventually
        (((hf.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
          hy.differentiableAt one_ne_zero)
    filter_upwards [h1, h2] with y hy1 hy2 using fderiv_comp (x := y) hy2 hy1
  rw [hev.fderiv_eq, fderiv_clm_comp_fderiv (hf.hasFDerivAt_fderiv le_rfl).differentiableAt
    (hφ.differentiableAt (by norm_num)) (hφ.hasFDerivAt_fderiv le_rfl).differentiableAt]
  simp

/-- **The second-order chain rule, as an identity of bilinear maps.** If `f` is `C²` at `φ b` and
`φ` is `C²` at `b`, then `D²(f ∘ φ)(b) = D²f(φ b)(Dφ b, Dφ b) + Df(φ b) ∘ D²φ(b)`. -/
theorem fderiv_fderiv_comp {f : E → G} {φ : F → E} {b : F}
    (hf : ContDiffAt 𝕜 2 f (φ b)) (hφ : ContDiffAt 𝕜 2 φ b) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ φ)) b =
      (fderiv 𝕜 (fderiv 𝕜 f) (φ b)).bilinearComp (fderiv 𝕜 φ b) (fderiv 𝕜 φ b) +
        (ContinuousLinearMap.compL 𝕜 F E G (fderiv 𝕜 f (φ b))).comp
          (fderiv 𝕜 (fderiv 𝕜 φ) b) := by
  ext v w
  rw [fderiv_fderiv_comp_apply hf hφ]
  simp

/-- **A bound on the second derivative of a composition.** If `f` is `C²` at `φ b` and `φ` is `C²`
at `b`, then `‖D²(f ∘ φ)(b)‖ ≤ ‖D²f(φ b)‖ ‖Dφ(b)‖² + ‖Df(φ b)‖ ‖D²φ(b)‖`. -/
theorem norm_fderiv_fderiv_comp_le {f : E → G} {φ : F → E} {b : F}
    (hf : ContDiffAt 𝕜 2 f (φ b)) (hφ : ContDiffAt 𝕜 2 φ b) :
    ‖fderiv 𝕜 (fderiv 𝕜 (f ∘ φ)) b‖ ≤
      ‖fderiv 𝕜 (fderiv 𝕜 f) (φ b)‖ * ‖fderiv 𝕜 φ b‖ ^ 2 +
        ‖fderiv 𝕜 f (φ b)‖ * ‖fderiv 𝕜 (fderiv 𝕜 φ) b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
  rw [fderiv_fderiv_comp_apply hf hφ]
  refine (norm_add_le _ _).trans ?_
  have h1 := ((fderiv 𝕜 (fderiv 𝕜 f) (φ b)).le_opNorm₂ (fderiv 𝕜 φ b v) (fderiv 𝕜 φ b w)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ((fderiv 𝕜 φ b).le_opNorm v)
      (ContinuousLinearMap.opNorm_nonneg _)) ((fderiv 𝕜 φ b).le_opNorm w) (norm_nonneg _)
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _))))
  have h2 := ((fderiv 𝕜 f (φ b)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((fderiv 𝕜 (fderiv 𝕜 φ) b).le_opNorm₂ v w) (ContinuousLinearMap.opNorm_nonneg _))
  linear_combination h1 + h2

/-- **The second derivative at a critical point is a bilinear form pullback.** If `f` is `C²` at
`φ b`, `φ` is `C²` at `b`, and the differential of `f` vanishes at `φ b`, then the second
derivative of `f ∘ φ` at `b` is the second derivative of `f` at `φ b` evaluated on the images of
the differential of `φ`. -/
theorem fderiv_fderiv_comp_apply_of_fderiv_eq_zero {f : E → G} {φ : F → E} {b : F}
    (hf : ContDiffAt 𝕜 2 f (φ b)) (hφ : ContDiffAt 𝕜 2 φ b) (hc : fderiv 𝕜 f (φ b) = 0) (v w : F) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ φ)) b v w =
      fderiv 𝕜 (fderiv 𝕜 f) (φ b) (fderiv 𝕜 φ b v) (fderiv 𝕜 φ b w) := by
  simp [fderiv_fderiv_comp_apply hf hφ, hc]

/-- **Differentiating `f ∘ φ = c` twice.** If `f` is `C²` at `φ b`, `φ` is `C²` at `b`, and `f ∘ φ`
is constant near `b`, then `Df(φ b)(D²φ(v, w)) = -D²f(φ b)(Dφ v, Dφ w)`. -/
theorem fderiv_apply_fderiv_fderiv_of_eventually_comp_eq {f : E → G} {φ : F → E} {b : F} {c : G}
    (hf : ContDiffAt 𝕜 2 f (φ b)) (hφ : ContDiffAt 𝕜 2 φ b) (h : ∀ᶠ y in 𝓝 b, f (φ y) = c)
    (v w : F) :
    fderiv 𝕜 f (φ b) (fderiv 𝕜 (fderiv 𝕜 φ) b v w) =
      -fderiv 𝕜 (fderiv 𝕜 f) (φ b) (fderiv 𝕜 φ b v) (fderiv 𝕜 φ b w) := by
  have h0 : fderiv 𝕜 (fderiv 𝕜 (f ∘ φ)) b = 0 := by
    have hc : f ∘ φ =ᶠ[𝓝 b] fun _ ↦ c := h
    simp [hc.fderiv.fderiv_eq]
  rw [eq_neg_iff_add_eq_zero, add_comm, ← fderiv_fderiv_comp_apply hf hφ, h0]
  simp

/-- The second derivative of the slice `x ↦ f (x, b)` of a `C²` map on a product is the
second derivative of `f` evaluated on directions in the first factor. -/
theorem fderiv_fderiv_slice_left_apply {f : E × F → G} {a : E} {b : F}
    (hf : ContDiffAt 𝕜 2 f (a, b)) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (fun x ↦ f (x, b))) a v w =
      fderiv 𝕜 (fderiv 𝕜 f) (a, b) (v, 0) (w, 0) := by
  have hD : fderiv 𝕜 (fun x : E ↦ (x, b)) = fun _ ↦ ContinuousLinearMap.inl 𝕜 E F :=
    funext fun x ↦ (hasFDerivAt_prodMk_left x b).fderiv
  simpa [Function.comp_def, hD] using fderiv_fderiv_comp_apply (φ := fun x : E ↦ (x, b)) hf
    (contDiffAt_id.prodMk contDiffAt_const) v w

/-- The second derivative of the restriction `y ↦ f (a, y)` of a `C²` map on a product to a fibre
is the second derivative of `f` evaluated on fibre directions. -/
theorem fderiv_fderiv_slice_right_apply {f : E × F → G} {a : E} {b : F}
    (hf : ContDiffAt 𝕜 2 f (a, b)) (v w : F) :
    fderiv 𝕜 (fderiv 𝕜 (fun y ↦ f (a, y))) b v w =
      fderiv 𝕜 (fderiv 𝕜 f) (a, b) (0, v) (0, w) := by
  have hD : fderiv 𝕜 (fun y : F ↦ (a, y)) = fun _ ↦ ContinuousLinearMap.inr 𝕜 E F :=
    funext fun y ↦ (hasFDerivAt_prodMk_right a y).fderiv
  simpa [Function.comp_def, hD] using fderiv_fderiv_comp_apply (φ := fun y : F ↦ (a, y)) hf
    (contDiffAt_const.prodMk contDiffAt_id) v w

/-- **The fibre second derivatives of a `C^{n+2}` map form a `C^n` family.** If `f` is `C^{n+2}`
at `(a, b)`, then `x ↦ D²(f (x, ·))(b)`, the second derivative at `b` of the restriction of `f`
to the fibre over `x`, is `C^n` at `a`. -/
theorem contDiffAt_fderiv_fderiv_slice_right {n : WithTop ℕ∞} {f : E × F → G} {a : E} {b : F}
    (hf : ContDiffAt 𝕜 (n + 2) f (a, b)) :
    ContDiffAt 𝕜 n (fun x ↦ fderiv 𝕜 (fderiv 𝕜 (fun y ↦ f (x, y))) b) a := by
  -- Differentiate the fibre restrictions in the fibre variable twice, as smooth families.
  have h1 : ContDiffAt 𝕜 (n + 1) (fun p : E × F ↦ fderiv 𝕜 (fun y ↦ f (p.1, y)) p.2) (a, b) :=
    ContDiffAt.fderiv (f := fun p y ↦ f (p.1, y))
      (hf.comp ((a, b), b) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
      contDiffAt_snd (by rw [add_assoc]; rfl)
  exact ContDiffAt.fderiv (f := fun x y ↦ fderiv 𝕜 (fun v ↦ f (x, v)) y) h1 contDiffAt_const le_rfl

/-- **Invertibility of the fibre second derivative is an open condition.** If `f` is `C²` at
`(a, b)` and `D²(f (a, ·))(b)` is invertible, then `D²(f (x, ·))(b)` is invertible for every `x`
near `a`. -/
theorem eventually_isInvertible_fderiv_fderiv_slice_right [CompleteSpace F] {f : E × F → G}
    {a : E} {b : F} (hf : ContDiffAt 𝕜 2 f (a, b))
    (hH : (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ f (a, y))) b).IsInvertible) :
    ∀ᶠ x in 𝓝 a, (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ f (x, y))) b).IsInvertible := by
  -- The fibre second derivative depends continuously on the base point, and invertible maps
  -- form an open set.
  obtain ⟨e, he⟩ := hH
  have hcont := (contDiffAt_fderiv_fderiv_slice_right (n := 0) (by simpa using hf)).continuousAt
  exact hcont.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, he⟩)

/-- **Base directions of a critical zero section are null for the second derivative.** If `f` is
`C²` at `(a, 0)` and every point `(b, 0)` with `b` near `a` is a critical point of `f`, then the
second derivative of `f` at `(a, 0)` vanishes on every base direction `(u, 0)`. -/
theorem fderiv_fderiv_apply_inl_eq_zero {f : E × F → G} {a : E} (hf : ContDiffAt 𝕜 2 f (a, 0))
    (hcrit : ∀ᶠ b in 𝓝 a, fderiv 𝕜 f (b, 0) = 0) (u : E) :
    fderiv 𝕜 (fderiv 𝕜 f) (a, 0) (u, 0) = 0 := by
  -- The map `b ↦ Df(b, 0)` vanishes near `a`, so its derivative `D²f(a, 0) ∘ inl` vanishes.
  have hd : HasFDerivAt (fun b ↦ fderiv 𝕜 f (b, 0))
      ((fderiv 𝕜 (fderiv 𝕜 f) (a, 0)).comp (ContinuousLinearMap.inl 𝕜 E F)) a :=
    (hf.hasFDerivAt_fderiv le_rfl).comp a (hasFDerivAt_prodMk_left a 0)
  have hzero :=
    hd.unique ((hasFDerivAt_const (0 : E × F →L[𝕜] G) a).congr_of_eventuallyEq hcrit)
  simpa using congr($hzero u)

/-- The second derivative of a separated sum `φ ∘ Prod.fst + ψ ∘ Prod.snd` at `(a, b)` is block
diagonal: it sends `(v, w)` to the coproduct of `D²φ a v` and `D²ψ b w`, i.e. to the functional
`(v', w') ↦ D²φ a v v' + D²ψ b w w'`. -/
theorem fderiv_fderiv_comp_fst_add_comp_snd {φ : E → G} {ψ : F → G} {a : E} {b : F}
    (hφ : ContDiffAt 𝕜 2 φ a) (hψ : ContDiffAt 𝕜 2 ψ b) :
    fderiv 𝕜 (fderiv 𝕜 (φ ∘ Prod.fst + ψ ∘ Prod.snd)) (a, b) =
      (ContinuousLinearMap.coprodEquivL 𝕜 :
          ((E →L[𝕜] G) × (F →L[𝕜] G)) ≃L[𝕜] (E × F →L[𝕜] G)) ∘L
        (fderiv 𝕜 (fderiv 𝕜 φ) a).prodMap (fderiv 𝕜 (fderiv 𝕜 ψ) b) := by
  -- Near `(a, b)` both summands are differentiable, so the first derivative is the coproduct of
  -- the derivatives of the summands, which is the image of the pair of derivatives under the
  -- linear homeomorphism `coprodEquivL`.
  have hev : fderiv 𝕜 (φ ∘ Prod.fst + ψ ∘ Prod.snd) =ᶠ[𝓝 (a, b)]
      fun p ↦ ContinuousLinearMap.coprodEquivL 𝕜 (fderiv 𝕜 φ p.1, fderiv 𝕜 ψ p.2) := by
    have h1 : ∀ᶠ p : E × F in 𝓝 (a, b), DifferentiableAt 𝕜 φ p.1 :=
      continuousAt_fst.eventually (((hφ.of_le (by norm_num)).eventually (by norm_num)).mono
        fun _ hy ↦ hy.differentiableAt one_ne_zero)
    have h2 : ∀ᶠ p : E × F in 𝓝 (a, b), DifferentiableAt 𝕜 ψ p.2 :=
      continuousAt_snd.eventually (((hψ.of_le (by norm_num)).eventually (by norm_num)).mono
        fun _ hy ↦ hy.differentiableAt one_ne_zero)
    filter_upwards [h1, h2] with ⟨u, w⟩ hu hw
    rw [fderiv_comp_fst_add_comp_snd hu hw]
    refine ContinuousLinearMap.ext fun q ↦ ?_
    simp [ContinuousLinearMap.coprodEquivL_apply_apply]
  have hD : HasFDerivAt (fun p : E × F ↦ (fderiv 𝕜 φ p.1, fderiv 𝕜 ψ p.2))
      ((fderiv 𝕜 (fderiv 𝕜 φ) a).prodMap (fderiv 𝕜 (fderiv 𝕜 ψ) b)) (a, b) :=
    ((hφ.hasFDerivAt_fderiv le_rfl).comp (a, b) (hasFDerivAt_fst (𝕜 := 𝕜) (p := (a, b)))).prodMk
      ((hψ.hasFDerivAt_fderiv le_rfl).comp (a, b) (hasFDerivAt_snd (𝕜 := 𝕜) (p := (a, b))))
  rw [hev.fderiv_eq]
  exact ((ContinuousLinearMap.coprodEquivL 𝕜 :
    ((E →L[𝕜] G) × (F →L[𝕜] G)) ≃L[𝕜] (E × F →L[𝕜] G)).hasFDerivAt.comp (a, b) hD).fderiv

section SumCompEval

variable {ι : Type*} [Fintype ι] {φ : ι → 𝕜 → 𝕜} {y : ι → 𝕜}

open ContinuousLinearMap in
/-- **The second derivative of a separated sum is diagonal**: at a point at which every summand is
twice continuously differentiable, it sends `v` and `w` to `∑ i, φ i'' (y i) * v i * w i`. -/
theorem fderiv_fderiv_sum_comp_eval_apply (hφ : ∀ i, ContDiffAt 𝕜 2 (φ i) (y i))
    (v w : ι → 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 (fun z : ι → 𝕜 ↦ ∑ i, φ i (z i))) y v w =
      ∑ i, deriv (deriv (φ i)) (y i) * v i * w i := by
  have hd : HasFDerivAt (fun z : ι → 𝕜 ↦ ∑ i, deriv (φ i) (z i) • (proj i : (ι → 𝕜) →L[𝕜] 𝕜))
      (∑ i, (deriv (deriv (φ i)) (y i) • (proj i : (ι → 𝕜) →L[𝕜] 𝕜)).smulRight
        (proj i : (ι → 𝕜) →L[𝕜] 𝕜)) y := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h := ((hφ i).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h' : HasFDerivAt (fun z : ι → 𝕜 ↦ deriv (φ i) (z i))
        (deriv (deriv (φ i)) (y i) • (proj i : (ι → 𝕜) →L[𝕜] 𝕜)) y :=
      -- The inner function is named, since unification cannot split the composite itself.
      HasDerivAt.comp_hasFDerivAt (f := fun z : ι → 𝕜 ↦ z i) y h.hasDerivAt
        (hasFDerivAt_apply i y)
    exact h'.smul_const (proj i : (ι → 𝕜) →L[𝕜] 𝕜)
  rw [(fderiv_sum_comp_eval_eventuallyEq fun i ↦ (hφ i).of_le one_le_two).fderiv_eq, hd.fderiv]
  simp [mul_comm, mul_left_comm]

end SumCompEval

/-- The second derivative of the directional derivative `y ↦ Dg(y) v` of a `C³` map `g` is the
third derivative of `g`, evaluated at `v`. -/
theorem fderiv_fderiv_fderiv_apply {g : E → F} {x : E} (hg : ContDiffAt 𝕜 3 g x) (v a b : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ fderiv 𝕜 g y v) x a b =
      fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) x a b v := by
  have hDg : ContDiffAt 𝕜 2 (fderiv 𝕜 g) x := hg.fderiv_right (m := 2) (by norm_num)
  have hD2 : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) x :=
    (hDg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv : ContDiffAt 𝕜 2 (fun y ↦ fderiv 𝕜 g y v) x := hDg.clm_apply contDiffAt_const
  have hfirst : (fun y ↦ fderiv 𝕜 (fun y ↦ fderiv 𝕜 g y v) y b) =ᶠ[𝓝 x]
      fun y ↦ fderiv 𝕜 (fderiv 𝕜 g) y b v := by
    have hev : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 2 (fderiv 𝕜 g) y := hDg.eventually (by simp)
    filter_upwards [hev] with y hy
    exact fderiv_clm_apply_const_apply (hy.differentiableAt (by norm_num)) v b
  rw [← fderiv_clm_apply_const_apply ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)), hfirst.fderiv_eq, fderiv_clm_apply (hD2.clm_apply (differentiableAt_const b))
    (differentiableAt_const v)]
  simp [fderiv_clm_apply_const_apply hD2]

/-- **Mixed directional derivatives commute.** For a map that is `C^{minSmoothness 𝕜 2}` at `x`
(so `C²` over `ℝ` or `ℂ`), the derivative in the direction `w` of `y ↦ Dg(y) v` equals the
derivative in the direction `v` of `y ↦ Dg(y) w`. -/
theorem fderiv_fderiv_apply_comm {n : WithTop ℕ∞} {g : E → F} {x : E}
    (hg : ContDiffAt 𝕜 n g x) (hn : minSmoothness 𝕜 2 ≤ n) (v w : E) :
    fderiv 𝕜 (fun y ↦ fderiv 𝕜 g y v) x w = fderiv 𝕜 (fun y ↦ fderiv 𝕜 g y w) x v := by
  have hD : DifferentiableAt 𝕜 (fderiv 𝕜 g) x :=
    (hg.fderiv_right (m := 1) ((by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2).trans
      (le_minSmoothness.trans hn))).differentiableAt one_ne_zero
  rw [fderiv_clm_apply_const_apply hD, fderiv_clm_apply_const_apply hD]
  exact (hg.isSymmSndFDerivAt hn).eq w v

/-- A second directional derivative is bounded by the second iterated derivative: if `fderiv 𝕜 g`
is differentiable at `x`, the derivative in the direction `w` of `y ↦ Dg(y) v` has norm at most
`‖D²g(x)‖ ‖v‖ ‖w‖`. -/
theorem norm_fderiv_fderiv_apply_le {g : E → F} {x : E}
    (hg : DifferentiableAt 𝕜 (fderiv 𝕜 g) x) (v w : E) :
    ‖fderiv 𝕜 (fun y ↦ fderiv 𝕜 g y v) x w‖ ≤ ‖iteratedFDeriv 𝕜 2 g x‖ * ‖v‖ * ‖w‖ := by
  rw [fderiv_clm_apply_const_apply hg, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
    mul_assoc, mul_comm ‖v‖, ← mul_assoc]
  exact (fderiv 𝕜 (fderiv 𝕜 g) x).le_opNorm₂ w v

/-- Over `ℝ` or `ℂ`, at every point and with no differentiability assumption, the derivative of `f`
vanishes or the second derivative of `f` is symmetric. -/
theorem fderiv_eq_zero_or_isSymmSndFDerivAt [IsRCLikeNormedField 𝕜] (f : E → F) (x : E) :
    fderiv 𝕜 f x = 0 ∨ IsSymmSndFDerivAt 𝕜 f x := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  by_cases hD : DifferentiableAt 𝕜 (fderiv 𝕜 f) x
  · -- The derivative is nonzero near `x` by continuity, so `f` is differentiable there.
    exact second_derivative_symmetric_of_eventually ((hD.continuousAt.eventually_ne h).mono
      fun _ hy ↦ (differentiableAt_of_fderiv_ne_zero hy).hasFDerivAt) hD.hasFDerivAt
  · exact fun v w ↦ by simp [fderiv_zero_of_not_differentiableAt hD]

open scoped Matrix in
/-- **An antisymmetric matrix annihilates a second derivative.** For a map that is
`C^{minSmoothness 𝕜 2}` at `x` (so `C²` over `ℝ` or `ℂ`), directions `v i` and a matrix `A` with
`Aᵀ = -A`, the contraction `∑ᵢⱼ Aᵢⱼ D²g(x)(vⱼ, vᵢ)` vanishes: the second derivative is symmetric. -/
theorem sum_sum_smul_fderiv_fderiv_apply_eq_zero_of_transpose_eq_neg [CharZero 𝕜]
    {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} {g : E → F} {x : E} (hg : ContDiffAt 𝕜 n g x)
    (hn : minSmoothness 𝕜 2 ≤ n) (v : ι → E) {A : Matrix ι ι 𝕜} (hA : Aᵀ = -A) :
    ∑ i, ∑ j, A i j • fderiv 𝕜 (fderiv 𝕜 g) x (v j) (v i) = 0 := by
  have hAij : ∀ i j, A j i = -A i j := fun i j ↦ congrFun (congrFun hA i) j
  refine Finset.sum_sum_eq_zero_of_diag _ (fun i _ ↦ ?_) fun i _ j _ _ ↦ ?_
  · simp [show A i i = 0 from self_eq_neg.1 (hAij i i)]
  · rw [hAij, (hg.isSymmSndFDerivAt hn).eq (v i) (v j), neg_smul, neg_add_cancel]

open scoped Matrix in
/-- **The double divergence of an antisymmetric matrix field vanishes.** Let `K` be a matrix
field whose entries are `C^{minSmoothness 𝕜 2}` at `x` (so `C²` over `ℝ` or `ℂ`) and whose values
are antisymmetric, `Kᵀ = -K`, near `x`. Then, for directions `v i`,
`∑ᵢ ∂ᵢ (∑ⱼ ∂ⱼ Kᵢⱼ) = 0` at `x`, where `∂ᵢ` differentiates in the direction `v i`. -/
theorem sum_fderiv_sum_fderiv_apply_eq_zero_of_transpose_eq_neg [CharZero 𝕜]
    {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} {K : E → Matrix ι ι F} {x : E}
    (hK : ∀ i j, ContDiffAt 𝕜 n (fun z ↦ K z i j) x) (hn : minSmoothness 𝕜 2 ≤ n)
    (hKt : ∀ᶠ z in 𝓝 x, (K z)ᵀ = -K z) (v : ι → E) :
    ∑ i, fderiv 𝕜 (fun y ↦ ∑ j, fderiv 𝕜 (fun z ↦ K z i j) y (v j)) x (v i) = 0 := by
  have hdd : ∀ i j, DifferentiableAt 𝕜 (fderiv 𝕜 fun z ↦ K z i j) x := fun i j ↦
    ((hK i j).fderiv_right (m := 1) ((by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2).trans
      (le_minSmoothness.trans hn))).differentiableAt one_ne_zero
  -- The second derivatives `Hᵢⱼ` of the entries are symmetric, and antisymmetric in `(i, j)`.
  have hneg : ∀ i j, fderiv 𝕜 (fderiv 𝕜 fun z ↦ K z j i) x =
      -fderiv 𝕜 (fderiv 𝕜 fun z ↦ K z i j) x := fun i j ↦ by
    have heq : (fun z ↦ K z j i) =ᶠ[𝓝 x] fun z ↦ -K z i j :=
      hKt.mono fun z hz ↦ by simpa using congrFun (congrFun hz i) j
    rw [(heq.fderiv.trans (Eventually.of_forall fun z ↦ fderiv_neg)).fderiv_eq, fderiv_fun_neg]
  rw [Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_fun_sum fun j _ ↦ (hdd i j).clm_apply (differentiableAt_const _), sum_apply]]
  simp_rw [fderiv_clm_apply_const_apply (hdd _ _)]
  refine Finset.sum_sum_eq_zero_of_diag _ (fun i _ ↦ ?_) fun i _ j _ _ ↦ ?_
  · have h := hneg i i
    rw [eq_neg_iff_add_eq_zero, ← two_smul 𝕜, smul_eq_zero] at h
    simp [h.resolve_left two_ne_zero]
  · rw [hneg i j, neg_apply, neg_apply, ((hK i j).isSymmSndFDerivAt hn).eq (v i) (v j),
      add_neg_cancel]

/-- The operator `∑ᵢⱼ aᵢⱼ D²g(vᵢ, vⱼ)` only sees the coefficients where the second derivative of
`g` is nonzero: if the points of `t` at which `D²g` is nonzero lie in `s`, and the coefficient
fields `a'` and `a` agree on `s`, then the two operators agree on `t`. -/
theorem eqOn_sum_sum_smul_fderiv_fderiv_apply {ι : Type*} [Fintype ι] {g : E → F}
    {a a' : E → Matrix ι ι 𝕜} {v : ι → E} {s t : Set E}
    (hst : Function.support (iteratedFDeriv 𝕜 2 g) ∩ t ⊆ s) (ha : Set.EqOn a' a s) :
    Set.EqOn (fun x ↦ ∑ i, ∑ j, a' x i j • fderiv 𝕜 (fderiv 𝕜 g) x (v i) (v j))
      (fun x ↦ ∑ i, ∑ j, a x i j • fderiv 𝕜 (fderiv 𝕜 g) x (v i) (v j)) t := by
  intro x hx
  by_cases hx' : x ∈ Function.support (iteratedFDeriv 𝕜 2 g)
  · simp only [ha (hst ⟨hx', hx⟩)]
  · have hzero (i j : ι) : fderiv 𝕜 (fderiv 𝕜 g) x (v i) (v j) = 0 := by
      simpa [iteratedFDeriv_two_apply] using
        congrArg (fun H ↦ H ![v i, v j]) (Function.notMem_support.1 hx')
    simp [hzero]

/-- **Homogeneity of the operator `∑ᵢⱼ aᵢⱼ D²g(vᵢ, vⱼ)` in its coefficients.** Multiplying the
coefficient field `a` by a scalar `c` multiplies the operator by `c`. -/
theorem sum_smul_fderiv_fderiv_smul_coefficients {ι : Type*} [Fintype ι] (c : 𝕜)
    (a : E → Matrix ι ι 𝕜) (v : ι → E) (g : E → F) :
    (fun x ↦ ∑ i, ∑ j, (c • a) x i j • fderiv 𝕜 (fderiv 𝕜 g) x (v i) (v j)) =
      c • fun x ↦ ∑ i, ∑ j, a x i j • fderiv 𝕜 (fderiv 𝕜 g) x (v i) (v j) := by
  ext x
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

/-- **The third derivative is symmetric in its last two directions.** For a map that is
`C^{minSmoothness 𝕜 3}` at `x` (so `C³` over `ℝ` or `ℂ`), differentiating the symmetry of the
second derivative near `x` gives `D³g(x)(a, b, c) = D³g(x)(a, c, b)`. -/
theorem fderiv_fderiv_fderiv_apply_comm {n : WithTop ℕ∞} {g : E → F} {x : E}
    (hg : ContDiffAt 𝕜 n g x) (hn : minSmoothness 𝕜 3 ≤ n) (a b c : E) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) x a b c = fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) x a c b := by
  obtain ⟨n', hn', hn'n, hn'top⟩ := exist_minSmoothness_le_ne_infty (m := 3) hn
  have hg' : ContDiffAt 𝕜 n' g x := hg.of_le hn'n
  have hD2 : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) x :=
    ((hg'.fderiv_right (m := 2) (le_minSmoothness.trans hn')).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hsymm : (fun y ↦ fderiv 𝕜 (fderiv 𝕜 g) y b c) =ᶠ[𝓝 x]
      fun y ↦ fderiv 𝕜 (fderiv 𝕜 g) y c b := by
    filter_upwards [hg'.eventually hn'top] with y hy
    exact hy.isSymmSndFDerivAt ((minSmoothness_monotone (by norm_num)).trans hn') b c
  have h := congrArg (fun L : E →L[𝕜] F ↦ L a) hsymm.fderiv_eq
  have hb : DifferentiableAt 𝕜 (fun y ↦ fderiv 𝕜 (fderiv 𝕜 g) y b) x :=
    hD2.clm_apply (differentiableAt_const b)
  have hc : DifferentiableAt 𝕜 (fun y ↦ fderiv 𝕜 (fderiv 𝕜 g) y c) x :=
    hD2.clm_apply (differentiableAt_const c)
  rwa [fderiv_clm_apply_const_apply hb, fderiv_clm_apply_const_apply hc,
    fderiv_clm_apply_const_apply hD2, fderiv_clm_apply_const_apply hD2] at h

/-- **Traces of the second derivative commute with differentiation.** For a map that is
`C^{minSmoothness 𝕜 3}` at `x` (so `C³` over `ℝ` or `ℂ`) and a finite family of directions `u`,
the derivative in the direction `v` of `y ↦ ∑ᵢ D²g(y)(uᵢ, uᵢ)` is `∑ᵢ D²(Dg(·) v)(x)(uᵢ, uᵢ)`:
both are traces of the symmetric third derivative. -/
theorem fderiv_sum_fderiv_fderiv_apply {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} {g : E → F}
    {x : E} (hg : ContDiffAt 𝕜 n g x) (hn : minSmoothness 𝕜 3 ≤ n) (u : ι → E) (v : E) :
    fderiv 𝕜 (fun y ↦ ∑ i, fderiv 𝕜 (fderiv 𝕜 g) y (u i) (u i)) x v =
      ∑ i, fderiv 𝕜 (fderiv 𝕜 fun y ↦ fderiv 𝕜 g y v) x (u i) (u i) := by
  have h3 : ContDiffAt 𝕜 3 g x := hg.of_le (le_minSmoothness.trans hn)
  have hDg : ContDiffAt 𝕜 (minSmoothness 𝕜 2) (fderiv 𝕜 g) x :=
    hg.fderiv_right (by rw [← minSmoothness_add]; exact hn)
  have hD2 : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) x :=
    ((h3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  rw [fderiv_fun_sum fun i _ ↦ (hD2.clm_apply (differentiableAt_const _)).clm_apply
    (differentiableAt_const _)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fderiv_fderiv_apply h3, fderiv_fderiv_fderiv_apply_comm hg hn,
    (hDg.isSymmSndFDerivAt le_rfl) (u i) v,
    fderiv_clm_apply (hD2.clm_apply (differentiableAt_const _)) (differentiableAt_const _),
    fderiv_clm_apply hD2 (differentiableAt_const _)]
  simp

/-- **Divergences commute with differentiation.** For a field `g` of continuous linear maps that is
`C^{minSmoothness 𝕜 2}` at `x` (so `C²` over `ℝ` or `ℂ`) and finite families `u` and `w`, the
derivative in the direction `v` of `y ↦ ∑ᵢ Dg(y)(uᵢ) wᵢ` is `∑ᵢ D(Dg(·)(v) wᵢ)(x)(uᵢ)`. -/
theorem fderiv_sum_fderiv_apply_apply {ι : Type*} [Fintype ι] {n : WithTop ℕ∞}
    {g : E → F →L[𝕜] G} {x : E} (hg : ContDiffAt 𝕜 n g x) (hn : minSmoothness 𝕜 2 ≤ n)
    (u : ι → E) (w : ι → F) (v : E) :
    fderiv 𝕜 (fun y ↦ ∑ i, fderiv 𝕜 g y (u i) (w i)) x v =
      ∑ i, fderiv 𝕜 (fun y ↦ fderiv 𝕜 g y v (w i)) x (u i) := by
  have hd (a : E) : DifferentiableAt 𝕜 (fun y ↦ fderiv 𝕜 g y a) x :=
    (hg.hasFDerivAt_fderiv_apply (le_minSmoothness.trans hn) a).differentiableAt
  rw [fderiv_fun_sum fun i _ ↦ (hd (u i)).clm_apply (differentiableAt_const _), sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_clm_apply_const_apply (hd (u i)), fderiv_clm_apply_const_apply (hd v),
    fderiv_fderiv_apply_comm hg hn]

/-- A constant multiple `c • u` is `Cⁿ` at `x` when `u` is `Cⁿ` at `x` or `c = 0`. -/
theorem contDiffAt_const_smul_of_imp {R : Type*} [Semiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] {n : WithTop ℕ∞} {c : R} {u : E → F} {x : E}
    (hu : c ≠ 0 → ContDiffAt 𝕜 n u x) : ContDiffAt 𝕜 n (c • u) x := by
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc, zero_smul]
    exact contDiffAt_const
  · exact (hu hc).const_smul c

/-- The second derivative of a constant multiple `c • g` is `c` times the second derivative of
`g`. No regularity is needed. -/
theorem fderiv_fderiv_const_smul (c : 𝕜) (g : E → F) (x : E) :
    fderiv 𝕜 (fderiv 𝕜 (c • g)) x = c • fderiv 𝕜 (fderiv 𝕜 g) x := by
  rw [fderiv_const_smul_field, fderiv_const_smul_field (𝕜 := 𝕜) (f := fderiv 𝕜 g), Pi.smul_apply]

/-- The second derivative of a translate `v ↦ φ (v + y)` at `w` is that of `φ` at `w + y`. No
regularity is needed. -/
theorem fderiv_fderiv_comp_add_right (φ : E → F) (y w : E) :
    fderiv 𝕜 (fderiv 𝕜 fun v ↦ φ (v + y)) w = fderiv 𝕜 (fderiv 𝕜 φ) (w + y) := by
  have hD : (fderiv 𝕜 fun v ↦ φ (v + y)) = fun v ↦ fderiv 𝕜 φ (v + y) :=
    funext fun _ ↦ fderiv_comp_add_right y
  rw [hD, fderiv_comp_add_right]

/-- The derivative of the restriction `w ↦ f (x + w)` of `f` to a subspace `K`, translated to `x`,
is the derivative of `f` restricted to `K`. -/
theorem fderiv_comp_add_coe {K : Submodule 𝕜 E} {f : E → F} {x : E} {y : K}
    (hf : DifferentiableAt 𝕜 f (x + y)) :
    fderiv 𝕜 (fun w : K ↦ f (x + w)) y = (fderiv 𝕜 f (x + y)).comp K.subtypeL :=
  (hf.hasFDerivAt.comp y ((K.subtypeL.hasFDerivAt).const_add x)).fderiv

/-- The second derivative of the restriction `w ↦ f (x + w)` of `f` to a subspace `K`, translated
to `x`, is the second derivative of `f` evaluated on vectors of `K`. -/
theorem fderiv_fderiv_comp_add_coe_apply {K : Submodule 𝕜 E} {f : E → F} {x : E} {y : K}
    (hf : ContDiffAt 𝕜 2 f (x + y)) (u w : K) :
    fderiv 𝕜 (fderiv 𝕜 fun w : K ↦ f (x + w)) y u w = fderiv 𝕜 (fderiv 𝕜 f) (x + y) u w := by
  have hψ : ContDiff 𝕜 2 fun w : K ↦ x + (w : E) := contDiff_const.add K.subtypeL.contDiff
  have hd : (fderiv 𝕜 fun w : K ↦ x + (w : E)) = fun _ ↦ K.subtypeL :=
    funext fun w ↦ ((K.subtypeL.hasFDerivAt).const_add x).fderiv
  have h := fderiv_fderiv_comp_apply (f := f) (φ := fun w : K ↦ x + (w : E)) hf hψ.contDiffAt u w
  rw [hd] at h
  simpa only [Function.comp_def, fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, add_zero,
    Submodule.subtypeL_apply] using h

/-- The second derivative of `y ↦ P y • v` is that of the scalar function `P`, times `v`. -/
theorem fderiv_fderiv_smul_const_apply {P : E → 𝕜} {x : E} (hP : ContDiffAt 𝕜 2 P x) (v : F)
    (u w : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ P y • v) x u w = fderiv 𝕜 (fderiv 𝕜 P) x u w • v := by
  have hfd : fderiv 𝕜 (fun y ↦ P y • v) =ᶠ[𝓝 x]
      fun y ↦ (StrongDual.smulRightL 𝕜 E F).flip v (fderiv 𝕜 P y) := by
    filter_upwards [hP.eventually (by simp)] with y hy
    exact fderiv_smul_const (hy.differentiableAt (by simp)) v
  rw [hfd.fderiv_eq, fderiv_fun_comp x
    ((StrongDual.smulRightL 𝕜 E F).flip v).differentiableAt
    (hP.hasFDerivAt_fderiv le_rfl).differentiableAt]
  simp

/-- Subtracting a continuous linear map does not change the second derivative, at a point near
which `g` is differentiable. -/
theorem fderiv_fderiv_sub_clm {g : E → F} {x : E} (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (L : E →L[𝕜] F) :
    fderiv 𝕜 (fderiv 𝕜 fun y => g y - L y) x = fderiv 𝕜 (fderiv 𝕜 g) x := by
  have h : (fderiv 𝕜 fun y => g y - L y) =ᶠ[𝓝 x] fun y => fderiv 𝕜 g y - L :=
    hg.mono fun y hy => by rw [fderiv_fun_sub hy L.differentiableAt, L.fderiv]
  rw [h.fderiv_eq, fderiv_sub_const]

/-- The second derivative of a sum of maps that are `C²` at `x` is the sum of their second
derivatives. -/
theorem fderiv_fderiv_add {u w : E → F} {x : E} (hu : ContDiffAt 𝕜 2 u x)
    (hw : ContDiffAt 𝕜 2 w x) :
    fderiv 𝕜 (fderiv 𝕜 (u + w)) x = fderiv 𝕜 (fderiv 𝕜 u) x + fderiv 𝕜 (fderiv 𝕜 w) x := by
  have h : fderiv 𝕜 (u + w) =ᶠ[𝓝 x] fderiv 𝕜 u + fderiv 𝕜 w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with y huy hwy
    exact fderiv_add (huy.differentiableAt (by simp)) (hwy.differentiableAt (by simp))
  rw [h.fderiv_eq, fderiv_add (hu.hasFDerivAt_fderiv le_rfl).differentiableAt
    (hw.hasFDerivAt_fderiv le_rfl).differentiableAt]

/-- The second derivative of a finite sum of maps that are `C²` at `x` is the sum of their second
derivatives. -/
theorem fderiv_fderiv_sum {ι : Type*} {s : Finset ι} {u : ι → E → F} {x : E}
    (hu : ∀ i ∈ s, ContDiffAt 𝕜 2 (u i) x) :
    fderiv 𝕜 (fderiv 𝕜 (∑ i ∈ s, u i)) x = ∑ i ∈ s, fderiv 𝕜 (fderiv 𝕜 (u i)) x := by
  have h : fderiv 𝕜 (∑ i ∈ s, u i) =ᶠ[𝓝 x] ∑ i ∈ s, fderiv 𝕜 (u i) := by
    filter_upwards [(eventually_all_finset s).2 fun i hi ↦ (hu i hi).eventually (by simp)]
      with y hy
    rw [Finset.sum_apply]
    exact fderiv_sum fun i hi ↦ (hy i hi).differentiableAt (by simp)
  rw [h.fderiv_eq, fderiv_sum fun i hi ↦ ((hu i hi).hasFDerivAt_fderiv le_rfl).differentiableAt]

/-- The second derivative of a difference of maps that are `C²` at `x` is the difference of their
second derivatives. -/
theorem fderiv_fderiv_sub {u w : E → F} {x : E} (hu : ContDiffAt 𝕜 2 u x)
    (hw : ContDiffAt 𝕜 2 w x) :
    fderiv 𝕜 (fderiv 𝕜 (u - w)) x = fderiv 𝕜 (fderiv 𝕜 u) x - fderiv 𝕜 (fderiv 𝕜 w) x := by
  have h : fderiv 𝕜 (u - w) =ᶠ[𝓝 x] fderiv 𝕜 u - fderiv 𝕜 w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with y huy hwy
    exact fderiv_sub (huy.differentiableAt (by simp)) (hwy.differentiableAt (by simp))
  rw [h.fderiv_eq, fderiv_sub (hu.hasFDerivAt_fderiv le_rfl).differentiableAt
    (hw.hasFDerivAt_fderiv le_rfl).differentiableAt]

/-- The third derivative of a sum of maps that are `C³` at `x` is the sum of their third
derivatives. -/
theorem fderiv_fderiv_fderiv_add {u w : E → F} {x : E} (hu : ContDiffAt 𝕜 3 u x)
    (hw : ContDiffAt 𝕜 3 w x) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 (u + w))) x =
      fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 u)) x + fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 w)) x := by
  have h : fderiv 𝕜 (fderiv 𝕜 (u + w)) =ᶠ[𝓝 x] fderiv 𝕜 (fderiv 𝕜 u) + fderiv 𝕜 (fderiv 𝕜 w) := by
    filter_upwards [(hu.of_le (m := 2) (by norm_num)).eventually (by simp),
      (hw.of_le (m := 2) (by norm_num)).eventually (by simp)] with y huy hwy
    exact fderiv_fderiv_add huy hwy
  rw [h.fderiv_eq, fderiv_add
    ((hu.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt
    ((hw.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt]

/-- The third derivative of a difference of maps that are `C³` at `x` is the difference of their
third derivatives. -/
theorem fderiv_fderiv_fderiv_sub {u w : E → F} {x : E} (hu : ContDiffAt 𝕜 3 u x)
    (hw : ContDiffAt 𝕜 3 w x) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 (u - w))) x =
      fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 u)) x - fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 w)) x := by
  have h : fderiv 𝕜 (fderiv 𝕜 (u - w)) =ᶠ[𝓝 x] fderiv 𝕜 (fderiv 𝕜 u) - fderiv 𝕜 (fderiv 𝕜 w) := by
    filter_upwards [(hu.of_le (m := 2) (by norm_num)).eventually (by simp),
      (hw.of_le (m := 2) (by norm_num)).eventually (by simp)] with y huy hwy
    exact fderiv_fderiv_sub huy hwy
  rw [h.fderiv_eq, fderiv_sub
    ((hu.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt
    ((hw.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt]

/-- The third derivative of a constant multiple `c • g` is `c` times the third derivative of `g`.
No regularity is needed. -/
theorem fderiv_fderiv_fderiv_const_smul (c : 𝕜) (g : E → F) (x : E) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 (c • g))) x = c • fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) x := by
  rw [fderiv_const_smul_field, fderiv_const_smul_field (𝕜 := 𝕜) (f := fderiv 𝕜 g),
    fderiv_const_smul_field (𝕜 := 𝕜) (f := fderiv 𝕜 (fderiv 𝕜 g)), Pi.smul_apply]

/-- The second derivative of a continuous linear map vanishes. -/
@[simp]
theorem _root_.ContinuousLinearMap.fderiv_fderiv (L : E →L[𝕜] F) : fderiv 𝕜 (fderiv 𝕜 L) = 0 := by
  rw [show fderiv 𝕜 L = fun _ ↦ L from funext fun _ ↦ L.fderiv, fderiv_fun_const]
  rfl

/-- The third derivative of a continuous linear map vanishes. -/
theorem _root_.ContinuousLinearMap.fderiv_fderiv_fderiv (L : E →L[𝕜] F) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 L)) = 0 := by
  rw [L.fderiv_fderiv, fderiv_zero]

/-- The second derivative of `y ↦ L (φ y)`, for a continuous linear map `L` and `φ` that is `C²` at
`b`, is `L` applied to the second derivative of `φ`: the second-order chain rule
`TauCeti.fderiv_fderiv_comp_apply` for a linear outer map. -/
theorem _root_.ContinuousLinearMap.fderiv_fderiv_comp_apply (L : E →L[𝕜] G) {φ : F → E} {b : F}
    (hφ : ContDiffAt 𝕜 2 φ b) (v w : F) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ L (φ y)) b v w = L (fderiv 𝕜 (fderiv 𝕜 φ) b v w) := by
  simpa [Function.comp_def] using TauCeti.fderiv_fderiv_comp_apply L.contDiff.contDiffAt hφ v w

/-- **The second-order product rule for a scalar multiple.** For a map `f` into a normed algebra
`𝕜'` and a map `g` into a `𝕜'`-module which are `C²` at `x`,
`D²(f • g)(v, w) = f D²g(v, w) + D²f(v, w) g + Df(v) Dg(w) + Df(w) Dg(v)`. -/
@[to_fun fderiv_fderiv_fun_smul_apply]
theorem fderiv_fderiv_smul_apply {𝕜' : Type*} [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] [Module 𝕜' F]
    [IsBoundedSMul 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {f : E → 𝕜'} {g : E → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (f • g)) x v w =
      f x • fderiv 𝕜 (fderiv 𝕜 g) x v w + fderiv 𝕜 (fderiv 𝕜 f) x v w • g x +
        fderiv 𝕜 f x v • fderiv 𝕜 g x w + fderiv 𝕜 f x w • fderiv 𝕜 g x v := by
  have hev : (fun y ↦ fderiv 𝕜 (f • g) y w) =ᶠ[𝓝 x]
      fun y ↦ f y • fderiv 𝕜 g y w + fderiv 𝕜 f y w • g y := by
    filter_upwards [(hf.of_le (m := 1) (by norm_num)).eventually (by simp),
      (hg.of_le (m := 1) (by norm_num)).eventually (by simp)] with y hfy hgy
    simp [fderiv_smul (hfy.differentiableAt one_ne_zero) (hgy.differentiableAt one_ne_zero)]
  have hfx := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hgx := (hg.differentiableAt (by norm_num)).hasFDerivAt
  rw [← fderiv_clm_apply_const_apply ((hf.smul hg).hasFDerivAt_fderiv le_rfl).differentiableAt w v,
    (((hfx.fun_smul (hg.hasFDerivAt_fderiv_apply le_rfl w)).add
      ((hf.hasFDerivAt_fderiv_apply le_rfl w).fun_smul hgx)).congr_of_eventuallyEq hev).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply]
  abel

/-- **The second-order product rule.** For maps `f` and `g` into a normed commutative algebra
which are `C²` at `x`,
`D²(f g)(v, w) = f D²g(v, w) + g D²f(v, w) + Df(v) Dg(w) + Dg(v) Df(w)`. This is the case
`𝕜' = F` of `TauCeti.fderiv_fderiv_smul_apply`. -/
@[to_fun fderiv_fderiv_fun_mul_apply]
theorem fderiv_fderiv_mul_apply {𝔸' : Type*} [NormedCommRing 𝔸'] [NormedAlgebra 𝕜 𝔸']
    {f g : E → 𝔸'} {x : E} (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (f * g)) x v w =
      f x * fderiv 𝕜 (fderiv 𝕜 g) x v w + g x * fderiv 𝕜 (fderiv 𝕜 f) x v w +
        fderiv 𝕜 f x v * fderiv 𝕜 g x w + fderiv 𝕜 g x v * fderiv 𝕜 f x w := by
  simp_rw [Pi.mul_def, ← smul_eq_mul, fderiv_fderiv_fun_smul_apply hf hg v w, smul_eq_mul]
  ring

/-- The third derivative of the cube `y ↦ ℓ y ^ 3` of a linear functional is
`(a, b, c) ↦ 6 * ℓ a * ℓ b * ℓ c` at every point. -/
@[simp]
theorem _root_.ContinuousLinearMap.fderiv_fderiv_fderiv_pow_three_apply (ℓ : E →L[𝕜] 𝕜)
    (x a b c : E) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 fun y ↦ ℓ y ^ 3)) x a b c = 6 * ℓ a * ℓ b * ℓ c := by
  set g : E → 𝕜 := fun y ↦ ℓ y ^ 3
  have hg : ContDiff 𝕜 3 g := by fun_prop
  have hd1 : Differentiable 𝕜 (fderiv 𝕜 g) :=
    (hg.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hd2 : Differentiable 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) :=
    ((hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero
  have h1 : ∀ c, (fun y ↦ fderiv 𝕜 g y c) = fun y ↦ 3 * ℓ c * ℓ y ^ 2 := fun c ↦ funext fun y ↦ by
    rw [(ℓ.hasFDerivAt.pow 3).fderiv]
    simp only [Nat.add_one_sub_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ b c, (fun y ↦ fderiv 𝕜 (fderiv 𝕜 g) y b c) = fun y ↦ 6 * ℓ b * ℓ c * ℓ y :=
    fun b c ↦ funext fun y ↦ by
      rw [← fderiv_clm_apply_const_apply (hd1 y), h1, ((ℓ.hasFDerivAt.pow 2).const_mul
        (3 * ℓ c)).fderiv]
      simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply,
        smul_eq_mul]
      ring
  rw [← fderiv_clm_apply_const_apply₂ (hd2 x), h2, (ℓ.hasFDerivAt.const_mul (6 * ℓ b * ℓ c)).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- **The derivative of a partition of unity by squares.** If `∑ₐ Jₐ²` is constant near `x` and
every `Jₐ` is differentiable at `x`, differentiating this identity in a direction `v` gives
`∑ₐ Jₐ ∂ᵥJₐ = 0` at `x`. -/
theorem sum_mul_fderiv_apply_eq_zero_of_sum_sq_eventuallyEq_const [NeZero (2 : 𝕜)] {α : Type*}
    {A : Finset α} {J : α → E → 𝕜} {x : E} {c : 𝕜} (hJ : ∀ a ∈ A, DifferentiableAt 𝕜 (J a) x)
    (hJA : (fun y ↦ ∑ a ∈ A, J a y ^ 2) =ᶠ[𝓝 x] fun _ ↦ c) (v : E) :
    ∑ a ∈ A, J a x * fderiv 𝕜 (J a) x v = 0 := by
  have hd : HasFDerivAt (fun y ↦ ∑ a ∈ A, J a y ^ 2)
      (∑ a ∈ A, (2 • J a x ^ (2 - 1)) • fderiv 𝕜 (J a) x) x :=
    HasFDerivAt.fun_sum fun a ha ↦ HasFDerivAt.pow (hJ a ha).hasFDerivAt 2
  have h := congrArg (fun L : E →L[𝕜] 𝕜 ↦ L v) (hd.fderiv.symm.trans hJA.fderiv_eq)
  simp only [fderiv_const_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum] at h
  exact (mul_eq_zero.1 h).resolve_left two_ne_zero

/-- **The second derivative of a partition of unity by squares.** If `∑ₐ Jₐ²` is constant near
`x` and every `Jₐ` is `C²` at `x`, differentiating this identity in the directions `v` and `w`
gives `∑ₐ (Jₐ D²Jₐ(v, w) + DJₐ(v) DJₐ(w)) = 0` at `x`. -/
theorem sum_mul_fderiv_fderiv_apply_add_fderiv_apply_mul_eq_zero_of_sum_sq_eventuallyEq_const
    [NeZero (2 : 𝕜)] {α : Type*} {A : Finset α} {J : α → E → 𝕜} {x : E} {c : 𝕜}
    (hJ : ∀ a ∈ A, ContDiffAt 𝕜 2 (J a) x)
    (hJA : (fun y ↦ ∑ a ∈ A, J a y ^ 2) =ᶠ[𝓝 x] fun _ ↦ c) (v w : E) :
    ∑ a ∈ A, (J a x * fderiv 𝕜 (fderiv 𝕜 (J a)) x v w +
      fderiv 𝕜 (J a) x v * fderiv 𝕜 (J a) x w) = 0 := by
  set G : E → 𝕜 := fun y ↦ ∑ a ∈ A, J a y * fderiv 𝕜 (J a) y w
  -- `G` is the derivative of `∑ₐ Jₐ²` in the direction `w`, up to a factor `2`; it vanishes
  -- near `x`.
  have hG : G =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have hdiff : ∀ᶠ y in 𝓝 x, ∀ a ∈ A, DifferentiableAt 𝕜 (J a) y :=
      (Filter.eventually_all_finset A).2 fun a ha ↦
        (((hJ a ha).of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun y hy ↦
          hy.differentiableAt one_ne_zero
    filter_upwards [hdiff, hJA.eventuallyEq_nhds] with y hy hS
    exact sum_mul_fderiv_apply_eq_zero_of_sum_sq_eventuallyEq_const hy hS w
  have hGd : HasFDerivAt G (∑ a ∈ A, (J a x • (fderiv 𝕜 (fderiv 𝕜 (J a)) x).flip w +
      fderiv 𝕜 (J a) x w • fderiv 𝕜 (J a) x)) x :=
    HasFDerivAt.fun_sum fun a ha ↦ ((hJ a ha).differentiableAt (by norm_num)).hasFDerivAt.mul
      ((hJ a ha).hasFDerivAt_fderiv_apply le_rfl w)
  have h := congrArg (fun L : E →L[𝕜] 𝕜 ↦ L v) (hGd.fderiv.symm.trans hG.fderiv_eq)
  simp only [fderiv_const_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **The second-order product rule at a point of a cutoff.** If `f` and `g` are `C²` on an open
set `s`, then the second-order product rule
`D²(f g)(v, w) = f D²g(v, w) + g D²f(v, w) + Df(v) Dg(w) + Dg(v) Df(w)` holds at every point
`x` which lies in `s` or outside the topological support of `f`: there both sides vanish, whatever
`f` and `g` are. -/
theorem fderiv_fderiv_mul_apply_of_mem_or_notMem_tsupport {f g : E → 𝕜} {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn 𝕜 2 f s) (hg : ContDiffOn 𝕜 2 g s) {x : E}
    (hx : x ∈ s ∨ x ∉ tsupport f) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (f * g)) x v w =
      f x * fderiv 𝕜 (fderiv 𝕜 g) x v w + g x * fderiv 𝕜 (fderiv 𝕜 f) x v w +
        fderiv 𝕜 f x v * fderiv 𝕜 g x w + fderiv 𝕜 g x v * fderiv 𝕜 f x w := by
  rcases hx with hx | hfx
  · exact fderiv_fderiv_mul_apply (hf.contDiffAt (hs.mem_nhds hx)) (hg.contDiffAt (hs.mem_nhds hx))
      v w
  · have hfgx : x ∉ tsupport (fderiv 𝕜 (f * g)) := fun h =>
      hfx ((tsupport_fderiv_subset 𝕜).trans tsupport_mul_subset_left h)
    have hf'x : x ∉ tsupport (fderiv 𝕜 f) := fun h => hfx (tsupport_fderiv_subset 𝕜 h)
    simp [image_eq_zero_of_notMem_tsupport hfx, fderiv_of_notMem_tsupport 𝕜 hfx,
      fderiv_of_notMem_tsupport 𝕜 hfgx, fderiv_of_notMem_tsupport 𝕜 hf'x]

/-- **The second-order product rule for a cutoff.** If `f` and `g` are `C²` on an open set `s`
containing the topological support of `f`, then the second-order product rule
`D²(f g)(v, w) = f D²g(v, w) + g D²f(v, w) + Df(v) Dg(w) + Dg(v) Df(w)` holds at every point:
off `s` both sides vanish, whatever `f` and `g` are there. -/
theorem fderiv_fderiv_mul_apply_of_tsupport_subset {f g : E → 𝕜} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn 𝕜 2 f s) (hfs : tsupport f ⊆ s) (hg : ContDiffOn 𝕜 2 g s) (x v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (f * g)) x v w =
      f x * fderiv 𝕜 (fderiv 𝕜 g) x v w + g x * fderiv 𝕜 (fderiv 𝕜 f) x v w +
        fderiv 𝕜 f x v * fderiv 𝕜 g x w + fderiv 𝕜 g x v * fderiv 𝕜 f x w :=
  fderiv_fderiv_mul_apply_of_mem_or_notMem_tsupport hs hf hg
    ((em (x ∈ s)).imp_right fun hx h => hx (hfs h)) v w

/-- The second derivative of a function of one variable is its second iterated derivative:
`D²φ(t)(a, b) = (a b) • φ''(t)`. -/
theorem fderiv_fderiv_apply_eq_smul_iteratedDeriv (φ : 𝕜 → F) (t a b : 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 φ) t a b = (a * b) • iteratedDeriv 2 φ t := by
  have h := iteratedFDeriv_two_apply (𝕜 := 𝕜) φ t ![a, b]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h
  simpa [Fin.prod_univ_two] using h.symm

/-- The third derivative of a function of one variable is its third iterated derivative:
`D³φ(t)(a, b, c) = (a b c) • φ'''(t)`. -/
theorem fderiv_fderiv_fderiv_apply_eq_smul_iteratedDeriv (φ : 𝕜 → F) (t a b c : 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 φ)) t a b c = (a * b * c) • iteratedDeriv 3 φ t := by
  have h := iteratedFDeriv_three_apply (𝕜 := 𝕜) φ t ![a, b, c]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h
  simpa [Fin.prod_univ_three, mul_assoc] using h.symm

/-- **The second derivative of a function of separated variables.** For continuous linear maps
`P : E → F` and `ℓ : E → 𝕜` and `C²` functions `φ` on `F` and `η` on `𝕜`, the second derivative
of `y ↦ φ(P y) η(ℓ y)` is
`D²φ(P v, P w) η + φ η'' ℓ v ℓ w + Dφ(P v) η' ℓ w + η' ℓ v Dφ(P w)`, all evaluated at `P y`
and `ℓ y`. -/
theorem fderiv_fderiv_mul_comp_apply {φ : F → 𝕜} {η : 𝕜 → 𝕜} (P : E →L[𝕜] F) (ℓ : E →L[𝕜] 𝕜)
    {y : E} (hφ : ContDiffAt 𝕜 2 φ (P y)) (hη : ContDiffAt 𝕜 2 η (ℓ y)) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y => φ (P y) * η (ℓ y)) y v w =
      φ (P y) * (ℓ v * ℓ w * iteratedDeriv 2 η (ℓ y)) +
        η (ℓ y) * fderiv 𝕜 (fderiv 𝕜 φ) (P y) (P v) (P w) +
        fderiv 𝕜 φ (P y) (P v) * (deriv η (ℓ y) * ℓ w) +
        deriv η (ℓ y) * ℓ v * fderiv 𝕜 φ (P y) (P w) := by
  have hφP : ContDiffAt 𝕜 2 (φ ∘ P) y := hφ.comp y P.contDiff.contDiffAt
  have hηℓ : ContDiffAt 𝕜 2 (η ∘ ℓ) y := hη.comp y ℓ.contDiff.contDiffAt
  have h := fderiv_fderiv_fun_mul_apply hφP hηℓ v w
  simp only [Function.comp_apply] at h
  rw [h, fderiv_fderiv_comp_apply hφ P.contDiff.contDiffAt,
    fderiv_fderiv_comp_apply hη ℓ.contDiff.contDiffAt,
    fderiv_comp y (hφ.differentiableAt two_ne_zero) P.differentiableAt,
    fderiv_comp y (hη.differentiableAt two_ne_zero) ℓ.differentiableAt,
    fderiv_fderiv_apply_eq_smul_iteratedDeriv]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv_fderiv, Pi.zero_apply,
    zero_apply, map_zero, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul]
  ring

/-- The second derivative of a scalar function of one variable, a map from `𝕜` to the linear forms
on `𝕜`, is invertible exactly when the second iterated derivative is nonzero. -/
theorem isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero {φ : 𝕜 → 𝕜} {t : 𝕜} :
    (fderiv 𝕜 (fderiv 𝕜 φ) t).IsInvertible ↔ iteratedDeriv 2 φ t ≠ 0 := by
  have h : fderiv 𝕜 (fderiv 𝕜 φ) t =
      (ContinuousLinearMap.toSpanSingletonCLE : 𝕜 ≃L[𝕜] 𝕜 →L[𝕜] 𝕜) ∘L
        ContinuousLinearMap.toSpanSingleton 𝕜 (iteratedDeriv 2 φ t) := by
    ext
    simpa using fderiv_fderiv_apply_eq_smul_iteratedDeriv φ t 1 1
  rw [h, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_toSpanSingleton_iff]

/-- The second derivative of a scalar function of one variable is invertible exactly when its
iterated `deriv` is nonzero. -/
theorem isInvertible_fderiv_fderiv_iff_deriv_deriv_ne_zero {φ : 𝕜 → 𝕜} {t : 𝕜} :
    (fderiv 𝕜 (fderiv 𝕜 φ) t).IsInvertible ↔ deriv (deriv φ) t ≠ 0 := by
  rw [isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero, iteratedDeriv_succ,
    iteratedDeriv_one]

/-- The second derivative of a function of one variable, evaluated at `(1, 1)`, is its iterated
`deriv`. No regularity is needed. -/
theorem fderiv_fderiv_apply_one_one (φ : 𝕜 → F) (t : 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 φ) t 1 1 = deriv (deriv φ) t := by
  simpa [iteratedDeriv_succ] using fderiv_fderiv_apply_eq_smul_iteratedDeriv φ t 1 1

/-- The third derivative of a function of one variable, evaluated at `(1, 1, 1)`, is its iterated
`deriv`. No regularity is needed. -/
theorem fderiv_fderiv_fderiv_apply_one_one_one (φ : 𝕜 → F) (t : 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 φ)) t 1 1 1 = deriv (deriv (deriv φ)) t := by
  have h := iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod (f := φ) (x := t)
    (m := fun _ : Fin 3 ↦ (1 : 𝕜))
  simpa [iteratedFDeriv_three_apply, iteratedDeriv_succ] using h

/-- Scalar post-composition with nonzero derivative preserves criticality. -/
@[simp]
theorem fderiv_scalar_comp_eq_zero_iff {f : E → 𝕜} {φ : 𝕜 → 𝕜} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (hφ' : deriv φ (f x) ≠ 0) :
    fderiv 𝕜 (φ ∘ f) x = 0 ↔ fderiv 𝕜 f x = 0 := by
  have hφ := differentiableAt_of_deriv_ne_zero hφ'
  rw [(hφ.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt).fderiv]
  constructor
  · intro h
    ext v
    have hv := congrArg (fun L : E →L[𝕜] 𝕜 ↦ L v) h
    simpa [hφ'] using hv
  · intro h
    ext v
    simp [h]

/-- **The second-order chain rule through a scalar.** If `f : E → 𝕜` is `C²` at `x` and
`φ : 𝕜 → F` is `C²` at `f x`, then
`D²(φ ∘ f)(v, w) = (Df(v) Df(w)) • φ''(f x) + D²f(v, w) • φ'(f x)`. -/
theorem fderiv_fderiv_scalar_comp_apply {f : E → 𝕜} {φ : 𝕜 → F} {x : E}
    (hφ : ContDiffAt 𝕜 2 φ (f x)) (hf : ContDiffAt 𝕜 2 f x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (φ ∘ f)) x v w =
      (fderiv 𝕜 f x v * fderiv 𝕜 f x w) • iteratedDeriv 2 φ (f x) +
        fderiv 𝕜 (fderiv 𝕜 f) x v w • deriv φ (f x) := by
  rw [fderiv_fderiv_comp_apply hφ hf, fderiv_fderiv_apply_eq_smul_iteratedDeriv,
    fderiv_eq_smul_deriv]

/-- At a critical point, scalar post-composition scales the second derivative by the
first derivative of the outer function. -/
theorem fderiv_fderiv_scalar_comp_of_fderiv_eq_zero {f : E → 𝕜} {φ : 𝕜 → 𝕜} {x : E}
    (hφ : ContDiffAt 𝕜 2 φ (f x)) (hf : ContDiffAt 𝕜 2 f x)
    (hc : fderiv 𝕜 f x = 0) :
    fderiv 𝕜 (fderiv 𝕜 (φ ∘ f)) x = deriv φ (f x) • fderiv 𝕜 (fderiv 𝕜 f) x := by
  ext v w
  simp [fderiv_fderiv_scalar_comp_apply hφ hf, hc, mul_comm]

/-- **The second derivative along a curve.** If `f` is `C²` at `γ t` and the curve `γ` is `C²` at
`t`, then `(f ∘ γ)''(t) = D²f(γ t)(γ'(t), γ'(t)) + Df(γ t)(γ''(t))`. -/
theorem iteratedDeriv_two_comp {f : E → F} {γ : 𝕜 → E} {t : 𝕜}
    (hf : ContDiffAt 𝕜 2 f (γ t)) (hγ : ContDiffAt 𝕜 2 γ t) :
    iteratedDeriv 2 (f ∘ γ) t =
      fderiv 𝕜 (fderiv 𝕜 f) (γ t) (deriv γ t) (deriv γ t) +
        fderiv 𝕜 f (γ t) (iteratedDeriv 2 γ t) := by
  have h := fderiv_fderiv_comp_apply hf hγ 1 1
  rw [fderiv_fderiv_apply_eq_smul_iteratedDeriv, fderiv_fderiv_apply_eq_smul_iteratedDeriv] at h
  simpa [fderiv_apply_one_eq_deriv] using h

/-- The first and second derivatives along the curve `σ ↦ (x + σ • ξ + σ ^ 2 • ν, y)`. -/
theorem _root_.ContDiffAt.deriv_and_deriv_deriv_comp_quadratic_prod {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {f : V × W → G} {x : V} {y : W} (hf : ContDiffAt 𝕜 2 f (x, y)) (ξ ν : V) :
    deriv (fun σ : 𝕜 ↦ f (x + σ • ξ + σ ^ 2 • ν, y)) 0 = fderiv 𝕜 f (x, y) (ξ, 0) ∧
    deriv (deriv fun σ : 𝕜 ↦ f (x + σ • ξ + σ ^ 2 • ν, y)) 0 =
      fderiv 𝕜 (fderiv 𝕜 f) (x, y) (ξ, 0) (ξ, 0) + fderiv 𝕜 f (x, y) ((2 : 𝕜) • ν, 0) := by
  set γ : 𝕜 → V × W := fun σ ↦ (x + σ • ξ + σ ^ 2 • ν, y)
  have hγ (σ : 𝕜) : HasDerivAt γ (ξ + ((2 : 𝕜) * σ) • ν, 0) σ := by
    simpa using HasDerivAt.prodMk ((((hasDerivAt_id σ).smul_const ξ).const_add x).add
      ((hasDerivAt_pow 2 σ).smul_const ν)) (hasDerivAt_const σ y)
  have hdγ : deriv γ = fun σ ↦ (ξ + ((2 : 𝕜) * σ) • ν, (0 : W)) := funext fun σ ↦ (hγ σ).deriv
  have h2γ : iteratedDeriv 2 γ 0 = ((2 : 𝕜) • ν, 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdγ]
    simpa using HasDerivAt.deriv (HasDerivAt.prodMk
      ((((hasDerivAt_id (0 : 𝕜)).const_mul (2 : 𝕜)).smul_const ν).const_add ξ)
      (hasDerivAt_const (0 : 𝕜) (0 : W)))
  have hγ0 : γ 0 = (x, y) := by simp [γ]
  have hf' : ContDiffAt 𝕜 2 f (γ 0) := hγ0 ▸ hf
  have hγc : ContDiffAt 𝕜 2 γ 0 := by fun_prop
  constructor
  · have h := fderiv_comp_deriv _ (hf'.differentiableAt two_ne_zero)
      (hγc.differentiableAt two_ne_zero)
    rw [hγ0, hdγ] at h
    simpa [γ, Function.comp_def] using h
  · have h := iteratedDeriv_two_comp hf' hγc
    rw [iteratedDeriv_succ, iteratedDeriv_one, h2γ, hdγ, hγ0] at h
    simpa [γ, Function.comp_def] using h

/-- **A line along which a map is affine is isotropic for its second derivative.** If `f` is `C²`
at `x` and `f (x + t • v) = f x + t • z` for all `t` near `0`, then `D²f(x)(v, v) = 0`. -/
theorem fderiv_fderiv_apply_self_eq_zero_of_eventually_eq_add_smul {f : E → F} {x v : E} {z : F}
    (hf : ContDiffAt 𝕜 2 f x) (hv : ∀ᶠ t in 𝓝 (0 : 𝕜), f (x + t • v) = f x + t • z) :
    fderiv 𝕜 (fderiv 𝕜 f) x v v = 0 := by
  have h := iteratedDeriv_two_comp (f := f) (γ := fun t : 𝕜 ↦ x + t • v) (t := 0)
    (by simpa using hf) (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  rw [(show f ∘ (fun t : 𝕜 ↦ x + t • v) =ᶠ[𝓝 0] fun t ↦ f x + t • z from hv).iteratedDeriv_eq]
    at h
  simp only [iteratedDeriv_two_const_add_smul, deriv_const_add_smul] at h
  simpa using h.symm

section RestrictScalars

variable {𝕜' E' F' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedSpace 𝕜' E'] [IsScalarTower 𝕜 𝕜' E']
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F'] [IsScalarTower 𝕜 𝕜' F']

/-- For a map which is `C²` over a larger field `𝕜'`, the second derivative over `𝕜` is the
second derivative over `𝕜'`. In particular, the real second derivative of a holomorphic map is
complex bilinear. -/
theorem _root_.ContDiffAt.fderiv_fderiv_restrictScalars_apply {g : E' → F'} {x : E'}
    (hg : ContDiffAt 𝕜' 2 g x) (v w : E') :
    fderiv 𝕜 (fderiv 𝕜 g) x v w = fderiv 𝕜' (fderiv 𝕜' g) x v w := by
  have h := congrArg (fun L ↦ L ![v, w]) (hg.restrictScalars_iteratedFDeriv (𝕜 := 𝕜))
  simpa [iteratedFDeriv_two_apply] using h.symm

end RestrictScalars

section Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {x : V}

/-- The real second derivative of the real part of a holomorphic function is the real part of its
complex second derivative. -/
theorem fderiv_fderiv_re_apply {g : V → ℂ} (hg : ContDiffAt ℂ 2 g x) (v w : V) :
    fderiv ℝ (fderiv ℝ fun z ↦ (g z).re) x v w = (fderiv ℂ (fderiv ℂ g) x v w).re := by
  have hre : ContDiffAt ℝ 2 Complex.re (g x) := Complex.reCLM.contDiff.contDiffAt
  have h := fderiv_fderiv_comp_apply hre (hg.restrict_scalars ℝ) v w
  have h1 : fderiv ℝ Complex.re = fun _ ↦ Complex.reCLM := funext fun _ ↦ Complex.reCLM.fderiv
  simp only [Function.comp_def] at h
  rw [h, h1, hg.fderiv_fderiv_restrictScalars_apply]
  simp

end Complex

/-- The first and second derivatives of a composition along a twice differentiable curve through a
point at which `f` is twice continuously differentiable. The first derivative formula holds near
`t`. -/
theorem _root_.ContDiffAt.hasDerivAt_comp_and_fderiv_apply {f : E → F} {g g' : 𝕜 → E} {g'' : E}
    {t : 𝕜} (hf : ContDiffAt 𝕜 2 f (g t)) (hg : ∀ᶠ τ in 𝓝 t, HasDerivAt g (g' τ) τ)
    (hg' : HasDerivAt g' g'' t) :
    (∀ᶠ τ in 𝓝 t, HasDerivAt (fun τ ↦ f (g τ)) (fderiv 𝕜 f (g τ) (g' τ)) τ) ∧
      HasDerivAt (fun τ ↦ fderiv 𝕜 f (g τ) (g' τ))
        (fderiv 𝕜 (fun x ↦ fderiv 𝕜 f x (g' t)) (g t) (g' t) + fderiv 𝕜 f (g t) g'') t := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hg.self_of_nhds.continuousAt.tendsto.eventually (hf.eventually (by simp)), hg]
      with τ hτf hτg
    exact (hτf.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt τ hτg
  · have h2 := hf.hasFDerivAt_fderiv le_rfl
    refine ((h2.comp_hasDerivAt t hg.self_of_nhds).clm_apply hg').congr_deriv ?_
    rw [fderiv_clm_apply_const_apply h2.differentiableAt]
    rfl

/-- If `f` is twice continuously differentiable at `g t` and affine along the twice differentiable
curve `g` near `t`, its first derivative along `g` at `t` is the affine slope and its second
derivative along `g` at `t` vanishes. -/
theorem _root_.ContDiffAt.fderiv_and_second_deriv_comp_of_eventuallyEq_affine {f : E → F}
    {g g' : 𝕜 → E} {g'' : E} {t : 𝕜} (hf : ContDiffAt 𝕜 2 f (g t))
    (hg : ∀ᶠ τ in 𝓝 t, HasDerivAt g (g' τ) τ) (hg' : HasDerivAt g' g'' t)
    {α β : F} (haff : ∀ᶠ τ in 𝓝 t, f (g τ) = α + τ • β) :
    fderiv 𝕜 f (g t) (g' t) = β ∧
      fderiv 𝕜 (fun x ↦ fderiv 𝕜 f x (g' t)) (g t) (g' t) + fderiv 𝕜 f (g t) g'' = 0 := by
  obtain ⟨hφ, hφ'⟩ := hf.hasDerivAt_comp_and_fderiv_apply hg hg'
  have hb : ∀ᶠ τ in 𝓝 t, fderiv 𝕜 f (g τ) (g' τ) = β := by
    filter_upwards [hφ, haff.eventually_nhds] with τ hτ hτaff
    exact hτ.unique (by
      simpa using (((hasDerivAt_id τ).smul_const β).const_add α).congr_of_eventuallyEq hτaff)
  exact ⟨hb.self_of_nhds, hφ'.unique ((hasDerivAt_const t β).congr_of_eventuallyEq hb)⟩

/-- The first and second derivatives along the line `τ ↦ w + τ • v` through a point at which
`f` is twice continuously differentiable. The first derivative formula holds near `t`. -/
theorem _root_.ContDiffAt.hasDerivAt_comp_add_smul_and_fderiv_apply {f : E → F}
    {w v : E} {t : 𝕜} (hf : ContDiffAt 𝕜 2 f (w + t • v)) :
    (∀ᶠ τ in 𝓝 t, HasDerivAt (fun τ ↦ f (w + τ • v)) (fderiv 𝕜 f (w + τ • v) v) τ) ∧
      HasDerivAt (fun τ ↦ fderiv 𝕜 f (w + τ • v) v) (fderiv 𝕜 (fderiv 𝕜 f) (w + t • v) v v) t := by
  have hline (τ : 𝕜) : HasDerivAt (fun τ : 𝕜 ↦ w + τ • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add w
  constructor
  · filter_upwards [(hline t).continuousAt.tendsto.eventually (hf.eventually (by simp))]
      with τ hτ
    exact (hτ.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt τ (hline τ)
  · exact hasDerivAt_fderiv_apply_line (hf.hasFDerivAt_fderiv le_rfl).differentiableAt v

end TauCeti

end
