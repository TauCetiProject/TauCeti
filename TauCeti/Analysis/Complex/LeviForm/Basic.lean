/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Extend
public import TauCeti.Analysis.Calculus.DerivativeTest
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.LinearAlgebra.Complex.Finrank
public import TauCeti.LinearAlgebra.Complex.LeviForm

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Topology.MetricSpace.ContinuousRadius

/-!
# The Levi form of a real function on a complex vector space

For a real-valued function `f` on a complex normed space `V`, the **Levi form** of `f` at `x` is
the Levi form `LinearMap.BilinForm.leviForm` of its real second derivative `D²f(x)`:
the sesquilinear form `leviForm f x` whose real and imaginary parts are

`Re (leviForm f x v w) = (D²f(x)(v, w) + D²f(x)(I • v, I • w)) / 4`,
`Im (leviForm f x v w) = (D²f(x)(I • v, w) - D²f(x)(v, I • w)) / 4`.

In holomorphic coordinates `z_j = x_j + I y_j` with coordinate vectors `e_j`, its matrix entries
are the Wirtinger second derivatives, with the arguments reversed: for `C²` `f`,
`leviForm f x (e_k) (e_j) = ∂²f / ∂z_j ∂(conj z_k)`. For `C²` `f` its diagonal value
`leviForm f x v v` is the real number `(D²f(x)(v, v) + D²f(x)(I • v, I • v)) / 4`. Unlike the
real Hessian, which is intrinsic only at critical points, the Levi form transforms as a Hermitian
form under holomorphic changes of variables at every point. Positive definiteness of the Levi form
is strict plurisubharmonicity.

This file gives the calculus of the Levi form: its value on the diagonal in terms of the Hessian
quadratic form, Hermitian symmetry, the sum rule, the product rule, the rule for post-composition
with a function of one real variable, invariance under holomorphic maps, and the vanishing of the
Levi form of the real part of a holomorphic function.

It also shows that strict positivity of the Levi form survives small `C²` perturbations. The
real part of the Levi diagonal moves by at most `‖D²g(y) - D²f(x)‖ ‖v‖² / 2` when `(f, x)` is
replaced by `(g, y)`. On a finite-dimensional space a Levi form which depends continuously on
the point and is positive definite at every point of a compact set has a uniform lower bound
`c ‖v‖²` there, and the set of continuous bilinear forms with positive definite Levi form is open.
Consequently, for `f` whose second derivative is continuous on a set `U`, strict Levi positivity
of `f` on `U` is open in the fine (Whitney) `C²` topology: it survives every perturbation whose
second derivative stays within a continuous positive tolerance `ε(x)` of that of `f`.

Finally, it gives the inertia of a Levi flat function, such as the real part of a holomorphic
function.

## Main definitions

* `TauCeti.leviForm f x`: the Levi form of `f : V → ℝ` at `x`.
* `ContinuousLinearMap.imLeviFormL V`: the imaginary part of the Levi form of a continuous real
  bilinear form `B`, as a continuous linear map of `B`.
* `TauCeti.imLeviFormCLM f x`: the imaginary part of the Levi form of `f` at `x`, as a continuous
  real bilinear form.

## Main results

* `ContinuousAt.leviForm_apply`: the Levi form on fixed vectors is continuous wherever the second
  derivative is.
* `TauCeti.leviForm_apply_self`: the diagonal of the Levi form is one quarter of
  `Hess f(v, v) + Hess f(I • v, I • v)`.
* `TauCeti.re_leviForm_nonpos_of_isLocalMax`: at a local maximum, the Levi form is nonpositive
  on every diagonal.
* `TauCeti.isSymm_leviForm`: the Levi form of a `C²` function is Hermitian.
* `TauCeti.leviForm_add`, `TauCeti.leviForm_sum`, `TauCeti.leviForm_neg`,
  `TauCeti.leviForm_smul`: the Levi form is real linear in the function.
* `TauCeti.imLeviFormCLM_add`, `TauCeti.imLeviFormCLM_neg`, `TauCeti.imLeviFormCLM_smul`: so is
  its imaginary part.
* `TauCeti.leviForm_const`: the Levi form vanishes on constants.
* `TauCeti.leviForm_I_smul_I_smul`: the Levi form is invariant under `I • ·` in both arguments.
* `TauCeti.leviForm_mul_apply`: the product rule
  `L(f g) = f L g + g L f + (conj (∂f) ⊗ ∂g + conj (∂g) ⊗ ∂f)`.
* `TauCeti.leviForm_scalar_comp_apply`: the composition rule
  `L(φ ∘ f) = φ'(f) L f + φ''(f) conj (∂f) ⊗ ∂f`, and
  `TauCeti.le_re_leviForm_scalar_comp_apply_self`: where `φ'' ≥ 0`, the diagonal of `L(φ ∘ f)`
  dominates `φ'(f)` times the diagonal of `L f`.
* `TauCeti.leviForm_comp_apply`: invariance under holomorphic maps,
  `L(f ∘ g)(v, w) = L f(Dg v, Dg w)`; in particular the Levi form transforms as a Hermitian form
  under holomorphic changes of coordinates.
* `TauCeti.hessianQuadraticForm_re`, `TauCeti.leviForm_re_eq_zero`: the real Hessian of the real
  part of a holomorphic function is the real part of its complex Hessian, and its Levi form
  vanishes (it is pluriharmonic).
* `TauCeti.leviForm_log_norm_sq_eq_zero`: `log ‖g‖²` is pluriharmonic where the holomorphic
  function `g` does not vanish.
* `TauCeti.leviForm_comp_apply_of_eventuallyEq_add_log_norm_sq`: a holomorphic map carries the
  Levi form of `ψ` to that of `φ` when its pullback of `φ` is `ψ + log ‖h‖²` for a holomorphic,
  nonvanishing `h`.
* `TauCeti.abs_re_leviForm_apply_self_sub_le`: the Levi diagonal is Lipschitz in the second
  derivative, with constant `‖v‖² / 2`.
* `IsCompact.exists_pos_mul_sq_norm_le_re_leviForm`: a continuous family of bilinear forms whose
  Levi forms are positive definite on a compact set has a uniform lower bound `c ‖v‖²` there.
* `IsCompact.exists_pos_forall_sub_mul_sq_norm_le_re_leviForm`: for `f` with second derivative
  continuous on a compact set `K` and Levi form positive definite there, the Levi form has a
  uniform lower bound `c ‖v‖²` on `K`, which a perturbation lowers by at most half the change of
  the second derivative.
* `TauCeti.isOpen_setOf_forall_re_leviForm_toBilinForm_pos`: positive definiteness of the Levi
  form is an open condition on continuous bilinear forms.
* `TauCeti.exists_continuousOn_pos_forall_re_leviForm_pos`: strict Levi positivity is open in the
  fine `C²` topology, with a continuous positive tolerance function.
* `TauCeti.morseIndex_neg_eq_of_leviForm_eq_zero`,
  `TauCeti.morseIndex_eq_finrank_of_leviForm_eq_zero`: if the Levi form vanishes, then
  multiplication by `I` exchanges the positive and negative directions of the Hessian, so a
  nondegenerate Hessian has Morse index the complex dimension.

Here `∂f = (Df(x)(·) - I * Df(x)(I • ·)) / 2` is the complex-linear part of the real
differential. The statements use the complex-linear extension
`StrongDual.extendRCLike (Df(x)) = 2 ∂f`, which accounts for their factor `1/4`.

## References

* R. Hain, *Notes on the Morse theory of complex manifolds*.
* L. Hörmander, *An introduction to complex analysis in several variables*, Chapter II.
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 7.
-/

public section

open Complex ComplexConjugate Filter Metric Set Topology

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {f g : V → ℝ} {x : V}

/-- The **Levi form** of a real function `f` at `x`: the sesquilinear form
`(D²f(x)(v, w) + D²f(x)(I • v, I • w) + I * (D²f(x)(I • v, w) - D²f(x)(v, I • w))) / 4`,
conjugate-linear in `v` and complex-linear in `w`. Its matrix entries in holomorphic coordinates
are the Wirtinger derivatives, with the arguments reversed: for `C²` `f` and coordinate vectors
`e_j`, `leviForm f x (e_k) (e_j) = ∂²f / ∂z_j ∂(conj z_k)`. -/
noncomputable def leviForm (f : V → ℝ) (x : V) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  (fderiv ℝ (fderiv ℝ f) x).toBilinForm.leviForm

theorem leviForm_def (f : V → ℝ) (x : V) :
    leviForm f x = (fderiv ℝ (fderiv ℝ f) x).toBilinForm.leviForm :=
  (rfl)

/-- The real part of the Levi form. -/
@[simp]
theorem re_leviForm_apply (f : V → ℝ) (x v w : V) :
    (leviForm f x v w).re =
      (fderiv ℝ (fderiv ℝ f) x v w + fderiv ℝ (fderiv ℝ f) x (I • v) (I • w)) / 4 := by
  simp [leviForm_def]

/-- The imaginary part of the Levi form. -/
@[simp]
theorem im_leviForm_apply (f : V → ℝ) (x v w : V) :
    (leviForm f x v w).im =
      (fderiv ℝ (fderiv ℝ f) x (I • v) w - fderiv ℝ (fderiv ℝ f) x v (I • w)) / 4 := by
  simp [leviForm_def]

/-- The Levi form of `f`, evaluated on fixed vectors, is continuous at a point where the second
derivative of `f` is continuous. -/
theorem _root_.ContinuousAt.leviForm_apply (h : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x)
    (v w : V) : ContinuousAt (fun y ↦ leviForm f y v w) x := by
  have hD (v' w' : V) : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ f) y v' w') x :=
    (h.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hre : ContinuousAt (fun y ↦ (leviForm f y v w).re) x := by
    simp only [re_leviForm_apply]
    exact ((hD _ _).add (hD _ _)).div_const _
  have him : ContinuousAt (fun y ↦ (leviForm f y v w).im) x := by
    simp only [im_leviForm_apply]
    exact ((hD _ _).sub (hD _ _)).div_const _
  simpa only [Function.comp_def, Pi.add_def, re_add_im] using
    (continuous_ofReal.continuousAt.comp hre).add
      ((continuous_ofReal.continuousAt.comp him).mul_const I)

variable (V) in
/-- The imaginary part of the Levi form of a continuous real bilinear form `B`, as a continuous
linear map of `B`: it sends `B` to `(v, w) ↦ (B (I • v) w - B v (I • w)) / 4`. -/
noncomputable def _root_.ContinuousLinearMap.imLeviFormL :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ where
  toFun B := (4 : ℝ)⁻¹ • (B.comp (ContinuousLinearMap.lsmul ℝ ℂ I) -
    (B.flip.comp (ContinuousLinearMap.lsmul ℝ ℂ I)).flip)
  map_add' B C := by
    ext v w
    simp
    ring
  map_smul' r B := by
    ext v w
    simp
    ring
  cont := by
    have hflip := (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous
    exact ((continuous_id.clm_comp continuous_const).sub
      (hflip.comp (hflip.clm_comp continuous_const))).const_smul (4 : ℝ)⁻¹

/-- The imaginary part of the Levi form of `B` in terms of composition with `I • ·` in each of the
two arguments. -/
theorem _root_.ContinuousLinearMap.imLeviFormL_def (B : V →L[ℝ] V →L[ℝ] ℝ) :
    ContinuousLinearMap.imLeviFormL V B =
      (4 : ℝ)⁻¹ • (B.comp (ContinuousLinearMap.lsmul ℝ ℂ I) -
        (B.flip.comp (ContinuousLinearMap.lsmul ℝ ℂ I)).flip) :=
  (rfl)

/-- The bilinear form `ContinuousLinearMap.imLeviFormL V B` is the imaginary part of the Levi form
of `B`. -/
@[simp]
theorem _root_.ContinuousLinearMap.imLeviFormL_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    ContinuousLinearMap.imLeviFormL V B v w = (B.toBilinForm.leviForm v w).im := by
  rw [ContinuousLinearMap.imLeviFormL_def]
  simp [div_eq_inv_mul]

/-- The imaginary part `(v, w) ↦ Im L_f(x)(v, w)` of the Levi form of `f : V → ℝ` at `x`, as a
continuous real bilinear form: `(D²f(I • v, w) - D²f(v, I • w)) / 4`. -/
noncomputable def imLeviFormCLM (f : V → ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ContinuousLinearMap.imLeviFormL V (fderiv ℝ (fderiv ℝ f) x)

/-- `TauCeti.imLeviFormCLM f x` is `ContinuousLinearMap.imLeviFormL` of the second derivative. -/
theorem imLeviFormCLM_def (f : V → ℝ) (x : V) :
    imLeviFormCLM f x = ContinuousLinearMap.imLeviFormL V (fderiv ℝ (fderiv ℝ f) x) :=
  (rfl)

/-- The bilinear form `TauCeti.imLeviFormCLM f x` is the imaginary part of the Levi form. -/
@[simp]
theorem imLeviFormCLM_apply (f : V → ℝ) (x v w : V) :
    imLeviFormCLM f x v w = (leviForm f x v w).im := by
  rw [imLeviFormCLM_def, ContinuousLinearMap.imLeviFormL_apply, leviForm_def]

/-- On an open set where `f` is `C²`, the imaginary part of its Levi form depends continuously on
the point. -/
theorem continuousOn_imLeviFormCLM {s : Set V} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) :
    ContinuousOn (imLeviFormCLM f) s :=
  (ContinuousLinearMap.imLeviFormL V).continuous.comp_continuousOn
    ((hf.fderiv_of_isOpen hs (by norm_num)).continuousOn_fderiv_of_isOpen hs le_rfl)

/-- The imaginary part of the Levi form of a constant function vanishes. -/
@[simp]
theorem imLeviFormCLM_const (c : ℝ) (x : V) : imLeviFormCLM (fun _ : V ↦ c) x = 0 := by
  simp [imLeviFormCLM_def]

/-- **The diagonal of the Levi form.** For a `C²` function, `leviForm f x v v` is the real number
`(Hess f(v, v) + Hess f(I • v, I • v)) / 4`. -/
theorem leviForm_apply_self (hf : ContDiffAt ℝ 2 f x) (v : V) :
    leviForm f x v v =
      ((hessianQuadraticForm f x v + hessianQuadraticForm f x (I • v)) / 4 : ℝ) := by
  have hB : (fderiv ℝ (fderiv ℝ f) x).toBilinForm.IsSymm := ⟨hf.isSymmSndFDerivAt (by simp)⟩
  rw [leviForm_def, LinearMap.BilinForm.leviForm_apply_self hB]
  simp

/-- At a local maximum of a real `C²` function, the Levi form is nonpositive on the diagonal. -/
theorem re_leviForm_nonpos_of_isLocalMax (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax f x) (v : V) : (leviForm f x v v).re ≤ 0 := by
  rw [re_leviForm_apply]
  have hnear := hf.eventually_differentiableAt (by norm_num)
  exact div_nonpos_of_nonpos_of_nonneg
    (add_nonpos (fderiv_fderiv_self_nonpos_of_isLocalMax hnear hmax v)
      (fderiv_fderiv_self_nonpos_of_isLocalMax hnear hmax (Complex.I • v))) (by norm_num)

/-- The Levi form of a `C²` function is Hermitian. -/
theorem isSymm_leviForm (hf : ContDiffAt ℝ 2 f x) : (leviForm f x).IsSymm := by
  have hB : (fderiv ℝ (fderiv ℝ f) x).toBilinForm.IsSymm := ⟨hf.isSymmSndFDerivAt (by simp)⟩
  exact LinearMap.BilinForm.isSymm_leviForm hB

/-- The Levi form depends only on the germ of the function at the point. -/
theorem leviForm_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) : leviForm f x = leviForm g x := by
  rw [leviForm_def, leviForm_def, hfg.fderiv.fderiv_eq]

/-- **The sum rule.** -/
theorem leviForm_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    leviForm (f + g) x = leviForm f x + leviForm g x := by
  ext v w
  apply Complex.ext <;> simp [fderiv_fderiv_add hf hg] <;> ring

/-- Negating a function negates its Levi form. -/
@[simp]
theorem leviForm_neg (f : V → ℝ) (x : V) : leviForm (-f) x = -leviForm f x := by
  have hfd : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  have h2 : fderiv ℝ (fderiv ℝ (-f)) x = -fderiv ℝ (fderiv ℝ f) x := by
    rw [hfd, fderiv_neg]
  ext v w
  apply Complex.ext <;> simp [h2] <;> ring

/-- The Levi form of a constant function vanishes. -/
@[simp]
theorem leviForm_const (c : ℝ) (x : V) : leviForm (fun _ : V ↦ c) x = 0 := by
  ext v w
  apply Complex.ext <;> simp

/-- The Levi form is real homogeneous in the function. -/
@[simp]
theorem leviForm_smul (a : ℝ) (f : V → ℝ) (x : V) :
    leviForm (a • f) x = (a : ℂ) • leviForm f x := by
  rw [leviForm_def, leviForm_def, fderiv_fderiv_const_smul, ← LinearMap.BilinForm.leviForm_smul]
  exact congrArg _ (map_smul ContinuousLinearMap.toLinearMap₁₂ a _)

/-- The Levi form is invariant under applying the complex structure `I • ·` to both arguments,
because it is sesquilinear. -/
theorem leviForm_I_smul_I_smul (f : V → ℝ) (x v w : V) :
    leviForm f x (I • v) (I • w) = leviForm f x v w := by
  simp [← mul_assoc]

/-- **The sum rule** for the imaginary part of the Levi form. -/
theorem imLeviFormCLM_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    imLeviFormCLM (f + g) x = imLeviFormCLM f x + imLeviFormCLM g x := by
  ext v w
  simp [leviForm_add hf hg]

/-- Negating a function negates the imaginary part of its Levi form. -/
@[simp]
theorem imLeviFormCLM_neg (f : V → ℝ) (x : V) : imLeviFormCLM (-f) x = -imLeviFormCLM f x := by
  ext v w
  simp

/-- The imaginary part of the Levi form is real homogeneous in the function. -/
@[simp]
theorem imLeviFormCLM_smul (a : ℝ) (f : V → ℝ) (x : V) :
    imLeviFormCLM (a • f) x = a • imLeviFormCLM f x := by
  ext v w
  simp

/-- **The sum rule** for finite sums. -/
theorem leviForm_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    leviForm (∑ i ∈ s, f i) x = ∑ i ∈ s, leviForm (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using leviForm_smul 0 (0 : V → ℝ) x
  | insert i s hi ih =>
    have hs : ContDiffAt ℝ 2 (∑ j ∈ s, f j) x := by
      simpa only [Finset.sum_fn] using
        ContDiffAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      leviForm_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **The product rule** for the Levi form. Writing `∂f` for the complex-linear extension
`StrongDual.extendRCLike` of the real differential `Df(x)`, the Levi form of `f g` at `x` is
`f(x) L g + g(x) L f + (conj (∂f v) ∂g w + conj (∂g v) ∂f w) / 4`. -/
theorem leviForm_mul_apply (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v w : V) :
    leviForm (f * g) x v w =
      f x * leviForm g x v w + g x * leviForm f x v w +
        (4 : ℂ)⁻¹ * (conj (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) v) *
            StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x) w +
          conj (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x) v) *
            StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) w) := by
  apply Complex.ext <;>
  simp [fderiv_fderiv_mul_apply hf hg, StrongDual.extendRCLike_apply] <;> ring

/-- **The composition rule** for post-composition with a function of one real variable. Writing
`∂f` for the complex-linear extension `StrongDual.extendRCLike` of `Df(x)`, the Levi form of
`φ ∘ f` at `x` is `φ'(f x) L f + φ''(f x) conj (∂f v) ∂f w / 4`. -/
theorem leviForm_scalar_comp_apply {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (f x))
    (hf : ContDiffAt ℝ 2 f x) (v w : V) :
    leviForm (φ ∘ f) x v w =
      deriv φ (f x) * leviForm f x v w +
        iteratedDeriv 2 φ (f x) * ((4 : ℂ)⁻¹ *
          (conj (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) v) *
            StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) w)) := by
  apply Complex.ext <;>
  simp [fderiv_fderiv_scalar_comp_apply hφ hf, StrongDual.extendRCLike_apply] <;> ring

/-- **Post-composition with a convex function.** If `φ'' ≥ 0` at `f x`, then the diagonal of the
Levi form of `φ ∘ f` dominates `φ'(f x)` times the diagonal of the Levi form of `f`. In particular,
if moreover `φ'(f x) > 0`, post-composition with `φ` preserves strict positivity of the Levi
form at `x`. -/
theorem le_re_leviForm_scalar_comp_apply_self {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (f x))
    (hf : ContDiffAt ℝ 2 f x) (hφ₂ : 0 ≤ iteratedDeriv 2 φ (f x)) (v : V) :
    deriv φ (f x) * (leviForm f x v v).re ≤ (leviForm (φ ∘ f) x v v).re := by
  simp only [re_leviForm_apply, fderiv_fderiv_scalar_comp_apply hφ hf, smul_eq_mul]
  nlinarith [mul_nonneg hφ₂ (add_nonneg (sq_nonneg (fderiv ℝ f x v))
    (sq_nonneg (fderiv ℝ f x (I • v))))]

/-- **Invariance under holomorphic maps.** If `g : W → V` is complex `C²` at `b` and `f` is real
`C²` at `g b`, then the Levi form of `f ∘ g` at `b` is the Levi form of `f` at `g b` evaluated on
the images under the complex derivative of `g`. The second derivative of `g` contributes to the
real Hessian of `f ∘ g` but not to its Levi form, because it is complex bilinear. -/
theorem leviForm_comp_apply {g : W → V} {b : W} (hf : ContDiffAt ℝ 2 f (g b))
    (hg : ContDiffAt ℂ 2 g b) (v w : W) :
    leviForm (f ∘ g) b v w = leviForm f (g b) (fderiv ℂ g b v) (fderiv ℂ g b w) := by
  have h1 (u : W) : fderiv ℝ g b u = fderiv ℂ g b u := by
    rw [(hg.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]
    rfl
  have h2 (u u' : W) : fderiv ℝ (fderiv ℝ g) b u u' = fderiv ℂ (fderiv ℂ g) b u u' :=
    hg.fderiv_fderiv_restrictScalars_apply u u'
  apply Complex.ext <;>
  simp [fderiv_fderiv_comp_apply hf (hg.restrict_scalars ℝ), h1, h2, smul_smul]
  ring

/-! ### The real part of a holomorphic function -/

/-- The Hessian quadratic form of the real part of a holomorphic function is the real part of its
complex Hessian. -/
theorem hessianQuadraticForm_re {g : V → ℂ} (hg : ContDiffAt ℂ 2 g x) (v : V) :
    hessianQuadraticForm (fun z ↦ (g z).re) x v = (fderiv ℂ (fderiv ℂ g) x v v).re := by
  rw [hessianQuadraticForm_apply, fderiv_fderiv_re_apply hg]

/-- **The real part of a holomorphic function is pluriharmonic**: its Levi form vanishes. -/
@[simp]
theorem leviForm_re_eq_zero {g : V → ℂ} (hg : ContDiffAt ℂ 2 g x) :
    leviForm (fun z ↦ (g z).re) x = 0 := by
  rw [leviForm_def, LinearMap.BilinForm.leviForm_eq_zero_iff]
  intro v w
  simp [fderiv_fderiv_re_apply hg]

/-- **`log ‖g‖²` is pluriharmonic** where the holomorphic function `g` does not vanish: its Levi
form vanishes. -/
theorem leviForm_log_norm_sq_eq_zero {g : V → ℂ} (hg : ContDiffAt ℂ 2 g x) (hx : g x ≠ 0) :
    leviForm (fun z ↦ Real.log (‖g z‖ ^ 2)) x = 0 := by
  -- Near `x`, `log ‖g‖² = 2 Re (log (g / g x)) + log ‖g x‖²`, and `g / g x` is near `1`.
  have hlog : ContDiffAt ℂ 2 (fun z ↦ log (g z / g x)) x :=
    (contDiffAt_log (by simp [hx])).comp x (hg.div_const _)
  have heq : (fun z ↦ Real.log (‖g z‖ ^ 2)) =ᶠ[𝓝 x]
      (2 : ℝ) • (fun z ↦ (log (g z / g x)).re) + fun _ ↦ Real.log (‖g x‖ ^ 2) := by
    filter_upwards [hg.continuousAt.eventually_ne hx] with z hz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hx), Real.log_pow]
    ring
  have hre : ContDiffAt ℝ 2 ((2 : ℝ) • fun z ↦ (log (g z / g x)).re) x :=
    ((reCLM.contDiff.contDiffAt.comp x (hlog.restrict_scalars ℝ)).const_smul (2 : ℝ))
  rw [leviForm_congr_of_eventuallyEq heq, leviForm_add hre contDiffAt_const, leviForm_smul,
    leviForm_re_eq_zero hlog, leviForm_const]
  simp

/-- **Potentials differing by a pluriharmonic `log ‖h‖²` have the same Levi form.** If the
pullback of `φ` along a holomorphic map `g` agrees near `b` with `ψ + log ‖h‖²` for a holomorphic
`h` with `h b ≠ 0`, then the Levi form of `φ` at `g b`, evaluated on the images of `v` and `w`
under the derivative of `g` at `b`, is the Levi form of `ψ` at `b` evaluated on `v` and `w`. -/
theorem leviForm_comp_apply_of_eventuallyEq_add_log_norm_sq {φ : V → ℝ} {g : W → V}
    {ψ : W → ℝ} {h : W → ℂ} {b : W} (hφ : ContDiffAt ℝ 2 φ (g b)) (hg : ContDiffAt ℂ 2 g b)
    (hψ : ContDiffAt ℝ 2 ψ b) (hh : ContDiffAt ℂ 2 h b) (hb : h b ≠ 0)
    (heq : φ ∘ g =ᶠ[𝓝 b] ψ + fun z ↦ Real.log (‖h z‖ ^ 2)) (v w : W) :
    leviForm φ (g b) (fderiv ℂ g b v) (fderiv ℂ g b w) = leviForm ψ b v w := by
  have hlog : ContDiffAt ℝ 2 (fun z ↦ Real.log (‖h z‖ ^ 2)) b :=
    ((hh.restrict_scalars ℝ).norm_sq ℂ).log (by positivity)
  rw [← leviForm_comp_apply hφ hg, leviForm_congr_of_eventuallyEq heq, leviForm_add hψ hlog,
    leviForm_log_norm_sq_eq_zero hh hb, add_zero]

/-! ### Perturbations of the Levi form -/

/-- The real part of the Levi diagonal of a continuous real bilinear form `B` is at most
`‖B‖ ‖v‖² / 2` in absolute value. -/
theorem _root_.ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
    (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    |(B.toBilinForm.leviForm v v).re| ≤ ‖B‖ * ‖v‖ ^ 2 / 2 := by
  have hI : ‖I • v‖ = ‖v‖ := by rw [norm_smul, norm_I, one_mul]
  have h₁ := B.le_opNorm₂ v v
  have h₂ := B.le_opNorm₂ (I • v) (I • v)
  rw [hI] at h₂
  rw [Real.norm_eq_abs] at h₁ h₂
  simp only [LinearMap.BilinForm.re_leviForm_apply, ContinuousLinearMap.toBilinForm_apply]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [abs_add_le (B v v) (B (I • v) (I • v))]

/-- The diagonal of the real part of the Levi form, `(B, v) ↦ re (L_B(v, v))`, is jointly continuous
in the continuous real bilinear form `B` and the vector `v`. -/
theorem continuous_re_leviForm_toBilinForm_apply_self :
    Continuous fun z : (V →L[ℝ] V →L[ℝ] ℝ) × V ↦ (z.1.toBilinForm.leviForm z.2 z.2).re := by
  simp only [LinearMap.BilinForm.re_leviForm_apply]
  have hvI : Continuous fun z : (V →L[ℝ] V →L[ℝ] ℝ) × V ↦ I • z.2 :=
    continuous_const_smul I |>.comp continuous_snd
  exact ((continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd).add
    ((continuous_fst.clm_apply hvI).clm_apply hvI) |>.div_const 4

private theorem re_leviForm_toBilinForm_apply_self_sub (B B' : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    (B.toBilinForm.leviForm v v).re - (B'.toBilinForm.leviForm v v).re =
      ((B - B').toBilinForm.leviForm v v).re := by
  simp only [LinearMap.BilinForm.re_leviForm_apply, ContinuousLinearMap.toBilinForm_apply,
    sub_apply]
  ring

/-- A lower bound `c ‖v‖²` for the Levi diagonal of `B₀` gives the lower bound
`(c - ‖B - B₀‖ / 2) ‖v‖²` for that of `B`. -/
private theorem sub_mul_sq_norm_le_re_leviForm_toBilinForm_apply_self
    {B B₀ : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} {v : V}
    (h : c * ‖v‖ ^ 2 ≤ (B₀.toBilinForm.leviForm v v).re) :
    (c - ‖B - B₀‖ / 2) * ‖v‖ ^ 2 ≤ (B.toBilinForm.leviForm v v).re := by
  have h₂ := (abs_le.1 (ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
    (B - B₀) v)).1
  rw [← re_leviForm_toBilinForm_apply_self_sub] at h₂
  linarith

/-- **The Levi diagonal is Lipschitz in the second derivative.** Replacing `f` at `x` by `g` at
`y` changes the real part of the Levi diagonal by at most `‖D²g(y) - D²f(x)‖ ‖v‖² / 2`. -/
theorem abs_re_leviForm_apply_self_sub_le (f g : V → ℝ) (x y v : V) :
    |(leviForm g y v v).re - (leviForm f x v v).re| ≤
      ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ ^ 2 / 2 := by
  rw [leviForm_def, leviForm_def, re_leviForm_toBilinForm_apply_self_sub]
  exact ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le _ v

/-- **Uniform Levi positivity on compact sets.** Let `B` be a family of continuous real bilinear
forms on a finite-dimensional complex space, continuous on a compact set `K`. If the Levi form of
every `B x`, `x ∈ K`, is positive definite, then it is bounded below by `c ‖v‖²` for a single
`c > 0`. -/
theorem _root_.IsCompact.exists_pos_mul_sq_norm_le_re_leviForm [FiniteDimensional ℂ V]
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {B : X → V →L[ℝ] V →L[ℝ] ℝ} (hB : ContinuousOn B K)
    (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < ((B x).toBilinForm.leviForm v v).re) :
    ∃ c > 0, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ((B x).toBilinForm.leviForm v v).re := by
  have := FiniteDimensional.proper ℂ V
  set φ : X × V → ℝ := fun p ↦ ((B p.1).toBilinForm.leviForm p.2 p.2).re
  have hS : IsCompact (K ×ˢ sphere (0 : V) 1) := hK.prod (isCompact_sphere 0 1)
  have hφ : ContinuousOn φ (K ×ˢ sphere (0 : V) 1) := by
    have h₁ : ContinuousOn (fun p : X × V ↦ B p.1) (K ×ˢ sphere (0 : V) 1) :=
      hB.comp continuousOn_fst fun p hp ↦ hp.1
    exact continuous_re_leviForm_toBilinForm_apply_self.comp_continuousOn
      (h₁.prodMk continuousOn_snd)
  -- The Levi diagonal is homogeneous of degree two, so a bound on unit vectors suffices.
  have hhom (c : ℝ) (x : X) (h : ∀ u ∈ sphere (0 : V) 1, c ≤ φ (x, u)) (v : V) :
      c * ‖v‖ ^ 2 ≤ ((B x).toBilinForm.leviForm v v).re := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
    have hsmul : φ (x, ‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * ((B x).toBilinForm.leviForm v v).re := by
      simp only [φ]
      rw [LinearMap.BilinForm.re_leviForm_smul_smul, inv_pow]
    have := h _ hu
    rw [hsmul, inv_mul_eq_div, le_div_iff₀ (by positivity)] at this
    linarith
  rcases (K ×ˢ sphere (0 : V) 1).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun x hx v ↦ hhom 1 x (fun u hu ↦ ?_) v⟩
    exact absurd (hempty.subset (mk_mem_prod hx hu)) (notMem_empty _)
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne hφ
  exact ⟨φ p, hpos p.1 hp.1 p.2 (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩),
    fun x hx v ↦ hhom _ x (fun u hu ↦ hmin (mk_mem_prod hx hu)) v⟩

/-- **Continuity of the Levi lower bound under `C²` perturbations on compact sets.** Let `f` have
second derivative continuous on a compact set `K` of a finite-dimensional complex space, with
positive definite Levi form at every point of `K`. Then there is `c > 0` such that, for every
function `g`, the Levi diagonal of `g` at `x ∈ K` is at least
`(c - ‖D²g(x) - D²f(x)‖ / 2) ‖v‖²`. In particular every `g` whose second derivative stays within
`2 c` of that of `f` on `K` has positive definite Levi form on `K`. -/
theorem _root_.IsCompact.exists_pos_forall_sub_mul_sq_norm_le_re_leviForm
    [FiniteDimensional ℂ V] {K : Set V} (hK : IsCompact K) {f : V → ℝ}
    (hf : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ f) x) K)
    (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < (leviForm f x v v).re) :
    ∃ c > 0, ∀ g : V → ℝ, ∀ x ∈ K, ∀ v,
      (c - ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x‖ / 2) * ‖v‖ ^ 2 ≤
        (leviForm g x v v).re := by
  simp only [leviForm_def] at hpos ⊢
  obtain ⟨c, hc, hle⟩ := hK.exists_pos_mul_sq_norm_le_re_leviForm hf hpos
  exact ⟨c, hc, fun g x hx v ↦ sub_mul_sq_norm_le_re_leviForm_toBilinForm_apply_self (hle x hx v)⟩

/-- **Positivity of the Levi form is an open condition.** On a finite-dimensional complex space,
the continuous real bilinear forms whose Levi form is positive definite form an open set. -/
theorem isOpen_setOf_forall_re_leviForm_toBilinForm_pos [FiniteDimensional ℂ V] :
    IsOpen {B : V →L[ℝ] V →L[ℝ] ℝ | ∀ v, v ≠ 0 → 0 < (B.toBilinForm.leviForm v v).re} := by
  refine (Metric.isOpen_iff (X := V →L[ℝ] V →L[ℝ] ℝ)).2 fun B₀ hB₀ ↦ ?_
  obtain ⟨c, hc, hle⟩ := isCompact_singleton.exists_pos_mul_sq_norm_le_re_leviForm
    continuousOn_id fun B hB ↦ by rw [mem_singleton_iff.1 hB]; exact hB₀
  refine ⟨2 * c, by positivity, fun B hB v hv ↦ ?_⟩
  have hB' : ‖B - B₀‖ < 2 * c := (dist_eq_norm B B₀).symm.trans_lt hB
  have h := sub_mul_sq_norm_le_re_leviForm_toBilinForm_apply_self (B := B) (B₀ := B₀) (hle B₀ rfl v)
  have : 0 < (c - ‖B - B₀‖ / 2) * ‖v‖ ^ 2 := mul_pos (by linarith) (by positivity)
  linarith

/-- **Strict Levi positivity is open in the fine `C²` topology.** Let `f` have second derivative
continuous on a set `U` of a finite-dimensional complex space, with positive definite Levi form at
every point of `U`. Then there is a tolerance `ε`, continuous and positive on `U`, such that the
Levi form of any function `g` is positive definite at each `x ∈ U` where
`‖D²g(x) - D²f(x)‖ < ε x`. -/
theorem exists_continuousOn_pos_forall_re_leviForm_pos [FiniteDimensional ℂ V] {U : Set V}
    {f : V → ℝ} (hf : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ f) x) U)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < (leviForm f x v v).re) :
    ∃ ε : V → ℝ, ContinuousOn ε U ∧ (∀ x ∈ U, 0 < ε x) ∧
      ∀ g : V → ℝ, ∀ x ∈ U,
        ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x‖ < ε x →
          ∀ v, v ≠ 0 → 0 < (leviForm g x v v).re := by
  simp only [leviForm_def] at hpos ⊢
  set S := {B : V →L[ℝ] V →L[ℝ] ℝ | ∀ v, v ≠ 0 → 0 < (B.toBilinForm.leviForm v v).re}
  have hS : IsOpen S := isOpen_setOf_forall_re_leviForm_toBilinForm_pos
  -- A margin of the open set `S` along the second derivative of `f`.
  obtain ⟨ε, hε, -, hεpos, hεS⟩ :=
    hS.exists_continuousOn_forall_dist_lt (G := fun x ↦ fderiv ℝ (fderiv ℝ f) x) hf
  exact ⟨ε, hε, fun x hx ↦ hεpos x (hpos x hx), fun g x _ hlt ↦
    hεS x (fderiv ℝ (fderiv ℝ g) x)
      ((dist_eq_norm (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ f) x)).trans_lt hlt)⟩

/-! ### Inertia of a Levi-flat function -/

/-- **Inertia of a Levi-flat function.** If the Levi form of `f` vanishes at `x`, then
multiplication by `I` exchanges the positive and negative directions of the Hessian, so `f` and
`-f` have the same Morse index at `x`. -/
theorem morseIndex_neg_eq_of_leviForm_eq_zero (h : leviForm f x = 0) :
    morseIndex (-f) x = morseIndex f x := by
  have hB := (LinearMap.BilinForm.leviForm_eq_zero_iff _).1 ((leviForm_def f x).symm.trans h)
  rw [morseIndex_def, morseIndex_def, hessianQuadraticForm_neg, sigNeg_neg]
  refine (QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg _
    ((LinearEquiv.smulOfNeZero ℂ V I I_ne_zero).restrictScalars ℝ) fun v ↦ ?_).symm
  simpa [hessianQuadraticForm_apply] using hB v v

/-- **The Morse index of a Levi-flat function.** If the Levi form of `f` vanishes at `x` and its
Hessian there is nondegenerate, then the Morse index of `f` at `x` is the complex dimension. This
applies to the real part of a holomorphic function, by `TauCeti.leviForm_re_eq_zero`. -/
theorem morseIndex_eq_finrank_of_leviForm_eq_zero (h : leviForm f x = 0)
    (hnd : (hessianQuadraticForm f x).Nondegenerate) :
    morseIndex f x = Module.finrank ℂ V := by
  have hsum := morseIndex_neg_add_morseIndex_eq_finrank hnd
  rw [morseIndex_neg_eq_of_leviForm_eq_zero h, finrank_real_eq_two_mul_finrank_complex] at hsum
  omega

end TauCeti
