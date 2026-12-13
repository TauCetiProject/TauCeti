/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Calculus.DifferentialForm.Codifferential
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The exterior derivative, the codifferential and the Hodge Laplacian in an orthonormal frame

Let `V` be an oriented finite-dimensional real inner product space with an orthonormal basis
`(eᵢ)`. For a differential form `ω : V → V [⋀^Fin k]→L[ℝ] ℝ` write `∂ᵢω` for its derivative in
the direction `eᵢ`. This file computes the exterior derivative `extDeriv`, the codifferential
`δ = ± ⋆ d ⋆` of `Orientation.codifferential` and the Hodge Laplacian `δ d + d δ` in this frame:

* `dω = ∑ᵢ eⁱ ∧ ∂ᵢω` (`TauCeti.alternatingFormEquiv_symm_extDeriv`), stated on the elements of
  the exterior powers representing the forms, where wedging with a vector is
  `TauCeti.ExteriorAlgebra.wedgeLeft`. It specializes the frame formula for alternation,
  `TauCeti.alternatingFormEquiv_symm_alternatizeUncurryFin`. On the forms themselves it reads
  `dω = ∑ᵢ ε_{eᵢ} ∂ᵢω` (`TauCeti.extDeriv_eq_sum_wedgeCovector`), with `ε_u` the exterior
  multiplication `TauCeti.wedgeCovector u`;
* `δω = -∑ᵢ ι_{eᵢ} ∂ᵢω` (`Orientation.codifferential_eq_neg_sum_curryLeft`), where the interior
  product `ι_u α` is `α.curryLeft u`. Although the codifferential is built from the Hodge star of
  the orientation, it is a first-order operator in contractions alone. In particular it obeys the
  Leibniz rule `δ(c ω) = c δω - ι_{∇c} ω` for a scalar function `c`
  (`Orientation.codifferential_function_smul`). For a two-form, `d δ ω` on a pair of vectors is
  `(d δ ω)(u, w) = ∑ᵢ (∂_w∂_{eᵢ}ω (eᵢ, u) - ∂_u∂_{eᵢ}ω (eᵢ, w))`
  (`Orientation.extDeriv_codifferential_apply_pair`);
* `δ d ω + d δ ω = -Δω` for forms of class `C²`
  (`Orientation.codifferential_extDeriv_add_extDeriv_codifferential_eq_neg_laplacian`), where
  `Δ = ∑ᵢ ∂ᵢ²` is Mathlib's Laplacian of maps from an inner product space, acting on the form as a
  vector-valued function. In degree zero only `δ d` occurs
  (`Orientation.codifferential_extDeriv_eq_neg_laplacian_zero`) and in the top degree only `d δ`
  (`Orientation.extDeriv_codifferential_eq_neg_laplacian_of_eq_finrank`); these two need only a
  differentiable derivative, not symmetry of second derivatives.

So the Hodge Laplacian of Euclidean space is the nonnegative Laplacian `-∑ᵢ ∂ᵢ²` acting on the
coefficients of a form. The proof expands `δ d + d δ` with the first two formulas and uses the
anticommutation relation `ι_{eⱼ} (eⁱ ∧ α) + eⁱ ∧ ι_{eⱼ} α = ⟪eⱼ, eᵢ⟫ α` of the interior product
and exterior multiplication `TauCeti.wedgeCovector` (`TauCeti.curryLeftFlipL_wedgeCovector_add`),
together with the symmetry of second derivatives.

**Closed forms.** For a form closed near `x`, `δ d ω` vanishes at `x`, so `d δ ω = -Δω`
(`Orientation.extDeriv_codifferential_eq_neg_laplacian_of_extDeriv_eq_zero`). In the middle degree
of an even-dimensional space the Hodge dual of a closed form is coclosed,
`δ⋆ω = ±⋆dω = 0` (`Orientation.codifferential_formHodgeStar_eq_zero`), so `δω = δ(ω + ⋆ω)` and
the Laplacian of a closed form is determined by its self-dual combination: if `ω + ⋆ω = Φ` near
`x`, then `Δω = -d δ Φ` at `x`
(`Orientation.laplacian_eq_neg_extDeriv_codifferential_of_add_formHodgeStar_eq`). For a curvature
two-form in dimension four whose self-dual part is prescribed by an equation, such as the curvature
equation of Seiberg–Witten theory, this computes the Laplacian of the whole curvature from the
right side of the equation.

These are the flat, chart-level frame formulas for the undeformed operators. They have the same
shape as the coordinate operators `∑ᵢ εᵢ ∂ᵢ`, `-∑ᵢ ιᵢ ∂ᵢ` and `-∑ᵢ ∂ᵢ²` of the Witten complex in
`TauCeti.euclideanWittenLaplacian_apply`, which act on coefficient families rather than on forms.
The two are identified, for the Witten operators and so at `t = 0` for these, in
`TauCeti.Analysis.Calculus.WittenLaplacian.Coordinates`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1.
* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
-/

public section

noncomputable section

open Module exteriorPower Laplacian
open scoped RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

namespace TauCeti

/-- **The exterior derivative in an orthonormal frame**: `dω = ∑ᵢ eⁱ ∧ ∂ᵢω`, read on the elements
of the exterior powers representing the forms. -/
theorem alternatingFormEquiv_symm_extDeriv (b : OrthonormalBasis ι ℝ V) {k : ℕ}
    (ω : V → V [⋀^Fin k]→L[ℝ] ℝ) (x : V) :
    (alternatingFormEquiv V (k + 1)).symm (extDeriv ω x) =
      ∑ i, ExteriorAlgebra.wedgeLeft (b i) k
        ((alternatingFormEquiv V k).symm (fderiv ℝ ω x (b i))) :=
  alternatingFormEquiv_symm_alternatizeUncurryFin b (fderiv ℝ ω x)

/-- **The exterior derivative in an orthonormal frame**, on forms: `dω = ∑ᵢ ε_{eᵢ} ∂ᵢω`, where
`ε_u` is the exterior multiplication `TauCeti.wedgeCovector u`. -/
theorem extDeriv_eq_sum_wedgeCovector (b : OrthonormalBasis ι ℝ V) {k : ℕ}
    (ω : V → V [⋀^Fin k]→L[ℝ] ℝ) (x : V) :
    extDeriv ω x = ∑ i, wedgeCovector (b i) k (fderiv ℝ ω x (b i)) := by
  rw [← LinearEquiv.apply_symm_apply (alternatingFormEquiv V (k + 1)) (extDeriv ω x),
    alternatingFormEquiv_symm_extDeriv b, map_sum]
  simp only [wedgeCovector_apply]

end TauCeti

namespace Orientation

open TauCeti

variable {n : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) {k l : ℕ}

/-- **The codifferential in an orthonormal frame**: `δω = -∑ᵢ ι_{eᵢ} ∂ᵢω`, where the interior
product `ι_u α` is `α.curryLeft u`. -/
theorem codifferential_eq_neg_sum_curryLeft (b : OrthonormalBasis ι ℝ V)
    (hkl : k + 1 + l = finrank ℝ V) (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : V) :
    o.codifferential hkl ω x = -∑ i, (fderiv ℝ ω x (b i)).curryLeft (b i) := by
  have hlk : l + 1 + k = finrank ℝ V := by omega
  -- The derivative of `⋆ω` is the star of the derivative of `ω`.
  have hstar : fderiv ℝ (fun y ↦ o.formHodgeStar hkl (ω y)) x =
      ((o.formHodgeStar hkl).toContinuousLinearEquiv : _ →L[ℝ] _).comp (fderiv ℝ ω x) :=
    (o.formHodgeStar hkl).toContinuousLinearEquiv.comp_fderiv
  -- Each summand `(-1) ^ (n (k + 2) + 1) ⋆ (ε_{eᵢ} ⋆ ∂ᵢω)` is the contraction `-ι_{eᵢ} ∂ᵢω`.
  rw [codifferential_apply o hkl hlk, extDeriv_eq_sum_wedgeCovector b, hstar, map_sum,
    Finset.smul_sum]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearEquiv.coe_toContinuousLinearEquiv',
    o.neg_one_pow_smul_formHodgeStar_wedgeCovector_formHodgeStar _ hkl hlk,
    ContinuousAlternatingMap.curryLeftFlipL_apply_apply, Finset.sum_neg_distrib]

/-- **The Leibniz rule for the codifferential**: `δ(c ω) = c δω - ι_{∇c} ω` at a point where the
function `c` and the form `ω` are differentiable. -/
theorem codifferential_function_smul (hkl : k + 1 + l = finrank ℝ V) {c : V → ℝ}
    {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} {x : V} (hc : DifferentiableAt ℝ c x)
    (hω : DifferentiableAt ℝ ω x) :
    o.codifferential hkl (fun y ↦ c y • ω y) x =
      c x • o.codifferential hkl ω x - (ω x).curryLeft (gradient c x) := by
  set b := stdOrthonormalBasis ℝ V
  rw [o.codifferential_eq_neg_sum_curryLeft b, o.codifferential_eq_neg_sum_curryLeft b,
    fderiv_fun_smul hc hω, ← b.sum_repr' (gradient c x), map_sum, smul_neg, Finset.smul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_gradient_left]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ← ContinuousAlternatingMap.curryLeftFlipL_apply_apply, map_add, map_smul]
  abel

/-! ### The Hodge Laplacian -/

section HodgeLaplacian

open ContinuousAlternatingMap (curryLeftFlipL curryLeftFlipL_apply_apply)

variable {x : V}

/-- `δ d ω` in an orthonormal frame: `δ d ω = -∑ⱼ ∑ᵢ ι_{eⱼ} (eⁱ ∧ ∂ⱼ∂ᵢω)`. -/
private theorem codifferential_extDeriv_eq_neg_sum (b : OrthonormalBasis ι ℝ V)
    (hkl : k + 1 + l = finrank ℝ V) {ω : V → V [⋀^Fin k]→L[ℝ] ℝ}
    (hω : DifferentiableAt ℝ (fderiv ℝ ω) x) :
    o.codifferential hkl (extDeriv ω) x = -∑ j, ∑ i, curryLeftFlipL (n := k) (b j)
      (wedgeCovector (b i) k (fderiv ℝ (fderiv ℝ ω) x (b j) (b i))) := by
  rw [o.codifferential_eq_neg_sum_curryLeft b, funext (extDeriv_eq_sum_wedgeCovector b ω)]
  simp only [fderiv_sum_comp_fderiv_apply (fun i ↦ wedgeCovector (b i) k) b hω,
    ← curryLeftFlipL_apply_apply, map_sum]

/-- The codifferential as a field, in an orthonormal frame: `δ ω = -∑ᵢ ι_{eᵢ} ∂ᵢω`. -/
private theorem codifferential_eq_fun_sum (b : OrthonormalBasis ι ℝ V)
    (hkl : k + 1 + l = finrank ℝ V) (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    o.codifferential hkl ω =
      fun y ↦ ∑ i, (-curryLeftFlipL (n := k) (b i)) (fderiv ℝ ω y (b i)) := by
  funext y
  simp [o.codifferential_eq_neg_sum_curryLeft b, curryLeftFlipL_apply_apply]

/-- `d δ ω` in an orthonormal frame: `d δ ω = -∑ᵢ ∑ⱼ eⁱ ∧ ι_{eⱼ} ∂ᵢ∂ⱼω`. -/
private theorem extDeriv_codifferential_eq_neg_sum (b : OrthonormalBasis ι ℝ V)
    (hkl : k + 1 + l = finrank ℝ V) {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hω : DifferentiableAt ℝ (fderiv ℝ ω) x) :
    extDeriv (o.codifferential hkl ω) x = -∑ i, ∑ j, wedgeCovector (b i) k
      (curryLeftFlipL (n := k) (b j) (fderiv ℝ (fderiv ℝ ω) x (b i) (b j))) := by
  rw [extDeriv_eq_sum_wedgeCovector b, o.codifferential_eq_fun_sum b hkl]
  simp only [fderiv_sum_comp_fderiv_apply (fun j ↦ -curryLeftFlipL (n := k) (b j)) b hω]
  simp only [neg_apply, map_neg, map_sum, Finset.sum_neg_distrib]

/-- **`d δ` of a two-form on a pair of vectors, in an orthonormal frame**:
`(d δ ω)(u, w) = ∑ᵢ (∂_w∂_{eᵢ}ω (eᵢ, u) - ∂_u∂_{eᵢ}ω (eᵢ, w))` for a two-form `ω` whose derivative
is differentiable at `x`. -/
theorem extDeriv_codifferential_apply_pair (b : OrthonormalBasis ι ℝ V)
    (hkl : 1 + 1 + l = finrank ℝ V) {ω : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (hω : DifferentiableAt ℝ (fderiv ℝ ω) x) (u w : V) :
    extDeriv (o.codifferential hkl ω) x ![u, w] =
      ∑ i, (fderiv ℝ (fderiv ℝ ω) x w (b i) ![b i, u] -
        fderiv ℝ (fderiv ℝ ω) x u (b i) ![b i, w]) := by
  have hcons (a v : V) : Matrix.vecCons a (fun _ : Fin 1 ↦ v) = ![a, v] := by
    rw [← Matrix.vec_single_eq_const]
  rw [TauCeti.extDeriv_apply_pair, o.codifferential_eq_fun_sum b hkl,
    fderiv_sum_comp_fderiv_apply _ _ hω,
    fderiv_sum_comp_fderiv_apply _ _ hω]
  simp only [_root_.sum_apply, _root_.neg_apply, curryLeftFlipL_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, hcons, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  ring

/-- **The Hodge Laplacian of Euclidean space**: for a `(k + 1)`-form `ω` of class `C²` at `x`,
in an intermediate degree `0 < k + 1 < n`, `δ d ω + d δ ω = -Δω` at `x`, where `Δ = ∑ᵢ ∂ᵢ²` is the
Laplacian of `ω` as a vector-valued function. -/
theorem codifferential_extDeriv_add_extDeriv_codifferential_eq_neg_laplacian {l' : ℕ}
    (hkl : k + 1 + l = finrank ℝ V) (hkl' : k + 1 + 1 + l' = finrank ℝ V)
    {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hω : ContDiffAt ℝ 2 ω x) :
    o.codifferential hkl' (extDeriv ω) x + extDeriv (o.codifferential hkl ω) x = -Δ ω x := by
  set b := stdOrthonormalBasis ℝ V
  have hω' : DifferentiableAt ℝ (fderiv ℝ ω) x :=
    (hω.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hS : ∀ v w, fderiv ℝ (fderiv ℝ ω) x v w = fderiv ℝ (fderiv ℝ ω) x w v :=
    hω.isSymmSndFDerivAt (by simp)
  rw [o.codifferential_extDeriv_eq_neg_sum b hkl' hω',
    o.extDeriv_codifferential_eq_neg_sum b hkl hω',
    laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b, Finset.sum_comm, ← neg_add,
    ← Finset.sum_add_distrib]
  -- By symmetry of second derivatives and the anticommutation relation, the `i`-th summand is
  -- `∑ⱼ ⟪eⱼ, eᵢ⟫ ∂ᵢ∂ⱼω = ∂ᵢ²ω`.
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ by
    rw [hS (b j) (b i), curryLeftFlipL_wedgeCovector_add]]
  simp [orthonormal_iff_ite.mp b.orthonormal]

/-- **The Laplacian of Euclidean space on functions**: for a `0`-form `ω` whose derivative is
differentiable at `x`, `δ d ω = -Δω` at `x`. -/
theorem codifferential_extDeriv_eq_neg_laplacian_zero (hkl : 0 + 1 + l = finrank ℝ V)
    {ω : V → V [⋀^Fin 0]→L[ℝ] ℝ} (hω : DifferentiableAt ℝ (fderiv ℝ ω) x) :
    o.codifferential hkl (extDeriv ω) x = -Δ ω x := by
  set b := stdOrthonormalBasis ℝ V
  rw [o.codifferential_extDeriv_eq_neg_sum b hkl hω,
    laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl fun i _ ↦ curryLeftFlipL_wedgeCovector_zero (b j) (b i) _]
  simp [orthonormal_iff_ite.mp b.orthonormal]

/-- **The Hodge Laplacian of Euclidean space in the top degree**: for a form `ω` of degree
`k + 1 = n` whose derivative is differentiable at `x`, `d δ ω = -Δω` at `x`. -/
theorem extDeriv_codifferential_eq_neg_laplacian_of_eq_finrank (hkl : k + 1 + 0 = finrank ℝ V)
    {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hω : DifferentiableAt ℝ (fderiv ℝ ω) x) :
    extDeriv (o.codifferential hkl ω) x = -Δ ω x := by
  set b := stdOrthonormalBasis ℝ V
  rw [o.extDeriv_codifferential_eq_neg_sum b hkl hω,
    laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun j _ ↦ wedgeCovector_curryLeftFlipL_of_eq_finrank (b j) (b i) hkl _]
  simp [orthonormal_iff_ite.mp b.orthonormal]

/-- **The Laplacian of a closed form**: if a `(k + 1)`-form `ω` of class `C²` at `x`, in an
intermediate degree `0 < k + 1 < n`, is closed near `x`, then `d δ ω = -Δω` at `x`. -/
theorem extDeriv_codifferential_eq_neg_laplacian_of_extDeriv_eq_zero {l' : ℕ}
    (hkl : k + 1 + l = finrank ℝ V) (hkl' : k + 1 + 1 + l' = finrank ℝ V)
    {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hω : ContDiffAt ℝ 2 ω x)
    (hdω : ∀ᶠ y in 𝓝 x, extDeriv ω y = 0) :
    extDeriv (o.codifferential hkl ω) x = -Δ ω x := by
  have h := o.codifferential_extDeriv_add_extDeriv_codifferential_eq_neg_laplacian hkl hkl' hω
  have hdω' : extDeriv ω =ᶠ[𝓝 x] 0 := hdω.mono fun y hy ↦ by rw [hy, Pi.zero_apply]
  rwa [hdω'.codifferential_eq o hkl', codifferential_zero, Pi.zero_apply, zero_add] at h

/-- **The Laplacian of a closed middle-degree form is determined by its self-dual part.** On a space
of dimension `2 (k + 1)`, let the `(k + 1)`-form `ω` be of class `C²` at `x` and closed near `x`,
and let `ω + ⋆ω = Φ` near `x`. Then `Δω = -d δ Φ` at `x`: `d δ ω = -Δω` since `ω` is closed, and
`δ⋆ω = ±⋆dω = 0`, so `δω = δΦ` near `x`. In dimension four this computes the Laplacian of a closed
two-form, such as the curvature of a connection, from an equation prescribing its self-dual part. -/
theorem laplacian_eq_neg_extDeriv_codifferential_of_add_formHodgeStar_eq
    (hkk : k + 1 + (k + 1) = finrank ℝ V) (hkk' : k + 1 + 1 + k = finrank ℝ V)
    {ω Φ : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hω : ContDiffAt ℝ 2 ω x)
    (hdω : ∀ᶠ y in 𝓝 x, extDeriv ω y = 0)
    (hΦ : ∀ᶠ y in 𝓝 x, ω y + o.formHodgeStar hkk (ω y) = Φ y) :
    Δ ω x = -extDeriv (o.codifferential hkk Φ) x := by
  -- Near `x`, `δΦ = δω + δ⋆ω = δω`.
  have hδ : o.codifferential hkk Φ =ᶠ[𝓝 x] o.codifferential hkk ω := by
    filter_upwards [hΦ.eventually_nhds, hω.eventually (by simp), hdω] with y hΦy hωy hdωy
    have hω₁ : DifferentiableAt ℝ ω y := hωy.differentiableAt (by norm_num)
    have hΦy' : (ω + fun z ↦ o.formHodgeStar hkk (ω z)) =ᶠ[𝓝 y] Φ :=
      hΦy.mono fun z hz ↦ by rw [Pi.add_apply, hz]
    rw [← hΦy'.codifferential_eq o hkk,
      o.codifferential_add hkk hω₁ (o.differentiableAt_formHodgeStar_comp hkk hω₁),
      o.codifferential_formHodgeStar_eq_zero hkk hkk hdωy, add_zero]
  rw [hδ.extDeriv_eq,
    o.extDeriv_codifferential_eq_neg_laplacian_of_extDeriv_eq_zero hkk hkk' hω hdω, neg_neg]

end HodgeLaplacian

end Orientation
