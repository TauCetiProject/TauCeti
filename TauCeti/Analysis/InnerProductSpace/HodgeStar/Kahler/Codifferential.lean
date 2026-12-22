/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# The codifferential of a function multiple of the Kähler form

Let `V` be a finite-dimensional oriented real inner product space with an orthogonal almost
complex structure `J`, and let `ω(u, w) = ⟪J u, w⟫` be its Kähler form, read as a constant field of
two-forms on `V`. For a function `g : V → ℝ`, the codifferential of `g ω` is, by the Leibniz rule
`δ(g ω) = g δω - ι_{∇g} ω` (`Orientation.codifferential_function_smul`), the one-form
`w ↦ Dg(J w)`. Its exterior derivative on the pair `(v, J v)` is therefore

`(d δ (g ω))(v, J v) = -(D²g(v, v) + D²g(J v, J v))`

(`TauCeti.AlmostComplexStructure.extDeriv_codifferential_smul_kahlerForm_apply_self`), minus the
Laplacian of `g` on the complex line spanned by `v`. This is a flat Kähler identity: the operator
`d δ` applied to multiples of `ω`, evaluated on complex lines, is a complex Laplacian.

In the large-parameter Seiberg–Witten equations the self-dual part of the curvature is prescribed
along `ω` by a function of the modulus of the spinor, and the Laplacian of the Hermitian part
`F(v, J v)` of a closed curvature form `F` is `-(d δ (F + ⋆F))(v, J v)`
(`Orientation.laplacian_eq_neg_extDeriv_codifferential_of_add_formHodgeStar_eq`). The identity
here turns the `ω`-component of that formula into second derivatives of a single function.

## Main results

* `TauCeti.AlmostComplexStructure.extDeriv_codifferential_smul_kahlerForm_apply_self`:
  `(d δ (g ω))(v, J v) = -(D²g(v, v) + D²g(J v, J v))` for `g` of class `C²` at the point.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §7 (the
  Kähler identities).
-/

public section

open Module Filter
open scoped RealInnerProductSpace Topology Gradient

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n l : ℕ} [Fact (finrank ℝ V = n)] (J : AlmostComplexStructure V) (o : Orientation ℝ V (Fin n))

/-- **The codifferential of a function multiple of the Kähler form**, on the complex line of `v`:
for an orthogonal almost complex structure `J` with Kähler form `ω(u, w) = ⟪J u, w⟫` and a function
`g` of class `C²` at `x`,

`(d δ (g ω))(v, J v) = -(D²g(v, v) + D²g(J v, J v))`

at `x`. -/
theorem extDeriv_codifferential_smul_kahlerForm_apply_self (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (hkl : 1 + 1 + l = finrank ℝ V) {g : V → ℝ} {x : V} (hg : ContDiffAt ℝ 2 g x) (v : V) :
    extDeriv (o.codifferential hkl fun y ↦ g y • alternatingFormEquiv V 2 J.kahlerForm) x
        ![v, J v] =
      -(fderiv ℝ (fderiv ℝ g) x v v + fderiv ℝ (fderiv ℝ g) x (J v) (J v)) := by
  set Ω := alternatingFormEquiv V 2 J.kahlerForm
  -- Near `x`, the Leibniz rule gives `δ(g ω) = -ι_{∇g} ω`, since the constant `ω` is coclosed.
  have hδ : o.codifferential hkl (fun y ↦ g y • Ω) =ᶠ[𝓝 x] fun y ↦ -Ω.curryLeft (∇ g y) := by
    filter_upwards [hg.eventually (by simp)] with y hy
    have h₀ : o.codifferential hkl (fun _ ↦ Ω) y = 0 := by
      simpa using congrFun (o.codifferential_const_add hkl Ω 0) y
    rw [o.codifferential_function_smul hkl (hy.differentiableAt (by simp))
      (differentiableAt_const Ω), h₀, smul_zero, zero_sub]
  -- That one-form is `w ↦ Dg(J w)`, since `J` is skew-adjoint.
  have hval (y w : V) : (-Ω.curryLeft (∇ g y)) (fun _ ↦ w) = fderiv ℝ g y (J w) := by
    have hcons : Matrix.vecCons (∇ g y) (fun _ : Fin 1 ↦ w) = ![∇ g y, w] := by
      rw [← Matrix.vec_single_eq_const]
    rw [_root_.neg_apply, ContinuousAlternatingMap.curryLeft_apply_apply, hcons,
      alternatingFormEquiv_apply, inner_kahlerForm_ιMulti hJ, ← inner_gradient_left,
      ← hJ (∇ g y) (J w), J.apply_apply, inner_neg_right]
  have hg₂ : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hθ : DifferentiableAt ℝ (fun y ↦ -Ω.curryLeft (∇ g y)) x :=
    (Ω.curryLeft.differentiableAt.comp x
      (hg.eventually_differentiableAt_gradient le_rfl).self_of_nhds).neg
  have hd (w : V) : fderiv ℝ (fun y ↦ (-Ω.curryLeft (∇ g y)) (fun _ ↦ w)) x =
      (fderiv ℝ (fderiv ℝ g) x).flip (J w) := by
    simp only [hval]
    rw [fderiv_clm_apply hg₂ (differentiableAt_const (J w))]
    simp
  rw [hδ.extDeriv_eq, extDeriv_apply_pair_of_differentiableAt hθ, hd, hd]
  simp only [ContinuousLinearMap.flip_apply, J.apply_apply, map_neg, _root_.neg_apply]
  ring

end TauCeti.AlmostComplexStructure
