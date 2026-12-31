/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.Analysis.PDE.HamiltonJacobi.Characteristics

/-!
# The characteristic system of a first-order equation

Let `E` be a real Hilbert space and `F : E × ℝ × E → ℝ` a function of the position `x`, the value
`z` and the momentum `p`, standing for the first-order equation `F(x, u(x), ∇u(x)) = 0`. Its
*characteristic system* is the ordinary differential equation on `E × ℝ × E`

    x' = ∂ₚF,   z' = ⟪∂ₚF, p⟫,   p' = -∂ₓF - (∂_zF) p,

with the partial derivatives of `F` evaluated at `(x, z, p)`. The vector field on the right is
`TauCeti.characteristicField F`.

The method of characteristics rests on two facts proved here. First, the characteristic system is
satisfied by the lift `s ↦ (x(s), u(x(s)), ∇u(x(s)))` of every curve `x(·)` along which a `C²`
solution `u` of the equation moves with velocity `∂ₚF(x, u(x), ∇u(x))` (Evans's structure
theorem): the equation for `x` is the hypothesis, the equation for `z` is the chain rule, and the
equation for `p` comes from differentiating the identity `F(x, u(x), ∇u(x)) = 0` and using the
symmetry of the Hessian of `u`. Second, `F` is a first integral of its characteristic field, so
it is constant along every solution of the characteristic system. Conversely, the method builds
solutions of the equation from the characteristics leaving a hypersurface, which needs a flow of
the system depending smoothly on its initial point: for `F` of class `C^{n+2}` the field is
`C^{n+1}`, and the general theory of ordinary differential equations provides a local flow of that
regularity and the uniqueness of solutions.

## Main definitions

* `TauCeti.characteristicField F`: the vector field `(∂ₚF, ⟪∂ₚF, p⟫, -∂ₓF - (∂_zF) p)` of the
  characteristic system of `F`.

## Main statements

* `DifferentiableAt.characteristicField_eq`: the field in terms of the partial gradients and the
  partial derivative of a differentiable `F`.
* `TauCeti.fderiv_gradient_apply_characteristicField_fst`: the differentiated equation; the
  Hessian of a solution maps `∂ₚF` to `-∂ₓF - (∂_zF) ∇u`.
* `TauCeti.hasDerivWithinAt_prodMk_gradient_of_characteristicField` and
  `ContDiffAt.hasDerivWithinAt_prodMk_gradient_of_characteristicField`: the structure theorem; the
  lift of a characteristic curve of a twice differentiable solution solves the characteristic
  system. The derivatives are within a set of times, which allows endpoints; the `hasDerivAt`
  forms are the two-sided case.
* `TauCeti.fderiv_apply_eq_inner_characteristicField`: the derivative of `F` in any direction in
  terms of the characteristic field and the partial derivative `∂_zF`.
* `TauCeti.fderiv_apply_characteristicField`: `F` is a first integral of its characteristic field.
* `IsIntegralCurveOn.apply_eq_of_characteristicField`: `F` is constant along solutions of the
  characteristic system.
* `ContDiffAt.characteristicField`: the field of a `C^{n+1}` function is `Cⁿ`.
* `ContDiffOn.exists_contDiffOn_localFlow_characteristicField`,
  `ContDiffAt.exists_contDiffOn_localFlow_characteristicField` and
  `IsIntegralCurveOn.eqOn_of_characteristicField`: a local flow with `C^{n+1}` dependence on
  the initial point for `F` of class `C^{n+2}`, including `n = ∞`, and uniqueness for `F` of
  class `C²`.
* `TauCeti.characteristicField_fst_of_quasilinear` and
  `TauCeti.characteristicField_snd_fst_of_quasilinear`: for a quasilinear equation
  `⟪b(x, z), p⟫ + c(x, z) = 0` the `(x, z)`-equations are `x' = b(x, z)`, `z' = ⟪b(x, z), p⟫`.
* `TauCeti.characteristicField_snd_fst_of_quasilinear_of_eq_zero`: where the quasilinear `F`
  vanishes the second equation is `z' = -c(x, z)`, so the `(x, z)`-equations do not involve `p`.
* `TauCeti.isIntegralCurve_characteristicField_inner_const_left`: for the transport equation
  `⟪b, ∇u⟫ = 0` with constant `b`, the characteristics are `s ↦ (x + s b, z + s ⟪b, p⟫, p)`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.2.1, Theorem 1.
-/

public section

open Set Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The *characteristic field* of a first-order equation `F(x, z, p) = 0`: the vector field
`(∂ₚF, ⟪∂ₚF, p⟫, -∂ₓF - (∂_zF) p)` on `E × ℝ × E`, whose integral curves are the solutions of the
characteristic system `x' = ∂ₚF`, `z' = ⟪∂ₚF, p⟫`, `p' = -∂ₓF - (∂_zF) p`. The partial gradients
`∂ₓF` and `∂ₚF` are the Riesz representatives of the restrictions of `fderiv ℝ F` to the first and
the last factor, and `∂_zF` is `fderiv ℝ F` applied to the unit vector of the middle factor. The
pair `(∂ₚF, -∂ₓF)` is the symplectic gradient of the restriction of `fderiv ℝ F` to the position
and momentum directions, as in Hamilton's equations. -/
noncomputable def characteristicField (F : E × ℝ × E → ℝ) (q : E × ℝ × E) : E × ℝ × E :=
  let v := symplecticGradient
    (fderiv ℝ F q ∘L (fst ℝ E E).prod ((0 : E × E →L[ℝ] ℝ).prod (snd ℝ E E)))
  (v.1, ⟪v.1, q.2.2⟫, v.2 - fderiv ℝ F q (0, 1, 0) • q.2.2)

/-- The `x`-component `∂ₚF` of the characteristic field represents the derivative of `F` in the
momentum. -/
@[simp]
theorem inner_characteristicField_fst (F : E × ℝ × E → ℝ) (q : E × ℝ × E) (w : E) :
    ⟪(characteristicField F q).1, w⟫ = fderiv ℝ F q (0, 0, w) := by
  simp [characteristicField]

/-- The `z`-component of the characteristic field is the inner product `⟪∂ₚF, p⟫` of its
`x`-component with the momentum. -/
theorem characteristicField_snd_fst_eq_inner (F : E × ℝ × E → ℝ) (q : E × ℝ × E) :
    (characteristicField F q).2.1 = ⟪(characteristicField F q).1, q.2.2⟫ :=
  (rfl)

/-- The `z`-component `⟪∂ₚF, p⟫` of the characteristic field is the derivative of `F` in the
momentum, applied to the momentum. -/
@[simp]
theorem characteristicField_snd_fst (F : E × ℝ × E → ℝ) (q : E × ℝ × E) :
    (characteristicField F q).2.1 = fderiv ℝ F q (0, 0, q.2.2) := by
  rw [characteristicField_snd_fst_eq_inner, inner_characteristicField_fst]

/-- The `p`-component `-∂ₓF - (∂_zF) p` of the characteristic field, tested against a vector `w`:
the derivatives of `F` in the position, in the direction `w`, and in the value enter. -/
@[simp]
theorem inner_characteristicField_snd_snd (F : E × ℝ × E → ℝ) (q : E × ℝ × E) (w : E) :
    ⟪(characteristicField F q).2.2, w⟫ =
      -fderiv ℝ F q (w, 0) - fderiv ℝ F q (0, 1, 0) * ⟪q.2.2, w⟫ := by
  simp [characteristicField, inner_sub_left, real_inner_smul_left, ← Prod.zero_eq_mk]

/-- Where `F` is not differentiable, its characteristic field vanishes. -/
theorem characteristicField_eq_zero_of_not_differentiableAt {F : E × ℝ × E → ℝ} {q : E × ℝ × E}
    (h : ¬ DifferentiableAt ℝ F q) : characteristicField F q = 0 := by
  simp [characteristicField, fderiv_zero_of_not_differentiableAt h]

/-- The derivative of `F` in a direction `(a, b, c)`, recovered from the characteristic field and
the partial derivative `∂_zF`: it is `⟪∂ₚF, c⟫ + ⟪∂ₓF, a⟫ + (∂_zF) b`, where `⟪∂ₓF, a⟫` is
`-⟪p', a⟫ - (∂_zF) ⟪p, a⟫` for the `p`-component `p'` of the field. -/
theorem fderiv_apply_eq_inner_characteristicField (F : E × ℝ × E → ℝ) (q : E × ℝ × E) (a : E)
    (b : ℝ) (c : E) :
    fderiv ℝ F q (a, b, c) = ⟪(characteristicField F q).1, c⟫ -
      ⟪(characteristicField F q).2.2, a⟫ + fderiv ℝ F q (0, 1, 0) * (b - ⟪q.2.2, a⟫) := by
  have h : ((a, b, c) : E × ℝ × E) = (a, 0) + b • ((0 : E), (1 : ℝ), (0 : E)) + (0, 0, c) := by
    ext <;> simp
  rw [h, map_add, map_add, map_smul, smul_eq_mul, inner_characteristicField_fst,
    inner_characteristicField_snd_snd]
  ring

/-- **`F` is a first integral of its characteristic field**: the derivative of `F` in the
direction of the characteristic field vanishes. No differentiability of `F` is needed. -/
@[simp]
theorem fderiv_apply_characteristicField (F : E × ℝ × E → ℝ) (q : E × ℝ × E) :
    fderiv ℝ F q (characteristicField F q) = 0 := by
  rw [fderiv_apply_eq_inner_characteristicField, characteristicField_snd_fst_eq_inner,
    real_inner_comm (characteristicField F q).2.2, real_inner_comm q.2.2, sub_self, sub_self,
    mul_zero, add_zero]

variable {F : E × ℝ × E → ℝ}

/-- The characteristic field of a differentiable `F` in terms of its partial gradients and its
partial derivative in the value: `(∂ₚF, ⟪∂ₚF, p⟫, -∂ₓF - (∂_zF) p)`. -/
theorem _root_.DifferentiableAt.characteristicField_eq {q : E × ℝ × E}
    (hF : DifferentiableAt ℝ F q) :
    characteristicField F q =
      (gradient (fun p ↦ F (q.1, q.2.1, p)) q.2.2,
        ⟪gradient (fun p ↦ F (q.1, q.2.1, p)) q.2.2, q.2.2⟫,
        -gradient (fun x ↦ F (x, q.2)) q.1 -
          deriv (fun z ↦ F (q.1, z, q.2.2)) q.2.1 • q.2.2) := by
  have hp : HasFDerivAt (fun p ↦ F (q.1, q.2.1, p))
      (fderiv ℝ F q ∘L (inr ℝ E (ℝ × E) ∘L inr ℝ ℝ E)) q.2.2 :=
    hF.hasFDerivAt.comp q.2.2
      ((hasFDerivAt_prodMk_right q.1 (q.2.1, q.2.2)).comp q.2.2
        (hasFDerivAt_prodMk_right q.2.1 q.2.2))
  have hz : HasDerivAt (fun z ↦ F (q.1, z, q.2.2)) (fderiv ℝ F q (0, 1, 0)) q.2.1 :=
    hasDerivAt_slice_right_left hF
  have h₁ : (characteristicField F q).1 = gradient (fun p ↦ F (q.1, q.2.1, p)) q.2.2 :=
    ext_inner_right ℝ fun w ↦ by simp [inner_gradient_left, hp.fderiv]
  have h₂ : (characteristicField F q).2.2 = -gradient (fun x ↦ F (x, q.2)) q.1 -
      deriv (fun z ↦ F (q.1, z, q.2.2)) q.2.1 • q.2.2 :=
    ext_inner_right ℝ fun w ↦ by
      simp [inner_sub_left, real_inner_smul_left, inner_gradient_left,
        fderiv_slice_left (a := q.1) (b := q.2) hF, hz.deriv]
  exact Prod.ext h₁ (Prod.ext (by rw [characteristicField_snd_fst_eq_inner, h₁]) h₂)

/-- **The differentiated equation.** Let `u` be differentiable near `y`, with gradient
differentiable at `y`, and solve `F(z, u(z), ∇u(z)) = 0` for `z` near `y`. Then the Hessian of `u`
at `y` maps `∂ₚF` to `-∂ₓF - (∂_zF) ∇u`, all evaluated at `(y, u(y), ∇u(y))`: the derivative of
`∇u` in the direction of the `x`-component of the characteristic field is its `p`-component. This
is the equation obtained by differentiating `F(z, u(z), ∇u(z)) = 0` and using the symmetry of the
Hessian. -/
theorem fderiv_gradient_apply_characteristicField_fst {u : E → ℝ} {y : E}
    (hu : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u z) (hgu : DifferentiableAt ℝ (gradient u) y)
    (hFu : ∀ᶠ z in 𝓝 y, F (z, u z, gradient u z) = 0) :
    fderiv ℝ (gradient u) y (characteristicField F (y, u y, gradient u y)).1 =
      (characteristicField F (y, u y, gradient u y)).2.2 := by
  set q : E × ℝ × E := (y, u y, gradient u y)
  set A := fderiv ℝ (gradient u) y
  by_cases hF : DifferentiableAt ℝ F q
  swap
  · simp [characteristicField_eq_zero_of_not_differentiableAt hF]
  have hu₁ : HasFDerivAt u (fderiv ℝ u y) y := hu.self_of_nhds.hasFDerivAt
  -- Differentiating `F(z, u(z), ∇u(z)) = 0` gives `D F(q) (w, ⟪∇u, w⟫, A w) = 0` for every `w`.
  have hG : HasFDerivAt (fun z ↦ F (z, u z, gradient u z))
      (fderiv ℝ F q ∘L (ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ u y).prod A)) y :=
    hF.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hu₁.prodMk hgu.hasFDerivAt))
  have hG₀ := hG.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hFu)
  -- Test against every `w`, using the symmetry of the Hessian `A`.
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw : fderiv ℝ F q (w, fderiv ℝ u y w, A w) = 0 := by
    simpa using DFunLike.congr_fun hG₀ w
  rw [fderiv_apply_eq_inner_characteristicField, ← inner_gradient_left, sub_self, mul_zero,
    add_zero, sub_eq_zero] at hw
  exact (isSymmetric_of_hasFDerivAt_gradient hu hgu.hasFDerivAt _ w).trans hw

/-- **The structure theorem of the method of characteristics** (Evans, §3.2.1, Theorem 1). Let `u`
be differentiable near `x(s)`, with gradient differentiable at `x(s)` (as it is when `u` is `C²`
there), and solve `F(y, u(y), ∇u(y)) = 0` for `y` near `x(s)`. If the curve `x(·)` moves at time
`s` with the velocity `∂ₚF(x, u(x), ∇u(x))` within the set of times `I`, then its lift
`r ↦ (x(r), u(x(r)), ∇u(x(r)))` solves the characteristic system of `F` at time `s` within `I`. -/
theorem hasDerivWithinAt_prodMk_gradient_of_characteristicField {u : E → ℝ} {x : ℝ → E}
    {I : Set ℝ} {s : ℝ} (hu : ∀ᶠ y in 𝓝 (x s), DifferentiableAt ℝ u y)
    (hgu : DifferentiableAt ℝ (gradient u) (x s))
    (hFu : ∀ᶠ y in 𝓝 (x s), F (y, u y, gradient u y) = 0)
    (hx : HasDerivWithinAt x (characteristicField F (x s, u (x s), gradient u (x s))).1 I s) :
    HasDerivWithinAt (fun r ↦ (x r, u (x r), gradient u (x r)))
      (characteristicField F (x s, u (x s), gradient u (x s))) I s := by
  have hz : fderiv ℝ u (x s) (characteristicField F (x s, u (x s), gradient u (x s))).1 =
      (characteristicField F (x s, u (x s), gradient u (x s))).2.1 := by
    rw [← inner_gradient_left, characteristicField_snd_fst_eq_inner, real_inner_comm]
  exact HasDerivWithinAt.congr_deriv
    (hx.prodMk ((hu.self_of_nhds.hasFDerivAt.comp_hasDerivWithinAt s hx).prodMk
      (hgu.hasFDerivAt.comp_hasDerivWithinAt s hx)))
    (Prod.ext rfl (Prod.ext hz (fderiv_gradient_apply_characteristicField_fst hu hgu hFu)))

/-- The structure theorem (Evans, §3.2.1, Theorem 1) with two-sided derivatives: if `x(·)` has
velocity `∂ₚF(x, u(x), ∇u(x))` at time `s`, then its lift `r ↦ (x(r), u(x(r)), ∇u(x(r)))` solves
the characteristic system of `F` at time `s`. -/
theorem hasDerivAt_prodMk_gradient_of_characteristicField {u : E → ℝ} {x : ℝ → E} {s : ℝ}
    (hu : ∀ᶠ y in 𝓝 (x s), DifferentiableAt ℝ u y) (hgu : DifferentiableAt ℝ (gradient u) (x s))
    (hFu : ∀ᶠ y in 𝓝 (x s), F (y, u y, gradient u y) = 0)
    (hx : HasDerivAt x (characteristicField F (x s, u (x s), gradient u (x s))).1 s) :
    HasDerivAt (fun r ↦ (x r, u (x r), gradient u (x r)))
      (characteristicField F (x s, u (x s), gradient u (x s))) s :=
  hasDerivWithinAt_univ.1 (hasDerivWithinAt_prodMk_gradient_of_characteristicField hu hgu hFu
    hx.hasDerivWithinAt)

/-- The structure theorem for a solution `u` which is `C²` at `x(s)`
(Evans, §3.2.1, Theorem 1): the lift `r ↦ (x(r), u(x(r)), ∇u(x(r)))` of a curve moving with
velocity `∂ₚF(x, u(x), ∇u(x))` within a set of times solves the characteristic system there. -/
theorem _root_.ContDiffAt.hasDerivWithinAt_prodMk_gradient_of_characteristicField {u : E → ℝ}
    {x : ℝ → E} {I : Set ℝ} {s : ℝ} (hu : ContDiffAt ℝ 2 u (x s))
    (hFu : ∀ᶠ y in 𝓝 (x s), F (y, u y, gradient u y) = 0)
    (hx : HasDerivWithinAt x (characteristicField F (x s, u (x s), gradient u (x s))).1 I s) :
    HasDerivWithinAt (fun r ↦ (x r, u (x r), gradient u (x r)))
      (characteristicField F (x s, u (x s), gradient u (x s))) I s :=
  TauCeti.hasDerivWithinAt_prodMk_gradient_of_characteristicField
    (hu.eventually_differentiableAt (by norm_num))
    ((hu.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) hFu hx

/-- The structure theorem for a solution `u` which is `C²` at `x(s)`
(Evans, §3.2.1, Theorem 1), with two-sided derivatives. -/
theorem _root_.ContDiffAt.hasDerivAt_prodMk_gradient_of_characteristicField {u : E → ℝ}
    {x : ℝ → E} {s : ℝ} (hu : ContDiffAt ℝ 2 u (x s))
    (hFu : ∀ᶠ y in 𝓝 (x s), F (y, u y, gradient u y) = 0)
    (hx : HasDerivAt x (characteristicField F (x s, u (x s), gradient u (x s))).1 s) :
    HasDerivAt (fun r ↦ (x r, u (x r), gradient u (x r)))
      (characteristicField F (x s, u (x s), gradient u (x s))) s :=
  hasDerivWithinAt_univ.1
    (hu.hasDerivWithinAt_prodMk_gradient_of_characteristicField hFu hx.hasDerivWithinAt)

/-- **`F` is constant along the solutions of its characteristic system.** If `γ` is an integral
curve of the characteristic field of `F` on a preconnected set of times `I`, and `F` is
differentiable at each point of `γ`, then `F ∘ γ` is constant on `I`. -/
theorem _root_.IsIntegralCurveOn.apply_eq_of_characteristicField {γ : ℝ → E × ℝ × E} {I : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ characteristicField F) I) (hI : IsPreconnected I)
    (hF : ∀ t ∈ I, DifferentiableAt ℝ F (γ t)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    F (γ s) = F (γ t) := by
  have hd : ∀ r ∈ I, HasDerivWithinAt (fun r ↦ F (γ r)) 0 I r := fun r hr ↦ by
    have h := (hF r hr).hasFDerivAt.comp_hasDerivWithinAt r (hγ r hr)
    rwa [fderiv_apply_characteristicField] at h
  exact hI.eq_of_hasDerivWithinAt_zero hd hs ht

/-- The characteristic field of a `C^{n+1}` function is `Cⁿ`. -/
protected theorem _root_.ContDiffAt.characteristicField {n : WithTop ℕ∞} {q : E × ℝ × E}
    (hF : ContDiffAt ℝ (n + 1) F q) : ContDiffAt ℝ n (characteristicField F) q := by
  have hD : ContDiffAt ℝ n (fderiv ℝ F) q := hF.fderiv_right le_rfl
  have hv := (symplecticGradient (E := E)).contDiff.contDiffAt.comp q
    (hD.clm_comp (contDiffAt_const (c := (fst ℝ E E).prod ((0 : E × E →L[ℝ] ℝ).prod (snd ℝ E E)))))
  exact hv.fst.prodMk ((hv.fst.inner ℝ contDiffAt_snd.snd).prodMk
    (hv.snd.sub ((hD.clm_apply contDiffAt_const).smul contDiffAt_snd.snd)))

/-- The characteristic field of a `C^{n+1}` function is `Cⁿ`. -/
protected theorem _root_.ContDiff.characteristicField {n : WithTop ℕ∞}
    (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (characteristicField F) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hF.contDiffAt.characteristicField

/-- **Local existence and smooth dependence for the characteristic system.** If `F` is `C^{n+2}`
on a neighbourhood of `q₀`, where `n` may be `∞`, the characteristic system has a local flow `Φ`
with `Φ q 0 = q` and the flow law `Φ q (t + u) = Φ (Φ q t) u`, jointly `C^{n+1}` in the initial
point and the time on a neighbourhood of `(q₀, 0)`, along which `r ↦ Φ q r` solves the system near
`(q₀, 0)`. -/
theorem _root_.ContDiffOn.exists_contDiffOn_localFlow_characteristicField {n : ℕ∞}
    {s : Set (E × ℝ × E)} {q₀ : E × ℝ × E} (hF : ContDiffOn ℝ (n + 2) F s) (hs : s ∈ 𝓝 q₀) :
    ∃ (Φ : E × ℝ × E → ℝ → E × ℝ × E) (U : Set ((E × ℝ × E) × ℝ)), IsOpen U ∧ (q₀, 0) ∈ U ∧
      ContDiffOn ℝ (n + 1) (fun p ↦ Φ p.1 p.2) U ∧ (∀ q, Φ q 0 = q) ∧
      (∀ q t u, Φ q (t + u) = Φ (Φ q t) u) ∧
      ∀ᶠ p in 𝓝 (q₀, 0), HasDerivAt (Φ p.1) (characteristicField F (Φ p.1 p.2)) p.2 := by
  have hv : ContDiffOn ℝ (n + 1) (characteristicField F) (interior s) := fun q hq ↦
    (ContDiffAt.characteristicField (by
      simpa [add_assoc, one_add_one_eq_two] using
        hF.contDiffAt (mem_interior_iff_mem_nhds.1 hq))).contDiffWithinAt
  exact ODE.exists_contDiffOn_localFlow _ hv (interior_mem_nhds.2 hs)

/-- Local existence and smooth dependence for the characteristic system of a function `F` which
is `C^{n+2}` at the point `q₀`, with `n` finite: a local flow, with the flow law, along which
`r ↦ Φ q r` solves the system near `(q₀, 0)`. -/
theorem _root_.ContDiffAt.exists_contDiffOn_localFlow_characteristicField {n : ℕ}
    {q₀ : E × ℝ × E} (hF : ContDiffAt ℝ (n + 2) F q₀) :
    ∃ (Φ : E × ℝ × E → ℝ → E × ℝ × E) (U : Set ((E × ℝ × E) × ℝ)), IsOpen U ∧ (q₀, 0) ∈ U ∧
      ContDiffOn ℝ (n + 1) (fun p ↦ Φ p.1 p.2) U ∧ (∀ q, Φ q 0 = q) ∧
      (∀ q t u, Φ q (t + u) = Φ (Φ q t) u) ∧
      ∀ᶠ p in 𝓝 (q₀, 0), HasDerivAt (Φ p.1) (characteristicField F (Φ p.1 p.2)) p.2 := by
  obtain ⟨s, hs, hFs⟩ := hF.contDiffOn le_rfl (by simp [← one_add_one_eq_two, ← add_assoc])
  exact_mod_cast ContDiffOn.exists_contDiffOn_localFlow_characteristicField (n := n)
    (by exact_mod_cast hFs) hs

/-- **Uniqueness for the characteristic system.** Two solutions of the characteristic system of
`F` on a preconnected set of times which agree at one time agree throughout, as soon as `F` is
`C²` at every point of the first one. -/
theorem _root_.IsIntegralCurveOn.eqOn_of_characteristicField {γ δ : ℝ → E × ℝ × E} {I : Set ℝ}
    {t₀ : ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ characteristicField F) I)
    (hδ : IsIntegralCurveOn δ (fun _ ↦ characteristicField F) I) (hI : IsPreconnected I)
    (hF : ∀ t ∈ I, ContDiffAt ℝ 2 F (γ t)) (ht₀ : t₀ ∈ I) (h : γ t₀ = δ t₀) : EqOn γ δ I :=
  hγ.eqOn_of_contDiffAt hδ hI
    (fun t ht ↦ ContDiffAt.characteristicField (by simpa [one_add_one_eq_two] using hF t ht))
    ht₀ h

/-- **The quasilinear case, position.** For `F(x, z, p) = ⟪b(x, z), p⟫ + c(x, z)` with `b` and `c`
differentiable, the `x`-equation of the characteristic system is `x' = b(x, z)`. -/
theorem characteristicField_fst_of_quasilinear {b : E × ℝ → E} {c : E × ℝ → ℝ}
    {q : E × ℝ × E} (hb : DifferentiableAt ℝ b (q.1, q.2.1))
    (hc : DifferentiableAt ℝ c (q.1, q.2.1)) :
    (characteristicField (fun q ↦ ⟪b (q.1, q.2.1), q.2.2⟫ + c (q.1, q.2.1)) q).1 =
      b (q.1, q.2.1) := by
  have hπ : DifferentiableAt ℝ (fun q : E × ℝ × E ↦ (q.1, q.2.1)) q := by fun_prop
  have hF : DifferentiableAt ℝ (fun q ↦ ⟪b (q.1, q.2.1), q.2.2⟫ + c (q.1, q.2.1)) q :=
    ((hb.comp q hπ).inner ℝ differentiableAt_snd.snd).add (hc.comp q hπ)
  rw [hF.characteristicField_eq]
  simp [gradient_add_const, gradient_inner_const_left]

/-- **The quasilinear case, value.** For `F(x, z, p) = ⟪b(x, z), p⟫ + c(x, z)` with `b` and `c`
differentiable, the `z`-equation of the characteristic system is `z' = ⟪b(x, z), p⟫`. -/
theorem characteristicField_snd_fst_of_quasilinear {b : E × ℝ → E} {c : E × ℝ → ℝ}
    {q : E × ℝ × E} (hb : DifferentiableAt ℝ b (q.1, q.2.1))
    (hc : DifferentiableAt ℝ c (q.1, q.2.1)) :
    (characteristicField (fun q ↦ ⟪b (q.1, q.2.1), q.2.2⟫ + c (q.1, q.2.1)) q).2.1 =
      ⟪b (q.1, q.2.1), q.2.2⟫ := by
  rw [characteristicField_snd_fst_eq_inner, characteristicField_fst_of_quasilinear hb hc]

/-- **The quasilinear case, decoupling.** For `F(x, z, p) = ⟪b(x, z), p⟫ + c(x, z)` with `b` and
`c` differentiable, the `z`-equation of the characteristic system is `z' = -c(x, z)` where `F`
vanishes. Together with `x' = b(x, z)` this is a system for `(x, z)` which does not involve `p`. -/
theorem characteristicField_snd_fst_of_quasilinear_of_eq_zero {b : E × ℝ → E} {c : E × ℝ → ℝ}
    {q : E × ℝ × E} (hb : DifferentiableAt ℝ b (q.1, q.2.1))
    (hc : DifferentiableAt ℝ c (q.1, q.2.1))
    (hq : ⟪b (q.1, q.2.1), q.2.2⟫ + c (q.1, q.2.1) = 0) :
    (characteristicField (fun q ↦ ⟪b (q.1, q.2.1), q.2.2⟫ + c (q.1, q.2.1)) q).2.1 =
      -c (q.1, q.2.1) := by
  rw [characteristicField_snd_fst_of_quasilinear hb hc, eq_neg_of_add_eq_zero_left hq]

/-- The characteristic field of the transport equation `⟪b, ∇u⟫ = 0` with constant velocity `b`
is `(b, ⟪b, p⟫, 0)`. -/
@[simp]
theorem characteristicField_inner_const_left (b : E) (q : E × ℝ × E) :
    characteristicField (fun q ↦ ⟪b, q.2.2⟫) q = (b, ⟪b, q.2.2⟫, 0) := by
  rw [((differentiableAt_const b).inner ℝ differentiableAt_snd.snd).characteristicField_eq]
  simp [gradient_inner_const_left]

/-- The characteristics of the transport equation `⟪b, ∇u⟫ = 0` with constant velocity `b` are
`s ↦ (x + s b, z + s ⟪b, p⟫, p)`; where the equation holds, `⟪b, p⟫ = 0`, the position moves along
a line and the value and the momentum are constant. -/
theorem isIntegralCurve_characteristicField_inner_const_left (b : E) (q : E × ℝ × E) :
    IsIntegralCurve (fun s ↦ (q.1 + s • b, q.2.1 + s * ⟪b, q.2.2⟫, q.2.2))
      (fun _ ↦ characteristicField (fun q ↦ ⟪b, q.2.2⟫)) := by
  intro s
  simp only [characteristicField_inner_const_left]
  refine HasDerivAt.congr_deriv (((hasDerivAt_id s).smul_const b |>.const_add q.1).prodMk
    (((hasDerivAt_id s).mul_const _ |>.const_add _).prodMk (hasDerivAt_const s q.2.2))) ?_
  simp

end TauCeti
