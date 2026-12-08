/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# The third derivative of a composition along a curve

Faà di Bruno's formula `iteratedDeriv_vcomp_three` writes the third derivative of `g ∘ X` at `x`
as four terms. After a continuous linear map `L` that vanishes on the range of `Dg(X x)`, the
term with the third derivative of the curve drops out. What remains is the third derivative of
`g` in the direction of the velocity `X'(x)` and the second derivative of `g` paired with the
velocity and the acceleration `X''(x)`.

Along a line, the curve has neither acceleration nor third derivative, so the third derivative of
`s ↦ g (x + s • v)` at `0` is `D³g(x) (v, v, v)`. Reading a composition `g ∘ h` along a line gives
the third-order chain rule at a critical point `h x` of `g`, along a vector `v` with `Dh(x) v` in
the kernel of the Hessian of `g`: the two terms of the chain rule other than
`D³g(h x) (Dh(x) v, Dh(x) v, Dh(x) v)` vanish there.

## Main results

* `TauCeti.iteratedDeriv_three_comp_of_apply_fderiv_eq_zero`: if `L ∘ Dg(X x) = 0`, then
  `(L ∘ g ∘ X)'''(x) = L (D³g (X', X', X')) + L (D²g (X'', X')) + 2 L (D²g (X', X''))`.
* `TauCeti.iteratedDeriv_three_comp_add_smul`: the third derivative of `s ↦ g (x + s • v)` at `0`
  is `D³g(x) (v, v, v)`.
* `TauCeti.fderiv_fderiv_fderiv_comp_apply_of_fderiv_eq_zero`: if `Dg(h x) = 0` and
  `D²g(h x) (Dh(x) v) = 0`, then `D³(g ∘ h)(x) (v, v, v) = D³g(h x) (Dh(x) v, Dh(x) v, Dh(x) v)`.
-/

public section

namespace TauCeti

section NontriviallyNormedField

variable {𝕜 F G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- **The third derivative of a composition along a curve, projected.** If `g` and the curve `X`
are `C³` and `L` vanishes on the range of `Dg(X x)`, then the third derivative of
`a ↦ L (g (X a))` at `x` is `L (D³g (X', X', X')) + L (D²g (X'', X')) + 2 L (D²g (X', X''))`,
with all derivatives of `g` taken at `X x` and those of `X` at `x`. -/
theorem iteratedDeriv_three_comp_of_apply_fderiv_eq_zero {g : F → G} {L : G →L[𝕜] H}
    {X : 𝕜 → F} {x : 𝕜} (hg : ContDiffAt 𝕜 3 g (X x)) (hX : ContDiffAt 𝕜 3 X x)
    (hL : ∀ y, L (fderiv 𝕜 g (X x) y) = 0) :
    iteratedDeriv 3 (fun a ↦ L (g (X a))) x =
      L (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) (X x) (deriv X x) (deriv X x) (deriv X x)) +
        L (fderiv 𝕜 (fderiv 𝕜 g) (X x) (iteratedDeriv 2 X x) (deriv X x)) +
        2 • L (fderiv 𝕜 (fderiv 𝕜 g) (X x) (deriv X x) (iteratedDeriv 2 X x)) := by
  -- Faà di Bruno's formula for `(L ∘ g) ∘ X`; `L ∘ Dg(X x) = 0` kills its last term.
  have hLg : fderiv 𝕜 (L ∘ g) (X x) = L.comp (fderiv 𝕜 g (X x)) :=
    (L.hasFDerivAt.comp (X x) (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h₃ := iteratedDeriv_vcomp_three (L.contDiff.contDiffAt.comp (X x) hg) hX
  rw [L.iteratedFDeriv_comp_left hg le_rfl, L.iteratedFDeriv_comp_left hg (i := 2) (by norm_num),
    hLg] at h₃
  simpa [Function.comp_def, hL, iteratedFDeriv_three_apply, iteratedFDeriv_two_apply] using h₃

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The third derivative along a line.** If `g` is `C³` at `x`, the third derivative at `0` of
its restriction `s ↦ g (x + s • v)` to the line through `x` in the direction `v` is
`D³g(x) (v, v, v)`. -/
theorem iteratedDeriv_three_comp_add_smul {g : E → F} {x : E} (hg : ContDiffAt 𝕜 3 g x) (v : E) :
    iteratedDeriv 3 (fun s : 𝕜 ↦ g (x + s • v)) 0 = fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) x v v v := by
  have hγ : ContDiffAt 𝕜 3 (fun s : 𝕜 ↦ x + s • v) 0 := by fun_prop
  have h₁ : deriv (fun s : 𝕜 ↦ x + s • v) = fun _ ↦ v := by
    funext s
    simpa using ((hasDerivAt_id s).smul_const v).const_add x |>.deriv
  have h₂ : iteratedDeriv 2 (fun s : 𝕜 ↦ x + s • v) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h₁, deriv_const']
  have h₃ : iteratedDeriv 3 (fun s : 𝕜 ↦ x + s • v) 0 = 0 := by
    rw [iteratedDeriv_succ, h₂, deriv_const]
  -- Faà di Bruno's formula; the line has no acceleration and no third derivative.
  have h := iteratedDeriv_vcomp_three (g := g) (x := 0) (by simpa using hg) hγ
  rw [h₃, congrFun h₂ 0, congrFun h₁ 0] at h
  simpa [Function.comp_def, iteratedFDeriv_three_apply, iteratedFDeriv_two_apply] using h

end NontriviallyNormedField

section RCLike

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The third-order chain rule along the kernel of the Hessian at a critical point.** Let `g` be
`C³` at `h x` and `h` be `C³` at `x`, with `h x` a critical point of `g`. If `Dh(x) v` lies in the
kernel of the Hessian of `g` at `h x`, then
`D³(g ∘ h)(x) (v, v, v) = D³g(h x) (Dh(x) v, Dh(x) v, Dh(x) v)`. In general the third derivative of
`g ∘ h` along `v` has two more terms, `3 D²g(h x) (D²h(x) (v, v), Dh(x) v)` and
`Dg(h x) (D³h(x) (v, v, v))`; the hypotheses kill both. -/
theorem fderiv_fderiv_fderiv_comp_apply_of_fderiv_eq_zero {g : F → G} {h : E → F} {x : E}
    (hg : ContDiffAt 𝕜 3 g (h x)) (hh : ContDiffAt 𝕜 3 h x) (hc : fderiv 𝕜 g (h x) = 0) {v : E}
    (hv : fderiv 𝕜 (fderiv 𝕜 g) (h x) (fderiv 𝕜 h x v) = 0) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 (g ∘ h))) x v v v =
      fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) (h x) (fderiv 𝕜 h x v) (fderiv 𝕜 h x v)
        (fderiv 𝕜 h x v) := by
  have hdh : DifferentiableAt 𝕜 h x := hh.differentiableAt (by norm_num)
  -- Read the left side along the line `s ↦ x + s • v`, whose image under `h` is the curve `X`.
  rw [← iteratedDeriv_three_comp_add_smul (hg.comp x hh) v]
  set X : 𝕜 → F := fun s ↦ h (x + s • v)
  have hX0 : X 0 = h x := by simp [X]
  have hX : ContDiffAt 𝕜 3 X 0 := by
    refine ContDiffAt.comp (g := h) (0 : 𝕜) ?_ (by fun_prop)
    simpa using hh
  have hX' : deriv X 0 = fderiv 𝕜 h x v := by
    have hline : HasDerivAt (fun s : 𝕜 ↦ x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const v).const_add x
    have hh0 : HasFDerivAt h (fderiv 𝕜 h x) (x + (0 : 𝕜) • v) := by
      simpa using hdh.hasFDerivAt
    exact (hh0.comp_hasDerivAt (0 : 𝕜) hline).deriv
  have hsymm := hg.isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_num)
  have h₃ := iteratedDeriv_three_comp_of_apply_fderiv_eq_zero (L := ContinuousLinearMap.id 𝕜 G)
    (g := g) (X := X) (x := 0) (by rwa [hX0]) hX (by simp [hX0, hc])
  -- The two middle terms vanish, since `Dh(x) v` is in the kernel of the symmetric Hessian.
  rw [show (fun s : 𝕜 ↦ (g ∘ h) (x + s • v)) = fun s ↦ ContinuousLinearMap.id 𝕜 G (g (X s)) from
    rfl, h₃, hX0, hX', hsymm (iteratedDeriv 2 X 0) (fderiv 𝕜 h x v)]
  simp [hv]

end RCLike

end TauCeti
