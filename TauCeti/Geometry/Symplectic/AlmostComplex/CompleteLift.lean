/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply

/-!
# The complete lift of an almost complex structure on a normed space

A field `J` of endomorphisms of a real normed space `F` induces the field

`(x, y) ↦ ((v, w) ↦ (J x v, (dJ x y) v + J x w))`

of endomorphisms of `TF = F × F` (`TauCeti.completeLift`). Its second component is the
derivative of `(x, v) ↦ J x v` in the direction `(y, w)`. If `J` is an almost complex structure,
then so is the complete lift (`TauCeti.completeLift_mul_self`), and if `J` is `C^{n+1}`,
then the complete lift is `C^n` (`TauCeti.contDiffOn_completeLift`).

The complete lift encodes the linearized Cauchy–Riemann equation: if `u` is a `J`-holomorphic map
and `ξ` a solution of the linearized equation at `u`, then `(u, ξ)` is holomorphic for the complete
lift of `J`. In particular, a family of `J`-holomorphic maps together with its derivative in a
parameter is a family of holomorphic maps for the complete lift, so that the regularity of such
families in the parameter can be proved by induction on the order of differentiability.

## Main definitions

* `TauCeti.completeLift`: the field of endomorphisms of `F × F` induced by one of `F`.

## Main results

* `TauCeti.completeLift_mul_self`: it is almost complex if the given field is.
* `TauCeti.contDiffOn_completeLift`: it is `C^n` if the given field is `C^{n+1}`.

## References

* K. Yano and S. Ishihara, *Tangent and Cotangent Bundles*, Marcel Dekker (1973), for complete lifts
  of tensor fields.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The complete lift** of a field `J` of endomorphisms of `F`: the field
`(x, y) ↦ ((v, w) ↦ (J x v, (dJ x y) v + J x w))` of endomorphisms of `TF = F × F`. -/
def completeLift (J : F → F →L[ℝ] F) (q : F × F) : F × F →L[ℝ] F × F :=
  ((J q.1).comp (.fst ℝ F F)).prod
    ((fderiv ℝ J q.1 q.2).comp (.fst ℝ F F) + (J q.1).comp (.snd ℝ F F))

/-- The value of the complete lift at `(x, y)` on `(v, w)` is
`(J x v, (dJ x y) v + J x w)`. -/
@[simp]
theorem completeLift_apply (J : F → F →L[ℝ] F) (q v : F × F) :
    completeLift J q v = (J q.1 v.1, fderiv ℝ J q.1 q.2 v.1 + J q.1 v.2) := by
  simp [completeLift]

/-- The complete lift of an almost complex structure is an almost complex structure: at `(x, y)`
this needs `J² = -1` near `x` and the derivative of `J` at `x`. -/
theorem completeLift_mul_self {J : F → F →L[ℝ] F} {q : F × F}
    (hJ : DifferentiableAt ℝ J q.1) (hJsq : ∀ᶠ x in 𝓝 q.1, J x * J x = -1) :
    completeLift J q * completeLift J q = -1 := by
  have hd := hJ.hasFDerivAt
  have hsq (v : F) : J q.1 (J q.1 v) = -v := by
    simpa using DFunLike.congr_fun hJsq.self_of_nhds v
  refine ContinuousLinearMap.ext fun v ↦ ?_
  -- Differentiate `(-J) J = 1`.
  have hv : J q.1 (fderiv ℝ J q.1 q.2 v.1) + fderiv ℝ J q.1 q.2 (J q.1 v.1) = 0 := by
    have := hd.neg.apply_apply_eq_neg_of_eventually_comp_eq_id hd
      (hJsq.mono fun x hx ↦ ContinuousLinearMap.ext fun v ↦ by
        simpa [neg_eq_iff_eq_neg] using DFunLike.congr_fun hx v) q.2 v.1
    simpa [neg_eq_iff_add_eq_zero, add_comm] using this
  ext
  · simp [hsq]
  · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      completeLift_apply, map_add, hsq]
    rw [← add_assoc, add_comm (fderiv ℝ J q.1 q.2 (J q.1 v.1)), hv]
    simp

/-- The complete lift of a field of class `C^{n+1}` is of class `C^n`. -/
theorem contDiffOn_completeLift {n : ℕ∞ω} {J : F → F →L[ℝ] F} {W : Set F} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ (n + 1) J W) :
    ContDiffOn ℝ n (completeLift J) (W ×ˢ univ) := by
  have h₁ : ContDiffOn ℝ n (fun q : F × F ↦ J q.1) (W ×ˢ univ) :=
    (hJ.of_le le_self_add).comp contDiffOn_fst mapsTo_fst_prod
  have h₂ := hJ.fderiv_apply_prod_of_isOpen hW le_rfl
  exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := F × F) (F := F) (G := F) ℝ).contDiff
    |>.comp_contDiffOn ((h₁.clm_comp contDiffOn_const).prodMk
      ((h₂.clm_comp contDiffOn_const).add (h₁.clm_comp contDiffOn_const)))

end TauCeti
