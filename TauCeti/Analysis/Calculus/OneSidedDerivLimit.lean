/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# One-sided derivatives from one-sided derivative limits

A function continuous at `t₀` from one side, whose derivative tends to a non-zero `L` from that
side, has one-sided derivative `L` at `t₀`. Mathlib's `hasDerivWithinAt_Ici_of_tendsto_deriv`
states this over a set containing a right neighbourhood on which the function is differentiable;
here that differentiability comes for free, since `deriv γ t = 0` wherever `γ` is not
differentiable and the non-zero limit makes `deriv γ` eventually non-zero. This is the form in
which the one-sided tangents of a piecewise-`C¹` immersion arrive.

For the normal derivative in Hopf's lemma, we also consider a function differentiable
along an inward ray away from its endpoint. The limit of its outward directional
derivatives may be zero.

## Main results

* `TauCeti.hasDerivWithinAt_Ioi_of_tendsto_deriv_of_ne_zero` — the right-sided derivative from
  a non-zero right derivative limit and right continuity.
* `TauCeti.hasDerivWithinAt_Iio_of_tendsto_deriv_of_ne_zero` — the left counterpart.
* `TauCeti.hasDerivWithinAt_sub_smul_of_tendsto_fderiv` — the right derivative along a ray
  from a limit of directional derivatives, including a zero limit.

## Provenance

The two `_of_ne_zero` lemmas are adapted from `hasDerivWithinAt_Ioi_of_tendsto` and
`hasDerivWithinAt_Iio_of_tendsto` of
`FlatnessConditions.lean` in the AINTLIB `LeanModularForms` development. The crossing analysis
of contour integrals (for instance `TauCeti.Analysis.Contour.Crossing.Monotonicity`) uses these
lemmas to recover the one-sided tangents of a piecewise-`C¹` curve from derivative limits.
-/

public section

namespace TauCeti

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function continuous from the right at `t₀` whose derivative tends to a non-zero `L` from
the right has right derivative `L` at `t₀`. No differentiability hypothesis is needed: since
`deriv γ t = 0` wherever `γ` is not differentiable, the non-zero limit makes `γ` differentiable on
a punctured right neighbourhood of `t₀`. -/
theorem hasDerivWithinAt_Ioi_of_tendsto_deriv_of_ne_zero {γ : ℝ → E} {t₀ : ℝ} {L : E}
    (hγ_cont : ContinuousWithinAt γ (Ici t₀) t₀) (hL_ne : L ≠ 0)
    (hL : Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 L)) :
    HasDerivWithinAt γ L (Ioi t₀) t₀ :=
  hasDerivWithinAt_Ioi_iff_Ici.mpr <|
    hasDerivWithinAt_Ici_of_tendsto_deriv (s := {t | deriv γ t ≠ 0} ∩ Ioi t₀)
      (fun _ ht => (differentiableAt_of_deriv_ne_zero ht.1).differentiableWithinAt)
      (hγ_cont.mono (inter_subset_right.trans Ioi_subset_Ici_self))
      (inter_mem (hL.eventually_ne hL_ne) self_mem_nhdsWithin) hL

/-- A function continuous from the left at `t₀` whose derivative tends to a non-zero `L` from
the left has left derivative `L` at `t₀`; the left counterpart of
`hasDerivWithinAt_Ioi_of_tendsto_deriv_of_ne_zero`. -/
theorem hasDerivWithinAt_Iio_of_tendsto_deriv_of_ne_zero {γ : ℝ → E} {t₀ : ℝ} {L : E}
    (hγ_cont : ContinuousWithinAt γ (Iic t₀) t₀) (hL_ne : L ≠ 0)
    (hL : Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 L)) :
    HasDerivWithinAt γ L (Iio t₀) t₀ :=
  hasDerivWithinAt_Iio_iff_Iic.mpr <|
    hasDerivWithinAt_Iic_of_tendsto_deriv (s := {t | deriv γ t ≠ 0} ∩ Iio t₀)
      (fun _ ht => (differentiableAt_of_deriv_ne_zero ht.1).differentiableWithinAt)
      (hγ_cont.mono (inter_subset_right.trans Iio_subset_Iic_self))
      (inter_mem (hL.eventually_ne hL_ne) self_mem_nhdsWithin) hL

/-- If the outward derivatives along an inward ray converge to `d`, the restriction
to the ray has right derivative `-d` at its endpoint. Continuity and differentiability
are needed only along the ray for small positive parameters. -/
theorem hasDerivWithinAt_sub_smul_of_tendsto_fderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {x₀ e : E} {d : F}
    {s : Set ℝ} (hs : s ∈ 𝓝[>] (0 : ℝ))
    (hcont : ContinuousWithinAt (fun t : ℝ ↦ u (x₀ - t • e)) s 0)
    (hu : ∀ t ∈ s, DifferentiableAt ℝ u (x₀ - t • e))
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (x₀ - t • e) e) (𝓝[>] 0) (𝓝 d)) :
    HasDerivWithinAt (fun t : ℝ ↦ u (x₀ - t • e)) (-d) (Ici 0) 0 := by
  let f := fun t : ℝ ↦ u (x₀ - t • e)
  have hf (t : ℝ) (ht : t ∈ s) : HasDerivAt f (-fderiv ℝ u (x₀ - t • e) e) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ - s • e) (-e) t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_sub x₀
    have h' := (hu t ht).hasFDerivAt.comp_hasDerivAt t hline
    rwa [map_neg] at h'
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt) hcont hs
    (hd.neg.congr' (by filter_upwards [hs] with t ht using (hf t ht).deriv.symm))

end TauCeti
