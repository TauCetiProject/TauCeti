/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ContinuousLog.Basic
public import Mathlib.Topology.Path
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Number.AbsolutelyContinuous

/-!
# Continuous logarithms of a Borsuk map off a connected set

For two points `p` and `q` of the plane, the Borsuk map `z ↦ (z - p) / (z - q)` has a continuous
logarithm off any path from `p` to `q`, and more generally off any closed preconnected set that
contains both points. The classical reason is that a closed curve avoiding such a set winds equally
often around `p` and `q`. The main statements are:

* `TauCeti.hasContinuousLogOn_sub_div_sub_compl`: if `K` is closed and preconnected and
  `p, q ∈ K`, then the Borsuk map has a continuous logarithm on `Kᶜ`;
* `Path.hasContinuousLogOn_sub_div_sub_compl_range`: the Borsuk map of the two endpoints of any
  path has a continuous logarithm off the range of that path.

These are dual to `TauCeti.hasContinuousLogOn_sub_div_sub`, which produces a logarithm on a closed
set when the two points are joined in its complement.

The logarithmic derivative of the Borsuk map is `(z - p)⁻¹ - (z - q)⁻¹`. Its integral along a
closed curve in `Kᶜ` is `2πi` times the difference of the winding numbers of the curve about `p`
and `q`, which vanishes because the winding number is constant on the preconnected set `K`. So the
logarithmic derivative has a primitive on `Kᶜ`, by
`TauCeti.Contour.isExactOn_of_forall_closed_integral_eq_zero`, and the Borsuk map has a holomorphic
logarithm there, by `TauCeti.Contour.exists_differentiableOn_eqOn_exp_comp_of_isExactOn`.

## References

* S. Janiszewski, *Sur les coupures du plan faites par les continus*, Prace Mat.-Fiz. **26**
  (1913).
* M. H. A. Newman, *Elements of the Topology of Plane Sets of Points*, Chapter V.
-/

public section

namespace TauCeti

open Set

variable {K : Set ℂ} {p q : ℂ}

/-- **The Borsuk map has a continuous logarithm off a closed connected set joining its two
points.** Let `K` be closed and preconnected, with `p, q ∈ K`. Then `z ↦ (z - p) / (z - q)` has a
continuous logarithm on the complement of `K`. -/
theorem hasContinuousLogOn_sub_div_sub_compl (hK : IsClosed K) (hKc : IsPreconnected K)
    (hp : p ∈ K) (hq : q ∈ K) : HasContinuousLogOn (fun z => (z - p) / (z - q)) Kᶜ := by
  have hU : IsOpen Kᶜ := hK.isOpen_compl
  have hne : ∀ w ∈ K, ∀ z ∈ Kᶜ, z - w ≠ 0 := fun w hw z hz h => hz (sub_eq_zero.mp h ▸ hw)
  have hcont : ∀ w ∈ K, ContinuousOn (fun z : ℂ => (z - w)⁻¹) Kᶜ := fun w hw =>
    (continuousOn_id.sub continuousOn_const).inv₀ (hne w hw)
  -- a closed curve off `K` has the same winding number about `p` and about `q`
  have hex : Complex.IsExactOn (fun z => (z - p)⁻¹ - (z - q)⁻¹) Kᶜ := by
    refine Contour.isExactOn_of_forall_closed_integral_eq_zero hU ((hcont p hp).sub (hcont q hq))
      fun γ a b hγ hγU hclosed => ?_
    have hac := hγ.absolutelyContinuousOnInterval
    have hsub : K ⊆ (γ '' uIcc a b)ᶜ := subset_compl_comm.mp (image_subset_iff.mpr hγU)
    have hw := hac.windingNumber_eq_of_mem_connectedComponentIn hclosed
      (hKc.subset_connectedComponentIn hp hsub hq)
    rw [hac.windingNumber_eq_integral (hsub hq), hac.windingNumber_eq_integral (hsub hp),
      mul_right_inj' (inv_ne_zero Complex.two_pi_I_ne_zero)] at hw
    simp_rw [smul_eq_mul, mul_sub, mul_comm (deriv γ _)]
    rw [intervalIntegral.integral_sub (hac.intervalIntegrable_inv_sub_mul_deriv (hsub hp))
      (hac.intervalIntegrable_inv_sub_mul_deriv (hsub hq)), hw, sub_self]
  have hlog : EqOn (fun z => (z - p)⁻¹ - (z - q)⁻¹)
      (logDeriv fun z => (z - p) / (z - q)) Kᶜ := by
    intro z hz
    have h := logDeriv_div (f := fun z => z - p) (g := fun z => z - q) z (hne p hp z hz)
      (hne q hq z hz) (by fun_prop) (by fun_prop)
    rw [show (fun z => (z - p) / (z - q)) = (fun z => z - p) / fun z => z - q from rfl, h]
    simp [logDeriv_apply]
  obtain ⟨F, hF⟩ := hex
  obtain ⟨L, hLd, hL⟩ := Contour.exists_differentiableOn_eqOn_exp_comp_of_isExactOn
    (g := fun z => (z - p) / (z - q)) hU
    ((differentiableOn_id.sub_const p).div (differentiableOn_id.sub_const q) (hne q hq))
    (by
      rintro ⟨z, hz, h0⟩
      exact div_ne_zero (hne p hp z hz) (hne q hq z hz) h0)
    ⟨F, fun z hz => hlog hz ▸ hF z hz⟩
  exact hasContinuousLogOn_iff.mpr ⟨L, hLd.continuousOn, fun z hz => hL hz⟩

end TauCeti

namespace Path

open Set TauCeti

variable {p q : ℂ}

/-- **The Borsuk map of the endpoints of a path has a continuous logarithm off the path.** For
any path `γ` from `p` to `q`, the map `z ↦ (z - p) / (z - q)` has a continuous logarithm on the
complement of `range γ`. The path need not be injective. -/
theorem hasContinuousLogOn_sub_div_sub_compl_range (γ : Path p q) :
    HasContinuousLogOn (fun z => (z - p) / (z - q)) (range γ)ᶜ :=
  hasContinuousLogOn_sub_div_sub_compl (isCompact_range γ.continuous).isClosed
    (isPreconnected_range γ.continuous) γ.source_mem_range γ.target_mem_range

end Path
