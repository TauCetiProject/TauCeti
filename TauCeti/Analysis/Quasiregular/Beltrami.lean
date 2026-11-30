/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
public import TauCeti.Analysis.Quasiregular.Euclidean
import Mathlib.LinearAlgebra.Complex.Orientation
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Planar quasiregularity from a bound on the Beltrami coefficient

A real-linear map `A z = z a + conj z b` of the plane, with Wirtinger parts `a` and `b`, has norm
`|a| + |b|` and Jacobian `|a|² - |b|²` (`TauCeti.norm_wirtingerPartsCLM`,
`TauCeti.det_wirtingerPartsCLM`). So for `k < 1` the Beltrami bound `|b| ≤ k |a|` is the
distortion inequality

`‖A‖² ≤ K det A`,  `K = (1 + k) / (1 - k)`

(`TauCeti.norm_wirtingerPartsCLM_sq_le_mul_det`), read off from the outer distortion of `A`
(`Orientation.outerDistortion_wirtingerPartsCLM_le_iff`). For a map `f : ℂ → ℂ` this is the
pointwise inequality `‖Df(x)‖² ≤ K det Df(x)` under `|\bar∂f(x)| ≤ k |∂f(x)|`
(`TauCeti.norm_fderiv_sq_le_mul_det_of_norm_conjWirtingerDeriv_le`), and a `C¹` map satisfying
the Beltrami bound at every point of an open set `Ω` is `K`-quasiregular on `Ω`
(`TauCeti.isQuasiregularOn_of_forall_norm_conjWirtingerDeriv_le`). This is the form in which a
pointwise estimate of the Beltrami coefficient, such as that of the projection of a
pseudoholomorphic curve to the base of normal coordinates, gives the quasiregular distortion
`K = (1 + k) / (1 - k)`.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., AMS University Lecture Series
  **38**, 2006, Chapter I.
-/

public section

noncomputable section

open Complex MeasureTheory Module TopologicalSpace

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-- **The Beltrami bound gives the distortion inequality.** For `k < 1`, if the Wirtinger parts
of `A z = z a + conj z b` satisfy `|b| ≤ k |a|`, then `‖A‖² ≤ (1 + k) / (1 - k) · det A`. -/
theorem norm_wirtingerPartsCLM_sq_le_mul_det {k : ℝ} (hk : k < 1) {a b : ℂ}
    (h : ‖b‖ ≤ k * ‖a‖) :
    ‖wirtingerPartsCLM a b‖ ^ 2 ≤ (1 + k) / (1 - k) * (wirtingerPartsCLM a b).det := by
  rcases lt_or_ge k 0 with hk₀ | hk₀
  · -- A negative bound forces `a = b = 0`, where both sides vanish.
    have ha : a = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg a, norm_nonneg b])
    have hb : b = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg a, norm_nonneg b])
    rw [norm_wirtingerPartsCLM, ContinuousLinearMap.det, det_wirtingerPartsCLM, ha, hb]
    simp
  have hK : 0 ≤ (1 + k) / (1 - k) := div_nonneg (by linarith) (by linarith)
  have h' := (Complex.orientation.outerDistortion_le_ofReal_iff Complex.orientation two_pos hK).1
    ((Complex.orientation.outerDistortion_wirtingerPartsCLM_le_iff hk a b).2 h)
  rw [Orientation.orientedJacobian_self, LinearMap.toContinuousLinearMap_coe] at h'
  exact h'

/-- **Pointwise quasiregularity from the Beltrami bound.** For `k < 1`, if
`|\bar∂f(x)| ≤ k |∂f(x)|`, then `‖Df(x)‖² ≤ (1 + k) / (1 - k) · det Df(x)`. -/
theorem norm_fderiv_sq_le_mul_det_of_norm_conjWirtingerDeriv_le {f : ℂ → ℂ} {x : ℂ} {k : ℝ}
    (hk : k < 1) (h : ‖conjWirtingerDeriv f x 1‖ ≤ k * ‖wirtingerDeriv f x 1‖) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ (1 + k) / (1 - k) * (fderiv ℝ f x).det := by
  rw [fderiv_eq_wirtingerPartsCLM]
  exact norm_wirtingerPartsCLM_sq_le_mul_det hk h

/-- **Quasiregularity from the Beltrami bound.** For `0 ≤ k < 1`, a map `f : ℂ → ℂ` of class `C¹`
on an open set `Ω` with `|\bar∂f| ≤ k |∂f|` at every point of `Ω` is `K`-quasiregular on `Ω`,
with `K = (1 + k) / (1 - k)`. The bound `0 ≤ k` is needed for `1 ≤ K`. -/
theorem isQuasiregularOn_of_forall_norm_conjWirtingerDeriv_le {f : ℂ → ℂ} {Ω : Opens ℂ} {k : ℝ}
    (hk₀ : 0 ≤ k) (hk : k < 1) (hf : ContDiffOn ℝ 1 f Ω)
    (h : ∀ x ∈ (Ω : Set ℂ), ‖conjWirtingerDeriv f x 1‖ ≤ k * ‖wirtingerDeriv f x 1‖) :
    IsQuasiregularOn ((1 + k) / (1 - k)) Ω f := by
  have hcont : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  refine (isQuasiregularOn_iff_of_differentiableAt
    (fun x hx ↦ (hf.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx))
    (hcont.locallyIntegrableOn Ω.isOpen.measurableSet)).2 ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · exact (hcont.norm.pow _).locallyIntegrableOn Ω.isOpen.measurableSet
  · refine ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [Complex.finrank_real_complex]
    exact norm_fderiv_sq_le_mul_det_of_norm_conjWirtingerDeriv_le hk (h x hx)

end TauCeti
