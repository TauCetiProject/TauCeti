/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.IntegrableSecondDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Contour.Winding.Integrand
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Unit-speed planar arcs with integrable signed curvature

Let `γ` be a planar curve, continuous on `[a, b]`, `C²` and of unit speed in `(a, b)`. Its signed
curvature is `k = Im (γ'' · conj γ')`, and `γ'' = i k γ'`: the acceleration is orthogonal to the
velocity. If `k` is interval integrable on `[a, b]`, so is `γ''`, and the unit tangent `γ'`
extends continuously to `[a, b]`. Hence `γ` is the restriction to `[a, b]` of a `C¹` curve on
the line with unit tangents on `[a, b]`, and the one-sided derivatives of `γ` at `a` and `b`
exist and are unit vectors. The curvature may be unbounded near the endpoints.

## Main results

* `TauCeti.Contour.realWindingIntegrand_eq_im_mul_conj`: at a unit vector `z`, the angular
  integrand of `(z, v)` is `Im (v · conj z)`; for `z = γ'` and `v = γ''` this is the signed
  curvature.
* `TauCeti.Contour.norm_deriv_deriv_eq_abs_im`: `‖γ''‖ = |k|` for a curve of unit speed.
* `TauCeti.Contour.exists_contDiff_one_eqOn_Icc_of_norm_deriv_eq_one`: the `C¹` extension.
* `TauCeti.hasDerivWithinAt_Ici_of_eqOn_Icc`, `TauCeti.hasDerivWithinAt_Iic_of_eqOn_Icc`: the
  one-sided derivatives at the endpoints of `[a, b]` of a function agreeing on `[a, b]` with a
  differentiable one.
-/

public section

open Set MeasureTheory
open scoped ComplexConjugate Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F} {a b : ℝ}

/-- A function agreeing on `[a, b]` with a function `g` differentiable at `a` has the right
derivative `deriv g a` at `a`. -/
theorem hasDerivWithinAt_Ici_of_eqOn_Icc (hab : a < b) (hg : DifferentiableAt ℝ g a)
    (h : EqOn g f (Icc a b)) : HasDerivWithinAt f (deriv g a) (Ici a) a :=
  ((hg.hasDerivAt.hasDerivWithinAt (s := Icc a b)).congr (fun _ hx ↦ (h hx).symm)
    (h (left_mem_Icc.2 hab.le)).symm).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)

/-- A function agreeing on `[a, b]` with a function `g` differentiable at `b` has the left
derivative `deriv g b` at `b`. -/
theorem hasDerivWithinAt_Iic_of_eqOn_Icc (hab : a < b) (hg : DifferentiableAt ℝ g b)
    (h : EqOn g f (Icc a b)) : HasDerivWithinAt f (deriv g b) (Iic b) b :=
  ((hg.hasDerivAt.hasDerivWithinAt (s := Icc a b)).congr (fun _ hx ↦ (h hx).symm)
    (h (right_mem_Icc.2 hab.le)).symm).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)

namespace Contour

variable {γ : ℝ → ℂ}

/-- At a unit vector `z`, the angular integrand of `(z, v)` is `Im (v · conj z)`. -/
theorem realWindingIntegrand_eq_im_mul_conj {z : ℂ} (hz : ‖z‖ = 1) (v : ℂ) :
    realWindingIntegrand z v = (v * conj z).im := by
  rw [realWindingIntegrand_def, Complex.inv_eq_conj hz, mul_comm]

/-- The acceleration of a planar curve of unit speed is orthogonal to its velocity. -/
theorem re_deriv_deriv_mul_conj_deriv_eq_zero (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1) {t : ℝ} (ht : t ∈ Ioo a b) :
    (deriv (deriv γ) t * conj (deriv γ t)).re = 0 := by
  have hd1 : ContDiffOn ℝ 1 (deriv γ) (Ioo a b) := hγ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hd1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have h2 : HasDerivAt (fun s ↦ ‖deriv γ s‖ ^ 2) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by simp [hunit s hs])
  have h3 := hd.norm_sq.unique h2
  rw [Complex.inner] at h3
  linarith

/-- The norm of the acceleration of a planar curve of unit speed is the absolute value of its
signed curvature. -/
theorem norm_deriv_deriv_eq_abs_im (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1) {t : ℝ} (ht : t ∈ Ioo a b) :
    ‖deriv (deriv γ) t‖ = |(deriv (deriv γ) t * conj (deriv γ t)).im| := by
  rw [Complex.abs_im_eq_norm.2 (re_deriv_deriv_mul_conj_deriv_eq_zero hγ hunit ht), norm_mul,
    RCLike.norm_conj, hunit t ht, mul_one]

/-- The second derivative of a planar curve of unit speed with interval-integrable signed
curvature is interval integrable. -/
theorem intervalIntegrable_deriv_deriv_of_norm_deriv_eq_one (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hk : IntervalIntegrable (fun t ↦ (deriv (deriv γ) t * conj (deriv γ t)).im) volume a b) :
    IntervalIntegrable (deriv (deriv γ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hk ⊢
  have hc : ContinuousOn (deriv (deriv γ)) (Ioo a b) :=
    ((hγ.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).deriv_of_isOpen isOpen_Ioo (m := 0)
      (by norm_num)).continuousOn
  exact Integrable.mono' (Integrable.abs hk) (hc.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht ↦
      (norm_deriv_deriv_eq_abs_im hγ hunit ht).le))

/-- A planar arc, continuous on `[a, b]`, `C²` and of unit speed in `(a, b)`, with
interval-integrable signed curvature, agrees on `[a, b]` with a `C¹` curve on the line whose
tangents on `[a, b]` are unit vectors. -/
theorem exists_contDiff_one_eqOn_Icc_of_norm_deriv_eq_one
    (hc : ContinuousOn γ (Icc a b)) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hk : IntervalIntegrable (fun t ↦ (deriv (deriv γ) t * conj (deriv γ t)).im) volume a b) :
    ∃ G : ℝ → ℂ, ContDiff ℝ 1 G ∧ EqOn G γ (Icc a b) ∧ ∀ t ∈ Icc a b, ‖deriv G t‖ = 1 := by
  rcases lt_or_ge a b with hab | hba
  swap
  · refine ⟨fun t : ℝ ↦ γ a + (t - a : ℝ), ?_, ?_, ?_⟩
    · exact contDiff_const.add (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))
    · intro t ht
      obtain rfl : t = a := le_antisymm (ht.2.trans hba) ht.1
      simp
    · intro t _
      have hd : HasDerivAt (fun t : ℝ ↦ γ a + (t - a : ℝ)) (1 : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.sub_const (a : ℂ)).const_add (γ a)
      rw [hd.deriv, norm_one]
  obtain ⟨G, hG, hGγ⟩ := exists_contDiff_one_eqOn_Icc_of_intervalIntegrable_deriv_deriv hc hγ
    (intervalIntegrable_deriv_deriv_of_norm_deriv_eq_one hab.le hγ hunit hk)
  refine ⟨G, hG, hGγ, fun t ht ↦ ?_⟩
  have hcont : Continuous fun s ↦ ‖deriv G s‖ := (hG.continuous_deriv le_rfl).norm
  have hIoo : EqOn (fun s ↦ ‖deriv G s‖) (fun _ ↦ (1 : ℝ)) (Ioo a b) := fun s hs ↦ by
    simp only [(hGγ.mono Ioo_subset_Icc_self).deriv isOpen_Ioo hs, hunit s hs]
  exact hIoo.closure hcont continuous_const (by rwa [closure_Ioo hab.ne])

end Contour

end TauCeti
