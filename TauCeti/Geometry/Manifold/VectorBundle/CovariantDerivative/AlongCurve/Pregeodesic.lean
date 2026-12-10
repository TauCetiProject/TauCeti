/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
import TauCeti.Analysis.ODE.SecondOrder.Reparametrization

/-!
# Pregeodesics of a connection

A *pregeodesic* of a connection `∇` on the tangent bundle is a `C²` curve with nowhere-vanishing
velocity whose covariant acceleration is a multiple of its velocity, `D_t γ' = f γ'`, with `f`
continuous.  Its image is that of a geodesic: a change of parameter `φ` turns it into one.  By the
chain rule for the covariant acceleration,

`D_t (γ ∘ φ)' = (φ'' + f(φ) φ'²) γ'(φ)`,

so `γ ∘ φ` is a geodesic as soon as `φ'' + f(φ) φ'² = 0`, and on an open interval this equation
has an increasing solution mapping an open interval onto the parameter interval of `γ`
(`TauCeti.exists_strictMonoOn_deriv_deriv_add_mul_deriv_sq_eq_zero`).

Null geodesics of a Lorentzian metric are preserved, as pregeodesics, by conformal changes of the
metric, and the curves of a projective class of connections are pregeodesics of each of them; this
file supplies the reparametrization that turns them back into geodesics.

## Main definitions and results

* `CovariantDerivative.IsPregeodesicOn`: `γ` is a pregeodesic of `cov` on the parameter set `s`.
* `CovariantDerivative.IsGeodesicOn.isPregeodesicOn`: a geodesic with nowhere-vanishing velocity
  is a pregeodesic.
* `CovariantDerivative.IsGeodesicOn.isPregeodesicOn_comp`: conversely, a geodesic with
  nowhere-vanishing velocity composed with a `C²` change of parameter with nowhere-vanishing
  derivative is a pregeodesic.
* `CovariantDerivative.isGeodesicOn_comp_of_accelerationWithin_eq_smul`: if `D_t γ' = f γ'` and
  `φ'' + f(φ) φ'² = 0`, then `γ ∘ φ` is a geodesic.
* `CovariantDerivative.IsPregeodesicOn.exists_isGeodesicOn_comp`: **a pregeodesic on an open
  interval has an increasing reparametrization that is a geodesic.**

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3: geodesics, pregeodesics and their reparametrizations.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ : ℝ → M} {s u : Set ℝ}

variable (cov γ s) in
/-- **A pregeodesic of a connection on a parameter set**: a `C²` curve whose velocity within `s`
vanishes nowhere on `s` and whose covariant acceleration within `s` is `f` times its velocity, for
some function `f` continuous on `s`. -/
structure IsPregeodesicOn : Prop where
  /-- The parameter set has unique derivatives. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- A pregeodesic is `C²` on its parameter set. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- A pregeodesic is regular: its velocity vanishes nowhere on the parameter set. -/
  curveVelocityWithin_ne_zero : ∀ t ∈ s, curveVelocityWithin I γ s t ≠ 0
  /-- The covariant acceleration of a pregeodesic is a continuous multiple of its velocity. -/
  exists_accelerationWithin_eq_smul : ∃ f : ℝ → ℝ, ContinuousOn f s ∧
    ∀ t ∈ s, accelerationWithin cov γ s t = f t • curveVelocityWithin I γ s t

/-- A geodesic whose velocity vanishes nowhere is a pregeodesic, with `f = 0`. -/
theorem IsGeodesicOn.isPregeodesicOn (h : cov.IsGeodesicOn γ s)
    (hv : ∀ t ∈ s, curveVelocityWithin I γ s t ≠ 0) : cov.IsPregeodesicOn γ s where
  uniqueDiffOn := h.uniqueDiffOn
  contMDiffOn := h.contMDiffOn
  curveVelocityWithin_ne_zero := hv
  exists_accelerationWithin_eq_smul :=
    ⟨0, continuousOn_const, fun t ht ↦ by simp [h.accelerationWithin_eq_zero t ht]⟩

/-- The chain rule for the covariant acceleration under a `C²` change of parameter `φ` from `u`
into `s`, for a curve `C²` on `s`: `D_t (γ ∘ φ)' = φ'' γ'(φ) + φ'² D_t γ'(φ)`. -/
private theorem accelerationWithin_comp_of_contDiffOn {φ : ℝ → ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (hu : UniqueDiffOn ℝ u) (hφ : ContDiffOn ℝ 2 φ u)
    (hmaps : MapsTo φ u s) (ht : t ∈ u) :
    accelerationWithin cov (γ ∘ φ) u t =
      derivWithin (derivWithin φ u) u t • curveVelocityWithin I γ s (φ t) +
        derivWithin φ u t ^ 2 • accelerationWithin cov γ s (φ t) :=
  accelerationWithin_comp cov γ hu ht (hφ.differentiableOn (by norm_num))
    ((hφ.derivWithin hu (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero t ht)
    hmaps (hγ.mdifferentiableOn (by norm_num))
    (differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ (hmaps ht)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ (φ t))))

/-- **Reparametrizing to a geodesic.**  Let `γ` be a `C²` curve whose covariant acceleration within
`s` is `f` times its velocity.  If a `C²` change of parameter `φ` from `u` into `s` solves
`φ'' + f(φ) φ'² = 0` on `u`, then `γ ∘ φ` is a geodesic on `u`.  No regularity of `f` is needed. -/
theorem isGeodesicOn_comp_of_accelerationWithin_eq_smul {f φ : ℝ → ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hacc : ∀ t ∈ s, accelerationWithin cov γ s t = f t • curveVelocityWithin I γ s t)
    (hu : UniqueDiffOn ℝ u) (hφ : ContDiffOn ℝ 2 φ u) (hmaps : MapsTo φ u s)
    (hode : ∀ t ∈ u, derivWithin (derivWithin φ u) u t + f (φ t) * derivWithin φ u t ^ 2 = 0) :
    cov.IsGeodesicOn (γ ∘ φ) u where
  uniqueDiffOn := hu
  contMDiffOn := hγ.comp hφ.contMDiffOn hmaps
  accelerationWithin_eq_zero t ht := by
    rw [accelerationWithin_comp_of_contDiffOn hs hγ hu hφ hmaps ht, hacc (φ t) (hmaps ht),
      smul_smul, ← add_smul, mul_comm (derivWithin φ u t ^ 2), hode t ht, zero_smul]

/-- **A reparametrized geodesic is a pregeodesic.**  If `γ` is a geodesic on `s` with
nowhere-vanishing velocity and `φ` is a `C²` change of parameter from `u` into `s` with
nowhere-vanishing derivative, then `γ ∘ φ` is a pregeodesic on `u`: its covariant acceleration is
`(φ'' / φ') (γ ∘ φ)'`. -/
theorem IsGeodesicOn.isPregeodesicOn_comp {φ : ℝ → ℝ} (h : cov.IsGeodesicOn γ s)
    (hv : ∀ t ∈ s, curveVelocityWithin I γ s t ≠ 0) (hu : UniqueDiffOn ℝ u)
    (hφ : ContDiffOn ℝ 2 φ u) (hmaps : MapsTo φ u s) (hφ' : ∀ t ∈ u, derivWithin φ u t ≠ 0) :
    cov.IsPregeodesicOn (γ ∘ φ) u := by
  have hvel (t : ℝ) (ht : t ∈ u) : curveVelocityWithin I (γ ∘ φ) u t =
      derivWithin φ u t • curveVelocityWithin I γ s (φ t) :=
    curveVelocityWithin_comp (hφ.differentiableOn (by norm_num) t ht).hasDerivWithinAt hmaps
      (h.mdifferentiableOn _ (hmaps ht)) (hu t ht)
  refine ⟨hu, h.contMDiffOn.comp hφ.contMDiffOn hmaps, fun t ht ↦ ?_,
    ⟨fun t ↦ derivWithin (derivWithin φ u) u t / derivWithin φ u t, ?_, fun t ht ↦ ?_⟩⟩
  · rw [hvel t ht]
    exact smul_ne_zero (hφ' t ht) (hv _ (hmaps ht))
  · exact ((hφ.derivWithin hu (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn_derivWithin
      hu le_rfl).div (hφ.continuousOn_derivWithin hu (by norm_num)) hφ'
  · rw [accelerationWithin_comp_of_contDiffOn h.uniqueDiffOn h.contMDiffOn hu hφ hmaps ht,
      h.accelerationWithin_eq_zero _ (hmaps ht), smul_zero, add_zero, hvel t ht, smul_smul,
      div_mul_cancel₀ _ (hφ' t ht)]

/-- **A pregeodesic is a reparametrized geodesic.**  A pregeodesic of `cov` on an open interval
`s` has a reparametrization `γ ∘ φ` which is a geodesic of `cov` on an open interval `u`, where
`φ` maps `u` onto `s`, is strictly increasing and `C²` on `u`, and has positive derivative there.

The change of parameter solves `φ'' + f(φ) φ'² = 0`, where `D_t γ' = f γ'`. -/
theorem IsPregeodesicOn.exists_isGeodesicOn_comp (h : cov.IsPregeodesicOn γ s) (hs : IsOpen s)
    (hs' : s.OrdConnected) :
    ∃ φ : ℝ → ℝ, ∃ u : Set ℝ, IsOpen u ∧ u.OrdConnected ∧ StrictMonoOn φ u ∧ φ '' u = s ∧
      ContDiffOn ℝ 2 φ u ∧ (∀ t ∈ u, 0 < deriv φ t) ∧ cov.IsGeodesicOn (γ ∘ φ) u := by
  obtain ⟨f, hf, hacc⟩ := h.exists_accelerationWithin_eq_smul
  obtain ⟨φ, u, hu, hu', hmono, himage, hφ, hpos, hode⟩ :=
    TauCeti.exists_strictMonoOn_deriv_deriv_add_mul_deriv_sq_eq_zero hs hs' hf
  refine ⟨φ, u, hu, hu', hmono, himage, hφ, hpos, ?_⟩
  -- On the open set `u` the derivatives within `u` are the unrestricted ones.
  have hderiv : EqOn (derivWithin φ u) (deriv φ) u := fun t ht ↦ derivWithin_of_isOpen hu ht
  refine isGeodesicOn_comp_of_accelerationWithin_eq_smul h.uniqueDiffOn h.contMDiffOn hacc
    hu.uniqueDiffOn hφ (himage ▸ mapsTo_image φ u) fun t ht ↦ ?_
  rw [derivWithin_congr hderiv (hderiv ht), derivWithin_of_isOpen hu ht, hderiv ht]
  exact hode t ht

end CovariantDerivative
