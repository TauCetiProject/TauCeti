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
continuous.  On an open parameter interval its image is that of a geodesic: a change of parameter
`φ` turns it into one.  By the chain rule for the covariant acceleration,

`D_t (γ ∘ φ)' = (φ'' + f(φ) φ'²) γ'(φ)`,

so `γ ∘ φ` is a geodesic as soon as `φ'' + f(φ) φ'² = 0`, and on an open interval this equation
has an increasing solution mapping an open interval onto the parameter interval of `γ`
(`TauCeti.exists_strictMonoOn_deriv_deriv_add_mul_deriv_sq_eq_zero`).

Null geodesics of a Lorentzian metric are preserved, as pregeodesics, by conformal changes of the
metric, and the curves of a projective class of connections are pregeodesics of each of them; for
such pregeodesics on open intervals, this file supplies the reparametrization that turns them back
into geodesics.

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
* `CovariantDerivative.IsPregeodesicOn.exists_isGeodesicOn_comp_of_mem`: the reparametrization can
  be chosen to start at a given point with the velocity of the pregeodesic there.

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
    rw [accelerationWithin_comp_of_contDiffOn cov γ hs hγ hu hφ hmaps ht, hacc (φ t) (hmaps ht)]
    linear_combination (norm := module) hode t ht • curveVelocityWithin I γ s (φ t)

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
  · rw [accelerationWithin_comp_of_contDiffOn cov γ h.uniqueDiffOn h.contMDiffOn hu hφ hmaps ht,
      h.accelerationWithin_eq_zero _ (hmaps ht), hvel t ht]
    match_scalars
    field_simp [hφ' t ht]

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

/-- **Pregeodesics reparametrize to geodesics through a given point, keeping the velocity there.**
For a pregeodesic `γ` of `cov` on an open interval `s` and `t₀ ∈ s`, there are an open interval `u`
containing `0` and a change of parameter `φ` with `φ 0 = t₀` and `φ' 0 = 1`, mapping `u` onto `s`,
such that `γ ∘ φ` is a geodesic of `cov` on `u`. Its velocity at `0` is therefore that of `γ` at
`t₀`. -/
theorem IsPregeodesicOn.exists_isGeodesicOn_comp_of_mem (h : cov.IsPregeodesicOn γ s)
    (hs : IsOpen s) (hs' : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    ∃ φ : ℝ → ℝ, ∃ u : Set ℝ, IsOpen u ∧ u.OrdConnected ∧ 0 ∈ u ∧ φ 0 = t₀ ∧ deriv φ 0 = 1 ∧
      StrictMonoOn φ u ∧ φ '' u = s ∧ ContDiffOn ℝ 2 φ u ∧ (∀ t ∈ u, 0 < deriv φ t) ∧
        cov.IsGeodesicOn (γ ∘ φ) u := by
  obtain ⟨φ, u, hu, hu', hmono, himage, hφ, hpos, hgeo⟩ := h.exists_isGeodesicOn_comp hs hs'
  obtain ⟨r, hr, rfl⟩ : t₀ ∈ φ '' u := himage ▸ ht₀
  -- Precompose with the affine map `ψ` with `ψ 0 = r` and slope `1 / φ' r`.
  let a : ℝ := (deriv φ r)⁻¹
  have ha : 0 < a := inv_pos.mpr (hpos r hr)
  let ψ : ℝ → ℝ := fun t ↦ a * t + r
  have hψ : ContDiff ℝ 2 ψ := by fun_prop
  have hψ0 : ψ 0 = r := by simp [ψ]
  have hψmono : StrictMono ψ := fun x y hxy ↦ by
    simpa [ψ] using mul_lt_mul_of_pos_left hxy ha
  have hψsurj : Function.Surjective ψ := fun y ↦ ⟨a⁻¹ * (y - r), by simp [ψ, ha.ne']⟩
  have hd (t : ℝ) (ht : ψ t ∈ u) : deriv (φ ∘ ψ) t = deriv φ (ψ t) * a :=
    (((hφ.differentiableOn two_ne_zero).differentiableAt (hu.mem_nhds ht)).hasDerivAt.comp t
      ((hasDerivAt_const_mul a).add_const r)).deriv
  have hu₂ : IsOpen (ψ ⁻¹' u) := hu.preimage hψ.continuous
  refine ⟨φ ∘ ψ, ψ ⁻¹' u, hu₂, hu'.preimage_mono hψmono.monotone, by simpa [hψ0] using hr,
    congrArg φ hψ0, ?_, fun x hx y hy hxy ↦ hmono hx hy (hψmono hxy), ?_,
    hφ.comp hψ.contDiffOn (mapsTo_preimage ψ u), fun t ht ↦ ?_,
    hgeo.comp_affine a r hu₂.uniqueDiffOn (mapsTo_preimage ψ u)⟩
  · rw [hd 0 (by simpa [hψ0] using hr), hψ0]
    exact mul_inv_cancel₀ (hpos r hr).ne'
  · rw [image_comp, image_preimage_eq u hψsurj, himage]
  · rw [hd t ht]
    exact mul_pos (hpos _ ht) ha

end CovariantDerivative
