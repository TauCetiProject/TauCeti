/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.NormallyHyperbolic.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.GeodesicSpray
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Maximal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

/-!
# Null bicharacteristics and null geodesics

Let `g` be a smooth nondegenerate metric on a finite-dimensional manifold `M`, for instance a
Lorentzian metric, and let `H(x, ξ) = ½ g⁻¹_x(ξ, ξ)` be its kinetic Hamiltonian on `T*M`
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.kineticHamiltonian`). A *null bicharacteristic* of
`g` is an integral curve of the Hamiltonian vector field of `H` contained in the characteristic set
`{H = 0, ξ ≠ 0}`. Up to a constant factor `H` is the principal symbol of every normally hyperbolic
operator `P` of `g`, such as the wave operator, and the characteristic set is the set of nonzero
covectors at which the principal symbol of `P` is not invertible.

Suppose that the tangent bundle of `M` is boundaryless, for instance that `M` has no boundary. Then
null bicharacteristics are the null geodesics, lifted to `T*M` by the metric: a curve
`t ↦ (x(t), ξ(t))` is a null bicharacteristic exactly when `x` is a geodesic of the Levi-Civita
connection with null velocity `x' = ξ^♯`. In particular the projection to `M` is an affinely
parametrized null geodesic. If `M` is also Hausdorff, then, since `H` is conserved and the velocity
of a geodesic vanishes nowhere or everywhere, an integral curve over an interval is a null
bicharacteristic as soon as it meets the characteristic set.

The parameter sets are arbitrary sets with unique derivatives, so half-open and compact intervals
are included.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullBicharacteristicOn`: null bicharacteristics.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsLeviCivitaConnection.isNullBicharacteristicOn_iff`: null bicharacteristics are the curves
  `(x, ξ)` with `x` a null geodesic and `x' = ξ^♯`.
* `IsLeviCivitaConnection.isGeodesicOn_proj_of_isNullBicharacteristicOn` and
  `IsNullBicharacteristicOn.isNull_curveVelocityWithin_proj`: null bicharacteristics project to null
  geodesics.
* `IsLeviCivitaConnection.isNullBicharacteristicOn_apply_curveVelocityWithin_iff`: a `C²` curve `γ`
  is a null geodesic exactly when `t ↦ g(γ'(t), ·)` is a null bicharacteristic.
* `isNullBicharacteristicOn_of_isMIntegralCurveOn`: an integral curve which meets the characteristic
  set stays in it.
* `IsNormallyHyperbolic.isNullBicharacteristicOn_iff`: null bicharacteristics in terms of the
  principal symbol of a normally hyperbolic operator.

## References

* C. Bär, N. Ginoux, F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*, 2007,
  Chapter 1.
-/

public section

open Bundle CovariantDerivative Function Module Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **null bicharacteristic** of a nondegenerate metric `g` on a set `s` of parameters: an
integral curve `t ↦ (x(t), ξ(t))` in `T*M` of the Hamiltonian vector field of `½ g⁻¹(ξ, ξ)` along
which `ξ` is null for the inverse metric, that is `g⁻¹(ξ, ξ) = 0` and `ξ ≠ 0`. -/
@[mk_iff]
structure IsNullBicharacteristicOn {k : ℕ∞ω}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (δ : ℝ → CotangentBundle I M)
    (s : Set ℝ) : Prop where
  /-- A null bicharacteristic is an integral curve of the kinetic Hamiltonian vector field. -/
  isMIntegralCurveOn : IsMIntegralCurveOn δ
    ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s
  /-- The covectors of a null bicharacteristic are null. -/
  isNull_snd : ∀ t ∈ s, ((g (δ t).proj).toBilinForm.dualForm (g.nondegenerate (δ t).proj)).IsNull
    ((δ t).snd : TangentSpace I (δ t).proj →ₗ[ℝ] ℝ)

/-- A covector is null for the inverse metric exactly when it is nonzero and the kinetic Hamiltonian
vanishes at it. -/
theorem isNull_dualForm_snd_iff {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (p : CotangentBundle I M) :
    ((g p.proj).toBilinForm.dualForm (g.nondegenerate p.proj)).IsNull
        (p.snd : TangentSpace I p.proj →ₗ[ℝ] ℝ) ↔
      g.kineticHamiltonian p = 0 ∧ p.snd ≠ 0 := by
  rw [LinearMap.BilinForm.isNull_iff, kineticHamiltonian_apply, mul_eq_zero_iff_left (by norm_num),
    ne_eq, ne_eq, ← ContinuousLinearMap.toLinearMap_zero, ContinuousLinearMap.coe_inj]

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {δ : ℝ → CotangentBundle I M} {s t : Set ℝ}

/-- Restriction of a null bicharacteristic to a smaller parameter set. -/
theorem IsNullBicharacteristicOn.mono {k : ℕ∞ω}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M) k} (h : g.IsNullBicharacteristicOn δ s)
    (hts : t ⊆ s) : g.IsNullBicharacteristicOn δ t :=
  ⟨h.isMIntegralCurveOn.mono hts, fun r hr ↦ h.isNull_snd r (hts hr)⟩

section BoundarylessTangentBundle

variable [BoundarylessManifold I.tangent (TangentBundle I M)]

/-- The projection of a null bicharacteristic has null velocity. -/
theorem IsNullBicharacteristicOn.isNull_curveVelocityWithin_proj
    (h : g.IsNullBicharacteristicOn δ s) {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) :
    (g (δ t).proj).toBilinForm.IsNull (curveVelocityWithin I (fun r ↦ (δ r).proj) s t) := by
  rw [curveVelocityWithin_proj_eq_sharp_of_isMIntegralCurveOn_kineticHamiltonian hs
    h.isMIntegralCurveOn ht]
  exact (g.isNull_dualForm_iff_isNull_sharp _ _).1 (h.isNull_snd t ht)

/-- **Null bicharacteristics project to null geodesics**, affinely parametrized. Their velocity is
null by `IsNullBicharacteristicOn.isNull_curveVelocityWithin_proj`. -/
theorem IsLeviCivitaConnection.isGeodesicOn_proj_of_isNullBicharacteristicOn
    (hcov : g.IsLeviCivitaConnection cov) (hs : UniqueDiffOn ℝ s)
    (h : g.IsNullBicharacteristicOn δ s) : cov.IsGeodesicOn (fun t ↦ (δ t).proj) s :=
  hcov.isGeodesicOn_proj_of_isMIntegralCurveOn_kineticHamiltonian hs h.isMIntegralCurveOn

/-- **Null bicharacteristics are the lifts of null geodesics.** A curve `t ↦ (x(t), ξ(t))` in `T*M`
is a null bicharacteristic exactly when `x` is a geodesic of a Levi-Civita connection with null
velocity `x' = ξ^♯`. The tangent bundle of `M` is assumed boundaryless. -/
theorem IsLeviCivitaConnection.isNullBicharacteristicOn_iff
    (hcov : g.IsLeviCivitaConnection cov) (hs : UniqueDiffOn ℝ s) :
    g.IsNullBicharacteristicOn δ s ↔
      cov.IsGeodesicOn (fun t ↦ (δ t).proj) s ∧ ∀ t ∈ s,
        curveVelocityWithin I (fun r ↦ (δ r).proj) s t = g.sharp (δ t).proj (δ t).snd ∧
          (g (δ t).proj).toBilinForm.IsNull
            (curveVelocityWithin I (fun r ↦ (δ r).proj) s t) := by
  refine ⟨fun h ↦ ⟨hcov.isGeodesicOn_proj_of_isNullBicharacteristicOn hs h, fun t ht ↦
    ⟨curveVelocityWithin_proj_eq_sharp_of_isMIntegralCurveOn_kineticHamiltonian (hs t ht)
      h.isMIntegralCurveOn ht, h.isNull_curveVelocityWithin_proj (hs t ht) ht⟩⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · exact (hcov.isMIntegralCurveOn_kineticHamiltonian_iff hs).2 ⟨h.1, fun t ht ↦ (h.2 t ht).1⟩
  · intro t ht
    obtain ⟨hv, hn⟩ := h.2 t ht
    rw [hv] at hn
    exact (g.isNull_dualForm_iff_isNull_sharp _ _).2 hn

/-- **Null geodesics lift to null bicharacteristics.** A curve `γ` is a geodesic with null velocity
exactly when the curve `t ↦ g(γ'(t), ·)` of covectors along `γ` is a null bicharacteristic. -/
theorem IsLeviCivitaConnection.isNullBicharacteristicOn_apply_curveVelocityWithin_iff
    (hcov : g.IsLeviCivitaConnection cov) {γ : ℝ → M} (hs : UniqueDiffOn ℝ s) :
    g.IsNullBicharacteristicOn
        (fun t ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (γ t) (g (γ t) (curveVelocityWithin I γ s t))) s ↔
      cov.IsGeodesicOn γ s ∧
        ∀ t ∈ s, (g (γ t)).toBilinForm.IsNull (curveVelocityWithin I γ s t) := by
  rw [hcov.isNullBicharacteristicOn_iff hs]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ and_iff_right ?_
  exact (g.eq_sharp_iff _ _ _).2 fun _ ↦ rfl

/-- **An integral curve which meets the characteristic set stays in it.** On a Hausdorff manifold
with boundaryless tangent bundle, an integral curve of the kinetic Hamiltonian vector field on a
preconnected parameter set whose covector is null at one parameter is a null bicharacteristic. -/
theorem isNullBicharacteristicOn_of_isMIntegralCurveOn [T2Space M]
    (hs : IsPreconnected s)
    (hδ : IsMIntegralCurveOn δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h : ((g (δ t₀).proj).toBilinForm.dualForm (g.nondegenerate (δ t₀).proj)).IsNull
      ((δ t₀).snd : TangentSpace I (δ t₀).proj →ₗ[ℝ] ℝ)) :
    g.IsNullBicharacteristicOn δ s := by
  refine ⟨hδ, fun t ht ↦ ?_⟩
  obtain rfl | hne := eq_or_ne t t₀
  · exact h
  have hu : UniqueDiffOn ℝ s := hs.uniqueDiffOn ht ht₀ hne
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  have : ContMDiffCovariantDerivative g.leviCivitaConnection 1 :=
    hcov.contMDiffCovariantDerivative (by simp) (by simp)
  have hv {r : ℝ} (hr : r ∈ s) :=
    curveVelocityWithin_proj_eq_sharp_of_isMIntegralCurveOn_kineticHamiltonian (hu r hr) hδ hr
  rw [isNull_dualForm_snd_iff] at h ⊢
  refine ⟨(g.kineticHamiltonian_eq_of_isMIntegralCurveOn (by simp) hs hδ ht₀ ht).trans h.1,
    fun h0 ↦ ?_⟩
  -- The covector vanishes only where the velocity of the projected geodesic does.
  refine (hcov.isGeodesicOn_proj_of_isMIntegralCurveOn_kineticHamiltonian hu
    hδ).curveVelocityWithin_ne_zero hs ht₀ ht (fun h1 ↦ h.2 ?_) ?_
  · rw [hv ht₀, map_eq_zero_iff _ (g.sharp _).injective] at h1
    exact ContinuousLinearMap.coe_injective h1
  · rw [hv ht, h0, ContinuousLinearMap.toLinearMap_zero, map_zero]

end BoundarylessTangentBundle

/-- **Null bicharacteristics of a normally hyperbolic operator.** Let `P` be a normally hyperbolic
operator of `g` on a bundle with nonzero fibres. The null bicharacteristics of `g` are the integral
curves of the kinetic Hamiltonian vector field along which the covector is nonzero and the principal
symbol of `P` is not invertible. -/
theorem IsNormallyHyperbolic.isNullBicharacteristicOn_iff [T2Space M] [BoundarylessManifold I M]
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    {V : M → Type*} [TopologicalSpace (TotalSpace F₀ V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F₀ V] [VectorBundle ℝ F₀ V] [ContMDiffVectorBundle ∞ F₀ V I]
    [∀ x, Nontrivial (V x)]
    {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₀, V⟯ Cₛ^∞⟮I; F₀, V⟯ 2}
    (hP : g.IsNormallyHyperbolic P) :
    g.IsNullBicharacteristicOn δ s ↔
      IsMIntegralCurveOn δ
          ((CotangentBundle.symplecticForm I M).hamiltonianVectorField g.kineticHamiltonian) s ∧
        ∀ t ∈ s, ¬ Bijective (sectionPrincipalSymbol I
          (BoundarylessManifold.isInteriorPoint (I := I) (x := (δ t).proj)) P (δ t).snd) ∧
            (δ t).snd ≠ 0 := by
  have key (t : ℝ) : (¬ Bijective (sectionPrincipalSymbol I
      (BoundarylessManifold.isInteriorPoint (I := I) (x := (δ t).proj)) P (δ t).snd) ∧
        (δ t).snd ≠ 0) ↔
      ((g (δ t).proj).toBilinForm.dualForm (g.nondegenerate (δ t).proj)).IsNull
        ((δ t).snd : TangentSpace I (δ t).proj →ₗ[ℝ] ℝ) := by
    rw [hP.sectionPrincipalSymbol_bijective_iff_dualForm_ne_zero, not_ne_iff,
      isNull_dualForm_snd_iff, kineticHamiltonian_apply, mul_eq_zero_iff_left (by norm_num)]
  simp only [key]
  exact ContMDiffNondegenerateMetric.isNullBicharacteristicOn_iff g δ s

end TauCeti.Manifold.ContMDiffNondegenerateMetric
