/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Riemannian
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection

/-!
# The pullback of a Hermitian line along a smooth map

Let `(V, J, ∇)` be a Hermitian line over a manifold `M` (`CovariantDerivative.IsHermitianLine`):
a smooth Riemannian bundle of rank two with a parallel skew-adjoint complex structure `J` and a
metric connection `∇`. For a smooth map `f : N → M`, the pullback bundle `f*V`, with fibres
`V (f y)`, carries the pulled-back metric (`Bundle.Pullback.isContMDiffRiemannianBundle`), the
complex structure `J ∘ f` and the pullback connection `f^*∇`
(`CovariantDerivative.pullback`), which differentiates a section along `f`. This file shows that
these form a Hermitian line again (`CovariantDerivative.IsHermitianLine.pullback`), and that its
curvature form is the pullback of the curvature form of `V`:

`f_{f^*∇} = f^* f_∇`

(`CovariantDerivative.IsHermitianLine.lineCurvatureForm_pullback`).

* **Metric compatibility.** Differentiation along `f` is metric for a metric connection
  (`CovariantDerivative.IsMetricCompatible.mvfderiv_inner_alongMap`), so `f^*∇` is metric
  (`CovariantDerivative.IsMetricCompatible.pullback`).
* **`J ∘ f` is parallel.** On a section `s ∘ f` pulled back from `V`, the pullback connection is
  `∇s` composed with the differential of `f` (`CovariantDerivative.pullback_apply_comp`), and
  `∇ (J s) = J ∇s` on the Hermitian line `V`. Every fibre vector of `f*V` is the value of such a
  section, so the covariant derivative of `J ∘ f` vanishes.
* **Phase forms.** For the same reason the phase form `⟪J u, ∇u⟫` of a section `u` pulls back to
  the phase form of `u ∘ f` (`CovariantDerivative.phaseForm_pullback_comp`).
* **Curvature.** Near every point the curvature form is the exterior derivative of the phase form
  of a local unit section (`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_mextDeriv`).
  The pullback of a unit section is a unit section of `f*V` whose phase form is the pullback
  form, and pullback commutes with the exterior derivative
  (`TauCeti.mpullback_mextDeriv_at`).

In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic curves, the Hermitian line
is the twisting line `E` over the four-manifold, and `f` is a disc mapped into it, along which the
cutoff current is integrated (`TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Pullback`).

## Main results

* `CovariantDerivative.IsMetricCompatible.pullback`: the pullback of a metric connection is
  metric.
* `CovariantDerivative.phaseForm_pullback_comp`: the phase form of a pulled-back section is the
  pulled-back phase form.
* `CovariantDerivative.contMDiffCovariantDerivative_pullback_ofClass`: the pullback connection
  along a smooth map is smooth, as an instance.
* `CovariantDerivative.IsHermitianLine.pullback`: the pullback of a Hermitian line along a smooth
  map is a Hermitian line.
* `CovariantDerivative.IsHermitianLine.lineCurvatureForm_pullback`: its curvature form is the
  pulled-back curvature form.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5–§6.
-/

public section

open Bundle FiberBundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {cov : CovariantDerivative I F V}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- **The pullback of a metric connection is metric.** -/
theorem IsMetricCompatible.pullback (hcov : cov.IsMetricCompatible) (f : C^∞⟮IN, N; I, M⟯) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).IsMetricCompatible := by
  rw [isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  simp only [pullback_apply]
  exact hcov.mvfderiv_inner_alongMap (f := ContinuousMap.ofClass f)
    (f.contMDiff.mdifferentiableAt (by simp))
    (TauCeti.Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback _ hσ)
    (TauCeti.Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback _ hτ) (X x)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ F V]
  [FiniteDimensional ℝ EN] [T2Space N] [IsManifold IN ∞ N] in
/-- **The phase form of a pulled-back section** is the pullback of its phase form: for the pullback
connection on `f*V`, the field `J ∘ f` and a section `u` of `V` differentiable at `f y`,
`⟪J u, ∇_v (u ∘ f)⟫ = ⟪J u, ∇_{df v} u⟫`. -/
theorem phaseForm_pullback_comp (J : Π x : M, V x →L[ℝ] V x) {u : Π x : M, V x}
    (f : C^∞⟮IN, N; I, M⟯) {y : N} (hu : MDiffAt (T% u) (f y)) (v : TangentSpace IN y) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).phaseForm (fun z ↦ J (f z))
        (fun z ↦ u (f z)) y v =
      cov.phaseForm J u (f y) (mfderiv IN I f y v) := by
  have h := pullback_apply_comp cov (J := IN) (ContinuousMap.ofClass f)
    (f.contMDiff.mdifferentiableAt (by simp)) hu
  -- The fibres of `f*V` are those of `V` by definition, but `rw` cannot see through the pullback
  -- bundle at reducible transparency, so the two defining equations are chained explicitly.
  exact (phaseForm_apply _ _ _ _ _).trans <| (congrArg (inner ℝ (J (f y) (u (f y))))
    (congrArg (fun L : TangentSpace IN y →L[ℝ] V (f y) ↦ L v) h)).trans
      (phaseForm_apply _ _ _ _ _).symm

/-- **The pullback of a smooth connection along a smooth map is smooth**, as an instance for
the pullback bundle `f*V` along the continuous map underlying a smooth map `f`. -/
instance contMDiffCovariantDerivative_pullback_ofClass [ContMDiffCovariantDerivative cov ∞]
    (f : C^∞⟮IN, N; I, M⟯) :
    ContMDiffCovariantDerivative (cov.pullback (J := IN) (ContinuousMap.ofClass f)) ∞ :=
  cov.contMDiffCovariantDerivative_pullback (f := ContinuousMap.ofClass f) f.contMDiff

namespace IsHermitianLine

variable {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The pullback of a Hermitian line is a Hermitian line**: for a smooth map `f`, the pullback
bundle `f*V` with the pulled-back metric, complex structure `J ∘ f` and connection. -/
theorem pullback (hL : cov.IsHermitianLine J)
    (f : C^∞⟮IN, N; I, M⟯) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).IsHermitianLine (fun y ↦ J (f y)) := by
  have hJ : ContMDiff IN (IN.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun y ↦ (ContinuousMap.ofClass f *ᵖ V) y →L[ℝ] (ContinuousMap.ofClass f *ᵖ V) y)
        y (J (f y))) :=
    (Bundle.Pullback.contMDiff_hom_section_iff (ContinuousMap.ofClass f) f.contMDiff _).2
      (hL.contMDiff.comp f.contMDiff)
  refine ⟨hL.finrank_eq_two, hL.isMetricCompatible.pullback f, hJ,
    fun y ↦ hL.inner_apply_left (f y), fun y ↦ hL.apply_apply (f y), fun y ↦ ?_⟩
  ext v w
  -- Test on the pullback of a section of `V` through `w`.
  let s : Π x : M, V x := extend F (show V (f y) from w)
  let sf : Π z, (ContinuousMap.ofClass f *ᵖ V) z := fun z ↦ s (f z)
  have hw : sf y = w :=
    extend_apply_self (F := F) (show V (f y) from w)
  have hsy : MDiffAt (T% s) (f y) := mdifferentiableAt_extend ..
  have hfy : MDifferentiableAt IN I f y := f.contMDiff.mdifferentiableAt (by simp)
  have hsf : MDifferentiableAt IN (IN.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := ContinuousMap.ofClass f *ᵖ V) z (sf z)) y :=
    TauCeti.Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt (ContinuousMap.ofClass f)
      (σ := sf) (hsy.comp y hfy)
  let cov' := cov.pullback (J := IN) (ContinuousMap.ofClass f)
  rw [← hw, hom_apply cov' cov' ((hJ y).mdifferentiableAt (by simp)) hsf]
  simp only [zero_apply]
  rw [sub_eq_zero]
  have h₁ : cov' sf y = (cov s (f y)).comp (mfderiv IN I f y) :=
    pullback_apply_comp cov _ hfy hsy
  have h₂ : cov' (fun z ↦ J (f z) (sf z)) y =
      (cov (fun x ↦ J x (s x)) (f y)).comp (mfderiv IN I f y) :=
    pullback_apply_comp cov (ContinuousMap.ofClass f) (X := fun x ↦ J x (s x)) hfy
      (((hL.contMDiff (f y)).mdifferentiableAt (by simp)).clm_bundle_apply hsy)
  -- As in `phaseForm_pullback_comp`, the equations are chained through the fibres `V (f y)`.
  refine (congrArg (fun L : TangentSpace IN y →L[ℝ] V (f y) ↦ L v) h₂).trans ?_
  refine Eq.trans ?_ (congrArg (fun L : TangentSpace IN y →L[ℝ] V (f y) ↦ J (f y) (L v)) h₁).symm
  exact hL.apply_comm hsy _

/-- **The curvature form of a pulled-back Hermitian line is the pulled-back curvature form.** -/
theorem lineCurvatureForm_pullback [ContMDiffCovariantDerivative cov ∞]
    (hL : cov.IsHermitianLine J) (f : C^∞⟮IN, N; I, M⟯) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).lineCurvatureForm (fun y ↦ J (f y)) =
      mpullback IN I f (cov.lineCurvatureForm J) := by
  funext y
  -- A unit section `u` near `f y`, with a smooth one-form `θ` representing its phase form.
  obtain ⟨u, hu, U, hU, hyU, hu₁⟩ := VectorBundle.exists_contMDiff_section_norm_eq_one I F V
    (by rw [hL.finrank_eq_two]; norm_num) (f y)
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J u hL.contMDiff hu
  -- Its pullback `u ∘ f` is a unit section of `f*V` near `y`, with phase form `f^*θ`.
  let uf : Π z, (ContinuousMap.ofClass f *ᵖ V) z := fun z ↦ u (f z)
  have huf : ContMDiff IN (IN.prod 𝓘(ℝ, F)) ∞
      (fun z ↦ TotalSpace.mk' F (E := ContinuousMap.ofClass f *ᵖ V) z (uf z)) :=
    -- Read in `V`, the section `u ∘ f` is the map `z ↦ (f z, u (f z))`.
    (Bundle.Pullback.contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).2
      ⟨contMDiff_id, by exact hu.comp f.contMDiff⟩
  let θf := SmoothForm.mpullback f f.contMDiff θ
  have hθf : ∀ z (v : TangentSpace IN z), θf.val z ![v] =
      (cov.pullback (J := IN) (ContinuousMap.ofClass f)).phaseForm (fun z ↦ J (f z)) uf z v := by
    intro z v
    rw [phaseForm_pullback_comp J f ((hu (f z)).mdifferentiableAt (by simp)), ← hθ,
      SmoothForm.coe_mpullback, mpullback_apply]
    congr 1
    ext i
    fin_cases i
    rfl
  rw [(hL.pullback f).lineCurvatureForm_eq_mextDeriv huf (hU.preimage f.contMDiff.continuous)
    (fun z hz ↦ hu₁ (f z) hz) θf hθf hyU, SmoothForm.coe_mpullback,
    ← mpullback_mextDeriv_at ((f.contMDiff y).of_le (by simp))
      ((θ.contMDiff (f y)).of_le (by simp))]
  ext v
  rw [mpullback_apply, mpullback_apply, hL.lineCurvatureForm_eq_mextDeriv hu hU hu₁ θ hθ hyU]

end IsHermitianLine

end CovariantDerivative
