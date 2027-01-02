/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle.DegreeOne
public import TauCeti.Geometry.Manifold.Riemannian.Curve.Ramp.Round.Slope
public import TauCeti.Geometry.Manifold.Riemannian.Prod.CurveProjection
public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.Curve.TangentComponent.Preservation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.RicciFlow.Product.Factor

/-!
# Projection of a round ramp along shortening in a Ricci flow

For periodic immersed curve shortening in the product of a fixed round circle with a Ricci
flow, the initial graph supplies positive signed slope. With a lower bound on the speed reaction,
the signed slope has an exponential lower bound. The circle projection remains a degree-one
diffeomorphism with an increasing lift. The slope determines the squared speed of the spatial
projection.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 19.13.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions),
  [`Degree/Preservation.lean`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Ramp/Slope/Degree/Preservation.lean).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Set VectorField
open scoped ContDiff Manifold TauCeti.RoundCircle

namespace TauCeti.Manifold

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

private theorem contMDiff_roundCurve_slice {s : Set ℝ} {c : ℝ → ℝ → Circle × M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod I) 2 (uncurry c) (s ×ˢ univ))
    {t : ℝ} (ht : t ∈ s) : ContMDiff 𝓘(ℝ) ((𝓡 1).prod I) 2 (c t) :=
  contMDiffOn_univ.mp <| hc.comp (contDiff_prodMk_right t).contMDiff.contMDiffOn
    (fun _ _ ↦ ⟨ht, mem_univ _⟩)

variable [IsManifold I ∞ M]

private theorem curveTangentComponent_round_slice
    (G : ℝ → ContMDiffRiemannianMetric ((𝓡 1).prod I) ∞ (EuclideanSpace ℝ (Fin 1) × E)
      (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _))
    (B : ∀ q : Circle × M, TangentSpace ((𝓡 1).prod I) q) (c : ℝ → ℝ → Circle × M)
    (a x : ℝ) :
    curveTangentComponent G B (fun _ ↦ c a) a x = curveTangentComponent G B c a x := by
  simp only [curveTangentComponent_def, movingCurveSpeed_def]

private theorem leviCivitaConnection_roundCircleUnitField_eq_zero {r : ℝ} (hr : 0 < r)
    (q : Circle) (v : TangentSpace (𝓡 1) q) :
    letI : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
      ⟨(roundCircleMetricOfRadius hr).toRiemannianMetric⟩
    leviCivitaConnection (𝓡 1) Circle (roundCircleUnitField r) q v = 0 := by
  let : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
    ⟨(roundCircleMetricOfRadius hr).toRiemannianMetric⟩
  have hB : MDifferentiableAt (𝓡 1) (𝓡 1).tangent (T% (roundCircleUnitField r)) q :=
    (contMDiff_roundCircleUnitField r).mdifferentiableAt (by simp)
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 1) (M := Circle)
  have hpar := hcov.apply_eq_zero_of_finrank_eq_one_of_eventually_norm_eq_one
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hB
    (Filter.Eventually.of_forall (norm_roundCircleUnitField hr))
  simp only [hpar, zero_apply]

variable [FiniteDimensional ℝ E]

private theorem leviCivitaConnection_roundCircleUnitField_prod_eq_zero
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {r : ℝ} (hr : 0 < r) (q : Circle × M) (v : TangentSpace ((𝓡 1).prod I) q) :
    (((roundCircleMetricOfRadius hr).prodTangentSpace g).leviCivitaConnection (by simp))
      (prodVectorField (roundCircleUnitField r) (0 : ∀ z : M, TangentSpace I z)) q v = 0 := by
  rw [ContMDiffRiemannianMetric.leviCivitaConnection_def]
  exact leviCivitaConnection_prodVectorField_eq_zero_of_parallel
    (Y₁ := roundCircleUnitField r) (Y₂ := (0 : ∀ z : M, TangentSpace I z)) (p := q)
    (roundCircleMetricOfRadius hr) g
    ((contMDiff_roundCircleUnitField r).mdifferentiableAt (by simp))
    (mdifferentiableAt_zeroSection ..) (leviCivitaConnection_roundCircleUnitField_eq_zero hr q.1)
    (fun _ ↦ by simp only [CovariantDerivative.zero, Pi.zero_apply, zero_apply]) v

variable [T2Space M]

/-- A positive initial lower bound on the graph slope gives an exponential lower bound
for the signed tangent component during shortening in a round circle times a Ricci flow.
The exponent uses the lower bound `k` on the speed reaction. -/
theorem mul_exp_le_curveTangentComponent_roundCircleUnitField_of_curveShortening
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {r a b k m : ℝ} (hr : 0 < r) (hm : 0 < m) {c : ℝ → ℝ → Circle × M} {γ : Circle → M}
    (hmin : ∀ x, m ≤ circleRampSlope (g a) hr γ x)
    (hinit : c a = circleRampCurve γ)
    (hperiodic : ∀ t ∈ Icc a b, Periodic (c t) (2 * Real.pi))
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod I) 2 (uncurry c) (Icc a b ×ˢ univ))
    (hvel : ∀ t ∈ Icc a b, ∀ x, curveVelocity ((𝓡 1).prod I) (c t) x ≠ 0)
    (hflow : ∀ t ∈ Ioo a b, IsRicciFlowAt g t) :
    let G := fun s ↦ (roundCircleMetricOfRadius hr).prodTangentSpace (g s)
    let B := prodVectorField (roundCircleUnitField r) (0 : ∀ q : M, TangentSpace I q)
    (∀ t ∈ Icc a b, ∀ x,
      ContMDiffWithinAt (𝓘(ℝ).prod ((𝓡 1).prod I))
        (((𝓡 1).prod I).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × E) →L[ℝ]
          (EuclideanSpace ℝ (Fin 1) × E) →L[ℝ] ℝ)) 1
        (fun q : ℝ × (Circle × M) ↦ TotalSpace.mk'
          ((EuclideanSpace ℝ (Fin 1) × E) →L[ℝ] (EuclideanSpace ℝ (Fin 1) × E) →L[ℝ] ℝ)
          (E := fun z : Circle × M ↦ TangentSpace ((𝓡 1).prod I) z →L[ℝ]
            TangentSpace ((𝓡 1).prod I) z →L[ℝ] ℝ) q.2 ((G q.1).inner q.2))
        (Icc a b ×ˢ univ) (t, c t x)) →
    (∀ t ∈ Ioo a b,
      letI : RiemannianBundle (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
        ⟨(G t).toRiemannianMetric⟩
      letI : IsContMDiffRiemannianBundle ((𝓡 1).prod I) ∞ (EuclideanSpace ℝ (Fin 1) × E)
          (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
        Bundle.instIsContMDiffRiemannianBundle (G t)
      letI : IsContMDiffRiemannianBundle ((𝓡 1).prod I) 1 (EuclideanSpace ℝ (Fin 1) × E)
          (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
      ∀ x, curveVelocity ((𝓡 1).prod I) (fun s ↦ c s x) t =
        curveCurvatureVector ((𝓡 1).prod I) (c t) x) →
    (∀ t ∈ Ioo a b, ∀ x,
      k ≤ curveShorteningSpeedReaction G c t x) →
    ∀ t ∈ Icc a b, ∀ x, m * Real.exp (k * (t - a)) ≤ curveTangentComponent G B c t x := by
  intro G B hg hshort hC t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hca := contMDiff_roundCurve_slice hc ha
  have hγ : ContMDiff (𝓡 1) I 1 γ := contMDiff_circleRampCurve_iff.mp
    (hinit ▸ hca.of_le (by norm_num))
  let gC := roundCircleMetricOfRadius hr
  have hB : ContMDiff ((𝓡 1).prod I) ((𝓡 1).prod I).tangent 1 (T% B) :=
    contMDiff_prodVectorField ((contMDiff_roundCircleUnitField r).of_le (by norm_num))
      (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _))
  have hini (x : ℝ) : m ≤ curveTangentComponent G B c a x := by
    have hEq := curveTangentComponent_roundCircleUnitField_circleRampCurve g hr
      (t := a) (x := x) (hγ.mdifferentiableAt one_ne_zero)
    have hcurve := congrArg (fun row : ℝ → Circle × M ↦
      curveTangentComponent G B (fun _ ↦ row) a x) hinit.symm
    exact (hmin x).trans_eq <| hEq.symm.trans <| hcurve.trans <|
      curveTangentComponent_round_slice G B c a x
  refine mul_exp_le_curveTangentComponent_of_curveShortening (g := G) (c := c) (B := B)
    (show 0 < 2 * Real.pi by positivity) hm hperiodic hc hg hvel hB ?_ ?_ hshort ?_ hC hini t ht
  · intro s _ t _ q v
    exact (gC.prodTangentSpace_inner_prodVectorField_zero (g s) (roundCircleUnitField r) q v).trans
      (gC.prodTangentSpace_inner_prodVectorField_zero (g t) (roundCircleUnitField r) q v).symm
  · intro s _ q v
    have hpar := leviCivitaConnection_roundCircleUnitField_prod_eq_zero (g s) hr q v
    rw [ContMDiffRiemannianMetric.leviCivitaConnection_def] at hpar
    exact hpar
  · intro s hs x
    simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
      ((hflow s hs).const_prodTangentSpace_of_finrank_le_one gC
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).le).hasDerivAt
        (c s x) (curveVelocity ((𝓡 1).prod I) (c s) x)
        (curveVelocity ((𝓡 1).prod I) (c s) x)

/-- For periodic immersed curve shortening in the product of a round circle with a Ricci flow,
an initial graph and a lower speed reaction bound `k` give a `C²` diffeomorphism on each
circle slice. Its real lift is strictly increasing of degree one, the signed slope is positive,
and the spatial projection satisfies the squared speed identity. -/
theorem exists_diffeomorph_fst_of_curveShortening
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {r a b k : ℝ} (hr : 0 < r) {c : ℝ → ℝ → Circle × M} {γ : Circle → M}
    (hinit : c a = circleRampCurve γ)
    (hperiodic : ∀ t ∈ Icc a b, Periodic (c t) (2 * Real.pi))
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod I) 2 (uncurry c) (Icc a b ×ˢ univ))
    (hvel : ∀ t ∈ Icc a b, ∀ x, curveVelocity ((𝓡 1).prod I) (c t) x ≠ 0)
    (hflow : ∀ t ∈ Ioo a b, IsRicciFlowAt g t) :
    let G := fun s ↦ (roundCircleMetricOfRadius hr).prodTangentSpace (g s)
    let B := prodVectorField (roundCircleUnitField r) (0 : ∀ q : M, TangentSpace I q)
    (∀ t ∈ Icc a b, ∀ x,
      ContMDiffWithinAt (𝓘(ℝ).prod ((𝓡 1).prod I))
        (((𝓡 1).prod I).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × E) →L[ℝ]
          (EuclideanSpace ℝ (Fin 1) × E) →L[ℝ] ℝ)) 1
        (fun q : ℝ × (Circle × M) ↦ TotalSpace.mk'
          ((EuclideanSpace ℝ (Fin 1) × E) →L[ℝ] (EuclideanSpace ℝ (Fin 1) × E) →L[ℝ] ℝ)
          (E := fun z : Circle × M ↦ TangentSpace ((𝓡 1).prod I) z →L[ℝ]
            TangentSpace ((𝓡 1).prod I) z →L[ℝ] ℝ) q.2 ((G q.1).inner q.2))
        (Icc a b ×ˢ univ) (t, c t x)) →
    (∀ t ∈ Ioo a b,
      letI : RiemannianBundle (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
        ⟨(G t).toRiemannianMetric⟩
      letI : IsContMDiffRiemannianBundle ((𝓡 1).prod I) ∞ (EuclideanSpace ℝ (Fin 1) × E)
          (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
        Bundle.instIsContMDiffRiemannianBundle (G t)
      letI : IsContMDiffRiemannianBundle ((𝓡 1).prod I) 1 (EuclideanSpace ℝ (Fin 1) × E)
          (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
      ∀ x, curveVelocity ((𝓡 1).prod I) (fun s ↦ c s x) t =
        curveCurvatureVector ((𝓡 1).prod I) (c t) x) →
    (∀ t ∈ Ioo a b, ∀ x,
      k ≤ curveShorteningSpeedReaction G c t x) →
    ∀ t ∈ Icc a b, ∃ e : AddCircle (2 * Real.pi) ≃ₘ^2⟮𝓘(ℝ), 𝓡 1⟯ Circle, ∃ F : ℝ → ℝ,
      StrictMono F ∧ (∀ x, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧
      ∀ x : ℝ, e x = (c t x).1 ∧ Circle.exp (F x) = e x ∧
        0 < curveTangentComponent G B c t x ∧
        movingCurveSpeed g (fun s ↦ Prod.snd ∘ c s) t x ^ 2 =
          (1 - curveTangentComponent G B c t x ^ 2) * movingCurveSpeed G c t x ^ 2 := by
  intro G B hg hshort hC t ht
  let gC := roundCircleMetricOfRadius hr
  have hunit := norm_roundCircleUnitField hr
  have hslice (s : ℝ) (hs : s ∈ Icc a b) : ContMDiff 𝓘(ℝ) ((𝓡 1).prod I) 2 (c s) :=
    contMDiff_roundCurve_slice hc hs
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hγ : ContMDiff (𝓡 1) I 1 γ := contMDiff_circleRampCurve_iff.mp
    (hinit ▸ (hslice a ha).of_le (by norm_num))
  obtain ⟨m, hm, hmin⟩ := exists_pos_le_circleRampSlope (g a) hr hγ
  have hlower := mul_exp_le_curveTangentComponent_roundCircleUnitField_of_curveShortening
    g hr hm hmin hinit hperiodic hc hvel hflow hg hshort hC
  have hpos (x : ℝ) : 0 < curveTangentComponent G B c t x :=
    (mul_pos hm (Real.exp_pos (k * (t - a)))).trans_le (hlower t ht x)
  have hloc := isLocalDiffeomorph_fst_of_curveTangentComponent_ne_zero gC g (by norm_num)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (hslice t ht) (fun x ↦ (hpos x).ne')
  -- The degree-one lift turns the local diffeomorphism into a global parametrization.
  obtain ⟨e, F, hmF, hshift, hF⟩ := Circle.exists_diffeomorph_of_periodic_homotopy
    (by norm_num : (2 : ℕ∞ω) ≠ 0) ht (f := fun s x ↦ (c s x).1)
    (fun x ↦ by rw [hinit, circleRampCurve_apply]) (fun s hs ↦ (hperiodic s hs).comp Prod.fst)
    (continuous_fst.comp_continuousOn hc.continuousOn) hloc
  refine ⟨e, F, hmF, hshift, fun x ↦ ⟨(hF x).1, (hF x).2, hpos x, ?_⟩⟩
  exact movingCurveSpeed_snd_sq_eq gC g (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
    (hunit (c t x).1) ((hslice t ht).mdifferentiableAt two_ne_zero)

end TauCeti.Manifold
