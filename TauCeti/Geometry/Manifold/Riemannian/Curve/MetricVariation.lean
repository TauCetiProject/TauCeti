/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic

/-!
# Differentiating pairings in a varying Riemannian metric

Joint regularity of a metric family gives joint regularity of a curve family's squared
speed. The metric time and the curve-family parameters can be independent `C¹` maps.
Along a single curve, the derivative of a pairing is the fixed-point metric derivative
plus the two covariant product-rule terms for the frozen metric. Squared speed is the
special case pairing the velocity with itself.

The squared-speed argument follows the Chow–Liao–Qin formalization
`pathLength_timeDeriv_of_ricciFlow` (Apache-2.0), whose original notice is:

DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {n : ℕ∞ω} {g : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
  {c : ℝ → ℝ → M} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {s : P → ℝ} {q : P → ℝ × ℝ} {z : P}

/-- The squared speed of a `C²` family of curves is jointly `C¹` in a jointly
`C¹` metric under `C¹` reparametrizations of metric time and the curve-family parameters. -/
theorem _root_.ContMDiffAt.contDiffAt_movingMetric_speed_sq
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ c p.1 p.2) (q z))
    (hs : ContDiffAt ℝ 1 s z) (hq : ContDiffAt ℝ 1 q z)
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (s z, c (q z).1 (q z).2)) :
    ContDiffAt ℝ 1 (fun p : P ↦ (g (s p)).inner (c (q p).1 (q p).2)
      (curveVelocity I (c (q p).1) (q p).2) (curveVelocity I (c (q p).1) (q p).2)) z := by
  have hbase : ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, ℝ).prod I) 1
      (fun p : P ↦ (s p, c (q p).1 (q p).2)) z :=
    hs.contMDiffAt.prodMk ((hc.of_le (by norm_num)).comp z hq.contMDiffAt)
  have hv := (hc.contMDiffAt_curveVelocity_snd (m := 1) (by norm_num)).comp z hq.contMDiffAt
  have h := (hg.comp z hbase).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) hv hv
  exact (contMDiffAt_totalSpace_iff.mp h).2.contDiffAt

variable [FiniteDimensional ℝ E]

/-- Differentiating a pairing of two tangent fields in a moving metric gives the derivative of
the metric on the fixed pair and the covariant product-rule terms for the frozen metric. -/
theorem _root_.TauCeti.Manifold.hasDerivAt_movingMetric_inner
    {γ : ℝ → M} {U V : ∀ r, TangentSpace I (γ r)} {t d : ℝ} (hn : 1 ≤ n)
    (hg : MDifferentiableAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ))
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (t, γ t))
    (hU : MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (U r)) t)
    (hV : MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t)
    (hd : HasDerivAt (fun r ↦ (g r).inner (γ t) (U t) (V t)) d t) :
    let k := g t
    let c := k.leviCivitaConnection hn
    HasDerivAt (fun r ↦ (g r).inner (γ r) (U r) (V r))
      (d + (k.inner (γ t) (alongCurve c γ U t) (V t) +
        k.inner (γ t) (U t) (alongCurve c γ V t))) t := by
  dsimp only
  have hγ := ((mdifferentiableAt_totalSpace_iff I _).mp hU).1
  let k := g t
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨k.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  let F : ℝ × ℝ → ℝ := fun p ↦ (g p.1).inner (γ p.2) (U p.2) (V p.2)
  have hfst : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst (t, t) :=
    differentiableAt_fst.mdifferentiableAt
  have hsnd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd (t, t) :=
    differentiableAt_snd.mdifferentiableAt
  have hU' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun p : ℝ × ℝ ↦ TotalSpace.mk' E (γ p.2) (U p.2)) (t, t) :=
    hU.comp (t, t) hsnd
  have hV' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun p : ℝ × ℝ ↦ TotalSpace.mk' E (γ p.2) (V p.2)) (t, t) :=
    hV.comp (t, t) hsnd
  have hbase : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
      (fun p : ℝ × ℝ ↦ (p.1, γ p.2)) (t, t) :=
    hfst.prodMk (hγ.comp (t, t) hsnd)
  have hF : DifferentiableAt ℝ F (t, t) :=
    ((hg.comp (t, t) hbase).clm_bundle_apply₂_trivial hU' hV').differentiableAt
  have hchart := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hmetric := (k.isLeviCivitaConnection_leviCivitaConnection hn).isMetricCompatible
  have hspace := hmetric.hasDerivAt_inner_alongCurve hγ
    (differentiableAt_sectionCoord γ U hU hchart)
    (differentiableAt_sectionCoord γ V hV hchart)
  exact hF.hasDerivAt_comp_diag hd (by simpa only [F, k.inner_riemannianBundle] using hspace)

end Bundle.ContMDiffRiemannianMetric
