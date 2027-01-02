/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Curve.Speed
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Speed and tangent components in a varying metric

Joint regularity of a metric family gives joint regularity of a curve family's squared
speed. The metric time and the curve-family parameters can be independent `C¹` maps.
Along a single curve, the derivative of squared speed is the fixed-point metric derivative
plus twice the frozen-metric pairing of acceleration and velocity.

`movingCurveSpeed` is the velocity norm in the instantaneous metric. The signed component
`curveTangentComponent` pairs the velocity with an ambient field and divides by this speed.
It inherits spatial periodicity from the curve and is jointly continuous at regular points
for a jointly `C¹` curve and continuous metric and field. For a field from the first factor
of a product, this component is the signed slope used in the ramp projection results.

The squared-speed argument follows the Chow–Liao–Qin formalization
`pathLength_timeDeriv_of_ricciFlow` (Apache-2.0), whose original notice is:

DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Set TauCeti.Manifold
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

/-- The squared-speed derivative along a curve in a moving metric is the metric derivative
on the fixed velocity pair plus twice the acceleration pairing in the frozen metric. -/
theorem _root_.TauCeti.Manifold.hasDerivAt_movingMetric_speed_sq_comp
    {γ : ℝ → M} {τ : ℝ → ℝ} {t d : ℝ} (hn : 1 ≤ n)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) (hτ : ContDiffAt ℝ 1 τ t)
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (τ t, γ t))
    (hd : HasDerivAt (fun r ↦ (g (τ r)).inner (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t)) d t) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g (τ t)).toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le hn
    HasDerivAt (fun r ↦ (g (τ r)).inner (γ r) (curveVelocity I γ r) (curveVelocity I γ r))
      (d + 2 * ⟪acceleration (CovariantDerivative.leviCivitaConnection I M) γ t,
        curveVelocity I γ t⟫_ℝ) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g (τ t)).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  let G : ℝ × ℝ → ℝ := fun p ↦ (g (τ p.1)).inner (γ p.2)
    (curveVelocity I γ p.2) (curveVelocity I γ p.2)
  have hsnd : ContDiffAt ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) (t, t) := contDiffAt_snd
  have hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ γ p.2) (t, t) :=
    hγ.comp (t, t) hsnd.contMDiffAt
  have hτ' : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ τ p.1) (t, t) :=
    hτ.comp (t, t) contDiffAt_fst
  have hG : DifferentiableAt ℝ G (t, t) :=
    (hc.contDiffAt_movingMetric_speed_sq (c := fun _ ↦ γ) (g := g)
      (s := fun p : ℝ × ℝ ↦ τ p.1) (q := id) (z := (t, t)) hτ' contDiffAt_id hg).differentiableAt
        one_ne_zero
  have hfrozen : HasDerivAt (fun r ↦ G (t, r))
      (2 * ⟪acceleration (CovariantDerivative.leviCivitaConnection I M) γ t,
        curveVelocity I γ t⟫_ℝ) t :=
    hγ.hasDerivAt_norm_sq_curveVelocity.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ ((g (τ t)).norm_sq (γ r) (curveVelocity I γ r)).symm)
  exact hG.hasDerivAt_comp_diag hd hfrozen

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {c : ℝ → ℝ → M} {t x : ℝ}

/-- The speed at a point of a curve in the metric at the given time. -/
def movingCurveSpeed (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (c : ℝ → ℝ → M) (t x : ℝ) : ℝ :=
  Real.sqrt ((g t).inner (c t x) (curveVelocity I (c t) x) (curveVelocity I (c t) x))

/-- Speed in the time-`t` metric is the square root of the velocity's self-pairing. -/
theorem movingCurveSpeed_def : movingCurveSpeed g c t x =
    Real.sqrt ((g t).inner (c t x) (curveVelocity I (c t) x) (curveVelocity I (c t) x)) := (rfl)

/-- Squared speed in the time-`t` metric is the velocity's self-pairing. -/
theorem movingCurveSpeed_sq : movingCurveSpeed g c t x ^ 2 =
    (g t).inner (c t x) (curveVelocity I (c t) x) (curveVelocity I (c t) x) := by
  rw [movingCurveSpeed_def, Real.sq_sqrt]
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  rw [← (g t).norm_sq]
  exact sq_nonneg _

/-- The signed component of the unit tangent along a chosen ambient field. -/
def curveTangentComponent (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (B : ∀ p : M, TangentSpace I p) (c : ℝ → ℝ → M) (t x : ℝ) : ℝ :=
  (g t).inner (c t x) (curveVelocity I (c t) x) (B (c t x)) / movingCurveSpeed g c t x

/-- The tangent component is the time-`t` pairing of velocity with `B`, divided by speed. -/
theorem curveTangentComponent_def (B : ∀ p : M, TangentSpace I p) :
    curveTangentComponent g B c t x =
      (g t).inner (c t x) (curveVelocity I (c t) x) (B (c t x)) / movingCurveSpeed g c t x := (rfl)

/-- The speed is the norm in the metric at the indicated time. -/
theorem movingCurveSpeed_eq_norm :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    movingCurveSpeed g c t x = ‖curveVelocity I (c t) x‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  rw [movingCurveSpeed, ← (g t).norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Speed is nonnegative in the metric at each time. -/
theorem movingCurveSpeed_nonneg : 0 ≤ movingCurveSpeed g c t x := Real.sqrt_nonneg _

/-- Speed vanishes exactly when the velocity vanishes. -/
@[simp]
theorem movingCurveSpeed_eq_zero_iff : movingCurveSpeed g c t x = 0 ↔
    curveVelocity I (c t) x = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  rw [movingCurveSpeed_eq_norm, norm_eq_zero]

/-- A nonzero velocity has positive speed. -/
theorem movingCurveSpeed_pos (hv : curveVelocity I (c t) x ≠ 0) : 0 < movingCurveSpeed g c t x :=
  lt_of_le_of_ne movingCurveSpeed_nonneg (Ne.symm (mt movingCurveSpeed_eq_zero_iff.mp hv))

/-- In the metric at the given time, the signed component is the velocity pairing divided by
the speed. -/
theorem curveTangentComponent_eq_inner_div (B : ∀ p : M, TangentSpace I p) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    curveTangentComponent g B c t x =
      inner ℝ (curveVelocity I (c t) x) (B (c t x)) / ‖curveVelocity I (c t) x‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  rw [curveTangentComponent, movingCurveSpeed_eq_norm]
  -- The frozen bundle installs `(g t).inner` as its fiberwise inner product.
  rfl

/-- Periodicity of a curve gives periodicity of the signed component of its unit tangent. -/
theorem _root_.Function.Periodic.curveTangentComponent {p : ℝ} {B : ∀ q : M, TangentSpace I q}
    (h : Function.Periodic (c t) p) : Function.Periodic (curveTangentComponent g B c t) p := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  intro y
  rw [curveTangentComponent_eq_inner_div, curveTangentComponent_eq_inner_div]
  rw [norm_tangentSpace_congr (I := I) (h y) h.curveVelocity_add,
    inner_tangentSpace_congr (I := I) (h y) h.curveVelocity_add (congrArg B (h y))]

private theorem continuousWithinAt_curveVelocity_snd {s : Set ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (Function.uncurry c) (s ×ˢ univ)) (ht : t ∈ s)
    (hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (s ×ˢ (univ : Set ℝ))) :
    ContinuousWithinAt
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (c z.1 z.2) (curveVelocity I (c z.1) z.2))
      (s ×ˢ univ) (t, x) := by
  let ι : ℝ × ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    fun z ↦ TotalSpace.mk' (ℝ × ℝ) z (0, 1)
  have hι : Continuous ι :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), (1 : ℝ)))))
  have htz : (t, x) ∈ s ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
  have hpre : ι (t, x) ∈ TotalSpace.proj ⁻¹' (s ×ˢ (univ : Set ℝ)) := htz
  have htan := (hc (t, x) htz).contMDiffWithinAt_tangentMapWithin
    hpre (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1) hu
  have hmapsι : MapsTo ι (s ×ˢ univ) (TotalSpace.proj ⁻¹' (s ×ˢ (univ : Set ℝ))) :=
    fun _ hz ↦ hz
  refine (htan.continuousWithinAt.comp hι.continuousAt.continuousWithinAt hmapsι).congr_of_mem
    (fun z hz ↦ ?_) htz
  have hslice : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ ↦ (z.1, y)) z.2
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)).hasMFDerivAt
  -- The spatial slice maps the entire real line into the set of joint differentiability.
  have hmaps : MapsTo (fun y : ℝ ↦ (z.1, y)) univ (s ×ˢ (univ : Set ℝ)) :=
    fun _ _ ↦ ⟨hz.1, mem_univ _⟩
  have hderiv := ((hc z hz).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt.comp
    z.2 hslice.hasMFDerivWithinAt hmaps
  have heq : curveVelocity I (c z.1) z.2 =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (Function.uncurry c) (s ×ˢ univ) z (0, 1) := by
    rw [curveVelocity_apply]
    exact congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (hderiv.hasMFDerivAt Filter.univ_mem).mfderiv
  simp only [Function.comp_apply, ι, tangentMapWithin, heq]
  rfl

/-- On a set of times with unique joint derivatives, the signed tangent component is continuous
within the parameter slab at regular points. The metric and curve need not extend smoothly in
time across the slab boundary. -/
theorem _root_.ContMDiffOn.continuousWithinAt_curveTangentComponent
    {s : Set ℝ} {B : ∀ p : M, TangentSpace I p}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (Function.uncurry c) (s ×ˢ univ)) (ht : t ∈ s)
    (hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (s ×ˢ (univ : Set ℝ)))
    (hg : ContinuousWithinAt
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun q : M ↦ TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (s ×ˢ univ) (t, c t x))
    (hB : ContinuousAt (T% B) (c t x)) (hv : curveVelocity I (c t) x ≠ 0) :
    ContinuousWithinAt (Function.uncurry (curveTangentComponent g B c)) (s ×ˢ univ) (t, x) := by
  have hc' := (hc (t, x) ⟨ht, mem_univ _⟩).continuousWithinAt
  have hpair := continuousAt_fst.continuousWithinAt.prodMk hc'
  have hv' := continuousWithinAt_curveVelocity_snd hc ht hu (x := x)
  have hb := hB.comp_continuousWithinAt (f := Function.uncurry c) hc'
  have hmaps : MapsTo (fun z : ℝ × ℝ ↦ (z.1, c z.1 z.2)) (s ×ˢ univ)
      (s ×ˢ (univ : Set M)) := fun _ hz ↦ ⟨hz.1, mem_univ _⟩
  have hmetric := hg.comp (f := fun z : ℝ × ℝ ↦ (z.1, c z.1 z.2))
    (t := s ×ˢ (univ : Set M)) hpair hmaps
  have hnum := hmetric.clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) hv' hb
  have hsq := hmetric.clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) hv' hv'
  have hfiber := (Bundle.Trivial.homeomorphProd M ℝ).continuous.snd
  have hn : movingCurveSpeed g c t x ≠ 0 := (movingCurveSpeed_pos hv).ne'
  exact (hfiber.continuousAt.comp_continuousWithinAt hnum).div
    (hfiber.continuousAt.comp_continuousWithinAt hsq).sqrt hn

end TauCeti.Manifold
