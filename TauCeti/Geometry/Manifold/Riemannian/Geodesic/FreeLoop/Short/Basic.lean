/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Broken
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic

/-!
# Radial contraction of short free loops

A free loop whose image lies in a normal ball centred at its value at `1` can be contracted
to the constant loop by radial geodesics. The contraction preserves evaluation at `1`, and at
parameter `s ∈ [0, 1]` it multiplies each point's distance to the centre by `s`.
Consequently the loops in their evaluation balls deform onto the constant loops, relative
to all constant loops, with no regularity requirement on the loops.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 18.27.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti.Manifold

variable {M : Type*} [MetricSpace M]

/-- Free loops whose images lie in the open radius-`r` ball centred at their value at `1`. -/
def freeLoopsInEvalBall (r : ℝ) : Set C(Circle, M) :=
  {γ | ∀ z, dist (γ 1) (γ z) < r}

/-- Membership means that every point of the loop is within radius `r` of its evaluation. -/
@[simp] theorem mem_freeLoopsInEvalBall {r : ℝ} {γ : C(Circle, M)} :
    γ ∈ freeLoopsInEvalBall r ↔ ∀ z, dist (γ 1) (γ z) < r :=
  Iff.rfl

/-- A radius-`r` evaluation ball contains the constant loop at its centre when `r > 0`. -/
theorem const_mem_freeLoopsInEvalBall {r : ℝ} (hr : 0 < r) (x : M) :
    ContinuousMap.const Circle x ∈ freeLoopsInEvalBall r :=
  mem_freeLoopsInEvalBall.2 fun _ ↦ by simpa using hr

/-- A loop of length less than `r` lies in the radius-`r` ball at its evaluation point. -/
theorem mem_freeLoopsInEvalBall_of_eVariationOn_lt {r : ℝ} {γ : C(Circle, M)}
    (hlen : eVariationOn (γ ∘ unitToCircle) univ < ENNReal.ofReal r) :
    γ ∈ freeLoopsInEvalBall r := by
  refine mem_freeLoopsInEvalBall.2 fun z ↦ ?_
  obtain ⟨t, rfl⟩ := unitToCircle_surjective z
  apply edist_lt_ofReal.1
  have hd := eVariationOn.edist_le (γ ∘ unitToCircle) (s := univ)
    (mem_univ (0 : unitInterval)) (mem_univ t)
  simpa only [Function.comp_apply, unitToCircle_zero] using hd.trans_lt hlen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ}
  (hN : ∀ x : M, IsNormalDomain I M x (ball 0 r))

/-- The loop obtained by moving every point a fraction `s` along its radial geodesic from
the evaluation point. The construction is continuous in the parameter and the loop. -/
def radialFreeLoop : C(unitInterval × freeLoopsInEvalBall (M := M) r, C(Circle, M)) :=
  ContinuousMap.curry
    ⟨fun p ↦ geodesicSegmentUnitPath hN
      ⟨(p.1.2.val 1, p.1.2.val p.2), (mem_freeLoopsInEvalBall.1 p.1.2.property) p.2⟩ p.1.1,
      by
        have he : Continuous fun
            (p : (unitInterval × freeLoopsInEvalBall (M := M) r) × Circle) ↦
            (p.1.2.val 1, p.1.2.val p.2) := by fun_prop
        have hp := he.subtype_mk (p := fun q : M × M ↦ dist q.1 q.2 < r)
          (fun p ↦ (mem_freeLoopsInEvalBall.1 p.1.2.property) p.2)
        exact ((geodesicSegmentUnitPath hN).continuous.comp hp).eval
          (continuous_fst.comp continuous_fst)⟩

/-- The radial homotopy evaluates by the exponential map at the original evaluation point. -/
theorem radialFreeLoop_apply (s : unitInterval) (γ : freeLoopsInEvalBall (M := M) r) (z : Circle) :
    radialFreeLoop hN (s, γ) z =
      riemannianExp I M (γ.val 1) ((s : ℝ) • riemannianLog I M (γ.val 1) (ball 0 r) (γ.val z)) :=
  geodesicSegmentUnitPath_apply hN ⟨(γ.val 1, γ.val z), mem_freeLoopsInEvalBall.1 γ.property z⟩ s

/-- At parameter zero, the radial homotopy gives the constant loop at the evaluation point. -/
@[simp] theorem radialFreeLoop_zero (γ : freeLoopsInEvalBall (M := M) r) :
    radialFreeLoop hN (0, γ) = ContinuousMap.const Circle (γ.val 1) := by
  ext z
  simp [radialFreeLoop_apply]

/-- At parameter one, the radial homotopy gives the original loop. -/
@[simp] theorem radialFreeLoop_one (γ : freeLoopsInEvalBall (M := M) r) :
    radialFreeLoop hN (1, γ) = γ.val := by
  ext z
  exact geodesicSegmentUnitPath_one hN
    ⟨(γ.val 1, γ.val z), mem_freeLoopsInEvalBall.1 γ.property z⟩

/-- The radial homotopy fixes the evaluation point. -/
@[simp] theorem radialFreeLoop_eval (s : unitInterval) (γ : freeLoopsInEvalBall (M := M) r) :
    radialFreeLoop hN (s, γ) 1 = γ.val 1 := by
  rw [radialFreeLoop_apply, (hN _).riemannianLog_self, smul_zero, riemannianExp_zero]

/-- The radial homotopy multiplies the distance to the evaluation point by its parameter. -/
theorem dist_eval_radialFreeLoop (s : unitInterval) (γ : freeLoopsInEvalBall (M := M) r)
    (z : Circle) : dist (γ.val 1) (radialFreeLoop hN (s, γ) z) =
      (s : ℝ) * dist (γ.val 1) (γ.val z) := by
  have h := hN (γ.val 1)
  have hz : γ.val z ∈ ball (γ.val 1) r := by
    rw [mem_ball, dist_comm]
    exact mem_freeLoopsInEvalBall.1 γ.property z
  have hv := riemannianLog_mem (h.mem_image_riemannianExp_ball subset_rfl
    (mem_freeLoopsInEvalBall.1 γ.property z))
  rw [radialFreeLoop_apply, h.dist_riemannianExp_eq_of_mem_ball subset_rfl
    (h.smul_mem hv s.property.1 s.property.2), norm_smul, Real.norm_of_nonneg s.property.1,
    h.dist_eq_norm_riemannianLog_of_mem_ball subset_rfl hz]

/-- The radial homotopy remains in the same radius evaluation ball. -/
theorem radialFreeLoop_mem (s : unitInterval) (γ : freeLoopsInEvalBall (M := M) r) :
    radialFreeLoop hN (s, γ) ∈ freeLoopsInEvalBall r :=
  mem_freeLoopsInEvalBall.2 fun z ↦ by
    rw [radialFreeLoop_eval, dist_eval_radialFreeLoop]
    exact (mul_le_of_le_one_left dist_nonneg s.property.2).trans_lt
      (mem_freeLoopsInEvalBall.1 γ.property z)

/-- The radial homotopy fixes constant loops at every parameter. -/
theorem radialFreeLoop_const (hr : 0 < r) (s : unitInterval) (x : M) :
    radialFreeLoop hN (s, ⟨ContinuousMap.const Circle x, const_mem_freeLoopsInEvalBall hr x⟩) =
      ContinuousMap.const Circle x := by
  ext _z
  exact geodesicSegmentUnitPath_of_eq hN ⟨(x, x), by simpa using hr⟩ rfl s

include hN in
/-- A loop in its evaluation ball is homotopic to the constant loop at its evaluation point. -/
theorem mem_contractibleLoops_of_mem_freeLoopsInEvalBall {γ : C(Circle, M)}
    (hγ : γ ∈ freeLoopsInEvalBall r) : γ ∈ contractibleLoops M := by
  rw [mem_contractibleLoops_iff_joined_const]
  let g : freeLoopsInEvalBall r := ⟨γ, hγ⟩
  exact ⟨(⟨(⟨fun t ↦ radialFreeLoop hN (t, g),
    (radialFreeLoop hN).continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(unitInterval, C(Circle, M))), radialFreeLoop_zero hN g, radialFreeLoop_one hN g⟩ :
        Path (ContinuousMap.const Circle (γ 1)) γ).symm⟩

/-- The section of evaluation given by constant loops inside their evaluation balls. -/
def constFreeLoopInEvalBall (hr : 0 < r) : C(M, freeLoopsInEvalBall (M := M) r) :=
  ⟨fun x ↦ ⟨ContinuousMap.const Circle x, const_mem_freeLoopsInEvalBall hr x⟩,
    ContinuousMap.continuous_const'.subtype_mk _⟩

/-- The constant-loop section evaluates to the constant loop at the given point. -/
@[simp] theorem coe_constFreeLoopInEvalBall (hr : 0 < r) (x : M) :
    (constFreeLoopInEvalBall hr x).val = ContinuousMap.const Circle x := (rfl)

include hN in
/-- The radial homotopy deforms the short-loop space onto the constant loops and fixes each
constant loop throughout. Its parameter runs from the retraction to the identity. -/
def radialFreeLoopHomotopy (hr : 0 < r) :
    ContinuousMap.HomotopyRel
      ((constFreeLoopInEvalBall (M := M) hr).comp
        ((mappingSpaceEval (1 : Circle)).comp (ContinuousMap.subtypeVal (freeLoopsInEvalBall r))))
      (ContinuousMap.id (freeLoopsInEvalBall r)) (range (constFreeLoopInEvalBall hr)) where
  toContinuousMap := ⟨fun p ↦ ⟨radialFreeLoop hN p, radialFreeLoop_mem hN p.1 p.2⟩,
    (radialFreeLoop hN).continuous.subtype_mk _⟩
  map_zero_left γ := by
    apply Subtype.ext
    simp [mappingSpaceEval_apply]
  map_one_left γ := Subtype.ext (radialFreeLoop_one hN γ)
  prop' t γ hγ := by
    obtain ⟨x, rfl⟩ := hγ
    apply Subtype.ext
    have hx : constFreeLoopInEvalBall hr x =
        ⟨ContinuousMap.const Circle x, const_mem_freeLoopsInEvalBall hr x⟩ :=
      Subtype.ext (coe_constFreeLoopInEvalBall hr x)
    rw [hx]
    simpa [mappingSpaceEval_apply] using radialFreeLoop_const hN hr t x

/-- The underlying loop at each stage of the relative homotopy is the radial interpolation. -/
@[simp] theorem coe_radialFreeLoopHomotopy_apply (hr : 0 < r)
    (p : unitInterval × freeLoopsInEvalBall (M := M) r) :
    (radialFreeLoopHomotopy hN hr p).val = radialFreeLoop hN p := (rfl)

end TauCeti.Manifold
