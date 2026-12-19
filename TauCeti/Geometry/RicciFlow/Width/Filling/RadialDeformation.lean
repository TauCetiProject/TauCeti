/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Short.Basic
public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.FreeLoop
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Radial
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Reparametrization
import TauCeti.Topology.MappingSpace.FreeLoop.Radial

/-!
# Radial deformation in filling width

Shrinking a continuous family of Lipschitz disks deforms its boundary family to constant
loops and controls the family width by a uniform bound on the disk areas. For an individual
loop, a near-minimizing disk suffices to stay in the same strict sublevel of filling area.
On a path connected manifold the constant loops can move at zero cost, so every positive
strict sublevel is path connected.

For a family of C¹ loops contained in their normal evaluation balls of radius `r`, each
intermediate loop of the relative contraction bounds a restriction of its exponential cone.
If `ℓ` uniformly bounds the loop lengths and `A` and `B` uniformly bound the norms of the
exponential and logarithm differentials, respectively, the width is at most `A² B r ℓ`
(formally `ENNReal.ofReal ((A : ℝ) ^ 2 * B * r) * ℓ`).

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A continuous family of Lipschitz fillings deforms the boundary family to the constant
loops at the disk centres. If every disk has area at most `a`, the radial deformation has
family width at most `a` at every time. -/
theorem _root_.ContinuousMap.exists_radialHomotopy_familyFillingWidth_le
    {P : Type*} [TopologicalSpace P]
    (F : C(P, contractibleLoops M)) (g : P → EuclideanSpace ℝ (Fin 2) → M)
    (hcont : ContinuousOn (uncurry g) (univ ×ˢ closedBall 0 1))
    (hg : ∀ p, IsLipschitzFilling
      ((F p).val.comp EuclideanSpace.sphereHomeomorphCircle.toContinuousMap) (g p))
    {a : ℝ≥0∞} (harea : ∀ p, parametricAreaOn I (g p) (closedBall 0 1) ≤ a) :
    ∃ c : C(P, M), (∀ p, c p = g p 0) ∧
      ∃ K : (constContractibleLoop.comp c).Homotopy F,
        (∀ t, familyFillingWidth I (K.curry t) ≤ a) ∧
        ∀ t p (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
          (K (t, p)).val (EuclideanSpace.sphereHomeomorphCircle x) =
            g p ((t : ℝ) • (x : EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨c, hc, K, hK⟩ := F.exists_radialHomotopy g hcont (fun p x ↦ (hg p).apply_eq x)
  refine ⟨c, hc, K, fun t ↦ (familyFillingWidth_le_iff (I := I)).2 fun p ↦ ?_, hK⟩
  have hboundary : (K.curry t p).val ∘ EuclideanSpace.sphereHomeomorphCircle =
      (hg p).radialPath t := by
    funext x
    rw [Function.comp_apply, ContinuousMap.Homotopy.curry_apply, hK, (hg p).radialPath_apply]
  rw [hboundary]
  exact ((hg p).fillingArea_radialPath_le (I := I) t).trans (harea p)

/-- A loop family admitting jointly continuous fillings has zero class filling
width: its class contains the family of constant loops at the disk centres. -/
theorem _root_.ContinuousMap.classFillingWidth_eq_zero_of_continuous_fillings
    {P : Type*} [TopologicalSpace P]
    (F : C(P, contractibleLoops M)) (g : P → EuclideanSpace ℝ (Fin 2) → M)
    (hcont : ContinuousOn (uncurry g) (univ ×ˢ closedBall 0 1))
    (hg : ∀ p (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      g p x = (F p).val (EuclideanSpace.sphereHomeomorphCircle x)) :
    classFillingWidth I F = 0 := by
  obtain ⟨c, -, K, -⟩ := F.exists_radialHomotopy g hcont hg
  exact (classFillingWidth_eq_of_homotopic (I := I) ⟨K.symm⟩).trans
    (classFillingWidth_constContractibleLoop (I := I) c)

/-- A null loop with filling area strictly below `a` can be joined to a constant loop along
a family of width strictly below `a`. -/
theorem exists_path_constContractibleLoop_familyFillingWidth_lt
    (γ : contractibleLoops M) {a : ℝ≥0∞}
    (hγ : fillingArea I (γ.val ∘ EuclideanSpace.sphereHomeomorphCircle) < a) :
    ∃ x : M, ∃ p : Path (constContractibleLoop x) γ,
      familyFillingWidth I p.toContinuousMap < a := by
  let f := γ.val.comp EuclideanSpace.sphereHomeomorphCircle.toContinuousMap
  have hf : fillingArea I f < a := by
    simpa only [f, ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap] using hγ
  obtain ⟨g, hg, harea⟩ := fillingArea_lt_iff.mp hf
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOnWith
  let F := ContinuousMap.const Unit γ
  have hcont : ContinuousOn (uncurry (fun _ : Unit ↦ g)) (univ ×ˢ closedBall 0 1) :=
    hL.continuousOn.comp continuous_snd.continuousOn fun _ hz ↦ hz.2
  obtain ⟨c, -, K, hK, -⟩ :=
    F.exists_radialHomotopy_familyFillingWidth_le (I := I) (fun _ ↦ g) hcont
      (fun _ ↦ hg) (fun _ ↦ le_rfl)
  refine ⟨c (), K.evalAt (), (familyFillingWidth_le_iff (I := I)).2 (fun t ↦ ?_) |>.trans_lt harea⟩
  simpa only [ContinuousMap.Homotopy.curry_apply, Path.coe_toContinuousMap,
    ContinuousMap.Homotopy.evalAt_apply] using
      (fillingArea_le_familyFillingWidth (I := I) (K.curry t) ()).trans (hK t)

/-- On a path connected manifold, every positive strict sublevel of filling area on
contractible free loops is path connected. -/
theorem isPathConnected_setOf_fillingArea_lt [PathConnectedSpace M] {a : ℝ≥0∞} (ha : 0 < a) :
    IsPathConnected {γ : contractibleLoops M |
      fillingArea I (γ.val ∘ EuclideanSpace.sphereHomeomorphCircle) < a} := by
  let A := {γ : contractibleLoops M |
    fillingArea I (γ.val ∘ EuclideanSpace.sphereHomeomorphCircle) < a}
  have hconst (x : M) : constContractibleLoop x ∈ A := by
    simpa only [A, mem_ofPred_eq, coe_constContractibleLoop, ContinuousMap.const_apply,
      Function.comp_def, fillingArea_const] using ha
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := M)
  refine ⟨constContractibleLoop x₀, hconst x₀, fun γ hγ ↦ ?_⟩
  obtain ⟨x, p, hp⟩ := exists_path_constContractibleLoop_familyFillingWidth_lt γ hγ
  have hx : JoinedIn A (constContractibleLoop x₀) (constContractibleLoop x) := by
    obtain ⟨q⟩ := PathConnectedSpace.joined x₀ x
    exact ⟨q.map constContractibleLoop.continuous, fun t ↦ hconst (q t)⟩
  exact hx.trans ⟨p, fun t ↦ (fillingArea_le_familyFillingWidth (I := I)
    p.toContinuousMap t).trans_lt hp⟩

end TauCeti

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] {r : ℝ} {A : ℝ≥0} {B : ℝ}

/-- For a family of C¹ loops in their normal evaluation balls of radius `r`, every slice of
the relative radial contraction has filling width at most `A² B r ℓ`. Here `ℓ` uniformly
bounds the loop lengths, and `A` and `B` uniformly bound the norms of the exponential and
logarithm differentials on the corresponding normal domains. The budget is
`ENNReal.ofReal ((A : ℝ) ^ 2 * B * r) * ℓ` in `ℝ≥0∞`. -/
theorem _root_.ContinuousMap.familyFillingWidth_radialFreeLoopHomotopy_le
    {P : Type*} [TopologicalSpace P] (F : C(P, freeLoopsInEvalBall (M := M) r))
    (hN : ∀ x : M, IsNormalDomain I M x (ball 0 r)) (hr : 0 < r)
    (hs : ∀ p, ContMDiff (𝓡 1) I 1 ((F p).val : Circle → M)) (hB : 0 ≤ B)
    (hExp : ∀ p, let x := (F p).val 1
      ∀ v ∈ ball (0 : TangentSpace I x) r, ∀ w : TangentSpace I x,
        ‖mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) v w‖ ≤ (A : ℝ) * ‖w‖)
    (hLog : ∀ p, let x := (F p).val 1
      ∀ q ∈ riemannianExp I M x '' ball 0 r, ∀ w : TangentSpace I q,
        ‖mfderiv I 𝓘(ℝ, TangentSpace I x) (riemannianLog I M x (ball 0 r)) q w‖ ≤ B * ‖w‖)
    {ℓ : ℝ≥0∞} (hℓ : ∀ p, pathELength I (fun θ ↦ (F p).val (Circle.exp θ))
      (-Real.pi) Real.pi ≤ ℓ) (t : unitInterval) :
    familyFillingWidth I
      ((ContinuousMap.inclusion (fun _ h ↦
        mem_contractibleLoops_of_mem_freeLoopsInEvalBall hN h)).comp
        (((radialFreeLoopHomotopy hN hr).toHomotopy.curry t).comp F)) ≤
      ENNReal.ofReal ((A : ℝ) ^ 2 * B * r) * ℓ := by
  refine familyFillingWidth_le_iff.2 fun p ↦ ?_
  have hrad : ((ContinuousMap.inclusion (fun _ h ↦
      mem_contractibleLoops_of_mem_freeLoopsInEvalBall hN h))
      ((radialFreeLoopHomotopy hN hr).toHomotopy (t, F p))).val = radialFreeLoop hN (t, F p) :=
    coe_radialFreeLoopHomotopy_apply hN hr (t, F p)
  simp only [ContinuousMap.comp_apply, ContinuousMap.Homotopy.curry_apply, hrad,
    fillingArea_comp_sphereHomeomorphCircle]
  refine (fillingArea_radialFreeLoop_le_mul_pathELength hN (F p) (hs p) hB
    (hExp p) (hLog p) t).trans ?_
  gcongr
  exact hℓ p

end TauCeti.Manifold
