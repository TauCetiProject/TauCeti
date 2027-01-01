/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.ConnectedSum.SimplyConnected
public import TauCeti.Geometry.Manifold.Quotient.SimplyConnected
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.TotalSpace
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Geometry.Sphere.Connected

/-!
# Classification of simply connected surgery factors

A simply connected manifold presented as a finite connected sum of smooth
sphere quotients and two-sphere bundles over the circle is diffeomorphic to
the three-sphere. Simple connectedness passes to each factor. It rules out
the bundles and makes every quotient projection a diffeomorphism.

The product `S² × S¹`, the orientable two-sphere bundle over the circle, is a surgery factor, and
so is every space homeomorphic to it (`TauCeti.IsSurgeryFactor.of_homeomorph_sphere_prod_circle`):
the second projection is a trivial two-sphere bundle.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 15.4.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Metric
open scoped ContDiff Manifold

namespace TauCeti

universe u

local notation "S³" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A factor in a three-dimensional surgery presentation is diffeomorphic to a free,
properly discontinuous smooth quotient of the three-sphere, or is the total space
of a locally trivial two-sphere bundle over a space homeomorphic to the circle. -/
inductive IsSurgeryFactor (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : Prop
  | sphereQuotient (G : Type) [Group G] [MulAction G (↑S³)]
      [ContinuousConstSMul G (↑S³)] [ProperlyDiscontinuousSMul G (↑S³)]
      [IsCancelSMul G (↑S³)] [ContMDiffConstSMul (𝓡 3) ∞ G (↑S³)]
      (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ MulAction.orbitRel.Quotient G (↑S³)) :
      IsSurgeryFactor M
  | sphereBundle (p : M → Circle)
      (h : ∀ y, ∃ e : Trivialization (↑S²) p, y ∈ e.baseSet) :
      IsSurgeryFactor M

/-- A bundle over any space homeomorphic to the circle is a surgery factor. -/
theorem IsSurgeryFactor.sphereBundle_of_homeomorph
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {B : Type*} [TopologicalSpace B] (p : M → B) (c : B ≃ₜ Circle)
    (h : ∀ y, ∃ e : Trivialization (↑S²) p, y ∈ e.baseSet) : IsSurgeryFactor M := by
  refine .sphereBundle (c ∘ p) fun y ↦ ?_
  obtain ⟨e, he⟩ := h (c.symm y)
  exact ⟨e.homeomorphComp c, he⟩

/-- A space homeomorphic to `S² × S¹`, the orientable two-sphere bundle over the circle, is a
surgery factor: the homeomorphism followed by the second projection is a trivial two-sphere bundle
over the circle. -/
theorem IsSurgeryFactor.of_homeomorph_sphere_prod_circle
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (e : M ≃ₜ ↑S² × Circle) : IsSurgeryFactor M := by
  let e' := e.trans (Homeomorph.prodComm _ _)
  exact .sphereBundle (fun x ↦ (e' x).1) fun _ ↦ ⟨e'.toTrivialization fun _ ↦ rfl, by simp⟩

/-- `S² × S¹`, the orientable two-sphere bundle over the circle, charted on `ℝ³` by the Euclidean
product charts `TauCeti.prodEuclideanChartedSpace`, is a surgery factor: its second projection is a
trivial two-sphere bundle. The charts are passed explicitly, since instance search cannot match
`Fin 3` with the `Fin (2 + 1)` of the product charts. -/
theorem isSurgeryFactor_sphere_prod_circle :
    @IsSurgeryFactor (↑S² × Circle) _ (prodEuclideanChartedSpace (n := 2) (m := 1)) :=
  @IsSurgeryFactor.of_homeomorph_sphere_prod_circle _ _
    (prodEuclideanChartedSpace (n := 2) (m := 1)) (.refl _)

/-- Each quotient or bundle in a surgery presentation has connected total space. -/
theorem IsSurgeryFactor.connectedSpace
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : IsSurgeryFactor M) : ConnectedSpace M := by
  cases h with
  | sphereQuotient G e =>
    exact e.toHomeomorph.connectedSpace_iff.2 inferInstance
  | sphereBundle p hp =>
    have := pathConnectedSpace_of_exists_trivialization hp
    infer_instance

/-- A simply connected surgery factor is diffeomorphic to the three-sphere. -/
theorem IsSurgeryFactor.nonempty_diffeomorph_sphere
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [SimplyConnectedSpace M] (h : IsSurgeryFactor M) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ↑S³) := by
  cases h with
  | sphereQuotient G e =>
    have := e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp
      (inferInstance : SimplyConnectedSpace M)
    exact ⟨e.trans (quotientDiffeomorphOfSimplyConnectedSpace (I := 𝓡 3) (n := ∞) (G := G)).symm⟩
  | sphereBundle p hp =>
    exact (Circle.not_simplyConnectedSpace
      (simplyConnectedSpace_base_of_exists_trivialization hp)).elim

/-- A simply connected three-manifold presented as a finite connected sum of
surgery factors is diffeomorphic to the three-sphere. -/
theorem IsIteratedConnectedSum.nonempty_diffeomorph_sphere_of_isSurgeryFactor
    {j : ℕ} {P : Fin j → Type u}
    [∀ i, TopologicalSpace (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)]
    [∀ i, IsManifold (𝓡 3) ∞ (P i)]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [SimplyConnectedSpace M]
    (hs : letI : ∀ i, T1Space (P i) := fun i ↦ ChartedSpace.t1Space (EuclideanSpace ℝ (Fin 3)) (P i)
      IsIteratedConnectedSum 3 P M)
    (hP : ∀ i, IsSurgeryFactor (P i)) : Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ↑S³) := by
  have : ∀ i, T1Space (P i) := fun i ↦ ChartedSpace.t1Space (EuclideanSpace ℝ (Fin 3)) (P i)
  have : ∀ i, ConnectedSpace (P i) := fun i ↦ (hP i).connectedSpace
  have hsc := (hs.simplyConnectedSpace_iff (by decide)).mp
    (inferInstance : SimplyConnectedSpace M)
  have hSphere (i : Fin j) : Nonempty (P i ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ↑S³) := by
    have := hsc i
    exact (hP i).nonempty_diffeomorph_sphere
  have : ∀ i, T2Space (P i) := fun i ↦
    (hSphere i).elim fun e ↦ e.symm.toHomeomorph.t2Space
  exact hs.nonempty_diffeomorph_sphere (by decide) hSphere

end TauCeti
