/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.Algebra.Group.ZMultiples
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.CodimensionOne
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Realization
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Instances.Shrink

/-!
# Closed simply connected three-manifolds and the three-sphere

A closed simply connected topological three-manifold `M` is 2-connected and has infinite
cyclic third homotopy group. Poincaré duality gives `H₂(M; ℤ) = 0`, so the Hurewicz theorem
applies first in degree two and then in degree three. A map from the three-sphere
representing a generator therefore induces an integral homology isomorphism in every degree.

## Main results

* `TauCeti.subsingleton_homotopyGroup_threeManifold_of_lt` gives trivial homotopy groups
  in degrees below three at every basepoint `x`. In particular, `π₂(M, x) = 0`.
* `TauCeti.homotopyGroupThreeManifoldAddEquiv` gives `π₃(M, x) ≃+ ℤ` by taking the
  Hurewicz image in top homology and reading its integer coordinate in the transported
  chart at a fixed reference point `z`. This coordinate is invariant under basepoint transport.
* `TauCeti.exists_sphere_three_isIso_singularHomologyMap` realizes the class with coordinate
  one by a based map `S³ → M` inducing isomorphisms on integral homology. Here `TopCat.sphere 3`
  is the unit sphere in Euclidean four-space lifted to the universe of `M`.

## References

* A. Hatcher, *Notes on Basic 3-Manifold Topology*, §3.1, proof of Proposition 3.7.
* A. Hatcher, *Algebraic Topology*, Theorems 3.26, 3.30 and 4.32.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module

universe u

namespace TauCeti

variable {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [SimplyConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

/-- A closed simply connected three-manifold is 2-connected at every basepoint. -/
theorem subsingleton_homotopyGroup_threeManifold_of_lt (hd : finrank ℝ E = 3) (x : M)
    {k : ℕ} (hk : k < 3) : Subsingleton (HomotopyGroup (Fin k) M x) := by
  by_cases h : k < 2
  · exact subsingleton_homotopyGroup_of_lt_two x h
  obtain rfl : k = 2 := by omega
  -- Apply Poincaré duality on a small homeomorphic copy of the manifold.
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let : ChartedSpace (Fin 3 → ℝ) M :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := E) M (by simp [hd])
  have : Small.{0} M := ChartedSpace.small_of_lindelof (Fin 3 → ℝ) M
  let e := Shrink.homeomorph.{0} M
  let : ChartedSpace (Fin 3 → ℝ) (Shrink.{0} M) := e.chartedSpace
  have : SimplyConnectedSpace (Shrink.{0} M) := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have := subsingleton_homotopyGroup_of_lt_two (e x) (by decide : 1 < 2)
  have := subsingleton_homotopyGroup_of_isZero_singularHomologyFunctor_ulift_of_le (e x)
    (k := 2) fun n hn ↦ by
      obtain rfl : n = 0 := by omega
      exact isZero_singularHomology_codimOne_of_simplyConnectedSpace (M := Shrink.{0} M)
        (E := Fin 3 → ℝ) (by simp) (ModuleCat.of ℤ (ULift.{0} ℤ))
  exact (HomotopyGroup.homeomorphEquiv (N := Fin 2) e x).subsingleton

/-- The third homotopy group of a closed simply connected three-manifold is infinite cyclic.
The degree-three `HomotopyGroup.hurewiczUliftAddEquiv` sends a based class at `x` to its
Hurewicz image. The integer assigned by `TauCeti.singularHomologyTopAddEquivOfSimplyConnectedSpace`
uses the chart at the reference point `z` transported by `ContinuousLinearEquiv.ofFinrankEq`.
The sign depends on both choices. -/
def homotopyGroupThreeManifoldAddEquiv (hd : finrank ℝ E = 3) (z x : M) :
    Additive (HomotopyGroup (Fin 3) M x) ≃+ ℤ :=
  haveI : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  (HomotopyGroup.hurewiczUliftAddEquiv (n := 1)
    (fun _ ↦ subsingleton_homotopyGroup_threeManifold_of_lt hd x)).trans
    (singularHomologyTopAddEquivOfSimplyConnectedSpace hd z)

/-- The integer coordinate is the local coordinate at `z` of the Hurewicz image evaluated at one. -/
theorem homotopyGroupThreeManifoldAddEquiv_apply (hd : finrank ℝ E = 3) (z x : M)
    (a : Additive (HomotopyGroup (Fin 3) M x)) :
    haveI : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    homotopyGroupThreeManifoldAddEquiv hd z x a =
      singularHomologyTopAddEquivOfSimplyConnectedSpace hd z
        (HomotopyGroup.hurewiczUliftIntHom M x 2 a) := by
  unfold homotopyGroupThreeManifoldAddEquiv
  rw [AddEquiv.trans_apply, ← HomotopyGroup.hurewiczUliftAddEquiv_toAddMonoidHom
    (n := 1) (fun _ ↦ subsingleton_homotopyGroup_threeManifold_of_lt hd x),
    AddEquiv.coe_toAddMonoidHom]

/-- Changing the basepoint along a path preserves the integer coordinate of a third homotopy
class as long as the reference chart at `z` is kept fixed. -/
@[simp]
theorem homotopyGroupThreeManifoldAddEquiv_homotopyGroupTransport (hd : finrank ℝ E = 3)
    (z : M) {x y : M} (γ : Path x y) (a : HomotopyGroup (Fin 3) M x) :
    homotopyGroupThreeManifoldAddEquiv hd z y (Additive.ofMul (homotopyGroupTransport γ a)) =
      homotopyGroupThreeManifoldAddEquiv hd z x (Additive.ofMul a) := by
  rw [homotopyGroupThreeManifoldAddEquiv_apply, homotopyGroupThreeManifoldAddEquiv_apply,
    HomotopyGroup.hurewiczUliftIntHom_homotopyGroupTransport]

/-- A based map from the three-sphere to a closed simply connected three-manifold induces
isomorphisms on integral homology exactly when its third homotopy class has coordinate `±1`.
The test is independent of the sign choice for the chart at `z`. -/
theorem forall_isIso_singularHomologyMap_sphere_three_iff_isUnit (hd : finrank ℝ E = 3)
    (z : M) {x : M} (f : TopCat.sphere 3 ⟶ TopCat.of M) (hf : f (diskBoundaryNorthPole 3) = x) :
    (∀ k, IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map f)) ↔
      IsUnit (homotopyGroupThreeManifoldAddEquiv hd z x
        (Additive.ofMul (HomotopyGroup.map f.hom hf ⟦diskBoundaryGenLoop 3⟧))) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  rw [f.forall_isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom (n := 1) hf
    (fun _ ↦ subsingleton_homotopyGroup_threeManifold_of_lt hd x)
    (fun _ hk ↦ isZero_singularHomology_of_lt (M := M) _ hd hk)]
  rw [← (homotopyGroupThreeManifoldAddEquiv hd z x).bijective_zmultiplesHom_apply_iff,
    IsUnit.isUnit_iff_mulRight_bijective]
  refine iff_of_eq (congrArg Function.Bijective ?_)
  funext k
  simp

/-- At every basepoint `x` of a closed simply connected three-manifold, there is a based
integral homology equivalence `S³ → M` representing the generator with coordinate one at `z`.
The generator on the source is the class of `diskBoundaryGenLoop 3`. -/
theorem exists_sphere_three_isIso_singularHomologyMap (hd : finrank ℝ E = 3) (z x : M) :
    ∃ (f : TopCat.sphere 3 ⟶ TopCat.of M) (hf : f (diskBoundaryNorthPole 3) = x),
      homotopyGroupThreeManifoldAddEquiv hd z x
        (Additive.ofMul (HomotopyGroup.map f.hom hf ⟦diskBoundaryGenLoop 3⟧)) = 1 ∧
      ∀ k, IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map f) := by
  obtain ⟨a, ha⟩ := (homotopyGroupThreeManifoldAddEquiv hd z x).surjective 1
  obtain ⟨p, hp⟩ := Quotient.exists_rep a.toMul
  refine ⟨GenLoop.diskBoundaryMap (X := TopCat.of M) p,
    GenLoop.diskBoundaryMap_diskBoundaryNorthPole (X := TopCat.of M) p, ?_⟩
  rw [forall_isIso_singularHomologyMap_sphere_three_iff_isUnit hd z
    _ (GenLoop.diskBoundaryMap_diskBoundaryNorthPole (X := TopCat.of M) p)]
  -- The sphere in the conclusion is the disk boundary used in the factorization of `p`.
  unfold TopCat.sphere
  rw [HomotopyGroup.map_mk, GenLoop.map_diskBoundaryMap_diskBoundaryGenLoop (X := TopCat.of M) p]
  simp [hp, ha]

end TauCeti
