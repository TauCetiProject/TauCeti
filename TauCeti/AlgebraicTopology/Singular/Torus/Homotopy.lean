/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
import TauCeti.Topology.Algebra.Module.Quotient
import TauCeti.Topology.Homotopy.Contractible
import TauCeti.Topology.Homotopy.HomotopyClassGroup.Basic
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Homotopy of maps into additive quotients

For a path-connected, locally path-connected source, two maps into the quotient of a contractible
topological additive commutative group by a discrete subgroup are freely homotopic exactly when
their induced maps on integral first homology agree. The lifting criterion applies to the
difference of the maps because the lifted images of every loop have equal displacements.
A contraction of the lifted difference yields the homotopy.

## Main declarations

* `AddSubgroup.orbitRelQuotient_homotopic_iff_singularHomologyMap_eq`: classification by
  the induced map on integral first homology.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 1.33 (covering-space lifting criterion).
* [Homotopy of period-lattice tori in Lean Low-Dimensional Topology][torus-marked-homotopy]
  (the torus case and homotopy by interpolation between lifts).

[torus-marked-homotopy]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/TorusMarkedHomotopy.lean#L134-L203
-/

public section

open TauCeti TauCeti.HurewiczOne
open scoped unitInterval

namespace AddSubgroup

variable {X F : Type} [TopologicalSpace X] [AddCommGroup F] [TopologicalSpace F]
  (M : AddSubgroup F)

variable [IsTopologicalAddGroup F]

/-- Equal first homology maps give equal displacements for lifts of any mapped source loop. -/
private theorem loop_displacement_eq [SimplyConnectedSpace F] [DiscreteTopology M]
    {f g : C(X, AddAction.orbitRel.Quotient M F)}
    (h : ContinuousMap.singularHomologyMap ℤ 1 f = ContinuousMap.singularHomologyMap ℤ 1 g)
    {x : X} (γ : Path x x) (A B : C(I, F))
    (hA : Quotient.mk (AddAction.orbitRel M F) ∘ A = γ.map f.continuous)
    (hB : Quotient.mk (AddAction.orbitRel M F) ∘ B = γ.map g.continuous) :
    A 1 - A 0 = B 1 - B 0 := by
  rw [← M.orbitRelQuotientFirstHomologyEquiv_loopClass _ A hA,
    ← M.orbitRelQuotientFirstHomologyEquiv_loopClass _ B hB,
    ← ContinuousMap.singularHomologyMap_loopClass,
    ← ContinuousMap.singularHomologyMap_loopClass, h]

/-- The difference of maps from a path-connected, locally path-connected source that induce the
same first homology map lifts to the cover. -/
private theorem exists_lift_sub [SimplyConnectedSpace F] [DiscreteTopology M]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {f g : C(X, AddAction.orbitRel.Quotient M.toIntSubmodule F)}
    (h : ContinuousMap.singularHomologyMap ℤ 1 f = ContinuousMap.singularHomologyMap ℤ 1 g) :
    ∃ D : C(X, F), Quotient.mk (AddAction.orbitRel M.toIntSubmodule F) ∘ D = ⇑(g - f) := by
  -- The subgroup and its integer submodule have the same orbit relation by definition.
  let p : C(F, AddAction.orbitRel.Quotient M.toIntSubmodule F) :=
    ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hp : IsAddQuotientCoveringMap p M := M.isAddQuotientCoveringMap_quotientMk
  have hcover := hp.isCoveringMap
  have hmk_sub (y z : F) : p (y - z) = p y - p z := by
    simpa only [p, ContinuousMap.coe_mk] using M.toIntSubmodule.orbitRelQuotient_mk_sub y z
  let x : X := Classical.choice inferInstance
  obtain ⟨a, ha⟩ := hp.surjective (f x)
  obtain ⟨b, hb⟩ := hp.surjective (g x)
  have hbase : p (b - a) = (g - f) x := by
    rw [hmk_sub, ha, hb, sub_apply]
  let e : p ⁻¹' {(g - f) x} := ⟨b - a, hbase⟩
  have hrange : (FundamentalGroup.map (g - f) x).range ≤
      (FundamentalGroup.mapOfEq p hbase).range := by
    rintro _ ⟨u, rfl⟩
    let γ : Path x x := Quotient.out u.toPath
    have hu : FundamentalGroup.fromPath (.mk γ) = u := FundamentalGroup.fromPath_mk_out u
    rw [← hu, TauCeti.FundamentalGroup.map_fromPath]
    apply (hcover.monodromy_eq_self_iff_mem_range e _).1
    apply Subtype.ext
    rw [FundamentalGroup.toPath_fromPath]
    obtain ⟨A, hA, hA₀⟩ := hcover.exists_path_lifts
      (γ.map f.continuous).toContinuousMap a (by rw [Path.coe_toContinuousMap, Path.source, ha])
    obtain ⟨B, hB, hB₀⟩ := hcover.exists_path_lifts
      (γ.map g.continuous).toContinuousMap b (by rw [Path.coe_toContinuousMap, Path.source, hb])
    simp only [Path.coe_toContinuousMap] at hA hB
    -- The difference of the lifts is a closed lift of the image under the difference map.
    have hend := M.loop_displacement_eq h γ A B hA hB
    have hstart : (B - A) 0 = b - a := by rw [sub_apply, hA₀, hB₀]
    have hlift : ⇑p ∘ ⇑(B - A) = ⇑(γ.map (g - f).continuous) := by
      funext t
      have hAt : p (A t) = f (γ t) := by
        simpa only [Path.map_coe, Function.comp_apply] using congrFun hA t
      have hBt : p (B t) = g (γ t) := by
        simpa only [Path.map_coe, Function.comp_apply] using congrFun hB t
      simp only [Path.map_coe, Function.comp_apply, sub_apply, hmk_sub, hAt, hBt]
    calc
      _ = (B - A) 1 := hcover.monodromy_eq_apply_one hlift hstart
      _ = b - a := by
        rw [sub_apply, ← hA₀, ← hB₀, sub_eq_sub_iff_sub_eq_sub]
        exact hend.symm
  obtain ⟨D, -, hD⟩ := (hcover.existsUnique_continuousMap_lifts_of_range_le hbase hrange).exists
  exact ⟨D, by simpa only [p, ContinuousMap.coe_mk] using hD⟩

variable [ContractibleSpace F] [DiscreteTopology M]

/-- Continuous maps from a path-connected, locally path-connected space into the quotient of a
contractible topological additive commutative group by a discrete subgroup are freely homotopic
exactly when they induce the same map on integral first singular homology. -/
theorem orbitRelQuotient_homotopic_iff_singularHomologyMap_eq
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f g : C(X, AddAction.orbitRel.Quotient M F)) :
    f.Homotopic g ↔
      ContinuousMap.singularHomologyMap ℤ 1 f = ContinuousMap.singularHomologyMap ℤ 1 g := by
  refine ⟨ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1, fun hfg ↦ ?_⟩
  -- Use the integer submodule quotient to access the additive group operations on the maps.
  let f' : C(X, AddAction.orbitRel.Quotient M.toIntSubmodule F) := f
  let g' : C(X, AddAction.orbitRel.Quotient M.toIntSubmodule F) := g
  obtain ⟨D, hD⟩ := M.exists_lift_sub (f := f') (g := g') hfg
  let p : C(F, AddAction.orbitRel.Quotient M.toIntSubmodule F) :=
    ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hproj : p.comp D = g' - f' := by
    apply DFunLike.coe_injective
    simpa only [ContinuousMap.coe_comp, p, ContinuousMap.coe_mk] using hD
  have hzero : p.comp (0 : C(X, F)) = 0 := by
    ext x
    simp only [ContinuousMap.comp_apply, zero_apply, p, ContinuousMap.coe_mk,
      Submodule.orbitRelQuotient_mk_zero]
  have h := (ContinuousMap.Homotopic.refl p).comp
    (ContinuousMap.homotopic_of_contractibleSpace (0 : C(X, F)) D)
  rw [hzero, hproj] at h
  change f'.Homotopic g'
  simpa only [zero_add, sub_add_cancel] using h.add (.refl f')

end AddSubgroup
