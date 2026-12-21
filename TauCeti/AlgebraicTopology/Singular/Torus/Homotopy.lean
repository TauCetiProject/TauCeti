/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
import TauCeti.Topology.Algebra.GroupAction.Quotient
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
    (e : AddAction.orbitRel.Quotient M F ≃ₜ F ⧸ M) {f g : C(X, F ⧸ M)}
    (h : ContinuousMap.singularHomologyMap ℤ 1 f = ContinuousMap.singularHomologyMap ℤ 1 g)
    {x : X} (γ : Path x x) (A B : C(I, F))
    (hA : ∀ t, e (Quotient.mk (AddAction.orbitRel M F) (A t)) = γ.map f.continuous t)
    (hB : ∀ t, e (Quotient.mk (AddAction.orbitRel M F) (B t)) = γ.map g.continuous t) :
    A 1 - A 0 = B 1 - B 0 := by
  rw [← M.firstHomologyEquivOfHomeomorph_loopClass e _ A hA,
    ← M.firstHomologyEquivOfHomeomorph_loopClass e _ B hB,
    ← ContinuousMap.singularHomologyMap_loopClass,
    ← ContinuousMap.singularHomologyMap_loopClass, h]

/-- The difference of maps from a path-connected, locally path-connected source that induce the
same first homology map lifts to the cover. -/
private theorem exists_lift_sub [SimplyConnectedSpace F] [DiscreteTopology M]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : F →ₜ+ F ⧸ M) (hp : IsAddQuotientCoveringMap p M)
    (e : AddAction.orbitRel.Quotient M F ≃ₜ F ⧸ M)
    (he : ∀ v, e (Quotient.mk (AddAction.orbitRel M F) v) = p v) {f g : C(X, F ⧸ M)}
    (h : ContinuousMap.singularHomologyMap ℤ 1 f = ContinuousMap.singularHomologyMap ℤ 1 g) :
    ∃ D : C(X, F), p.toContinuousMap.comp D = g - f := by
  have hcover := hp.isCoveringMap
  let x : X := Classical.choice inferInstance
  obtain ⟨a, ha⟩ := hp.surjective (f x)
  obtain ⟨b, hb⟩ := hp.surjective (g x)
  have hbase : p (b - a) = (g - f) x := by
    rw [map_sub, ha, hb, sub_apply]
  let z : p ⁻¹' {(g - f) x} := ⟨b - a, hbase⟩
  have hrange : (FundamentalGroup.map (g - f) x).range ≤
      (FundamentalGroup.mapOfEq p.toContinuousMap hbase).range := by
    rintro _ ⟨u, rfl⟩
    let γ : Path x x := Quotient.out u.toPath
    have hu : FundamentalGroup.fromPath (.mk γ) = u := FundamentalGroup.fromPath_mk_out u
    rw [← hu, TauCeti.FundamentalGroup.map_fromPath]
    apply (hcover.monodromy_eq_self_iff_mem_range z _).1
    apply Subtype.ext
    rw [FundamentalGroup.toPath_fromPath]
    obtain ⟨A, hA, hA₀⟩ := hcover.exists_path_lifts
      (γ.map f.continuous).toContinuousMap a (by rw [Path.coe_toContinuousMap, Path.source, ha])
    obtain ⟨B, hB, hB₀⟩ := hcover.exists_path_lifts
      (γ.map g.continuous).toContinuousMap b (by rw [Path.coe_toContinuousMap, Path.source, hb])
    have hAt (t : I) : p (A t) = (γ.map f.continuous) t := by
      simpa only [Path.coe_toContinuousMap, Function.comp_apply] using congrFun hA t
    have hBt (t : I) : p (B t) = (γ.map g.continuous) t := by
      simpa only [Path.coe_toContinuousMap, Function.comp_apply] using congrFun hB t
    -- The difference of the lifts is a closed lift of the image under the difference map.
    have hend := M.loop_displacement_eq e h γ A B
      (fun t ↦ (he _).trans (hAt t)) (fun t ↦ (he _).trans (hBt t))
    have hstart : (B - A) 0 = b - a := by rw [sub_apply, hA₀, hB₀]
    have hlift : ⇑p ∘ ⇑(B - A) = ⇑(γ.map (g - f).continuous) := by
      funext t
      simp only [Path.map_coe, Function.comp_apply, sub_apply, map_sub, hAt, hBt]
    calc
      _ = (B - A) 1 := hcover.monodromy_eq_apply_one hlift hstart
      _ = b - a := by
        rw [sub_apply, ← hA₀, ← hB₀, sub_eq_sub_iff_sub_eq_sub]
        exact hend.symm
  obtain ⟨D, -, hD⟩ := (hcover.existsUnique_continuousMap_lifts_of_range_le hbase hrange).exists
  exact ⟨D, DFunLike.coe_injective (by
    simpa only [ContinuousMap.coe_comp, ContinuousAddMonoidHom.coe_toContinuousMap] using hD)⟩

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
  let p := QuotientTopAddGroup.mk M
  have hp : IsAddQuotientCoveringMap p M := by
    have hcoe : (p : F → F ⧸ M) = QuotientAddGroup.mk :=
      (congrArg (fun q : F →+ F ⧸ M ↦ (q : F → F ⧸ M))
        (QuotientTopAddGroup.coe_mk M)).trans (QuotientAddGroup.coe_mk' M)
    rw [hcoe]
    exact M.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete
  -- The quotient group projection has the additive orbits as its fibres.
  let e := hp.toIsQuotientMap.addOrbitRelQuotientHomeomorph fun _ _ ↦ hp.apply_eq_iff_mem_orbit
  have he (v : F) : e (Quotient.mk (AddAction.orbitRel M F) v) = p v :=
    hp.toIsQuotientMap.addOrbitRelQuotientHomeomorph_mk _ v
  let f' := e.toContinuousMap.comp f
  let g' := e.toContinuousMap.comp g
  have hfg' : ContinuousMap.singularHomologyMap ℤ 1 f' =
      ContinuousMap.singularHomologyMap ℤ 1 g' := by
    simp only [f', g', ContinuousMap.singularHomologyMap_comp', hfg]
  obtain ⟨D, hD⟩ := M.exists_lift_sub p hp e he hfg'
  have hzero : p.toContinuousMap.comp (0 : C(X, F)) = 0 := by
    ext x
    simp only [ContinuousMap.comp_apply, ContinuousAddMonoidHom.coe_toContinuousMap, zero_apply,
      map_zero]
  have h := (ContinuousMap.Homotopic.refl p.toContinuousMap).comp
    (ContinuousMap.homotopic_of_contractibleSpace (0 : C(X, F)) D)
  rw [hzero, hD] at h
  have h' : f'.Homotopic g' := by
    simpa only [zero_add, sub_add_cancel] using h.add (.refl f')
  simpa only [f', g', ← ContinuousMap.comp_assoc, Homeomorph.symm_comp_toContinuousMap,
    ContinuousMap.id_comp] using (ContinuousMap.Homotopic.refl e.symm.toContinuousMap).comp h'

end AddSubgroup
