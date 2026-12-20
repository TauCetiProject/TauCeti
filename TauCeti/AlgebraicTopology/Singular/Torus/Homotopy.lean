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

/-!
# Homotopy of maps into additive quotients

Two maps into a lattice quotient are freely homotopic when their induced maps on integral first
homology agree. The lifting criterion applies to the difference of the maps because the lifted
images of every loop have equal displacements. A contraction of the lifted difference yields the
homotopy.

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

variable [IsTopologicalAddGroup F] [ContractibleSpace F] [DiscreteTopology M]

/-- Equal first homology maps give equal displacements for lifts of any mapped source loop. -/
private theorem loop_displacement_eq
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

/-- The difference of maps inducing the same first homology map lifts to the cover. -/
private theorem exists_lift_sub [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {f g : C(X, AddAction.orbitRel.Quotient M F)}
    (h : ContinuousMap.singularHomologyMap ℤ 1 f = ContinuousMap.singularHomologyMap ℤ 1 g) :
    ∃ D : C(X, F), ∀ x,
      (D x : F ⧸ M) = M.toIntSubmodule.orbitRelQuotientContinuousAddEquiv.toHomeomorph (g x) -
        M.toIntSubmodule.orbitRelQuotientContinuousAddEquiv.toHomeomorph (f x) := by
  let e : AddAction.orbitRel.Quotient M F ≃ₜ F ⧸ M :=
    M.toIntSubmodule.orbitRelQuotientContinuousAddEquiv.toHomeomorph
  let p : C(F, AddAction.orbitRel.Quotient M F) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hp : IsAddQuotientCoveringMap p M := M.isAddQuotientCoveringMap_quotientMk
  let q : C(F, F ⧸ M) := ⟨QuotientAddGroup.mk, QuotientAddGroup.continuous_mk⟩
  have he (y : F) : e (p y) = (y : F ⧸ M) := by
    change M.toIntSubmodule.orbitRelQuotientContinuousAddEquiv.toHomeomorph
      (Quotient.mk (AddAction.orbitRel M.toIntSubmodule F) y) =
        (QuotientAddGroup.mk y : F ⧸ M.toIntSubmodule)
    rw [ContinuousAddEquiv.toHomeomorph_eq_ofClass,
      Homeomorph.coe_ofClass, M.toIntSubmodule.orbitRelQuotientContinuousAddEquiv_mk,
      Submodule.Quotient.quotientAddGroupMk_eq_mk]
  have hq : IsCoveringMap q := by
    simpa only [q, ContinuousMap.coe_mk] using
      (M.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap
  let d : C(X, F ⧸ M) := ⟨fun x ↦ e (g x) - e (f x), by fun_prop⟩
  let x : X := Classical.choice inferInstance
  obtain ⟨a, ha⟩ := hp.surjective (f x)
  obtain ⟨b, hb⟩ := hp.surjective (g x)
  have hbase : q (b - a) = d x := by
    change (↑(b - a) : F ⧸ M) = e (g x) - e (f x)
    rw [← ha, ← hb, he, he, QuotientAddGroup.mk_sub]
  have hrange : (FundamentalGroup.map d x).range ≤ (FundamentalGroup.mapOfEq q hbase).range := by
    rintro _ ⟨u, rfl⟩
    let γ : Path x x := Quotient.out u.toPath
    rw [← FundamentalGroup.fromPath_mk_out (g := u), TauCeti.FundamentalGroup.map_fromPath]
    obtain ⟨A, hA, hA₀⟩ := hp.isCoveringMap.exists_path_lifts
      (γ.map f.continuous).toContinuousMap a (by simpa using ha.symm)
    obtain ⟨B, hB, hB₀⟩ := hp.isCoveringMap.exists_path_lifts
      (γ.map g.continuous).toContinuousMap b (by simpa using hb.symm)
    -- The difference of the lifts is a closed lift of the image under the difference map.
    have hend := M.loop_displacement_eq h γ A B hA hB
    let Γ : Path (b - a) (b - a) := ⟨⟨fun t ↦ B t - A t, by fun_prop⟩,
      by change B 0 - A 0 = b - a; rw [hA₀, hB₀],
      by change B 1 - A 1 = b - a
         rw [← hA₀, ← hB₀, sub_eq_sub_iff_sub_eq_sub]
         exact hend.symm⟩
    refine ⟨FundamentalGroup.fromPath (.mk Γ), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.asHom_fromPath,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 2
    ext t
    change (↑(B t - A t) : F ⧸ M) = e (g (γ t)) - e (f (γ t))
    have hAt : p (A t) = f (γ t) := congrFun hA t
    have hBt : p (B t) = g (γ t) := congrFun hB t
    rw [QuotientAddGroup.mk_sub, ← he, ← he, hAt, hBt]
  obtain ⟨D, -, hD⟩ := (hq.existsUnique_continuousMap_lifts_of_range_le hbase hrange).exists
  exact ⟨D, congrFun hD⟩

/-- Continuous maps from a path-connected, locally path-connected space into the quotient of a
contractible topological additive commutative group by a discrete subgroup are freely homotopic
exactly when they induce the same map on integral first singular homology. -/
theorem orbitRelQuotient_homotopic_iff_singularHomologyMap_eq
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f g : C(X, AddAction.orbitRel.Quotient M F)) :
    f.Homotopic g ↔
      ContinuousMap.singularHomologyMap ℤ 1 f = ContinuousMap.singularHomologyMap ℤ 1 g := by
  refine ⟨ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1, fun hfg ↦ ?_⟩
  obtain ⟨D, hD⟩ := M.exists_lift_sub hfg
  obtain ⟨H⟩ := ContinuousMap.homotopic_of_contractibleSpace (ContinuousMap.const _ (0 : F)) D
  let e : AddAction.orbitRel.Quotient M F ≃ₜ F ⧸ M :=
    M.toIntSubmodule.orbitRelQuotientContinuousAddEquiv.toHomeomorph
  change ∀ x, (D x : F ⧸ M) = e (g x) - e (f x) at hD
  refine ⟨⟨⟨fun z ↦ e.symm ((H z : F ⧸ M) + e (f z.2)), by fun_prop⟩, ?_, ?_⟩⟩
  · intro x
    change e.symm ((H (0, x) : F ⧸ M) + e (f x)) = f x
    rw [H.apply_zero, ContinuousMap.const_apply, QuotientAddGroup.mk_zero, zero_add,
      Homeomorph.symm_apply_apply]
  · intro x
    change e.symm ((H (1, x) : F ⧸ M) + e (f x)) = g x
    rw [H.apply_one, hD, sub_add_cancel, Homeomorph.symm_apply_apply]

end AddSubgroup
