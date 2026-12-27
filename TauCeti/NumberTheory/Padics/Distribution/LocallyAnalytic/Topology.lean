/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic
public import TauCeti.Topology.Algebra.Nonarchimedean.FinalTopology

import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Topology.MetricSpace.Ultra.ContinuousMaps

/-!
# The inductive limit topology on locally analytic functions

The space `TauCeti.LocallyAnalytic p S E` of locally analytic functions on `ℤ_p` is the union of
its analytic stages `LA_h(E)`, the Banach spaces of coefficient vectors of functions analytic on
the discs `a + pʰℤ_p`. This file gives it the inductive limit topology of the stages: the finest
nonarchimedean group topology making every stage map `ofStage S h : LA_h(E) → LA(ℤ_p, E)`
continuous (`TauCeti.finalNonarchimedeanTopology`). Its open subgroups are those whose preimage in
every stage is open (`TauCeti.LocallyAnalytic.isOpen_addSubgroup_iff`), and they form a basis of
neighbourhoods of zero (`TauCeti.LocallyAnalytic.hasBasis_nhds_zero`). The stages are ultrametric
Banach spaces, whose balls around zero are `ℤ_p`-submodules, so for `ℤ_p`-valued scalars these open
subgroups can be shrunk to open lattices (`TauCeti.LocallyAnalytic.isLinearTopology`): this is the
locally convex inductive limit topology of the stages.

An additive map out of `LA(ℤ_p, E)` into a nonarchimedean topological group, such as an
ultrametric normed group, is continuous exactly when it is continuous on every stage
(`TauCeti.LocallyAnalytic.continuous_iff`); in particular a compatible family of continuous linear
maps on the stages glues to a continuous linear map (`TauCeti.LocallyAnalytic.continuous_lift`).
Evaluation into the continuous functions with the supremum norm is continuous
(`TauCeti.LocallyAnalytic.continuous_eval`), so the topology is Hausdorff when multiplication by
`p` on `E` is injective (`TauCeti.LocallyAnalytic.t2Space`). Constant scalar multiplication by `S`
is continuous, and for coefficients with a bounded action of a normed ring `R`, such as `ℤ_p` or a
normed field, scalar multiplication by `R` on the locally analytic functions is jointly continuous.

## Main results

* `TauCeti.LocallyAnalytic.continuous_ofStage`: every stage map is continuous.
* `TauCeti.LocallyAnalytic.isOpen_addSubgroup_iff`, `TauCeti.LocallyAnalytic.isOpen_submodule_iff`,
  `TauCeti.LocallyAnalytic.hasBasis_nhds_zero`: the open subgroups and submodules.
* `TauCeti.LocallyAnalytic.isLinearTopology`: for scalars of norm at most one, such as `ℤ_p`, the
  topology is linear.
* `TauCeti.LocallyAnalytic.continuous_iff`, `TauCeti.LocallyAnalytic.continuous_lift`: the
  universal property.
* `TauCeti.LocallyAnalytic.continuous_eval`, `TauCeti.LocallyAnalytic.t2Space`: evaluation is
  continuous, and the topology is Hausdorff for `p`-torsion-free coefficients.

## References

* P. Schneider and J. Teitelbaum, *p-adic Fourier theory*, Documenta Math. 6 (2001), 447–481, §1.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4.
-/

public section

open Topology

namespace TauCeti.LocallyAnalytic

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E]
  [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- The inductive limit topology on locally analytic functions: the finest nonarchimedean group
topology making every analytic stage map continuous. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (LocallyAnalytic p S E) :=
  finalNonarchimedeanTopology fun h ↦ (ofStage (p := p) (E := E) S h).toAddMonoidHom

instance : NonarchimedeanAddGroup (LocallyAnalytic p S E) :=
  inferInstanceAs (@NonarchimedeanAddGroup _ _ (finalNonarchimedeanTopology _))

instance : ContinuousConstSMul S (LocallyAnalytic p S E) :=
  FinalNonarchimedeanTopology.continuousConstSMul _ fun h ↦ (ofStage S h).map_smul

/-- The topology of the locally analytic functions is the final nonarchimedean topology of the
analytic stage maps. -/
theorem instTopologicalSpace_def :
    instTopologicalSpace (p := p) (E := E) S =
      finalNonarchimedeanTopology fun h ↦ (ofStage (p := p) (E := E) S h).toAddMonoidHom :=
  rfl

/-- For coefficients with a bounded action of a normed ring `R`, scalar multiplication by `R` on
the locally analytic functions is jointly continuous. -/
instance {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E] [SMulCommClass ℤ_[p] R E] :
    ContinuousSMul R (LocallyAnalytic p R E) :=
  FinalNonarchimedeanTopology.continuousSMul (fun h ↦ ofStage (p := p) (E := E) R h) <|
    eq_top_iff.2 fun f _ ↦ by
      obtain ⟨h, c, rfl⟩ := exists_ofStage R f
      exact Submodule.mem_iSup_of_mem h ⟨c, rfl⟩

/-- An additive subgroup of the locally analytic functions is open exactly when its preimage in
every analytic stage is open. -/
theorem isOpen_addSubgroup_iff (U : AddSubgroup (LocallyAnalytic p S E)) :
    IsOpen (U : Set (LocallyAnalytic p S E)) ↔ ∀ h, IsOpen (ofStage (p := p) (E := E) S h ⁻¹' U) :=
  FinalNonarchimedeanTopology.isOpen_addSubgroup_iff _ U

/-- For scalars in a ring `R`, an `R`-submodule of the locally analytic functions, such as a
lattice, is open exactly when its preimage in every analytic stage is open. -/
theorem isOpen_submodule_iff {R : Type*} [Ring R] [Module R E] [ContinuousConstSMul R E]
    [SMulCommClass ℤ_[p] R E] (U : Submodule R (LocallyAnalytic p R E)) :
    IsOpen (U : Set (LocallyAnalytic p R E)) ↔ ∀ h, IsOpen (ofStage (p := p) (E := E) R h ⁻¹' U) :=
  isOpen_addSubgroup_iff R U.toAddSubgroup

/-- The additive subgroups of the locally analytic functions whose preimages in all the analytic
stages are open form a basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : LocallyAnalytic p S E)).HasBasis
      (fun U : AddSubgroup (LocallyAnalytic p S E) ↦
        ∀ h, IsOpen (ofStage (p := p) (E := E) S h ⁻¹' U)) (fun U ↦ (U : Set _)) :=
  FinalNonarchimedeanTopology.hasBasis_nhds_zero _

/-- For coefficients with a bounded action of a normed ring `R` all of whose elements have norm at
most one, such as `ℤ_p`, the topology of the locally analytic functions is linear over `R`: the
open subgroups can be shrunk to open `R`-submodules. -/
theorem isLinearTopology {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    [SMulCommClass ℤ_[p] R E] (hR : ∀ a : R, ‖a‖ ≤ 1) :
    IsLinearTopology R (LocallyAnalytic p R E) :=
  have := fun h ↦ isLinearTopology_of_norm_le_one (M := AnalyticStage p h E) hR
  FinalNonarchimedeanTopology.isLinearTopology fun h ↦ ofStage (p := p) (E := E) R h

/-- The open `ℤ_p`-lattices form a basis of neighbourhoods of zero in `LA(ℤ_p, E)`. -/
instance : IsLinearTopology ℤ_[p] (LocallyAnalytic p ℤ_[p] E) :=
  isLinearTopology PadicInt.norm_le_one

/-- Every analytic stage maps continuously into the locally analytic functions. -/
@[fun_prop]
theorem continuous_ofStage (h : ℕ) : Continuous (ofStage (p := p) (E := E) S h) :=
  FinalNonarchimedeanTopology.continuous (fun k ↦ (ofStage (p := p) (E := E) S k).toAddMonoidHom) h

/-- **The universal property of the inductive limit topology.** An additive map from the locally
analytic functions into a nonarchimedean topological group is continuous exactly when it is
continuous on every analytic stage. -/
theorem continuous_iff {X : Type*} [AddGroup X] [TopologicalSpace X] [NonarchimedeanAddGroup X]
    {F : Type*} [FunLike F (LocallyAnalytic p S E) X]
    [AddMonoidHomClass F (LocallyAnalytic p S E) X]
    (T : F) : Continuous T ↔ ∀ h, Continuous fun c : AnalyticStage p h E ↦ T (ofStage S h c) :=
  FinalNonarchimedeanTopology.continuous_iff _ T

/-- A compatible family of continuous linear maps on the analytic stages, with values in a
nonarchimedean topological module, induces a continuous linear map on the locally analytic
functions. -/
theorem continuous_lift {X : Type*} [AddCommGroup X] [Module S X] [TopologicalSpace X]
    [NonarchimedeanAddGroup X] (g : ∀ h, AnalyticStage p h E →ₗ[S] X)
    (hg : ∀ h k (hhk : h ≤ k) c, g k (AnalyticStage.transitionLE S hhk c) = g h c)
    (hgc : ∀ h, Continuous (g h)) :
    Continuous (Module.DirectLimit.lift S ℕ (fun k ↦ AnalyticStage p k E)
      (fun _ _ hhk ↦ (AnalyticStage.transitionLE S hhk).toLinearMap) g hg) :=
  (continuous_iff S _).2 fun h ↦ by simpa only [lift_ofStage] using hgc h

/-- Evaluation of locally analytic functions is continuous for the supremum norm. -/
@[fun_prop]
theorem continuous_eval : Continuous (eval (p := p) (E := E) S) :=
  (continuous_iff S _).2 fun h ↦ by
    simpa only [eval_ofStage] using (AnalyticStage.eval S).continuous

/-- With `p`-torsion-free coefficients, the inductive limit topology is Hausdorff, since evaluation
is continuous and injective. -/
theorem t2Space (hpE : IsSMulRegular E (p : ℤ_[p])) : T2Space (LocallyAnalytic p S E) :=
  .of_injective_continuous (eval_injective S hpE) (continuous_eval S)

end TauCeti.LocallyAnalytic
