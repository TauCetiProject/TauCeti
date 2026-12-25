/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.LocallyAnalytic
public import TauCeti.Topology.Algebra.Nonarchimedean.FinalTopology

import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Topology.MetricSpace.Ultra.ContinuousMaps

/-!
# The inductive limit topology on locally analytic functions on `ℤ_pⁿ`

The space `TauCeti.MvLocallyAnalytic p ι S E` of locally analytic functions on `ℤ_pᶥ` is the union
of its analytic stages `LA_h(ℤ_pᶥ, E)`, the Banach spaces of coefficient vectors of functions
analytic on the polydiscs `a + pʰℤ_pᶥ`. This file gives it the inductive limit topology of the
stages: the finest nonarchimedean group topology making every stage map
`ofStage S h : LA_h(ℤ_pᶥ, E) → LA(ℤ_pᶥ, E)` continuous (`TauCeti.finalNonarchimedeanTopology`).
Its open subgroups are those whose preimage in every stage is open
(`TauCeti.MvLocallyAnalytic.isOpen_addSubgroup_iff`), and they form a basis of neighbourhoods of
zero (`TauCeti.MvLocallyAnalytic.hasBasis_nhds_zero`). The stages are ultrametric Banach spaces,
whose balls around zero are `ℤ_p`-submodules, so for `ℤ_p`-valued scalars these open subgroups can
be shrunk to open lattices (`TauCeti.MvLocallyAnalytic.isLinearTopology`): this is the locally
convex inductive limit topology of the stages.

An additive map out of `LA(ℤ_pᶥ, E)` into a nonarchimedean topological group, such as an
ultrametric normed group, is continuous exactly when it is continuous on every stage
(`TauCeti.MvLocallyAnalytic.continuous_iff`); in particular a compatible family of continuous
linear maps on the stages glues to a continuous linear map
(`TauCeti.MvLocallyAnalytic.continuous_lift`). Evaluation into the continuous functions with the
supremum norm is continuous (`TauCeti.MvLocallyAnalytic.continuous_eval`), so the topology is
Hausdorff when multiplication by `p` on `E` is injective (`TauCeti.MvLocallyAnalytic.t2Space`).
Constant scalar multiplication by `S` is continuous, and for coefficients with a bounded action of
a normed ring `R`, such as `ℤ_p` or a normed field, scalar multiplication by `R` on the locally
analytic functions is jointly continuous.

For one variable this is the topology of `TauCeti.LocallyAnalytic`.

## Main results

* `TauCeti.MvLocallyAnalytic.continuous_ofStage`: every stage map is continuous.
* `TauCeti.MvLocallyAnalytic.isOpen_addSubgroup_iff`,
  `TauCeti.MvLocallyAnalytic.isOpen_submodule_iff`, `TauCeti.MvLocallyAnalytic.hasBasis_nhds_zero`:
  the open subgroups and submodules.
* `TauCeti.MvLocallyAnalytic.isLinearTopology`: for scalars of norm at most one, such as `ℤ_p`,
  the topology is linear.
* `TauCeti.MvLocallyAnalytic.continuous_iff`, `TauCeti.MvLocallyAnalytic.continuous_lift`: the
  universal property.
* `TauCeti.MvLocallyAnalytic.continuous_eval`, `TauCeti.MvLocallyAnalytic.t2Space`: evaluation is
  continuous, and the topology is Hausdorff for `p`-torsion-free coefficients.

## References

* G. Dospinescu, V. Paškūnas, B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7.
* P. Schneider and J. Teitelbaum, *Locally analytic distributions and p-adic representation
  theory, with applications to GL₂*, J. Amer. Math. Soc. 15 (2002), 443–468, §2.
-/

public section

open Topology

namespace TauCeti.MvLocallyAnalytic

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
  [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- The inductive limit topology on locally analytic functions on `ℤ_pᶥ`: the finest
nonarchimedean group topology making every analytic stage map continuous. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (MvLocallyAnalytic p ι S E) :=
  finalNonarchimedeanTopology fun h ↦ (ofStage (p := p) (ι := ι) (E := E) S h).toAddMonoidHom

instance : NonarchimedeanAddGroup (MvLocallyAnalytic p ι S E) :=
  inferInstanceAs (@NonarchimedeanAddGroup _ _ (finalNonarchimedeanTopology _))

instance : ContinuousConstSMul S (MvLocallyAnalytic p ι S E) :=
  FinalNonarchimedeanTopology.continuousConstSMul _ fun h ↦ (ofStage S h).map_smul

/-- The topology of the locally analytic functions on `ℤ_pᶥ` is the final nonarchimedean topology
of the analytic stage maps. -/
theorem instTopologicalSpace_def :
    instTopologicalSpace (p := p) (ι := ι) (E := E) S =
      finalNonarchimedeanTopology fun h ↦ (ofStage (p := p) (ι := ι) (E := E) S h).toAddMonoidHom :=
  rfl

/-- For coefficients with a bounded action of a normed ring `R`, scalar multiplication by `R` on
the locally analytic functions on `ℤ_pᶥ` is jointly continuous. -/
instance {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E] [SMulCommClass ℤ_[p] R E] :
    ContinuousSMul R (MvLocallyAnalytic p ι R E) :=
  FinalNonarchimedeanTopology.continuousSMul (fun h ↦ ofStage (p := p) (ι := ι) (E := E) R h) <|
    eq_top_iff.2 fun f _ ↦ by
      obtain ⟨h, c, rfl⟩ := exists_ofStage R f
      exact Submodule.mem_iSup_of_mem h ⟨c, rfl⟩

/-- An additive subgroup of the locally analytic functions on `ℤ_pᶥ` is open exactly when its
preimage in every analytic stage is open. -/
theorem isOpen_addSubgroup_iff (U : AddSubgroup (MvLocallyAnalytic p ι S E)) :
    IsOpen (U : Set (MvLocallyAnalytic p ι S E)) ↔
      ∀ h, IsOpen (ofStage (p := p) (ι := ι) (E := E) S h ⁻¹' U) :=
  FinalNonarchimedeanTopology.isOpen_addSubgroup_iff _ U

/-- For scalars in a ring `R`, an `R`-submodule of the locally analytic functions on `ℤ_pᶥ`, such
as a lattice, is open exactly when its preimage in every analytic stage is open. -/
theorem isOpen_submodule_iff {R : Type*} [Ring R] [Module R E] [ContinuousConstSMul R E]
    [SMulCommClass ℤ_[p] R E] (U : Submodule R (MvLocallyAnalytic p ι R E)) :
    IsOpen (U : Set (MvLocallyAnalytic p ι R E)) ↔
      ∀ h, IsOpen (ofStage (p := p) (ι := ι) (E := E) R h ⁻¹' U) :=
  isOpen_addSubgroup_iff R U.toAddSubgroup

/-- The additive subgroups of the locally analytic functions on `ℤ_pᶥ` whose preimages in all the
analytic stages are open form a basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : MvLocallyAnalytic p ι S E)).HasBasis
      (fun U : AddSubgroup (MvLocallyAnalytic p ι S E) ↦
        ∀ h, IsOpen (ofStage (p := p) (ι := ι) (E := E) S h ⁻¹' U)) (fun U ↦ (U : Set _)) :=
  FinalNonarchimedeanTopology.hasBasis_nhds_zero _

/-- For coefficients with a bounded action of a normed ring `R` all of whose elements have norm at
most one, such as `ℤ_p`, the topology of the locally analytic functions on `ℤ_pᶥ` is linear over
`R`: the open subgroups can be shrunk to open `R`-submodules. -/
theorem isLinearTopology {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    [SMulCommClass ℤ_[p] R E] (hR : ∀ a : R, ‖a‖ ≤ 1) :
    IsLinearTopology R (MvLocallyAnalytic p ι R E) :=
  have := fun h ↦ isLinearTopology_of_norm_le_one (M := MvAnalyticStage p ι h E) hR
  FinalNonarchimedeanTopology.isLinearTopology fun h ↦ ofStage (p := p) (ι := ι) (E := E) R h

/-- The open `ℤ_p`-lattices form a basis of neighbourhoods of zero in `LA(ℤ_pᶥ, E)`. -/
instance : IsLinearTopology ℤ_[p] (MvLocallyAnalytic p ι ℤ_[p] E) :=
  isLinearTopology PadicInt.norm_le_one

/-- Every analytic stage maps continuously into the locally analytic functions on `ℤ_pᶥ`. -/
@[fun_prop]
theorem continuous_ofStage (h : ℕ) : Continuous (ofStage (p := p) (ι := ι) (E := E) S h) :=
  FinalNonarchimedeanTopology.continuous
    (fun k ↦ (ofStage (p := p) (ι := ι) (E := E) S k).toAddMonoidHom) h

/-- **The universal property of the inductive limit topology.** An additive map from the locally
analytic functions on `ℤ_pᶥ` into a nonarchimedean topological group is continuous exactly when it
is continuous on every analytic stage. -/
theorem continuous_iff {X : Type*} [AddGroup X] [TopologicalSpace X] [NonarchimedeanAddGroup X]
    {F : Type*} [FunLike F (MvLocallyAnalytic p ι S E) X]
    [AddMonoidHomClass F (MvLocallyAnalytic p ι S E) X] (T : F) :
    Continuous T ↔ ∀ h, Continuous fun c : MvAnalyticStage p ι h E ↦ T (ofStage S h c) :=
  FinalNonarchimedeanTopology.continuous_iff _ T

/-- A compatible family of continuous linear maps on the analytic stages of `ℤ_pᶥ`, with values in
a nonarchimedean topological module, induces a continuous linear map on the locally analytic
functions. -/
theorem continuous_lift {X : Type*} [AddCommGroup X] [Module S X] [TopologicalSpace X]
    [NonarchimedeanAddGroup X] (g : ∀ h, MvAnalyticStage p ι h E →ₗ[S] X)
    (hg : ∀ h k (hhk : h ≤ k) c, g k (MvAnalyticStage.transitionLE S hhk c) = g h c)
    (hgc : ∀ h, Continuous (g h)) :
    Continuous (Module.DirectLimit.lift S ℕ (fun k ↦ MvAnalyticStage p ι k E)
      (fun _ _ hhk ↦ (MvAnalyticStage.transitionLE S hhk).toLinearMap) g hg) :=
  (continuous_iff S _).2 fun h ↦ by simpa only [lift_ofStage] using hgc h

/-- Evaluation of locally analytic functions on `ℤ_pᶥ` is continuous for the supremum norm. -/
@[fun_prop]
theorem continuous_eval : Continuous (eval (p := p) (ι := ι) (E := E) S) :=
  (continuous_iff S _).2 fun h ↦ by
    simpa only [eval_ofStage] using (MvAnalyticStage.eval S).continuous

/-- With `p`-torsion-free coefficients, the inductive limit topology on `LA(ℤ_pᶥ, E)` is
Hausdorff, since evaluation is continuous and injective. -/
theorem t2Space (hpE : IsSMulRegular E (p : ℤ_[p])) : T2Space (MvLocallyAnalytic p ι S E) :=
  .of_injective_continuous (eval_injective S hpE) (continuous_eval S)

end TauCeti.MvLocallyAnalytic
