/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.Topology.Algebra.Module.ModuleTopology

import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Topology of adelic vector spaces

Let `K` be a number field with adele ring `𝔸` and let `V` be a finite-dimensional `K`-vector
space. This file collects topological facts about `V_𝔸 = 𝔸 ⊗[K] V` with its module topology over
`𝔸`, all obtained coordinatewise from the case `V = K` through a basis of `V`:

* `V_𝔸` is a topological additive group, locally compact, σ-compact and second countable
  (`TauCeti.GlobalNumberFields.isTopologicalAddGroup_adeleTensor`,
  `TauCeti.GlobalNumberFields.locallyCompactSpace_adeleTensor`,
  `TauCeti.GlobalNumberFields.sigmaCompactSpace_adeleTensor`,
  `TauCeti.GlobalNumberFields.secondCountableTopology_adeleTensor`);
* the base change of a bilinear form on `V` is jointly continuous on `V_𝔸`
  (`TauCeti.GlobalNumberFields.continuous_baseChange_adele`);
* `V`, embedded as `v ↦ 1 ⊗ v`, is discrete and cocompact in `V_𝔸`: a compact set meets it in
  finitely many points and a compact set of representatives exists
  (`TauCeti.GlobalNumberFields.finite_preimage_one_tmul_of_isCompact`,
  `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_one_tmul_mem`), from the
  corresponding facts for `K ⊆ 𝔸` (`TauCeti.GlobalNumberFields.finite_setOf_comp_mem_of_isCompact`,
  `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem`). The discreteness
  is proved for any `𝔸`-module that is a base change of `V`
  (`TauCeti.GlobalNumberFields.finite_setOf_apply_mem_of_isCompact`);
* if `V = D` is a `K`-algebra, then `Dˣ` is discrete in the units of its base change to `𝔸`
  (`TauCeti.GlobalNumberFields.discreteTopology_range_unitsMap`).

The topology on `V_𝔸` is any topology with `[IsModuleTopology 𝔸 (𝔸 ⊗[K] V)]`, as in
`TauCeti.GlobalNumberFields.adeleBaseChangeEquiv`.
-/

public section

noncomputable section

open Function Module NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]

omit [FiniteDimensional K V] in
/-- `V_𝔸 = 𝔸 ⊗[K] V` is a topological additive group for its module topology. -/
instance isTopologicalAddGroup_adeleTensor : IsTopologicalAddGroup (𝔸[K] ⊗[K] V) :=
  IsModuleTopology.isTopologicalAddGroup 𝔸[K] _

/-- `V_𝔸 = 𝔸 ⊗[K] V` is locally compact for its module topology. -/
instance locallyCompactSpace_adeleTensor : LocallyCompactSpace (𝔸[K] ⊗[K] V) :=
  TauCeti.ModuleTopology.locallyCompactSpace ((Module.finBasis K V).baseChange 𝔸[K])

/-- `V_𝔸 = 𝔸 ⊗[K] V` is σ-compact for its module topology. -/
instance sigmaCompactSpace_adeleTensor : SigmaCompactSpace (𝔸[K] ⊗[K] V) :=
  TauCeti.ModuleTopology.sigmaCompactSpace ((Module.finBasis K V).baseChange 𝔸[K])

/-- `V_𝔸 = 𝔸 ⊗[K] V` is second countable for its module topology. -/
instance secondCountableTopology_adeleTensor : SecondCountableTopology (𝔸[K] ⊗[K] V) :=
  TauCeti.ModuleTopology.secondCountableTopology ((Module.finBasis K V).baseChange 𝔸[K])

/-- The base change of a bilinear form to `V_𝔸 = 𝔸 ⊗[K] V` is jointly continuous for the module
topology. -/
theorem continuous_baseChange_adele (B : LinearMap.BilinForm K V) :
    Continuous fun p : (𝔸[K] ⊗[K] V) × (𝔸[K] ⊗[K] V) ↦ B.baseChange 𝔸[K] p.1 p.2 :=
  IsModuleTopology.continuous_bilinear_of_finite_left (B.baseChange 𝔸[K])

omit [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)] in
/-- If an `𝔸`-module `M` with its module topology is the base change of a finite-dimensional
`K`-vector space `V`, then a compact subset of `M` contains the image of only finitely many elements
of `V`. -/
theorem finite_setOf_apply_mem_of_isCompact {M : Type*} [AddCommGroup M] [Module 𝔸[K] M]
    [Module K M] [IsScalarTower K 𝔸[K] M] [TopologicalSpace M] [IsModuleTopology 𝔸[K] M]
    {f : V →ₗ[K] M} (hf : IsBaseChange 𝔸[K] f) {s : Set M} (hs : IsCompact s) :
    {v : V | f v ∈ s}.Finite := by
  let b := Module.finBasis K V
  have := IsModuleTopology.toContinuousAdd 𝔸[K] M
  let e := TauCeti.ModuleTopology.equivFunHomeomorph (hf.basis b)
  refine ((finite_setOf_comp_mem_of_isCompact (hs.image e.continuous)).preimage
    b.equivFun.injective.injOn).subset fun v hv ↦ ⟨_, hv, funext fun i ↦ ?_⟩
  simpa [e] using hf.basis_repr_comp_apply b v i

/-- **`V` is discrete in `V_𝔸`**: a compact subset of `V_𝔸 = 𝔸 ⊗[K] V` contains `1 ⊗ w` for only
finitely many `w ∈ V`. -/
theorem finite_preimage_one_tmul_of_isCompact {s : Set (𝔸[K] ⊗[K] V)} (hs : IsCompact s) :
    {w : V | (1 : 𝔸[K]) ⊗ₜ[K] w ∈ s}.Finite :=
  finite_setOf_apply_mem_of_isCompact (TensorProduct.isBaseChange K V 𝔸[K]) hs

/-- **`V` is cocompact in `V_𝔸`**: there is a compact subset `D` of `V_𝔸 = 𝔸 ⊗[K] V` such that every
element of `V_𝔸` is translated into `D` by some `1 ⊗ w` with `w ∈ V`. -/
theorem exists_isCompact_forall_exists_sub_one_tmul_mem :
    ∃ D : Set (𝔸[K] ⊗[K] V), IsCompact D ∧ ∀ y, ∃ w : V, y - (1 : 𝔸[K]) ⊗ₜ[K] w ∈ D := by
  obtain ⟨D, hD, hDK⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem K
  let b := Module.finBasis K V
  let e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  refine ⟨e ⁻¹' Set.univ.pi fun _ ↦ D,
    e.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ hD), fun y ↦ ?_⟩
  choose ξ hξ using fun i ↦ hDK ((b.baseChange 𝔸[K]).equivFun y i)
  refine ⟨b.equivFun.symm ξ, fun i _ ↦ ?_⟩
  simpa [e, Basis.baseChange_repr_one_tmul, Finsupp.single_apply] using hξ i

/-- If `A` is the base change to the adeles of a finite-dimensional `K`-algebra `D`, then the units
of `D` form a discrete subgroup of `Aˣ`. -/
theorem discreteTopology_range_unitsMap {D A : Type*} [Ring D] [Algebra K D] [FiniteDimensional K D]
    [Ring A] [Algebra 𝔸[K] A] [Algebra K A] [IsScalarTower K 𝔸[K] A] [TopologicalSpace A]
    [IsModuleTopology 𝔸[K] A] {f : D →ₐ[K] A} (hf : IsBaseChange 𝔸[K] f.toLinearMap) :
    DiscreteTopology (Units.map (f : D →* A)).range := by
  let b := hf.basis (Module.finBasis K D)
  have : Module.Finite 𝔸[K] A := .of_basis b
  have := IsModuleTopology.isTopologicalRing 𝔸[K] A
  have := ModuleTopology.t2Space b
  have := ModuleTopology.locallyCompactSpace b
  obtain ⟨U, hU, hU1⟩ := exists_compact_mem_nhds (1 : Aˣ)
  exact (Units.map (f : D →* A)).discreteTopology_range_of_finite_preimage hU1
    (((finite_setOf_apply_mem_of_isCompact hf (hU.image Units.continuous_val)).preimage
      Units.val_injective.injOn).subset fun ξ hξ ↦ ⟨_, hξ, rfl⟩)

end TauCeti.GlobalNumberFields
