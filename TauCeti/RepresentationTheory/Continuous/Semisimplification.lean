/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Hom
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The semisimplification of a continuous representation

Let `ρ` be a continuous representation of a topological monoid `Γ` on a finite-dimensional
topological vector space `V` over a field `k`. The semisimplification `V^ss` of the underlying
representation (`Representation.semisimplification`) is the product `∏ᵢ Vᵢ₊₁/Vᵢ` of the factors
of a composition series of `V` by `Γ`-stable subspaces. Giving each `Vᵢ₊₁` the subspace topology,
each factor the quotient topology and the product the product topology makes `V^ss` a continuous
representation (`TauCeti.ContinuousRep.semisimplification`): each factor is a subquotient of `V`,
on which the action stays jointly continuous.

When `V` carries its module topology, so does `V^ss`
(`TauCeti.instIsModuleTopologySemisimplification`): over a field every subspace is a retract,
hence carries the module topology (`IsModuleTopology.instSubmodule`), and quotients and
finite products preserve it. Then equivalences of the underlying representations are
automatically continuous, and the statements about `V^ss` transfer to continuous representations:
`V^ss ≅ V` exactly when `V` is semisimple, `(V^ss)^ss ≅ V^ss`, `V^ss ≅ W^ss ⊕ (V/W)^ss` for an
invariant subspace `W`, and `V^ss` has the determinants of `V`. Brauer–Nesbitt for
semisimplifications of continuous representations is in
`TauCeti.RepresentationTheory.Continuous.BrauerNesbitt`.

## Main definitions

* `TauCeti.instTopologicalSpaceSemisimplification`: the topology on `V^ss` (subspace topologies,
  quotient topologies, product topology).
* `TauCeti.ContinuousRep.semisimplification ρ`: the continuous representation on `V^ss`.

## Main results

* `TauCeti.instIsModuleTopologySemisimplification`: `V^ss` carries the module topology when `V`
  does.
* `TauCeti.instIsTopologicalAddGroupSemisimplification`: `V^ss` is a topological additive group
  when `V` is.
* `TauCeti.ContinuousRep.charpoly_semisimplification_apply`: `V^ss` and `V` have the same
  characteristic polynomials.
* `TauCeti.ContinuousRep.trace_semisimplification_apply`: `V^ss` and `V` have the same traces,
  using `Representation.trace_semisimplification_apply`. Equality of their underlying characters
  follows by simp using `TauCeti.ContinuousRep.toRepresentation_semisimplification` and
  `Representation.char_semisimplification`.
* `TauCeti.ContinuousRep.nonempty_iso_semisimplification_iff`: `V^ss ≅ V` exactly when the
  underlying representation is semisimple.
* `TauCeti.ContinuousRep.nonempty_iso_semisimplification_semisimplification`: `(V^ss)^ss ≅ V^ss`.
* `TauCeti.ContinuousRep.det_semisimplification_apply`: `V^ss` and `V` have the same
  determinants.
* `TauCeti.ContinuousRep.nonempty_iso_semisimplification_of_isIrreducible`: an irreducible `V`
  has `V^ss ≅ V`.
* `TauCeti.ContinuousRep.nonempty_iso_semisimplification_of_iso`: isomorphic representations have
  isomorphic semisimplifications.
* `TauCeti.ContinuousRep.nonempty_iso_semisimplification_prod_of_exact`,
  `TauCeti.ContinuousRep.nonempty_iso_semisimplification_prod_quotient`: `V^ss ≅ U^ss ⊕ X^ss` for
  a short exact sequence `0 → U → V → X → 0`, in particular `V^ss ≅ W^ss ⊕ (V/W)^ss`.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

variable {Γ k V : Type*} [Monoid Γ] [TopologicalSpace Γ] [Field k]
  [AddCommGroup V] [Module k V] [TopologicalSpace V]

namespace ContinuousRep

/-- The action of `Γ` on a subquotient `W / N` of `ρ.asModule`, with the subspace and quotient
topologies, is jointly continuous. -/
theorem continuous_single_smul_subquotient [ContinuousAdd V] (ρ : ContinuousRep Γ k V)
    (W : Submodule k[Γ] ρ.toRepresentation.asModule) (N : Submodule k[Γ] W) :
    letI : TopologicalSpace ρ.toRepresentation.asModule := ‹TopologicalSpace V›
    Continuous fun p : Γ × (W ⧸ N) ↦ MonoidAlgebra.single p.1 (1 : k) • p.2 := by
  let _ : TopologicalSpace ρ.toRepresentation.asModule := ‹TopologicalSpace V›
  have _ : ContinuousAdd ρ.toRepresentation.asModule := ‹ContinuousAdd V›
  have _ : ContinuousAdd W := inferInstanceAs (ContinuousAdd W.toAddSubmonoid)
  rw [← (IsOpenQuotientMap.id.prodMap N.isOpenQuotientMap_mkQ).continuous_comp_iff]
  have hW : Continuous fun p : Γ × W ↦ MonoidAlgebra.single p.1 (1 : k) • p.2 := by
    have h : Continuous fun p : Γ × W ↦ (ρ.toRepresentation.asModuleEquiv.symm
        (ρ p.1 (ρ.toRepresentation.asModuleEquiv p.2.val)) : ρ.toRepresentation.asModule) :=
      ρ.continuous_action.comp
        (continuous_fst.prodMk ((continuous_subtypeVal (p := (· ∈ W))).comp continuous_snd))
    refine continuous_induced_rng.2 (h.congr fun p ↦ ?_)
    rw [Function.comp_apply, Submodule.coe_smul, Representation.single_smul, one_smul]
    -- `ρ.asModule` is a type synonym of `V` and `asModuleEquiv` is the identity on terms, so
    -- `asModuleEquiv.symm (ρ g v)` and `ρ g v` agree definitionally.
    rfl
  exact (N.continuous_mkQ.comp hW).congr fun p ↦ N.mkQ.map_smul _ _

end ContinuousRep

variable [FiniteDimensional k V]

/-- The topology on the semisimplification `V^ss = ∏ᵢ Vᵢ₊₁/Vᵢ` of a representation on a
topological space `V`: each `Vᵢ₊₁` has the subspace topology, each factor the quotient topology,
and the product the product topology. -/
noncomputable instance instTopologicalSpaceSemisimplification (ρ : Representation k Γ V) :
    TopologicalSpace (semisimplification k[Γ] ρ.asModule) :=
  letI : TopologicalSpace ρ.asModule := ‹TopologicalSpace V›
  inferInstanceAs (TopologicalSpace (seriesSemisimplification _))

/-- **The semisimplification carries the module topology** when `V` does: each subspace is a
retract, and quotients and finite products of modules with the module topology have the module
topology. -/
instance instIsModuleTopologySemisimplification [TopologicalSpace k] [IsModuleTopology k V]
    (ρ : Representation k Γ V) : IsModuleTopology k (semisimplification k[Γ] ρ.asModule) := by
  let _ : TopologicalSpace ρ.asModule := ‹TopologicalSpace V›
  have _ : IsModuleTopology k ρ.asModule := ‹IsModuleTopology k V›
  have (W : Submodule k[Γ] ρ.asModule) (N : Submodule k[Γ] W) : IsModuleTopology k (W ⧸ N) := by
    have : IsModuleTopology k W := inferInstanceAs (IsModuleTopology k (W.restrictScalars k))
    exact inferInstanceAs (IsModuleTopology k (W ⧸ N.restrictScalars k))
  exact inferInstanceAs (IsModuleTopology k (seriesSemisimplification _))

/-- The semisimplification of a representation on a topological additive group is a topological
additive group: subgroups, quotients and finite products of topological additive groups are. -/
instance instIsTopologicalAddGroupSemisimplification [IsTopologicalAddGroup V]
    (ρ : Representation k Γ V) : IsTopologicalAddGroup (semisimplification k[Γ] ρ.asModule) := by
  let _ : TopologicalSpace ρ.asModule := ‹TopologicalSpace V›
  have _ : IsTopologicalAddGroup ρ.asModule := ‹IsTopologicalAddGroup V›
  have (W : Submodule k[Γ] ρ.asModule) (N : Submodule k[Γ] W) :
      IsTopologicalAddGroup (W ⧸ N) := by
    have : IsTopologicalAddGroup W := inferInstanceAs (IsTopologicalAddGroup W.toAddSubgroup)
    exact inferInstanceAs (IsTopologicalAddGroup (W ⧸ N.toAddSubgroup))
  exact inferInstanceAs (IsTopologicalAddGroup (seriesSemisimplification _))

namespace ContinuousRep

section ContinuousAdd

variable [ContinuousAdd V]

/-- **The semisimplification of a continuous representation**: the representation
`Representation.semisimplification` on `V^ss = ∏ᵢ Vᵢ₊₁/Vᵢ` with the topology of
`TauCeti.instTopologicalSpaceSemisimplification`, which is jointly continuous because each factor
is a subquotient of `V`. -/
noncomputable def semisimplification (ρ : ContinuousRep Γ k V) :
    ContinuousRep Γ k (TauCeti.semisimplification k[Γ] ρ.toRepresentation.asModule) where
  toRepresentation := ρ.toRepresentation.semisimplification
  continuous_action := by
    let _ : TopologicalSpace ρ.toRepresentation.asModule := ‹TopologicalSpace V›
    refine continuous_pi fun i ↦
      ((ρ.continuous_single_smul_subquotient _ _).comp
        (continuous_fst.prodMk ((_root_.continuous_apply i).comp continuous_snd))).congr fun p ↦ ?_
    rw [Representation.semisimplification_apply]
    -- `TauCeti.semisimplification` is the exposed product `seriesSemisimplification` of the
    -- factors, whose scalar action is componentwise.
    exact (Pi.smul_apply _ _ _).symm

@[simp]
theorem toRepresentation_semisimplification (ρ : ContinuousRep Γ k V) :
    ρ.semisimplification.toRepresentation = ρ.toRepresentation.semisimplification :=
  (rfl)

/-- A group element acts on `V^ss` through the corresponding basis element of `k[Γ]`. -/
@[simp]
theorem semisimplification_apply (ρ : ContinuousRep Γ k V) (g : Γ)
    (x : TauCeti.semisimplification k[Γ] ρ.toRepresentation.asModule) :
    ρ.semisimplification g x = MonoidAlgebra.single g (1 : k) • x :=
  ρ.toRepresentation.semisimplification_apply g x

/-- The semisimplification has the characteristic polynomials of `ρ`. -/
@[simp]
theorem charpoly_semisimplification_apply (ρ : ContinuousRep Γ k V) (g : Γ) :
    (ρ.semisimplification g).charpoly = (ρ g).charpoly :=
  ρ.toRepresentation.charpoly_semisimplification_apply g

/-- For every `g`, the trace of the action of `g` on `ρ.semisimplification` equals its trace on
`ρ`. -/
@[simp]
theorem trace_semisimplification_apply (ρ : ContinuousRep Γ k V) (g : Γ) :
    LinearMap.trace k _ (ρ.semisimplification g) = LinearMap.trace k _ (ρ g) :=
  ρ.toRepresentation.trace_semisimplification_apply g

/-- The semisimplification has the determinants of `ρ`. -/
@[simp]
theorem det_semisimplification_apply (ρ : ContinuousRep Γ k V) (g : Γ) :
    LinearMap.det (ρ.semisimplification g) = LinearMap.det (ρ g) :=
  ρ.toRepresentation.det_semisimplification_apply g

/-- The underlying representation of the semisimplification is semisimple. -/
instance isSemisimpleRepresentation_semisimplification (ρ : ContinuousRep Γ k V) :
    ρ.semisimplification.toRepresentation.IsSemisimpleRepresentation :=
  ρ.toRepresentation.isSemisimpleRepresentation_semisimplification

variable [TopologicalSpace k] [IsModuleTopology k V]

/-- **`V^ss ≅ V` exactly when `V` is semisimple**, as continuous representations of modules with
their module topologies. -/
theorem nonempty_iso_semisimplification_iff (ρ : ContinuousRep Γ k V) :
    Nonempty (Iso ρ.semisimplification ρ) ↔ ρ.toRepresentation.IsSemisimpleRepresentation :=
  ⟨fun ⟨e⟩ ↦ ρ.toRepresentation.nonempty_equiv_semisimplification_iff.1
      ⟨e.toRepresentationEquiv⟩,
    fun h ↦ (ρ.toRepresentation.nonempty_equiv_semisimplification_iff.2 h).map Iso.ofEquiv⟩

/-- An irreducible continuous representation is isomorphic to its semisimplification. -/
theorem nonempty_iso_semisimplification_of_isIrreducible (ρ : ContinuousRep Γ k V)
    [ρ.toRepresentation.IsIrreducible] : Nonempty (Iso ρ.semisimplification ρ) :=
  (nonempty_iso_semisimplification_iff ρ).2 inferInstance

variable {U X : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U] [TopologicalSpace U]
  [ContinuousAdd U] [IsModuleTopology k U] [AddCommGroup X] [Module k X]
  [FiniteDimensional k X] [TopologicalSpace X] [ContinuousAdd X] [IsModuleTopology k X]

/-- **Isomorphic continuous representations have isomorphic semisimplifications.** -/
theorem nonempty_iso_semisimplification_of_iso {ρ : ContinuousRep Γ k V}
    {σ : ContinuousRep Γ k U} (e : Iso ρ σ) :
    Nonempty (Iso ρ.semisimplification σ.semisimplification) :=
  (Representation.nonempty_equiv_semisimplification_of_equiv e.toRepresentationEquiv).map
    Iso.ofEquiv

/-- **Semisimplification is additive in short exact sequences of continuous representations**:
for morphisms `f : U → V` injective and `g : V → X` surjective with `range f = ker g`,
`V^ss ≅ U^ss ⊕ X^ss`. -/
theorem nonempty_iso_semisimplification_prod_of_exact {ρ : ContinuousRep Γ k V}
    {σ : ContinuousRep Γ k U} {τ : ContinuousRep Γ k X} (f : Hom σ ρ) (g : Hom ρ τ)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Nonempty (Iso ρ.semisimplification (σ.semisimplification.prod τ.semisimplification)) := by
  obtain ⟨e⟩ := Representation.nonempty_equiv_semisimplification_prod_of_exact
    f.toIntertwiningMap g.toIntertwiningMap hf hg hfg
  refine ⟨Iso.ofEquiv ?_⟩
  simpa only [toRepresentation_prod, toRepresentation_semisimplification] using e

end ContinuousAdd

variable [IsTopologicalAddGroup V] [TopologicalSpace k] [IsModuleTopology k V]

/-- `(V^ss)^ss ≅ V^ss` as continuous representations. -/
theorem nonempty_iso_semisimplification_semisimplification
    (ρ : ContinuousRep Γ k V) :
    Nonempty (Iso ρ.semisimplification.semisimplification ρ.semisimplification) :=
  (nonempty_iso_semisimplification_iff _).2 inferInstance

/-- **`V^ss ≅ W^ss ⊕ (V/W)^ss`** for an invariant subspace `W` of a continuous representation `V`,
with the subspace and quotient topologies. -/
theorem nonempty_iso_semisimplification_prod_quotient (ρ : ContinuousRep Γ k V)
    (W : Submodule k V) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    Nonempty (Iso ρ.semisimplification
      ((ρ.subrepresentation W hW).semisimplification.prod
        (ρ.quotient W hW).semisimplification)) := by
  obtain ⟨e⟩ := Subrepresentation.nonempty_equiv_semisimplification_prod_quotient
    (⟨W, hW⟩ : Subrepresentation ρ.toRepresentation)
  refine ⟨Iso.ofEquiv ?_⟩
  simp only [toRepresentation_prod, toRepresentation_semisimplification]
  -- `simp` cannot rewrite the representations inside the dependent `semisimplification`, so the
  -- subrepresentation and quotient are unfolded with `rw`. Mathlib's
  -- `Representation.subrepresentation` and `Subrepresentation.toRepresentation` (and likewise the
  -- quotients) are the same structure, so `e` then closes the goal up to unfolding.
  rw [toRepresentation_subrepresentation, toRepresentation_quotient]
  exact e

end ContinuousRep

end TauCeti
