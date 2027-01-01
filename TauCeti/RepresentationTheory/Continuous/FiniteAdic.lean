/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module
import TauCeti.RepresentationTheory.Continuous.Adic
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.FiniteModule

/-!
# Continuous representations on finitely generated adic modules

Let `Γ` be a topological group and `I` an ideal of a commutative ring `R`. This file considers the
`R`-linear representations `V` of `Γ` for which `V` is a finitely generated `R`-module and the
action `Γ × V → V` is jointly continuous for the `I`-adic topology of `V`
(`TauCeti.finiteAdicRepresentations`). For `R = ℤ_p` and `I = (p)` these are the continuous
representations of `Γ` on finitely generated `ℤ_p`-modules, which are allowed to have torsion.

Linear maps are continuous for the `I`-adic topologies, so maps between such representations are
just maps of representations: the category of these representations is a full subcategory of
`Rep R Γ`. If `R` is noetherian and `I`-adically complete, then the modules `V` are `I`-adically
complete (`IsAdicComplete.of_finite`).

## Main definitions

* `TauCeti.finiteAdicRepresentations I`: the property of `Rep R Γ` above.

## Main results

* `TauCeti.finiteAdicRepresentations.exists_openNormalSubgroup_sub_mem`: modulo `Iⁿ`, the action is
  trivial on an open normal subgroup.
* `TauCeti.finiteAdicRepresentations.of_surjective`: the property passes to quotients.
* `TauCeti.finiteAdicRepresentations_trivial`: trivial representations on finitely generated
  modules.
* `TauCeti.finiteAdicRepresentations_ofLinearCharacter`: continuous characters `Γ →* Rˣ`.
-/

public section

universe u v w

open CategoryTheory

namespace TauCeti

variable {R : Type u} {Γ : Type v} [CommRing R] [Group Γ] [TopologicalSpace Γ] (I : Ideal R)

/-- The representations of a topological group `Γ` on finitely generated `R`-modules whose action is
jointly continuous for the `I`-adic topology of the module. -/
def finiteAdicRepresentations : ObjectProperty (Rep.{w} R Γ) := fun V ↦
  Module.Finite R V.V ∧ letI := I.adicModuleTopology V.V; Continuous fun p : Γ × V.V ↦ V.ρ p.1 p.2

variable {I}

lemma finiteAdicRepresentations_iff {V : Rep.{w} R Γ} :
    finiteAdicRepresentations I V ↔ Module.Finite R V.V ∧
      letI := I.adicModuleTopology V.V; Continuous fun p : Γ × V.V ↦ V.ρ p.1 p.2 :=
  Iff.rfl

namespace finiteAdicRepresentations

variable {V W : Rep.{w} R Γ}

lemma finite (hV : finiteAdicRepresentations I V) : Module.Finite R V.V :=
  hV.1

lemma continuous (hV : finiteAdicRepresentations I V) :
    letI := I.adicModuleTopology V.V; Continuous fun p : Γ × V.V ↦ V.ρ p.1 p.2 :=
  hV.2

/-- A continuous representation on a finitely generated adic module `V` is trivial modulo `Iⁿ V` on
an open normal subgroup. The group need not be compact. -/
theorem exists_openNormalSubgroup_sub_mem (hV : finiteAdicRepresentations I V) (n : ℕ) :
    ∃ U : OpenNormalSubgroup Γ, ∀ u ∈ U.toSubgroup, ∀ v,
      V.ρ u v - v ∈ (I ^ n • ⊤ : Submodule R V.V) := by
  have := hV.finite
  let := I.adicModuleTopology V.V
  -- The action on the finitely generated module `V ⧸ Iⁿ V` is smooth, so its kernel is open.
  have : (V.ρ.quotientSMulTop (I ^ n)).IsSmooth :=
    Representation.isSmooth_quotientSMulTop_of_continuous
      (fun v ↦ hV.continuous.comp (.prodMk_left v)) n
  refine ⟨{ toSubgroup := (V.ρ.quotientSMulTop (I ^ n)).ker
            isOpen' := Representation.IsSmooth.isOpen_ker }, fun u hu v ↦ ?_⟩
  rw [← Submodule.Quotient.eq, ← V.ρ.quotientSMulTop_apply_mk (I ^ n), MonoidHom.mem_ker.1 hu,
    one_apply_eq_self]

/-- A quotient of a continuous representation on a finitely generated adic module is again one. -/
lemma of_surjective (hV : finiteAdicRepresentations I V) (f : V ⟶ W)
    (hf : Function.Surjective f.hom) : finiteAdicRepresentations I W := by
  have := hV.finite
  refine ⟨.of_surjective f.hom.toLinearMap hf, ?_⟩
  let := I.adicModuleTopology V.V
  let := I.adicModuleTopology W.V
  have hq : IsOpenQuotientMap f.hom.toLinearMap :=
    f.hom.toLinearMap.isOpenQuotientMap_adicModuleTopology I hf
  refine (IsOpenQuotientMap.id.prodMap (X := Γ) hq).continuous_comp_iff.1 ?_
  refine (hq.continuous.comp hV.continuous).congr fun p ↦ ?_
  simp [Rep.hom_comm_apply]

end finiteAdicRepresentations

instance : (finiteAdicRepresentations (Γ := Γ) I).IsClosedUnderIsomorphisms where
  of_iso e hV := hV.of_surjective e.hom ((Rep.epi_iff_surjective e.hom).1 inferInstance)

/-- A trivial representation on a finitely generated module is continuous for the adic topology. -/
lemma finiteAdicRepresentations_trivial (V : Type w) [AddCommGroup V] [Module R V]
    [Module.Finite R V] : finiteAdicRepresentations I (Rep.trivial R Γ V) :=
  finiteAdicRepresentations_iff.2 ⟨‹_›, by
    let := I.adicModuleTopology V
    simpa using continuous_snd⟩

/-- **Continuous characters are continuous adic representations**: if `R` carries its `I`-adic
topology, then a character `χ : Γ →* Rˣ` with `g ↦ χ g` continuous acts on `R` by a continuous
representation. -/
lemma finiteAdicRepresentations_ofLinearCharacter [TopologicalSpace R] (hI : IsAdic I)
    {χ : Γ →* Rˣ} (hχ : Continuous fun g ↦ (χ g : R)) :
    finiteAdicRepresentations I (Rep.of (Representation.ofLinearCharacter χ)) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  -- The `I`-adic module topology of `R` is the topology of the ring.
  have h : I.adicModuleTopology R = ‹TopologicalSpace R› :=
    hI.adicModuleTopology_eq_moduleTopology.trans (eq_moduleTopology R R).symm
  have hmul : letI := I.adicModuleTopology R
      Continuous fun p : Γ × R ↦ Representation.ofLinearCharacter χ p.1 p.2 := by
    rw [h]
    simp only [Representation.ofLinearCharacter_apply]
    exact (hχ.comp continuous_fst).mul continuous_snd
  exact finiteAdicRepresentations_iff.2 ⟨Module.Finite.self R, hmul⟩

end TauCeti
