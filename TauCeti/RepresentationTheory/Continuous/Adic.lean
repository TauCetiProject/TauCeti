/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module

/-!
# Continuous actions on adic modules

A linear action on an `I`-adic module is jointly continuous precisely when the induced
representations on all reductions `V / I^n V` are smooth. This is the continuity condition
in the definition of an adically admissible representation. The module need not be finite,
complete or separated, and the coefficient ring need not be local or noetherian. That continuity
implies smoothness of the reductions needs no compatibility between the topology and the
multiplication of the group.

The reductions are `Representation.quotientSMulTop ρ (I ^ n)`, Mathlib's
`Representation.quotient` by `I ^ n • ⊤`; the topology on each reduction is
discrete. The proof uses the initial topology of these reductions and the open quotient
property of the reduction maps, so it establishes joint continuity, rather than only
continuity of individual orbit maps.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Definition 3.1.13(2).
-/

public section

open scoped Topology

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module A V]

/-- If the orbit maps `g ↦ ρ g v` of a linear action on the `I`-adic module `V` are continuous, its
reduction modulo every `I^n V` is smooth. -/
theorem isSmooth_quotientSMulTop_of_continuous {ρ : Representation A G V} {I : Ideal A}
    (hρ : letI := I.adicModuleTopology V; ∀ v, Continuous fun g ↦ ρ g v) (n : ℕ) :
    IsSmooth (ρ.quotientSMulTop (I ^ n)) := by
  let := I.adicModuleTopology V
  let P : Submodule A V := I ^ n • ⊤
  let : TopologicalSpace (V ⧸ P) := ⊥
  have : DiscreteTopology (V ⧸ P) := ⟨rfl⟩
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := P.mkQ_surjective x
  have hs : ((ρ.quotientSMulTop (I ^ n)).stabilizer (P.mkQ v) : Set G) =
      (fun g ↦ P.mkQ (ρ g v)) ⁻¹' {P.mkQ v} := by
    ext g
    rw [SetLike.mem_coe, mem_stabilizer, Submodule.mkQ_apply, quotientSMulTop_apply_mk,
      Set.mem_preimage, Set.mem_singleton_iff, Submodule.mkQ_apply]
  exact hs ▸ (isOpen_discrete _).preimage
    ((I.isOpenQuotientMap_mkQ_pow_smul_top n).continuous.comp (hρ v))

/-- A linear action on the `I`-adic module `V` is jointly continuous if and only if its
reductions modulo every `I^n V` are smooth. Neither completeness nor separatedness is needed. -/
theorem continuous_adicModuleTopology_iff [ContinuousConstSMul Gᵐᵒᵖ G]
    (ρ : Representation A G V) (I : Ideal A) :
    (letI := I.adicModuleTopology V;
      Continuous (fun p : G × V ↦ ρ p.1 p.2)) ↔
      ∀ n : ℕ, IsSmooth (ρ.quotientSMulTop (I ^ n)) := by
  let := I.adicModuleTopology V
  have hcont : Continuous (fun p : G × V ↦ ρ p.1 p.2) ↔
      ∀ n : ℕ, Continuous[inferInstance, ⊥]
        (fun p : G × V ↦ (I ^ n • (⊤ : Submodule A V)).mkQ (ρ p.1 p.2)) := by
    calc
      _ ↔ Continuous[inferInstance, ⨅ n : ℕ,
          TopologicalSpace.induced (I ^ n • (⊤ : Submodule A V)).mkQ ⊥]
          (fun p : G × V ↦ ρ p.1 p.2) := by
        rw [← I.adicModuleTopology_eq_iInf_induced]
      _ ↔ _ := by simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]
  rw [hcont]
  apply forall_congr'
  intro n
  let P : Submodule A V := I ^ n • ⊤
  let : TopologicalSpace (V ⧸ P) := ⊥
  have : DiscreteTopology (V ⧸ P) := ⟨rfl⟩
  have hq : IsOpenQuotientMap P.mkQ := I.isOpenQuotientMap_mkQ_pow_smul_top n
  have hprod := IsOpenQuotientMap.id.prodMap (X := G) hq
  -- The quotient action composed with `(id, mkQ)` is the reduction of the original action.
  rw [quotientSMulTop_def]
  exact (hprod.continuous_comp_iff (g := fun p : G × (V ⧸ P) ↦
    ρ.quotient P (fun g ↦ Submodule.smul_top_le_comap_smul_top (I ^ n) (ρ g)) p.1 p.2)).trans
      (continuous_iff_isSmooth _)

end Representation
