/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CompactQuotient
public import TauCeti.RepresentationTheory.Automorphic.JointModule
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.FixedType
import TauCeti.RepresentationTheory.Intertwining.Transport

/-!
# Finite fixed types in the joint modules of automorphic forms

Harish-Chandra's finiteness theorem is a statement about the spaces `automorphicFormsOfType` of
automorphic forms of a fixed level, a fixed ideal in the centre of the enveloping algebra and a
fixed type under the maximal compact subgroup `K`. The results on multiplicities and semisimplicity
for a joint action use the predicate `TauCeti.GKModule.CommutingAction.HasFiniteFixedTypes`. This
file deduces the predicate, for a stable space of automorphic forms, from the finiteness theorem for
that space. For automorphic forms that transform by a character under a subgroup with compact
quotient, the finiteness theorem is known.

## Main results

* `TauCeti.adelicSmoothFunctions.hasFiniteFixedTypes_of_finiteDimensional_automorphicFormsOfType`:
  the passage from spaces of a fixed type to the predicate.
* `TauCeti.adelicSmoothFunctions.hasFiniteFixedTypes_of_compactSpace`: stable spaces of automorphic
  forms that transform by a character have finite fixed types if the quotient is compact.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3 (i), p. 195.
-/

public section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

open GKModule GKModule.CommutingAction _root_.TauCeti.UniversalEnvelopingAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {K : Subgroup G} {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)}

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ L)

/-- **Finite fixed types from finiteness of spaces of automorphic forms.** Let `U` be a stable space
of automorphic forms contained in `P`, for instance in the space of cusp forms. If the forms in `P`
of a fixed compact open level, a fixed ideal of finite codimension in the centre of the enveloping
algebra and a fixed finite-dimensional type under `K` form a finite-dimensional space, then `U` has
finite fixed types. -/
theorem hasFiniteFixedTypes_of_finiteDimensional_automorphicFormsOfType
    [ContinuousConstSMul (ConjAct D) D]
    {U : GKSubmodule (kFiniteModule I D K.subtype)} (hU : (kFiniteAction I D K.subtype).IsStable U)
    (hUA : ∀ f ∈ U, IsAutomorphicForm Γ K H f.val)
    {P : Submodule ℂ (adelicSmoothFunctions I G D)} (hUP : ∀ f ∈ U, f.val ∈ P)
    (hP : ∀ J : OpenSubgroup D, IsCompact (J : Set D) → ∀ 𝔞 : Ideal Z, Module.Finite ℂ (Z ⧸ 𝔞) →
      ∀ (m : ℕ) (σ : Representation ℂ K (Fin m → ℂ)),
        FiniteDimensional ℂ ↥(automorphicFormsOfType I Γ K H.one_le J.toSubgroup 𝔞 σ ⊓ P)) :
    ((kFiniteAction I D K.subtype).submodule U hU).HasFiniteFixedTypes := by
  refine hasFiniteFixedTypes_iff.2 fun V hV J hJ 𝔞 h𝔞 ↦ ?_
  -- The representation `V` of `K` is finite-dimensional, and we write it in coordinates.
  have : FiniteDimensional ℂ V.toSubmodule := hV.finiteDimensional_of_forall_isGFinite fun v ↦ by
    refine .of_injective V.subtype ?_ (GKModule.isGFinite _ _)
    rw [Subrepresentation.coe_subtype]
    exact Subtype.val_injective
  let e := (Module.finBasis ℂ V.toSubmodule).equivFun
  let F := automorphicFormsOfType I Γ K H.one_le J.toSubgroup 𝔞 (V.toRepresentation.transport e) ⊓ P
  have : FiniteDimensional ℂ F := hP J hJ 𝔞 h𝔞 _ _
  let Q : Submodule ℂ U.toLieSubmodule := F.comap (realization U).toLinearMap
  have : FiniteDimensional ℂ (LinearMap.ker (realization U).toLinearMap) := by
    rw [LinearMap.ker_eq_bot.2 (realization_injective U)]
    infer_instance
  have : FiniteDimensional ℂ Q := inferInstance
  refine finiteDimensional_fixedTypeHom_of_forall_mem_submodule Q fun φ hφ s ↦ ?_
  obtain ⟨h1, h2⟩ := mem_fixedTypeHom.1 hφ s
  let r : Representation.IntertwiningMap ((kFiniteModule I D K.subtype).submodule U).ρ
      ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp K.subtype)) :=
    ⟨(realization U).toLinearMap, fun k ↦ LinearMap.ext fun f ↦ realization_submodule_ρ U k f⟩
  have hφU := (φ s).property
  refine Submodule.mem_comap.2 ⟨mem_automorphicFormsOfType.2 ⟨?_, ?_, fun z hz ↦ ?_, ?_⟩, ?_⟩
  · simpa using hUA _ hφU
  · refine mem_level_iff_le_stabilizer.2 fun t ht ↦ Representation.mem_stabilizer.2 ?_
    exact (realization_submodule_kFiniteAction_ρ U hU t (φ s)).symm.trans
      (congrArg (realization U) ((mem_invariants _).1 h1 ⟨t, ht⟩))
  · exact (UniversalEnvelopingAlgebra.map_centralAction (realization U) z (φ s)).symm.trans
      ((congrArg (realization U) (h2 z hz)).trans (realization U).map_zero)
  · rw [← Representation.isotypicComponent_congr _ (V.toRepresentation.transportEquiv e)]
    exact Representation.apply_mem_isotypicComponent (r.comp φ) s
  · simpa using hUP _ hφU

/-- **Automorphic forms with a character have finite fixed types if the quotient is compact.** Let
`χ` be a character of a subgroup `Δ` such that the quotient of `G × D` by `Δ` is compact. Then every
stable space of automorphic forms that transform by `χ` under `Δ` has finite fixed types. The
character need not be unitary. -/
theorem hasFiniteFixedTypes_of_compactSpace [IsTopologicalGroup D] [LocallyCompactSpace D]
    (hK : ∃ C : Lie.ReductiveCartanDatum I G, C.fixedSubgroup = K) {Δ : Subgroup (G × D)}
    [CompactSpace (MulAction.orbitRel.Quotient Δ (G × D))] {χ : Δ →* ℂˣ}
    {U : GKSubmodule (kFiniteModule I D K.subtype)} (hU : (kFiniteAction I D K.subtype).IsStable U)
    (hUA : ∀ f ∈ U, IsAutomorphicForm Γ K H f.val) (hUχ : ∀ f ∈ U, f.val ∈ leftEquivariant I χ) :
    ((kFiniteAction I D K.subtype).submodule U hU).HasFiniteFixedTypes := by
  obtain ⟨C, rfl⟩ := hK
  refine hasFiniteFixedTypes_of_finiteDimensional_automorphicFormsOfType hU hUA hUχ
    fun J _ 𝔞 h𝔞 m σ ↦ ?_
  have hP := fun f (hf : f ∈ automorphicFormsOfType I Γ C.fixedSubgroup H.one_le J.toSubgroup 𝔞 σ ⊓
    leftEquivariant I χ) ↦ mem_automorphicFormsOfType.1 (Submodule.mem_inf.1 hf).1
  -- The central subgroup in the finiteness theorem is trivial here.
  have : CompactSpace (MulAction.orbitRel.Quotient ↥(Δ ⊔ (⊥ : Subgroup G).prod ⊥) (G × D)) := by
    rwa [Subgroup.bot_prod_bot, sup_bot_eq]
  exact finiteDimensional_of_isUniformlyGFiniteOn_of_compactSpace C bot_le inf_le_right
    (fun f hf ↦ (hP f hf).2.1)
    (Representation.isUniformlyGFiniteOn_isotypicComponent.mono fun f hf ↦ (hP f hf).2.2.2)
    (isUniformlyGFiniteOn_of_le_center_of_isPreconnected h𝔞 bot_le
      (by simpa using isPreconnected_singleton) fun f hf ↦ (hP f hf).2.2.1) h𝔞
    fun f hf ↦ (hP f hf).2.2.1

end TauCeti.adelicSmoothFunctions
