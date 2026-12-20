/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Map
public import TauCeti.LinearAlgebra.Submodule.Section.Iterated
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Chain sections of linear relations

The section of a relation consists of its finite and infinite chain
spaces. Pairing this section with the section for the inverse relation
recovers the regular section. Its quotient is naturally isomorphic to
the iterated section factor for maps preserving the relations.

This is the periodic case of the refined functor of W. Crawley-Boevey,
*Classification of modules for infinite-dimensional string algebras*, §§4, 7.
-/

public section

namespace Submodule

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (C : Submodule R (M × M))

/-- The finite chains inside the infinite chains of a linear relation. -/
def relChainSection : Section R M :=
  ⟨⟨C.relFiniteChain, C.relInfiniteChain⟩, C.relFiniteChain_le_relInfiniteChain⟩

@[simp]
theorem relChainSection_fst : C.relChainSection.fst = C.relFiniteChain := (rfl)

@[simp]
theorem relChainSection_snd : C.relChainSection.snd = C.relInfiniteChain := (rfl)

/-- Pairing opposite chain sections produces the two endpoints of the regular quotient. -/
theorem pair_relChainSection :
    C.relChainSection.pair C.relInv.relChainSection = C.relRegularSection := by
  apply Section.ext
  · simp only [Section.pair_fst, relChainSection_fst, relChainSection_snd,
      relRegularSection_fst, relFlat_def]
  · simp only [Section.pair_snd, relChainSection_snd, relRegularSection_snd, relSharp_def]

/-- A map of relations preserves the chain sections. -/
theorem RelMapsTo.relChainSection {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {f : M →ₗ[R] N} (h : C.RelMapsTo D f f) :
    C.relChainSection.MapsTo D.relChainSection f :=
  Section.mapsTo_iff.mpr
    ⟨fun _ hx ↦ h.mem_relFiniteChain hx, fun _ hx ↦ h.mem_relInfiniteChain hx⟩

end Semiring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (C : Submodule R (M × M))

/-- The regular quotient computed by first taking the forward chain factor
and then the section induced by the inverse relation. -/
noncomputable def relRegularEquivInduced :
    C.RelRegular ≃ₗ[R] (C.relChainSection.induced C.relInv.relChainSection).Factor :=
  (subquotientEquivOfEq C.relFlat C.relSharp _ _
    (C.relRegularSection_fst.symm.trans
      (congrArg (fun B ↦ B.fst) C.pair_relChainSection.symm))
    (C.relRegularSection_snd.symm.trans
      (congrArg (fun B ↦ B.snd) C.pair_relChainSection.symm))).trans
    (C.relChainSection.pairEquivInduced C.relInv.relChainSection)

/-- A regular class maps to the class of its projection to the forward chain factor. -/
@[simp]
theorem relRegularEquivInduced_mk (x : C.relSharp) :
    C.relRegularEquivInduced (Quotient.mk x) =
      Quotient.mk (C.relChainSection.pairProjection C.relInv.relChainSection
        ⟨x, by
          rw [pair_relChainSection, relRegularSection_snd]
          exact x.property⟩) :=
  (congrArg (C.relChainSection.pairEquivInduced C.relInv.relChainSection)
    (subquotientEquivOfEq_mk C.relFlat C.relSharp _ _
      (C.relRegularSection_fst.symm.trans
        (congrArg (fun B ↦ B.fst) C.pair_relChainSection.symm))
      (C.relRegularSection_snd.symm.trans
        (congrArg (fun B ↦ B.snd) C.pair_relChainSection.symm)) x)).trans
    (C.relChainSection.pairEquivInduced_mk C.relInv.relChainSection _)

/-- The inverse recovers the regular class of the original representative. -/
@[simp]
theorem relRegularEquivInduced_symm_mk (x : C.relSharp) :
    C.relRegularEquivInduced.symm
      (Quotient.mk (C.relChainSection.pairProjection C.relInv.relChainSection
        ⟨x, by
          rw [pair_relChainSection, relRegularSection_snd]
          exact x.property⟩)) =
        Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (C.relRegularEquivInduced_mk x).symm

/-- The comparison commutes with the maps induced by maps of relations. -/
theorem relRegularEquivInduced_relRegularMap {D : Submodule R (N × N)}
    {f : M →ₗ[R] N} (h : C.RelMapsTo D f f) (z : C.RelRegular) :
    D.relRegularEquivInduced (C.relRegularMap D f h z) =
      (h.relChainSection.induced h.relInv.relChainSection).factorMap
        (C.relRegularEquivInduced z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  simp only [relRegularMap_apply_mk, relRegularEquivInduced_mk, Section.MapsTo.factorMap_mk]
  apply congrArg Quotient.mk
  apply Subtype.ext
  simp only [Section.coe_pairProjection_apply, Section.MapsTo.factorMap_mk]

end Submodule
