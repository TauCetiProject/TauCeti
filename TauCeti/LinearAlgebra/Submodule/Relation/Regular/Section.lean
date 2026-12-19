/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Map
public import TauCeti.LinearAlgebra.Submodule.Section.Iterated

/-!
# Chain sections of linear relations

The section of a relation consists of its finite and infinite chain
spaces. Pairing this section with the section for the inverse relation
recovers the regular quotient. In particular its automorphism acts on
the factor obtained by taking the two sections successively.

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

theorem relChainSection_fst : C.relChainSection.fst = C.relFiniteChain := (rfl)

theorem relChainSection_snd : C.relChainSection.snd = C.relInfiniteChain := (rfl)

/-- Pairing opposite chain sections produces the two endpoints of the regular quotient. -/
theorem pair_relChainSection :
    C.relChainSection.pair C.relInv.relChainSection =
      (⟨⟨C.relFlat, C.relSharp⟩, C.relFlat_le_relSharp⟩ : Section R M) := by
  apply NonemptyInterval.toProd_injective
  exact Prod.ext C.relFlat_def.symm C.relSharp_def.symm

/-- A map of relations preserves the chain sections. -/
theorem RelMapsTo.relChainSection {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {f : M →ₗ[R] N} (h : C.RelMapsTo D f f) :
    C.relChainSection.MapsTo D.relChainSection f :=
  ⟨fun _ hx ↦ h.mem_relFiniteChain hx, fun _ hx ↦ h.mem_relInfiniteChain hx⟩

end Semiring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (C : Submodule R (M × M))

/-- Identify the regular quotient with the paired chain factor by the identity
on representatives. -/
def relRegularEquivPair :
    C.RelRegular ≃ₗ[R] (C.relChainSection.pair C.relInv.relChainSection).Factor :=
  Section.factorCongr C.pair_relChainSection.symm

@[simp]
theorem relRegularEquivPair_mk (x : C.relSharp) :
    C.relRegularEquivPair (Quotient.mk x) =
      Quotient.mk (⟨x, by rw [pair_relChainSection]; exact x.property⟩ :
        (C.relChainSection.pair C.relInv.relChainSection).snd) := by
  exact Section.factorCongr_mk C.pair_relChainSection.symm x

/-- Under the identification by representatives the paired map is the regular map. -/
theorem relRegularEquivPair_natural {D : Submodule R (N × N)}
    {f : M →ₗ[R] N} (h : C.RelMapsTo D f f) (z : C.RelRegular) :
    D.relRegularEquivPair (C.relRegularMap D f h z) =
      (h.relChainSection.pair h.relInv.relChainSection).factorMap
        (C.relRegularEquivPair z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  rw [relRegularMap_apply_mk, relRegularEquivPair_mk, relRegularEquivPair_mk,
    Section.MapsTo.factorMap_mk]

/-- The regular quotient computed by first taking the forward chain factor
and then the section induced by the inverse relation. -/
noncomputable def relRegularEquivInduced :
    C.RelRegular ≃ₗ[R] (C.relChainSection.induced C.relInv.relChainSection).Factor :=
  C.relRegularEquivPair.trans (C.relChainSection.pairEquivInduced C.relInv.relChainSection)

/-- The comparison commutes with the maps induced by maps of relations. -/
theorem relRegularEquivInduced_natural {D : Submodule R (N × N)}
    {f : M →ₗ[R] N} (h : C.RelMapsTo D f f) (z : C.RelRegular) :
    D.relRegularEquivInduced (C.relRegularMap D f h z) =
      (h.relChainSection.induced h.relInv.relChainSection).factorMap
        (C.relRegularEquivInduced z) := by
  simp only [relRegularEquivInduced, LinearEquiv.trans_apply, relRegularEquivPair_natural]
  exact Section.pairEquivInduced_natural h.relChainSection h.relInv.relChainSection _

end Submodule
