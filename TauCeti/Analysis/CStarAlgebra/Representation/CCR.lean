/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic
import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Transitivity
import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Small
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# CCR and type I C⋆-algebras

A C⋆-algebra `A` is *CCR* (or liminal) when `π(A)` is the algebra of compact operators for every
irreducible representation `π`, and of *type I* (or GCR) when `π(A)` contains the compact operators
for every irreducible representation `π`.

The predicates quantify over Hilbert spaces in the universe of `A`. An irreducible representation
on a Hilbert space in any universe is unitarily equivalent to one of these, so the defining
properties hold for it too.

## Main declarations

* `TauCeti.CStarAlgebra.IsCCR` and `TauCeti.CStarAlgebra.IsTypeI`.
* `TauCeti.CStarAlgebra.IsCCR.range_eq` and
  `TauCeti.CStarAlgebra.IsTypeI.setOf_isCompactOperator_subset_range`: the defining properties for
  irreducible representations on Hilbert spaces in every universe.
* `TauCeti.CStarAlgebra.IsCCR.isTypeI`: a CCR algebra is of type I.
* `TauCeti.CStarAlgebra.isCCR_of_nonUnitalCommCStarAlgebra`: commutative C⋆-algebras are CCR.

## References

* Bruce Blackadar, *Operator Algebras*, IV.1.
-/

public section

universe u

namespace TauCeti.CStarAlgebra

variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- A C⋆-algebra is **CCR** when its image under every irreducible representation on a Hilbert
space is the algebra of compact operators. -/
def IsCCR : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
      Set.range π = {T : H →L[ℂ] H | IsCompactOperator T}

/-- A C⋆-algebra is of **type I** when its image under every irreducible representation on a
Hilbert space contains the compact operators. -/
def IsTypeI : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
      {T : H →L[ℂ] H | IsCompactOperator T} ⊆ Set.range π

variable {A}

theorem isCCR_iff : IsCCR A ↔
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
        Set.range π = {T : H →L[ℂ] H | IsCompactOperator T} :=
  Iff.rfl

theorem isTypeI_iff : IsTypeI A ↔
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
        {T : H →L[ℂ] H | IsCompactOperator T} ⊆ Set.range π :=
  Iff.rfl

/-- A CCR C⋆-algebra is of type I. -/
theorem IsCCR.isTypeI (h : IsCCR A) : IsTypeI A :=
  isTypeI_iff.mpr fun H _ _ _ π hπ ↦ (isCCR_iff.mp h H π hπ).superset

/-- The image of a C⋆-algebra of type I under an irreducible representation on a Hilbert space in
any universe contains the compact operators. -/
theorem IsTypeI.setOf_isCompactOperator_subset_range (h : IsTypeI A) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : π.IsIrreducible) :
    {T : H →L[ℂ] H | IsCompactOperator T} ⊆ Set.range π := by
  obtain ⟨K, _, _, _, U, hρ⟩ := hπ.exists_linearIsometryEquiv
  intro T hT
  obtain ⟨a, ha⟩ := isTypeI_iff.mp h K _ hρ (IsCompactOperator.conjStarAlgEquiv hT U)
  rw [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply] at ha
  exact ⟨a, U.conjStarAlgEquiv.injective ha⟩

/-- The image of a CCR C⋆-algebra under an irreducible representation on a Hilbert space in any
universe is the algebra of compact operators. -/
theorem IsCCR.range_eq (h : IsCCR A) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : π.IsIrreducible) :
    Set.range π = {T : H →L[ℂ] H | IsCompactOperator T} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun a ↦ ?_)
    (h.isTypeI.setOf_isCompactOperator_subset_range hπ)
  obtain ⟨K, _, _, _, U, hρ⟩ := hπ.exists_linearIsometryEquiv
  have ha := (isCCR_iff.mp h K _ hρ).subset (Set.mem_range_self a)
  rw [Set.mem_ofPred_eq, NonUnitalStarAlgHom.comp_apply,
    StarAlgEquiv.toNonUnitalStarAlgHom_apply] at ha
  have := ha.conjStarAlgEquiv U.symm
  rwa [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply] at this

/-- A commutative C⋆-algebra is CCR: its irreducible representations are one-dimensional. -/
theorem isCCR_of_nonUnitalCommCStarAlgebra (A : Type*) [NonUnitalCommCStarAlgebra A] : IsCCR A := by
  intro H _ _ _ π hπ
  have hdim : Module.finrank ℂ H = 1 := hπ.finrank_eq_one_of_forall_commute fun a b ↦ by
    rw [commute_iff_eq, ← map_mul, mul_comm, map_mul]
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_eq_succ hdim
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun a ↦ ?_) fun T _ ↦ ?_
  · have := FiniteDimensional.proper ℂ H
    exact isCompactOperator_of_locallyCompactSpace_dom (π a)
  · obtain ⟨a, -, ha⟩ := hπ.exists_norm_le_forall_apply_eq ⊤ T
    exact ⟨a, ContinuousLinearMap.ext fun ξ ↦ ha ξ (Submodule.mem_top)⟩

end TauCeti.CStarAlgebra
