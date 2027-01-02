/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Ideal.Basic
public import TauCeti.Analysis.CStarAlgebra.Representation.Ideal
public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic

/-!
# Irreducible representations and ideals

An irreducible representation restricts irreducibly to a two-sided star ideal on which it
is nonzero. In particular this applies to every closed ideal of a C⋆-algebra on which the
representation is nonzero. Conversely the canonical extension of an irreducible representation
of a closed ideal is irreducible.
-/

public section

namespace NonUnitalStarAlgHom

section General

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- Restricting an irreducible representation to a two-sided star ideal on which it
is nonzero preserves irreducibility. -/
theorem IsIrreducible.comp_subtype (hπ : π.IsIrreducible) {I : NonUnitalStarSubalgebra ℂ A}
    (hl : ∀ a : A, ∀ x ∈ I, a * x ∈ I) (hr : ∀ a : A, ∀ x ∈ I, x * a ∈ I)
    (hI : ∃ j : I, π j ≠ 0) :
    (π.comp (NonUnitalStarSubalgebraClass.subtype I)).IsIrreducible := by
  obtain ⟨j, hj⟩ := hI
  refine isIrreducible_iff_forall_dense_range_apply.mpr ⟨⟨j, by
    rwa [NonUnitalStarAlgHom.comp_apply, NonUnitalStarSubalgebraClass.subtype_apply]⟩,
    fun ξ hξ ↦ ?_⟩
  obtain ⟨b, hb⟩ := hπ.exists_apply_ne_zero_on_orbit hj hξ
  apply (hπ.dense_range_apply hb).mono
  rintro _ ⟨a, rfl⟩
  refine ⟨⟨a * (j.val * b), hl a _ (hr b _ j.property)⟩, ?_⟩
  simp only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarSubalgebraClass.subtype_apply,
    map_mul, mul_apply_eq_comp]

end General

variable {A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Restriction to a closed ideal on which an irreducible representation is nonzero preserves
irreducibility. -/
theorem IsIrreducible.comp_starAlgHom {J : TwoSidedIdeal A} [IsClosed (J : Set A)]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hπ : π.IsIrreducible) (hJ : ¬ J ≤ TwoSidedIdeal.ker π) :
    (π.comp J.starAlgHom).IsIrreducible := by
  obtain ⟨j, hj, hjπ⟩ := Set.not_subset.mp hJ
  have h := hπ.comp_subtype (I := J.toNonUnitalStarSubalgebra)
    J.mul_mem_toNonUnitalStarSubalgebra (fun a x hx ↦
      J.mem_toNonUnitalStarSubalgebra.mpr
        (J.mul_mem_right x a (J.mem_toNonUnitalStarSubalgebra.mp hx)))
    ⟨⟨j, J.mem_toNonUnitalStarSubalgebra.mpr hj⟩, fun h0 ↦ hjπ ((TwoSidedIdeal.mem_ker π).mpr h0)⟩
  rw [← J.subtype_comp_toNonUnitalStarSubalgebraEquiv, ← NonUnitalStarAlgHom.comp_assoc]
  exact (isIrreducible_comp_iff
    (φ := J.toNonUnitalStarSubalgebraEquiv.toNonUnitalStarAlgHom)
    J.toNonUnitalStarSubalgebraEquiv.surjective).mpr h

/-- The canonical extension of an irreducible representation of a closed ideal is irreducible. -/
theorem IsIrreducible.idealExtension {I : NonUnitalStarSubalgebra ℂ A} [IsClosed (I : Set A)]
    {π : I →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : π.IsIrreducible)
    (hmul : ∀ a : A, ∀ x ∈ I, a * x ∈ I) : (π.idealExtension hmul).IsIrreducible := by
  obtain ⟨x, hx⟩ := hπ.exists_apply_ne_zero
  refine ⟨⟨x, by rwa [idealExtension_coe]⟩,
    fun S hS hinv ↦ hπ.eq_bot_or_eq_top S hS fun y ξ hξ ↦ ?_⟩
  rw [← idealExtension_coe hmul]
  exact hinv y ξ hξ

end NonUnitalStarAlgHom
