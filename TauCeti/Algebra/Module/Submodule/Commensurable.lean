/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Length

/-!
# Commensurable submodules

Two submodules `A`, `B` of a module over a ring are *commensurable* when `A ⧸ (A ⊓ B)` and
`B ⧸ (A ⊓ B)` have finite length. Over a field this says that `A ⊓ B` has finite codimension in
both, and it is the relation that makes the relative dimension of two infinite-dimensional
subspaces meaningful: `Submodule.lengthIndex` is additive on commensurable submodules. The typical
examples are the `k⟦X⟧`-lattices of a finite-dimensional vector space over `k⸨X⸩`, read as
`k`-subspaces. This is the analogue for submodules of `Subgroup.Commensurable`, with length in
place of cardinality.

## Main definitions

* `Submodule.Commensurable`: the relation, an equivalence relation on submodules.

## Main statements

* `Submodule.Commensurable.trans`: transitivity.
* `Submodule.commensurable_iff_of_le`: for `A ≤ B` only the length of `B ⧸ A` matters.
* `Submodule.commensurable_iff_finite`: over a division ring, finite length is finite dimension.
* `Submodule.Commensurable.of_le_of_le`: a submodule between two commensurable ones is
  commensurable to them.
* `Submodule.Commensurable.comap`: preimages of commensurable submodules are commensurable.
-/

public section

open Module TauCeti

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {A B C : Submodule R M}

/-- Two submodules are **commensurable** when their intersection has finite colength in both. -/
def Commensurable (A B : Submodule R M) : Prop :=
  IsFiniteLength R (A ⧸ B.comap A.subtype) ∧ IsFiniteLength R (B ⧸ A.comap B.subtype)

/-- The defining condition of `Submodule.Commensurable`. -/
theorem commensurable_def :
    A.Commensurable B ↔
      IsFiniteLength R (A ⧸ B.comap A.subtype) ∧ IsFiniteLength R (B ⧸ A.comap B.subtype) :=
  Iff.rfl

/-- Commensurability in terms of `Module.length`. -/
theorem commensurable_iff_length_ne_top :
    A.Commensurable B ↔
      length R (A ⧸ B.comap A.subtype) ≠ ⊤ ∧ length R (B ⧸ A.comap B.subtype) ≠ ⊤ := by
  rw [commensurable_def, length_ne_top_iff, length_ne_top_iff]

/-- Over a division ring, two subspaces are commensurable exactly when their intersection has
finite codimension in both. -/
theorem commensurable_iff_finite {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {A B : Submodule K V} :
    A.Commensurable B ↔
      Module.Finite K (A ⧸ B.comap A.subtype) ∧ Module.Finite K (B ⧸ A.comap B.subtype) := by
  simp only [commensurable_iff_length_ne_top, length_eq_rank, ne_eq, Cardinal.toENat_eq_top,
    not_le, rank_lt_aleph0_iff]

/-- Commensurability is symmetric. -/
theorem commensurable_comm : A.Commensurable B ↔ B.Commensurable A :=
  and_comm

/-- Commensurability is symmetric. -/
@[symm]
theorem Commensurable.symm (h : A.Commensurable B) : B.Commensurable A :=
  commensurable_comm.1 h

/-- For `A ≤ B`, commensurability is finiteness of the length of `B ⧸ A`. -/
theorem commensurable_iff_of_le (h : A ≤ B) :
    A.Commensurable B ↔ IsFiniteLength R (B ⧸ A.comap B.subtype) := by
  rw [commensurable_iff_length_ne_top, comap_subtype_eq_top.2 h,
    length_eq_zero (M := ↥A ⧸ (⊤ : Submodule R A)), length_ne_top_iff]
  simp

/-- Every submodule is commensurable with itself. -/
@[refl, simp]
theorem Commensurable.refl (A : Submodule R M) : A.Commensurable A := by
  rw [commensurable_iff_of_le le_rfl, comap_subtype_self]
  exact .of_subsingleton

/-- `A ⧸ (A ⊓ C)` has finite length when `A ⧸ (A ⊓ B)` and `B ⧸ (B ⊓ C)` do. -/
private theorem length_quotient_comap_subtype_ne_top_trans
    (hAB : length R (A ⧸ B.comap A.subtype) ≠ ⊤) (hBC : length R (B ⧸ C.comap B.subtype) ≠ ⊤) :
    length R (A ⧸ C.comap A.subtype) ≠ ⊤ := by
  have h := length_quotient_comap_subtype_eq_add (inf_le_left : A ⊓ B ⊓ C ≤ A ⊓ B)
    (inf_le_left : A ⊓ B ≤ A)
  have h₁ : (A ⊓ B ⊓ C).comap (A ⊓ B).subtype = C.comap (A ⊓ B).subtype := by
    rw [comap_inf, comap_subtype_self, top_inf_eq]
  have h₂ : (A ⊓ B).comap A.subtype = B.comap A.subtype := by
    rw [comap_inf, comap_subtype_self, top_inf_eq]
  rw [h₁, h₂] at h
  refine ne_top_of_le_ne_top ?_ (length_quotient_anti
    (comap_mono (inf_le_right : A ⊓ B ⊓ C ≤ C)))
  rw [h]
  exact WithTop.add_ne_top.2
    ⟨ne_top_of_le_ne_top hBC (length_quotient_comap_subtype_mono inf_le_right C), hAB⟩

/-- Commensurability is transitive. -/
@[trans]
theorem Commensurable.trans (hAB : A.Commensurable B) (hBC : B.Commensurable C) :
    A.Commensurable C := by
  rw [commensurable_iff_length_ne_top] at *
  exact ⟨length_quotient_comap_subtype_ne_top_trans hAB.1 hBC.1,
    length_quotient_comap_subtype_ne_top_trans hBC.2 hAB.2⟩

/-- Commensurability is an equivalence relation. -/
theorem commensurable_equivalence : Equivalence (Commensurable (R := R) (M := M)) :=
  ⟨.refl, .symm, .trans⟩

/-- A submodule between two commensurable submodules is commensurable with the smaller one, and
hence, by transitivity, with the larger one. -/
theorem Commensurable.of_le_of_le (h : A.Commensurable C) (hAB : A ≤ B) (hBC : B ≤ C) :
    A.Commensurable B := by
  rw [commensurable_iff_of_le hAB, ← length_ne_top_iff]
  exact ne_top_of_le_ne_top (commensurable_iff_length_ne_top.1 h).2
    (length_quotient_comap_subtype_mono hBC A)

/-- The intersection of two commensurable submodules is commensurable with the first. -/
theorem Commensurable.inf_left (h : A.Commensurable B) : (A ⊓ B).Commensurable A := by
  rw [commensurable_iff_of_le inf_le_left, comap_inf, comap_subtype_self, top_inf_eq]
  exact h.1

/-- The intersection of two commensurable submodules is commensurable with the second. -/
theorem Commensurable.inf_right (h : A.Commensurable B) : (A ⊓ B).Commensurable B :=
  inf_comm B A ▸ h.symm.inf_left

/-- The length of `(A + C) ⧸ A` is at most that of `C`. -/
theorem length_quotient_sup_comap_subtype_le (A C : Submodule R M) :
    length R (↥(A ⊔ C) ⧸ A.comap (A ⊔ C).subtype) ≤ length R C := by
  rw [sup_comm, ← (LinearMap.quotientInfEquivSupQuotient C A).length_eq]
  exact length_le_of_surjective _ (mkQ_surjective _)

/-- Adding a submodule of finite length does not change the commensurability class. -/
theorem commensurable_sup_of_isFiniteLength (A : Submodule R M) (hC : IsFiniteLength R C) :
    A.Commensurable (A ⊔ C) := by
  rw [commensurable_iff_of_le le_sup_left, ← length_ne_top_iff]
  exact ne_top_of_le_ne_top (length_ne_top_iff.2 hC) (length_quotient_sup_comap_subtype_le A C)

/-- A linear map embeds `f⁻¹(B) ⧸ (f⁻¹(B) ⊓ f⁻¹(A))` in `B ⧸ (B ⊓ A)`. -/
theorem length_quotient_comap_comap_le (f : N →ₗ[R] M) (A B : Submodule R M) :
    length R (B.comap f ⧸ (A.comap f).comap (B.comap f).subtype) ≤
      length R (B ⧸ A.comap B.subtype) :=
  length_le_of_injective
    (mapQ _ (A.comap B.subtype) (f.submoduleComap B) fun _ hx ↦ hx)
    (LinearMap.ker_eq_bot.1 (ker_liftQ_eq_bot _ _ _ fun x hx ↦ by simpa using hx))

/-- The preimages of commensurable submodules under a linear map are commensurable. -/
theorem Commensurable.comap (h : A.Commensurable B) (f : N →ₗ[R] M) :
    (A.comap f).Commensurable (B.comap f) := by
  rw [commensurable_iff_length_ne_top] at *
  exact ⟨ne_top_of_le_ne_top h.1 (length_quotient_comap_comap_le f B A),
    ne_top_of_le_ne_top h.2 (length_quotient_comap_comap_le f A B)⟩

end Submodule
