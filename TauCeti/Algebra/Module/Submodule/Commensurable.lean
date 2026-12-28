/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Kernel
import TauCeti.RingTheory.Length.Finiteness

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
  commensurable with them.
* `Submodule.Commensurable.inf`: `A ⊓ C` and `B ⊓ D` are commensurable if `A, B` and `C, D` are.
* `Submodule.Commensurable.comap`: preimages of commensurable submodules are commensurable.
* `Submodule.Commensurable.comap_self`: if `f⁻¹(A)` is commensurable with `A`, the same holds for
  every submodule commensurable with `A`.
* `Submodule.Commensurable.restrictScalars`: commensurability is preserved by restriction of scalars
  along a local homomorphism with finite residue extension.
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
theorem Commensurable.comm : A.Commensurable B ↔ B.Commensurable A :=
  and_comm

/-- Commensurability is symmetric. -/
@[symm]
theorem Commensurable.symm (h : A.Commensurable B) : B.Commensurable A :=
  Commensurable.comm.1 h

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

/-- Commensurability is transitive. -/
@[trans]
theorem Commensurable.trans (hAB : A.Commensurable B) (hBC : B.Commensurable C) :
    A.Commensurable C := by
  simp only [commensurable_iff_length_ne_top, ← length_map_mkQ] at hAB hBC ⊢
  exact ⟨ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨hBC.1, length_map_mkQ A B ▸ hAB.1⟩)
      (length_map_mkQ_le_add_length_quotient A B C),
    ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨hAB.2, length_map_mkQ C B ▸ hBC.2⟩)
      (length_map_mkQ_le_add_length_quotient C B A)⟩

/-- Commensurability is an equivalence relation. -/
theorem Commensurable.equivalence : Equivalence (Commensurable (R := R) (M := M)) :=
  ⟨.refl, .symm, .trans⟩

/-- A submodule between two commensurable submodules is commensurable with the smaller one, and
hence, by transitivity, with the larger one. -/
theorem Commensurable.of_le_of_le (h : A.Commensurable C) (hAB : A ≤ B) (hBC : B ≤ C) :
    A.Commensurable B := by
  rw [commensurable_iff_of_le hAB, ← length_ne_top_iff]
  exact ne_top_of_le_ne_top (commensurable_iff_length_ne_top.1 h).2
    (length_quotient_comap_subtype_mono hBC A)

/-- Product submodules are commensurable precisely when both pairs of factors are. -/
@[simp] theorem commensurable_prod_iff {S T : Submodule R N} :
    (A.prod S).Commensurable (B.prod T) ↔ A.Commensurable B ∧ S.Commensurable T := by
  simp only [commensurable_iff_length_ne_top, length_quotient_comap_subtype_prod, ne_eq,
    ENat.add_eq_top, not_or]
  exact and_and_and_comm

/-- Products of commensurable pairs are commensurable. -/
theorem Commensurable.prod {S T : Submodule R N} (h : A.Commensurable B)
    (k : S.Commensurable T) : (A.prod S).Commensurable (B.prod T) :=
  commensurable_prod_iff.mpr ⟨h, k⟩

/-- Intersections of commensurable submodules are commensurable: if `A` and `B` are commensurable
and `C` and `D` are commensurable, then so are `A ⊓ C` and `B ⊓ D`. -/
theorem Commensurable.inf {D : Submodule R M} (hAB : A.Commensurable B) (hCD : C.Commensurable D) :
    (A ⊓ C).Commensurable (B ⊓ D) := by
  -- It suffices to change one of the two submodules at a time.
  have key {X Y : Submodule R M} (h : X.Commensurable Y) (P : Submodule R M) :
      (X ⊓ P).Commensurable (Y ⊓ P) := by
    rw [commensurable_iff_length_ne_top] at h ⊢
    rw [comap_inf, comap_inf, comap_subtype_eq_top.2 inf_le_right,
      comap_subtype_eq_top.2 inf_le_right, inf_top_eq, inf_top_eq]
    exact ⟨ne_top_of_le_ne_top h.1 (length_quotient_comap_subtype_mono inf_le_left Y),
      ne_top_of_le_ne_top h.2 (length_quotient_comap_subtype_mono inf_le_left X)⟩
  refine (key hAB C).trans ?_
  rw [inf_comm B C, inf_comm B D]
  exact key hCD B

/-- The intersection of two submodules commensurable with `C` is commensurable with `C`. -/
theorem Commensurable.inf_left (hAC : A.Commensurable C) (hBC : B.Commensurable C) :
    (A ⊓ B).Commensurable C := by
  simpa only [inf_idem] using hAC.inf hBC

/-- A submodule commensurable with `B` and with `C` is commensurable with their intersection. -/
theorem Commensurable.inf_right (hAB : A.Commensurable B) (hAC : A.Commensurable C) :
    A.Commensurable (B ⊓ C) :=
  (hAB.symm.inf_left hAC.symm).symm

/-- Adding a submodule of finite length does not change the commensurability class. -/
theorem commensurable_sup_of_isFiniteLength (A : Submodule R M) (hC : IsFiniteLength R C) :
    A.Commensurable (A ⊔ C) := by
  rw [commensurable_iff_of_le le_sup_left, ← length_ne_top_iff]
  exact ne_top_of_le_ne_top (length_ne_top_iff.2 hC) (length_quotient_sup_comap_subtype_le A C)

/-- The preimages of commensurable submodules under a linear map are commensurable. -/
theorem Commensurable.comap (h : A.Commensurable B) (f : N →ₗ[R] M) :
    (A.comap f).Commensurable (B.comap f) := by
  rw [commensurable_iff_length_ne_top] at *
  exact ⟨ne_top_of_le_ne_top h.1 (length_quotient_comap_comap_le f B A),
    ne_top_of_le_ne_top h.2 (length_quotient_comap_comap_le f A B)⟩

/-- If `f⁻¹(A)` is commensurable with `A`, then `f⁻¹(B)` is commensurable with `B` for every `B`
commensurable with `A`. -/
theorem Commensurable.comap_self {f : M →ₗ[R] M} (hA : (A.comap f).Commensurable A)
    (h : A.Commensurable B) : (B.comap f).Commensurable B :=
  ((h.comap f).symm.trans hA).trans h

section RestrictScalars

variable (S : Type*) {O M : Type*} [CommRing S] [CommRing O] [IsLocalRing S] [IsLocalRing O]
  [Algebra S O] [IsLocalHom (algebraMap S O)] [AddCommGroup M] [Module S M] [Module O M]
  [IsScalarTower S O M]

/-- Commensurable `O`-submodules remain commensurable over `S`, when `S → O` is a local
homomorphism with finite residue extension. -/
theorem Commensurable.restrictScalars
    [Module.Finite (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField O)]
    {A B : Submodule O M} (h : A.Commensurable B) :
    (A.restrictScalars S).Commensurable (B.restrictScalars S) := by
  rw [commensurable_iff_length_ne_top] at *
  simp only [length_quotient_comap_subtype_restrictScalars]
  exact ⟨WithTop.mul_ne_top h.1 length_ne_top, WithTop.mul_ne_top h.2 length_ne_top⟩

end RestrictScalars

end Submodule
