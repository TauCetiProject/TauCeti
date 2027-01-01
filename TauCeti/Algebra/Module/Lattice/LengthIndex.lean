/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Algebra.Module.Submodule.Commensurable
public import TauCeti.RingTheory.Length.Determinant
import TauCeti.RingTheory.Length.Free
import TauCeti.RingTheory.Length.Finiteness
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.RingTheory.LocalRing.CovBy
import TauCeti.RingTheory.OrderOfVanishing.Basic

/-!
# The length index of two lattices

For submodules `A`, `B` of a module over a ring `R`, `Submodule.lengthIndex A B` is the integer
`length (A / (A ⊓ B)) - length (B / (A ⊓ B))`, each length read through `ENat.toNat`.
For full lattices `A`, `B` in a vector space `V` over the fraction field `K` of a Noetherian domain
`O` of dimension at most one (for instance a discrete valuation ring) both lengths are finite, and
this is the index `idx(A, B)` of the lattices: it may be computed with any full lattice
`D ≤ A ⊓ B` in place of `A ⊓ B`, it equals `length (A / B)` when `B ≤ A`, and it is additive with
no inclusion among the lattices. Below `v(x)` is `WithZero.log (Ring.ordFrac O x)`; when `O` is a
discrete valuation ring this is its normalized valuation, with `v(ϖ) = 1` for a uniformizer `ϖ`
(`Ring.ordFrac_eq_valuation_inv`, `Ring.ordFrac_irreducible`), so the formulas read
`idx(A, gA) = v(det g)` and `idx(A, aA) = v(a) · dim V`. For `ℤ`-lattices,
`Submodule.IsFullLattice.isFiniteRelIndex` gives finiteness of the relative index measured by
cardinality. Length also works over a discrete valuation ring with infinite residue field.

## Main definitions

* `Submodule.lengthIndex`: the index `idx(A, B) ∈ ℤ`.

## Main statements

* `Submodule.isFiniteLength_quotient_comap_subtype`: `A ⧸ (A ⊓ D)` has finite length for `A`
  finitely generated and `D` a full lattice.
* `Submodule.lengthIndex_eq_sub`: the index may be computed with any full lattice `D ≤ A ⊓ B`.
* `Submodule.lengthIndex_of_le`, `Submodule.neg_lengthIndex`: `idx(A, B) = length (A / B)` for
  `B ≤ A`, and `idx(B, A) = -idx(A, B)`.
* `Submodule.covBy_iff_le_and_lengthIndex_eq_one`: `B ⋖ A` means `B ≤ A` and `idx(A, B) = 1`.
* `Submodule.exists_covBy_covBy_iff`: there is an `N` with `B ⋖ N ⋖ A` exactly when `B ≤ A` and
  `idx(A, B) = 2`.
* `Submodule.existsUnique_covBy_covBy`: over a local ring with maximal ideal `𝔪`, this `N` is unique
  if `B` does not contain `𝔪 A`.
* `Submodule.lengthIndex_add_lengthIndex`: `idx(A, B) + idx(B, C) = idx(A, C)`.
* `Submodule.Commensurable.lengthIndex_eq_sub`,
  `Submodule.Commensurable.lengthIndex_add_lengthIndex`: the same two statements for commensurable
  submodules over any ring. Two full lattices are commensurable
  (`Submodule.IsFullLattice.commensurable`).
* `Submodule.Commensurable.lengthIndex_prod`: indices add under products of commensurable pairs.
* `Submodule.lengthIndex_eq_finrank_sub`: over a division ring the index is the relative dimension.
* `Submodule.lengthIndex_restrictScalars`: restricting scalars along a local homomorphism
  multiplies the index by the residue degree.
* `Submodule.lengthIndex_pos_of_lt`: the index of a proper full sublattice is positive.
* `Submodule.eq_of_le_of_lengthIndex_eq`: nested full lattices with the same index relative to a
  third full lattice are equal.
* `Submodule.lengthIndex_mono_left`, `Submodule.lengthIndex_anti_right`: the index increases in its
  first argument and decreases in its second.
* `Submodule.lengthIndex_map`: semilinear injections over ring surjections preserve the index.
* `Submodule.lengthIndex_map_right_self_eq_log_ordFrac_det`: `idx(A, gA) = v(det g)`.
* `Submodule.lengthIndex_map_right_eq_log_ordFrac_det_toMatrix`: for an isomorphism `e : V ≃ W`,
  the index `idx(M, eL)` is the order of the determinant in bases of the full lattices `L` and `M`.
* `Submodule.lengthIndex_smul_right_self`: `idx(A, aA) = v(a) · dim V` for `a ∈ Kˣ`.
* `Submodule.length_quotient_le_of_smul_mem`: for full lattices `X ≤ A`, a submodule `Y` and a
  nonzero `a ∈ O` with `a X ⊆ Y`, `length (A / (A ⊓ Y)) ≤ length (A / X) + v(a) · dim V`.
* `Submodule.lengthIndex_inv_smul_inf`: `idx(t⁻¹B ⊓ W, B ⊓ W) = v(t) · dim W` for a subspace `W`.
* `Submodule.lengthIndex_inf_mono`, `Submodule.lengthIndex_inf_le`: for `B ≤ A`, the index of
  `B ⊓ P` in `A ⊓ P` increases with the submodule `P` and is at most `idx(A, B)`.
* `Submodule.Commensurable.lengthIndex_inf_add_lengthIndex_inf`,
  `Submodule.lengthIndex_inf_add_lengthIndex_inf`: the index is additive on the intersections of
  three commensurable submodules, for instance three full lattices, with a submodule.
* `Submodule.lengthIndex_inf_sub_lengthIndex_inf_le_log_ordFrac_mul`: if `tA ≤ B`, then
  `idx(A ⊓ Q, B ⊓ Q) - idx(A ⊓ P, B ⊓ P) ≤ v(t) · (dim Q - dim P)` for subspaces `P ≤ Q`.
* `Submodule.lengthIndex_inf_le_log_ordFrac_mul_finrank_add`: for every subspace `W` and `t ∈ Kˣ`,
  `idx(A ⊓ W, B ⊓ W) ≤ v(t) · dim W + length ((tA + B) / B)`; with `t = ϖ ^ d` this is
  `Submodule.lengthIndex_inf_le_mul_finrank_add`, the bound of the index on subspaces.

## References

The bound `idx(A ⊓ W, B ⊓ W) ≤ d · dim W + length ((ϖ ^ d A + B) / B)` for every subspace `W` and
every integer `d` is the form in which L. Alpöge's Lean formalization of the Riemann hypothesis for
Dirichlet L-functions (https://github.com/leanprover-community/riemann-hypothesis) uses the index
of two lattices over a discrete valuation ring.
-/

public section

open Module TauCeti
open scoped Pointwise

namespace Submodule

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]

/-- The **index** `idx(A, B)` of two submodules: the length of `A ⧸ (A ⊓ B)` minus the length of
`B ⧸ (A ⊓ B)`, each length read in `ℕ` through `ENat.toNat` (so an infinite length counts as
`0`). For full lattices over a Noetherian domain of dimension at most one both lengths are finite,
and `Submodule.lengthIndex_eq_sub` computes the index with any full lattice `D ≤ A ⊓ B`. -/
noncomputable def lengthIndex (A B : Submodule R M) : ℤ :=
  (length R (A ⧸ B.comap A.subtype)).toNat - (length R (B ⧸ A.comap B.subtype)).toNat

/-- The defining formula of `Submodule.lengthIndex`. -/
theorem lengthIndex_def (A B : Submodule R M) :
    lengthIndex A B = ((length R (A ⧸ B.comap A.subtype)).toNat : ℤ) -
      (length R (B ⧸ A.comap B.subtype)).toNat := by
  rw [lengthIndex]

/-- The index is antisymmetric: `idx(B, A) = -idx(A, B)`. -/
theorem neg_lengthIndex (A B : Submodule R M) : -lengthIndex A B = lengthIndex B A := by
  rw [lengthIndex_def, lengthIndex_def, neg_sub]

/-- For `B ≤ A`, the index of `B` in `A` is the length of `A ⧸ B`. -/
theorem lengthIndex_of_le {A B : Submodule R M} (h : B ≤ A) :
    lengthIndex A B = (length R (A ⧸ B.comap A.subtype)).toNat := by
  rw [lengthIndex_def, comap_subtype_eq_top.2 h,
    length_eq_zero (M := ↥B ⧸ (⊤ : Submodule R B)), ENat.toNat_zero, Nat.cast_zero, sub_zero]

/-- The index of a submodule in itself is `0`. -/
@[simp]
theorem lengthIndex_self (A : Submodule R M) : lengthIndex A A = 0 := by
  rw [lengthIndex_def, sub_self]

/-- The index of a submodule of `A` in `A` is nonnegative. -/
theorem lengthIndex_nonneg {A B : Submodule R M} (h : B ≤ A) : 0 ≤ lengthIndex A B := by
  rw [lengthIndex_of_le h]
  exact Nat.cast_nonneg _

/-- A submodule `B` is covered by `A` exactly when it is a submodule of `A` of index `1`. -/
theorem covBy_iff_le_and_lengthIndex_eq_one {A B : Submodule R M} :
    B ⋖ A ↔ B ≤ A ∧ lengthIndex A B = 1 := by
  refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨h, h₁⟩ ↦ ?_⟩
  · have := (covBy_iff_quot_is_simple h.le).1 h
    simp [lengthIndex_of_le h.le, length_eq_one]
  · rw [lengthIndex_of_le h, Nat.cast_eq_one, ENat.toNat_eq_iff one_ne_zero, Nat.cast_one] at h₁
    exact (covBy_iff_quot_is_simple h).2 (length_eq_one_iff.1 h₁)

/-- There is a submodule `N` with `B ⋖ N ⋖ A` exactly when `B` is a submodule of `A` of
index `2`. -/
theorem exists_covBy_covBy_iff {A B : Submodule R M} :
    (∃ N, B ⋖ N ∧ N ⋖ A) ↔ B ≤ A ∧ lengthIndex A B = 2 := by
  have key {N : Submodule R M} (hBN : B ⋖ N) (hNA : N ≤ A) :
      length R (A ⧸ B.comap A.subtype) = 1 + length R (A ⧸ N.comap A.subtype) := by
    rw [length_quotient_comap_subtype_eq_add hBN.le hNA,
      length_eq_one_iff.2 ((covBy_iff_quot_is_simple hBN.le).1 hBN)]
  refine ⟨fun ⟨N, hBN, hNA⟩ ↦ ⟨hBN.le.trans hNA.le, ?_⟩, fun ⟨hBA, h⟩ ↦ ?_⟩
  · rw [lengthIndex_of_le (hBN.le.trans hNA.le), key hBN hNA.le,
      length_eq_one_iff.2 ((covBy_iff_quot_is_simple hNA.le).1 hNA), one_add_one_eq_two]
    simp
  · rw [lengthIndex_of_le hBA] at h
    replace h := (ENat.toNat_eq_iff two_ne_zero).1 (by exact_mod_cast h)
    -- The interval from `B` to `A` satisfies the descending chain condition and is not a point.
    have hfin : IsFiniteLength R (A ⧸ B.comap A.subtype) := length_ne_top_iff.1 (by simp [h])
    have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hfin).2
    let e := iccOrderIsoQuotientOfMapEq (B.comap A.subtype)
      (by rw [map_comap_subtype, inf_eq_right.2 hBA])
    have : WellFoundedLT (Set.Icc B A) := e.toOrderEmbedding.wellFoundedLT
    obtain ⟨⟨N, hBN, hNA⟩, hN⟩ := exists_covBy_of_wellFoundedLT
      (a := (⟨B, le_rfl, hBA⟩ : Set.Icc B A)) fun hmax ↦ by
        have : A = B := le_antisymm (hmax (b := ⟨A, hBA, le_rfl⟩) hBA) hBA
        subst this
        simp [comap_subtype_self] at h
    have hBN' : B ⋖ N := Set.OrdConnected.coe_covBy_coe.2 hN
    rw [key hBN' hNA] at h
    refine ⟨N, hBN', (covBy_iff_quot_is_simple hNA).2 (length_eq_one_iff.1 ?_)⟩
    exact ENat.add_right_injective_of_ne_top ENat.one_ne_top (h.trans one_add_one_eq_two.symm)

/-- **The cyclic fibre.** Over a local ring with maximal ideal `𝔪`, let `B` be a submodule of `A` of
index `2` that does not contain `𝔪 A`, so that `A / B` is cyclic. Then there is exactly one
submodule `N` with `B ⋖ N ⋖ A`. It is `B + 𝔪 A`, by
`Submodule.eq_sup_maximalIdeal_smul_of_covBy_of_covBy`. -/
theorem existsUnique_covBy_covBy {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] {A B : Submodule R M} (hBA : B ≤ A) (h : lengthIndex A B = 2)
    (h𝔪 : ¬ IsLocalRing.maximalIdeal R • A ≤ B) : ∃! N : Submodule R M, B ⋖ N ∧ N ⋖ A := by
  refine existsUnique_of_exists_of_unique (exists_covBy_covBy_iff.2 ⟨hBA, h⟩) fun N₁ N₂ h₁ h₂ ↦ ?_
  rw [eq_sup_maximalIdeal_smul_of_covBy_of_covBy h₁.1 h₁.2 h𝔪,
    eq_sup_maximalIdeal_smul_of_covBy_of_covBy h₂.1 h₂.2 h𝔪]

/-- The index of `B` in `A` is at most the length of `A ⧸ (A ⊓ B)`. -/
theorem lengthIndex_le (A B : Submodule R M) :
    lengthIndex A B ≤ (length R (A ⧸ B.comap A.subtype)).toNat := by
  rw [lengthIndex_def]
  exact sub_le_self _ (Nat.cast_nonneg _)

/-- An injective semilinear map over a surjective ring homomorphism preserves the index. -/
theorem lengthIndex_map {S : Type*} [Ring S] [Module S N] {σ : R →+* S}
    [RingHomSurjective σ] {f : M →ₛₗ[σ] N}
    (hf : Function.Injective f) (A B : Submodule R M) :
    lengthIndex (A.map f) (B.map f) = lengthIndex A B := by
  rw [lengthIndex_def, lengthIndex_def, length_quotient_comap_subtype_map hf,
    length_quotient_comap_subtype_map hf]

/-- The length index of a product of commensurable pairs is the sum of the two indices. -/
theorem Commensurable.lengthIndex_prod {P : Type*} [AddCommGroup P] [Module R P]
    {A B : Submodule R M} {C D : Submodule R P}
    (h : A.Commensurable B) (k : C.Commensurable D) :
    (A.prod C).lengthIndex (B.prod D) = A.lengthIndex B + C.lengthIndex D := by
  obtain ⟨h₁, h₂⟩ := commensurable_iff_length_ne_top.mp h
  obtain ⟨k₁, k₂⟩ := commensurable_iff_length_ne_top.mp k
  simp only [lengthIndex_def, length_quotient_comap_subtype_prod, ENat.toNat_add h₁ k₁,
    ENat.toNat_add h₂ k₂, Nat.cast_add]
  exact (sub_add_sub_comm ..).symm

/-- Over a division ring the index is the relative dimension
`dim (A ⧸ (A ⊓ B)) - dim (B ⧸ (A ⊓ B))`. -/
theorem lengthIndex_eq_finrank_sub {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (A B : Submodule K V) :
    lengthIndex A B =
      (finrank K (A ⧸ B.comap A.subtype) : ℤ) - finrank K (B ⧸ A.comap B.subtype) := by
  rw [lengthIndex_def, toNat_length_eq_finrank, toNat_length_eq_finrank]

/-- **The index does not depend on the auxiliary submodule.** For any `D ≤ A ⊓ B` commensurable
with `A` and `B`, `idx(A, B) = length (A ⧸ D) - length (B ⧸ D)`. -/
theorem Commensurable.lengthIndex_eq_sub {A B D : Submodule R M} (hA : D.Commensurable A)
    (hB : D.Commensurable B) (hDA : D ≤ A) (hDB : D ≤ B) :
    lengthIndex A B = ((length R (A ⧸ D.comap A.subtype)).toNat : ℤ) -
      (length R (B ⧸ D.comap B.subtype)).toNat := by
  have hAB := commensurable_iff_length_ne_top.1 (hA.symm.trans hB)
  have hE := (commensurable_iff_length_ne_top.1
    (hA.of_le_of_le (le_inf hDA hDB) inf_le_left)).2
  have hA := length_quotient_comap_subtype_eq_add (le_inf hDA hDB) (inf_le_left : A ⊓ B ≤ A)
  have hB := length_quotient_comap_subtype_eq_add (le_inf hDA hDB) (inf_le_right : A ⊓ B ≤ B)
  rw [comap_inf, comap_subtype_self, top_inf_eq] at hA
  rw [comap_inf, comap_subtype_self, inf_top_eq] at hB
  rw [lengthIndex_def, hA, hB, ENat.toNat_add hE hAB.1, ENat.toNat_add hE hAB.2]
  push_cast
  ring

/-- **Additivity of the index** on commensurable submodules:
`idx(A, B) + idx(B, C) = idx(A, C)`. -/
theorem Commensurable.lengthIndex_add_lengthIndex {A B C : Submodule R M}
    (hAB : A.Commensurable B) (hBC : B.Commensurable C) :
    lengthIndex A B + lengthIndex B C = lengthIndex A C := by
  have hB : (A ⊓ B ⊓ C).Commensurable B := (hAB.inf_left (.refl B)).inf_left hBC.symm
  have hA := hB.trans hAB.symm
  have hC := hB.trans hBC
  have hDA : A ⊓ B ⊓ C ≤ A := inf_le_left.trans inf_le_left
  have hDB : A ⊓ B ⊓ C ≤ B := inf_le_left.trans inf_le_right
  rw [hA.lengthIndex_eq_sub hB hDA hDB, hB.lengthIndex_eq_sub hC hDB inf_le_right,
    hA.lengthIndex_eq_sub hC hDA inf_le_right]
  ring

/-- The index is additive on the intersections of three commensurable submodules with a submodule
`P`: `idx(A ⊓ P, B ⊓ P) + idx(B ⊓ P, C ⊓ P) = idx(A ⊓ P, C ⊓ P)`. -/
theorem Commensurable.lengthIndex_inf_add_lengthIndex_inf {A B C : Submodule R M}
    (hAB : A.Commensurable B) (hBC : B.Commensurable C) (P : Submodule R M) :
    lengthIndex (A ⊓ P) (B ⊓ P) + lengthIndex (B ⊓ P) (C ⊓ P) = lengthIndex (A ⊓ P) (C ⊓ P) :=
  (hAB.inf (.refl P)).lengthIndex_add_lengthIndex (hBC.inf (.refl P))

end Ring

section RestrictScalars

variable {S O M : Type*} [CommRing S] [CommRing O] [IsLocalRing S] [IsLocalRing O] [Algebra S O]
  [IsLocalHom (algebraMap S O)] [AddCommGroup M] [Module S M] [Module O M] [IsScalarTower S O M]

variable (S) in
/-- Restricting scalars along a local homomorphism `S → O` multiplies the index of two submodules
by the residue degree. -/
theorem lengthIndex_restrictScalars (A B : Submodule O M) :
    lengthIndex (A.restrictScalars S) (B.restrictScalars S) = lengthIndex A B *
      finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField O) := by
  simp only [lengthIndex_def, length_quotient_comap_subtype_restrictScalars, ENat.toNat_mul,
    toNat_length_eq_finrank]
  push_cast
  ring

end RestrictScalars

section Lattice

variable {O : Type*} (K : Type*) {V : Type*} [CommRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- `gL` is a full lattice when `det g ≠ 0`, since `g` is then surjective
(`Submodule.isFullLattice_map`). -/
private theorem isFullLattice_map_of_det_ne_zero (L : Submodule O V) [L.IsFullLattice K]
    {g : V →ₗ[K] V} (hg : LinearMap.det g ≠ 0) : (L.map (g.restrictScalars O)).IsFullLattice K :=
  have : Module.Finite K V := Module.Finite.of_isFullLattice L
  isFullLattice_map L g
    ((Module.End.isUnit_iff g).1 ((LinearMap.isUnit_iff_isUnit_det g).2 hg.isUnit)).2

variable [IsNoetherianRing O] [Ring.KrullDimLE 1 O]

/-- For a finitely generated `A` and a full lattice `D`, the quotient `A ⧸ (A ⊓ D)` has finite
length. -/
theorem isFiniteLength_quotient_comap_subtype {A : Submodule O V} (hA : A.FG) (D : Submodule O V)
    [D.IsFullLattice K] : IsFiniteLength O (A ⧸ D.comap A.subtype) := by
  have : IsDomain O := (IsFractionRing.injective O K).isDomain _
  have : Module.Finite O A := Module.Finite.iff_fg.2 hA
  obtain ⟨c, hc, hcD⟩ := IsLattice.exists_ne_zero_forall_smul_mem K D
    (IsFullLattice.span_eq_top (A := K) (M := D)) hA
  refine TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator
    (Module.mem_annihilator.2 fun y ↦ ?_) (mem_nonZeroDivisors_of_ne_zero hc)
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.mk_surjective _ y
  exact (Quotient.mk_eq_zero _).2 (hcD x hx)

/-- For a finitely generated `A` and a full lattice `D`, the length of `A ⧸ (A ⊓ D)` is
finite. -/
theorem length_quotient_comap_subtype_ne_top {A : Submodule O V} (hA : A.FG) (D : Submodule O V)
    [D.IsFullLattice K] : length O (A ⧸ D.comap A.subtype) ≠ ⊤ :=
  length_ne_top_iff.2 (isFiniteLength_quotient_comap_subtype K hA D)

/-- Two full lattices are commensurable. -/
theorem IsFullLattice.commensurable (A B : Submodule O V) [A.IsFullLattice K]
    [B.IsFullLattice K] : A.Commensurable B :=
  commensurable_def.2 ⟨isFiniteLength_quotient_comap_subtype K (IsLattice.fg K A) B,
    isFiniteLength_quotient_comap_subtype K (IsLattice.fg K B) A⟩

/-- **The index does not depend on the auxiliary lattice.** For full lattices `A`, `B` and any full
lattice `D ≤ A ⊓ B`, `idx(A, B) = length (A ⧸ D) - length (B ⧸ D)`. -/
theorem lengthIndex_eq_sub {A B D : Submodule O V} [A.IsFullLattice K] [B.IsFullLattice K]
    [D.IsFullLattice K] (hDA : D ≤ A) (hDB : D ≤ B) :
    lengthIndex A B = ((length O (A ⧸ D.comap A.subtype)).toNat : ℤ) -
      (length O (B ⧸ D.comap B.subtype)).toNat :=
  (IsFullLattice.commensurable K D A).lengthIndex_eq_sub (IsFullLattice.commensurable K D B)
    hDA hDB

/-- **Additivity of the index**, with no inclusion among the three full lattices:
`idx(A, B) + idx(B, C) = idx(A, C)`. -/
theorem lengthIndex_add_lengthIndex (A B C : Submodule O V) [A.IsFullLattice K]
    [B.IsFullLattice K] [C.IsFullLattice K] :
    lengthIndex A B + lengthIndex B C = lengthIndex A C :=
  (IsFullLattice.commensurable K A B).lengthIndex_add_lengthIndex
    (IsFullLattice.commensurable K B C)

/-- The index of a proper full sublattice `B < A` is positive. -/
theorem lengthIndex_pos_of_lt {A B : Submodule O V} (hA : A.FG) [B.IsFullLattice K] (h : B < A) :
    0 < lengthIndex A B := by
  rw [lengthIndex_of_le h.le]
  -- The quotient `A ⧸ B` is nontrivial since `B < A`, and of finite length since `A` is f.g.
  have h0 : length O (A ⧸ B.comap A.subtype) ≠ 0 := by
    rw [ne_eq, length_eq_zero_iff, Submodule.Quotient.subsingleton_iff, comap_subtype_eq_top]
    exact h.not_ge
  exact_mod_cast ENat.toNat_pos h0 (length_quotient_comap_subtype_ne_top K hA B)

/-- A full sublattice `B ≤ A` with the same index as `A` relative to a full lattice `C` is `A`. -/
theorem eq_of_le_of_lengthIndex_eq {A B C : Submodule O V} [A.IsFullLattice K]
    [B.IsFullLattice K] [C.IsFullLattice K] (hBA : B ≤ A)
    (h : lengthIndex C A = lengthIndex C B) : B = A :=
  hBA.eq_of_not_lt fun hlt ↦ by
    have hpos := lengthIndex_pos_of_lt K (IsLattice.fg K A) hlt
    have hadd := lengthIndex_add_lengthIndex K C A B
    omega

/-- Enlarging the first lattice from `A` to `A' ≥ A` adds `length (A' ⧸ A)` to the index. -/
theorem lengthIndex_eq_lengthIndex_add {A A' : Submodule O V} (B : Submodule O V)
    [A.IsFullLattice K] [A'.IsFullLattice K] [B.IsFullLattice K] (h : A ≤ A') :
    lengthIndex A' B = lengthIndex A B + (length O (A' ⧸ A.comap A'.subtype)).toNat := by
  rw [← lengthIndex_add_lengthIndex K A' A B, lengthIndex_of_le h, add_comm]

/-- The index increases in its first argument, for full lattices `A ≤ A'` and any submodule
`B`. -/
theorem lengthIndex_mono_left {A A' : Submodule O V} (B : Submodule O V) [A.IsFullLattice K]
    [A'.IsFullLattice K] (h : A ≤ A') : lengthIndex A B ≤ lengthIndex A' B := by
  -- Filter `A' ⧸ (A ⊓ B)` through `A` and through `A' ⊓ B`, and `B ⧸ (A ⊓ B)` through `A' ⊓ B`.
  have hAB : A ⊓ B ≤ A' ⊓ B := inf_le_inf_right B h
  have hx := length_quotient_comap_subtype_eq_add (inf_le_left : A ⊓ B ≤ A) h
  have hx' := length_quotient_comap_subtype_eq_add hAB (inf_le_left : A' ⊓ B ≤ A')
  have hy := length_quotient_comap_subtype_eq_add hAB (inf_le_right : A' ⊓ B ≤ B)
  have e₁ (X Y Z : Submodule O V) (hZ : Z ≤ Y) : (X ⊓ Y).comap Z.subtype = X.comap Z.subtype := by
    rw [comap_inf, comap_subtype_eq_top.2 hZ, inf_top_eq]
  have e₂ (X Y Z : Submodule O V) (hZ : Z ≤ X) : (X ⊓ Y).comap Z.subtype = Y.comap Z.subtype := by
    rw [comap_inf, comap_subtype_eq_top.2 hZ, top_inf_eq]
  rw [e₂ A B A le_rfl] at hx
  rw [e₁ A B (A' ⊓ B) inf_le_right, e₂ A' B A' le_rfl] at hx'
  rw [e₁ A B B le_rfl, e₁ A B (A' ⊓ B) inf_le_right, e₁ A' B B le_rfl] at hy
  -- The middle term `(A' ⊓ B) ⧸ (A ⊓ B)` embeds in `A' ⧸ A`, which has finite length.
  have hm := length_quotient_comap_subtype_mono (inf_le_left : A' ⊓ B ≤ A') A
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.1
    (length_quotient_comap_subtype_ne_top K (IsLattice.fg K A') A)
  rw [← hl] at hx hm
  obtain ⟨m, hm'⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top l) hm)
  rw [← hm'] at hx' hy hm
  rw [lengthIndex_def, lengthIndex_def]
  rw [hx] at hx'
  have hml : m ≤ l := by exact_mod_cast hm
  clear hx hm hm' hl e₁ e₂
  generalize length O (↥A ⧸ B.comap A.subtype) = x at *
  generalize length O (↥A' ⧸ B.comap A'.subtype) = x' at *
  generalize length O (↥B ⧸ A.comap B.subtype) = y at *
  generalize length O (↥B ⧸ A'.comap B.subtype) = y' at *
  -- Now `x + l = m + x'` and `y = m + y'` with `m ≤ l`; check each finite or infinite case.
  subst hy
  induction y' using ENat.recTopCoe <;> induction x using ENat.recTopCoe <;>
    induction x' using ENat.recTopCoe <;>
    simp only [← ENat.natCast_add, top_add, add_top, ENat.toNat_top, ENat.toNat_natCast,
      ENat.natCast_inj, ENat.top_ne_natCast, ENat.natCast_ne_top] at hx' ⊢ <;> omega

/-- The index decreases in its second argument, for any submodule `A` and full lattices
`B ≤ B'`. -/
theorem lengthIndex_anti_right (A : Submodule O V) {B B' : Submodule O V} [B.IsFullLattice K]
    [B'.IsFullLattice K] (h : B ≤ B') : lengthIndex A B' ≤ lengthIndex A B := by
  rw [← neg_lengthIndex B' A, ← neg_lengthIndex B A, neg_le_neg_iff]
  exact lengthIndex_mono_left K A h

/-- For a `K`-linear `φ` with nonzero determinant mapping the full lattice `L` into itself,
`idx(L, φL) = v(det φ)`, with `v = log ∘ Ring.ordFrac O`. -/
private theorem lengthIndex_map_right_self_eq_log_ordFrac_det_of_mapsTo [Nontrivial O]
    (L : Submodule O V) [L.IsFullLattice K] {φ : V →ₗ[K] V} (hφL : ∀ x ∈ L, φ x ∈ L)
    (hφ : LinearMap.det φ ≠ 0) :
    lengthIndex L (L.map (φ.restrictScalars O)) =
      WithZero.log (Ring.ordFrac O (LinearMap.det φ)) := by
  have : IsDomain O := (IsFractionRing.injective O K).isDomain _
  have := isFullLattice_map_of_det_ne_zero K L hφ
  have hle : L.map (φ.restrictScalars O) ≤ L := map_le_iff_le_comap.2 hφL
  have hφL' : ∀ x ∈ L, φ.restrictScalars O x ∈ L := hφL
  have hr : LinearMap.range ((φ.restrictScalars O).restrict hφL') =
      (L.map (φ.restrictScalars O)).comap L.subtype := by
    rw [LinearMap.range_eq_map, LinearMap.map_restrict, map_subtype_top]
  have hn : length O (L ⧸ LinearMap.range ((φ.restrictScalars O).restrict hφL')) =
      (length O (L ⧸ (L.map (φ.restrictScalars O)).comap L.subtype)).toNat := by
    rw [hr, ENat.natCast_toNat (length_quotient_comap_subtype_ne_top K (IsLattice.fg K L) _)]
  rw [lengthIndex_of_le hle, LinearMap.ordFrac_det_eq_coe_of_length_eq φ L (IsLattice.fg K L)
    IsFullLattice.span_eq_top hφL hφ hn]
  exact (WithZero.log_exp _).symm

/-- **The index of a translate is the valuation of the determinant.** For a full lattice `L` and
a `K`-linear `g` with nonzero determinant, `idx(L, gL) = v(det g)`, with
`v = log ∘ Ring.ordFrac O`. -/
theorem lengthIndex_map_right_self_eq_log_ordFrac_det [Nontrivial O] (L : Submodule O V)
    [L.IsFullLattice K] {g : V →ₗ[K] V} (hg : LinearMap.det g ≠ 0) :
    lengthIndex L (L.map (g.restrictScalars O)) =
      WithZero.log (Ring.ordFrac O (LinearMap.det g)) := by
  have : IsDomain O := (IsFractionRing.injective O K).isDomain _
  have : Module.Finite K V := Module.Finite.of_isFullLattice L
  set M := L.map (g.restrictScalars O)
  have : M.IsFullLattice K := isFullLattice_map_of_det_ne_zero K L hg
  obtain ⟨c, hc, hcM⟩ := IsLattice.exists_ne_zero_forall_smul_mem K L
    (IsFullLattice.span_eq_top (A := K) (M := L)) (IsLattice.fg K M)
  -- `ψ` is multiplication by `c`; it maps `M` into itself, and `ψ ∘ g` maps `L` into itself.
  set ψ : V →ₗ[K] V := algebraMap O K c • LinearMap.id
  have hψ : LinearMap.det ψ ≠ 0 := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hc)
  have hψM : ∀ x ∈ M, ψ x ∈ M := fun x hx ↦ by simpa [ψ, algebraMap_smul] using M.smul_mem c hx
  have hψgL : ∀ x ∈ L, (ψ ∘ₗ g) x ∈ L := fun x hx ↦ by
    simpa [ψ, algebraMap_smul] using hcM _ (mem_map_of_mem hx)
  have h₁ := lengthIndex_map_right_self_eq_log_ordFrac_det_of_mapsTo K L hψgL
    (by rw [LinearMap.det_comp]; exact mul_ne_zero hψ hg)
  have h₂ := lengthIndex_map_right_self_eq_log_ordFrac_det_of_mapsTo K M hψM hψ
  have := isFullLattice_map_of_det_ne_zero K M hψ
  rw [LinearMap.restrictScalars_comp, map_comp, ← lengthIndex_add_lengthIndex K L M, h₂,
    LinearMap.det_comp, map_mul, WithZero.log_mul (by simpa using hψ) (by simpa using hg)] at h₁
  linarith

/-- For an isomorphism between two spaces with full lattices, the index of the image
in the target is the order of the determinant in any pair of lattice bases. -/
theorem lengthIndex_map_right_eq_log_ordFrac_det_toMatrix [Nontrivial O] {W : Type*}
    [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]
    {L : Submodule O V} {M : Submodule O W} [L.IsFullLattice K] [M.IsFullLattice K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι O L) (c : Basis ι O M)
    (e : V ≃ₗ[K] W) :
    M.lengthIndex (L.map (e.toLinearMap.restrictScalars O)) =
      WithZero.log (Ring.ordFrac O (LinearMap.toMatrix
        (b.extendOfIsFullLattice K) (c.extendOfIsFullLattice K) e.toLinearMap).det) := by
  let B := b.extendOfIsFullLattice K
  let C := c.extendOfIsFullLattice K
  -- Identify the target frame with the source frame so the composite acts on one lattice.
  have := Module.Free.of_basis c
  let f := (c.equiv b (Equiv.refl ι)).extendOfIsFullLattice (K := K)
  have hf : M.map (f.toLinearMap.restrictScalars O) = L :=
    LinearEquiv.extendOfIsFullLattice_map _
  have h := lengthIndex_map_right_self_eq_log_ordFrac_det K M
    (f.trans e).isUnit_det'.ne_zero
  have he : LinearMap.toMatrix C C (f.trans e).toLinearMap =
      LinearMap.toMatrix B C e.toLinearMap := by
    ext i j
    simp [LinearMap.toMatrix_apply, f, B, C]
  rw [← LinearMap.det_toMatrix C, he, LinearEquiv.coe_trans, LinearMap.restrictScalars_comp,
    map_comp, hf] at h
  exact h

/-- **The index of a homothety.** For a full lattice `L` and `a ∈ Kˣ`,
`idx(L, aL) = v(a) · dim V`, with `v = log ∘ Ring.ordFrac O`. -/
theorem lengthIndex_smul_right_self [Nontrivial O] (L : Submodule O V) [L.IsFullLattice K]
    (a : Kˣ) : lengthIndex L (a • L) = WithZero.log (Ring.ordFrac O (a : K)) * finrank K V := by
  have : Module.Finite K V := Module.Finite.of_isFullLattice L
  have h : a • L = L.map (((a : K) • LinearMap.id : V →ₗ[K] V).restrictScalars O) := by
    ext x
    simp [mem_smul_pointwise_iff_exists, Units.smul_def]
  rw [h, lengthIndex_map_right_self_eq_log_ordFrac_det K L (by simp [LinearMap.det_smul]),
    LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow, WithZero.log_pow, nsmul_eq_mul,
    mul_comm]

/-- **Colength through a scaled sublattice.** Let `X ≤ A` be full lattices, `Y` a submodule and
`a ∈ O` nonzero with `a X ⊆ Y`. Then the colength of `A ∩ Y` in `A` is at most
`length (A / X) + v(a) · dim V`, with `v = log ∘ Ring.ordFrac O`. -/
theorem length_quotient_le_of_smul_mem [Nontrivial O] {A X Y : Submodule O V} [A.IsFullLattice K]
    [X.IsFullLattice K] (hXA : X ≤ A) {a : O} (ha : a ≠ 0) (hY : ∀ x ∈ X, a • x ∈ Y) :
    ((length O (A ⧸ Y.comap A.subtype)).toNat : ℤ) ≤
      (length O (A ⧸ X.comap A.subtype)).toNat +
        WithZero.log (Ring.ordFrac O (algebraMap O K a)) * finrank K V := by
  have : IsDomain O := (IsFractionRing.injective O K).isDomain _
  have ha' : algebraMap O K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr ha
  set u : Kˣ := Units.mk0 _ ha'
  have hu : ∀ x : V, u • x = a • x := fun x ↦ by
    rw [Units.smul_def, Units.val_mk0, algebraMap_smul]
  have huX : ∀ y ∈ u • X, y ∈ X ⊓ Y := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_smul_pointwise_iff_exists _ _ _ |>.mp hy
    rw [hu]
    exact ⟨X.smul_mem a hx, hY x hx⟩
  have huA : u • X ≤ A ⊓ Y := fun y hy ↦ ⟨hXA (huX y hy).1, (huX y hy).2⟩
  have hfin := length_quotient_comap_subtype_ne_top K (IsLattice.fg K A) (u • X)
  have hle : (length O (A ⧸ Y.comap A.subtype)).toNat ≤
      (length O (A ⧸ (u • X).comap A.subtype)).toNat :=
    ENat.toNat_le_toNat (length_quotient_anti (comap_mono (huA.trans inf_le_right))) hfin
  have hidx := lengthIndex_add_lengthIndex K A X (u • X)
  rw [lengthIndex_of_le hXA, lengthIndex_smul_right_self K X u,
    lengthIndex_of_le (huA.trans inf_le_left), Units.val_mk0] at hidx
  omega

/-- **Restriction to submodules.** For full lattices `B ≤ A`, the index of `B ⊓ P` in `A ⊓ P`
increases with the submodule `P` (for instance a subspace of `V`, as an `O`-submodule). -/
theorem lengthIndex_inf_mono {A B : Submodule O V} [A.IsFullLattice K] [B.IsFullLattice K]
    (hBA : B ≤ A) {P Q : Submodule O V} (hPQ : P ≤ Q) :
    lengthIndex (A ⊓ P) (B ⊓ P) ≤ lengthIndex (A ⊓ Q) (B ⊓ Q) := by
  -- `(A ⊓ P) ⧸ (B ⊓ P)` embeds in `(A ⊓ Q) ⧸ (B ⊓ Q)`, which embeds in `A ⧸ B`.
  have hc (S : Submodule O V) : (B ⊓ S).comap (A ⊓ S).subtype = B.comap (A ⊓ S).subtype := by
    rw [comap_inf, comap_subtype_eq_top.2 inf_le_right, inf_top_eq]
  have hfin := ne_top_of_le_ne_top (length_quotient_comap_subtype_ne_top K (IsLattice.fg K A) B)
    (length_quotient_comap_subtype_mono (inf_le_left : A ⊓ Q ≤ A) B)
  rw [lengthIndex_of_le (inf_le_inf_right P hBA), lengthIndex_of_le (inf_le_inf_right Q hBA),
    hc, hc]
  exact_mod_cast ENat.toNat_le_toNat
    (length_quotient_comap_subtype_mono (inf_le_inf_left A hPQ) B) hfin

/-- For full lattices `B ≤ A` and any submodule `P`, `idx(A ⊓ P, B ⊓ P) ≤ idx(A, B)`. -/
theorem lengthIndex_inf_le {A B : Submodule O V} [A.IsFullLattice K] [B.IsFullLattice K]
    (hBA : B ≤ A) (P : Submodule O V) : lengthIndex (A ⊓ P) (B ⊓ P) ≤ lengthIndex A B := by
  simpa only [inf_top_eq] using lengthIndex_inf_mono K hBA (le_top : P ≤ ⊤)

/-- The index of the pullbacks of `t⁻¹B` and `B` to a subspace `W` is `v(t) · dim W`. -/
private theorem lengthIndex_comap_inv_smul [Nontrivial O] (B : Submodule O V) [B.IsFullLattice K]
    (W : Submodule K V) (t : Kˣ) :
    lengthIndex ((t⁻¹ • B).comap (W.subtype.restrictScalars O))
        (B.comap (W.subtype.restrictScalars O)) =
      WithZero.log (Ring.ordFrac O (t : K)) * finrank K W := by
  have : ((t⁻¹ • B).comap (W.subtype.restrictScalars O)).IsFullLattice K :=
    isFullLattice_comap (t⁻¹ • B) W.subtype W.injective_subtype
  rw [← smul_inv_smul t B, comap_restrictScalars_units_smul W.subtype t (t⁻¹ • B),
    inv_smul_smul, lengthIndex_smul_right_self K]

/-- **The index of a homothety on a subspace.** For a full lattice `B`, a subspace `W` of `V` and
`t ∈ Kˣ`, `idx(t⁻¹B ⊓ W, B ⊓ W) = v(t) · dim W`, with `v = log ∘ Ring.ordFrac O`. -/
theorem lengthIndex_inv_smul_inf [Nontrivial O] (B : Submodule O V) [B.IsFullLattice K]
    (W : Submodule K V) (t : Kˣ) :
    lengthIndex (t⁻¹ • B ⊓ W.restrictScalars O) (B ⊓ W.restrictScalars O) =
      WithZero.log (Ring.ordFrac O (t : K)) * finrank K W := by
  rw [inf_restrictScalars_eq_map_comap, inf_restrictScalars_eq_map_comap,
    lengthIndex_map (f := W.subtype.restrictScalars O) W.injective_subtype,
    lengthIndex_comap_inv_smul K B W t]

/-- The index is additive on the intersections of three full lattices with a submodule `P` (for
instance a subspace of `V`, as an `O`-submodule):
`idx(A ⊓ P, B ⊓ P) + idx(B ⊓ P, C ⊓ P) = idx(A ⊓ P, C ⊓ P)`. -/
theorem lengthIndex_inf_add_lengthIndex_inf (A B C : Submodule O V) [A.IsFullLattice K]
    [B.IsFullLattice K] [C.IsFullLattice K] (P : Submodule O V) :
    lengthIndex (A ⊓ P) (B ⊓ P) + lengthIndex (B ⊓ P) (C ⊓ P) = lengthIndex (A ⊓ P) (C ⊓ P) :=
  (IsFullLattice.commensurable K A B).lengthIndex_inf_add_lengthIndex_inf
    (IsFullLattice.commensurable K B C) P

/-- **Growth of the index along subspaces.** For full lattices `A`, `B` and `t ∈ Kˣ` with
`t A ≤ B`, and for subspaces `P ≤ Q` of `V`, the difference
`idx(A ⊓ Q, B ⊓ Q) - idx(A ⊓ P, B ⊓ P)` is at most `v(t) · (dim Q - dim P)`, with
`v = log ∘ Ring.ordFrac O`. -/
theorem lengthIndex_inf_sub_lengthIndex_inf_le_log_ordFrac_mul [Nontrivial O] {A B : Submodule O V}
    [A.IsFullLattice K] [B.IsFullLattice K] {t : Kˣ} (h : t • A ≤ B) {P Q : Submodule K V}
    (hPQ : P ≤ Q) :
    lengthIndex (A ⊓ Q.restrictScalars O) (B ⊓ Q.restrictScalars O) -
        lengthIndex (A ⊓ P.restrictScalars O) (B ⊓ P.restrictScalars O) ≤
      WithZero.log (Ring.ordFrac O (t : K)) * (finrank K Q - finrank K P) := by
  -- Both sides are compared with the index of `A` in `t⁻¹B`, which increases with the subspace.
  have hmono := lengthIndex_inf_mono K (A := t⁻¹ • B) (B := A)
    (pointwise_smul_le_iff.1 h) (restrictScalars_mono O hPQ)
  have hadd (W : Submodule K V) := lengthIndex_inf_add_lengthIndex_inf K (t⁻¹ • B) A B
    (W.restrictScalars O)
  simp only [lengthIndex_inv_smul_inf] at hadd
  linarith [hadd P, hadd Q]

/-- **The index on subspaces.** For full lattices `A`, `B`, a subspace `W` of `V` and `t ∈ Kˣ`,
`idx(A ⊓ W, B ⊓ W) ≤ v(t) · dim W + length ((tA + B) ⧸ B)`, with `v = log ∘ Ring.ordFrac O`. -/
theorem lengthIndex_inf_le_log_ordFrac_mul_finrank_add [Nontrivial O] {A B : Submodule O V}
    [A.IsFullLattice K] [B.IsFullLattice K] (W : Submodule K V) (t : Kˣ) :
    lengthIndex (A ⊓ W.restrictScalars O) (B ⊓ W.restrictScalars O) ≤
      WithZero.log (Ring.ordFrac O (t : K)) * finrank K W +
        (length O (↥(t • A ⊔ B) ⧸ B.comap (t • A ⊔ B).subtype)).toNat := by
  set ι : W →ₗ[O] V := W.subtype.restrictScalars O
  have : (A.comap ι).IsFullLattice K := isFullLattice_comap A W.subtype W.injective_subtype
  have : ((t⁻¹ • B).comap ι).IsFullLattice K :=
    isFullLattice_comap (t⁻¹ • B) W.subtype W.injective_subtype
  -- `(A ⊓ W) ⧸ (A ⊓ t⁻¹B ⊓ W)` embeds in `A ⧸ (A ⊓ t⁻¹B)`, which `t` maps onto `(tA + B) ⧸ B`.
  -- The first embedding is `mapQ` along `ι` restricted to `A ⊓ W → A`.
  set ιA : A.comap ι →ₗ[O] A := ι.restrict fun _ hx ↦ hx
  have hq : ((t⁻¹ • B).comap ι).comap (A.comap ι).subtype =
      ((t⁻¹ • B).comap A.subtype).comap ιA := by
    rw [← comap_comp, ← comap_comp, LinearMap.subtype_comp_restrict, LinearMap.domRestrict]
  have h₁ : length O (↥(A.comap ι) ⧸ ((t⁻¹ • B).comap ι).comap (A.comap ι).subtype) ≤
      length O (A ⧸ (t⁻¹ • B).comap A.subtype) := by
    rw [hq]
    exact length_le_of_injective (mapQ _ _ ιA le_rfl)
      (LinearMap.ker_eq_bot.1 (by rw [ker_mapQ, mkQ_map_self]))
  have h₂ : length O (A ⧸ (t⁻¹ • B).comap A.subtype) =
      length O (↥(t • A ⊔ B) ⧸ B.comap (t • A ⊔ B).subtype) := by
    have hA : A.map (DistribSMul.toLinearMap O V t) = t • A := pointwise_smul_def.symm
    have hB : (t⁻¹ • B).map (DistribSMul.toLinearMap O V t) = B :=
      pointwise_smul_def.symm.trans (smul_inv_smul t B)
    rw [← length_quotient_comap_subtype_map (f := DistribSMul.toLinearMap O V t)
      (MulAction.injective t) A (t⁻¹ • B), hA, hB,
      ← (LinearMap.quotientInfEquivSupQuotient (t • A) B).length_eq, comap_subtype_self,
      top_inf_eq]
  have h₃ : ((length O (↥(A.comap ι) ⧸
      ((t⁻¹ • B).comap ι).comap (A.comap ι).subtype)).toNat : ℤ) ≤
      (length O (↥(t • A ⊔ B) ⧸ B.comap (t • A ⊔ B).subtype)).toNat := by
    rw [← h₂]
    exact_mod_cast ENat.toNat_le_toNat h₁
      (length_quotient_comap_subtype_ne_top K (IsLattice.fg K A) (t⁻¹ • B))
  have : (B.comap ι).IsFullLattice K := isFullLattice_comap B W.subtype W.injective_subtype
  rw [inf_restrictScalars_eq_map_comap, inf_restrictScalars_eq_map_comap,
    lengthIndex_map (f := ι) W.injective_subtype,
    ← lengthIndex_add_lengthIndex K _ ((t⁻¹ • B).comap ι), lengthIndex_comap_inv_smul K B W t]
  linarith [lengthIndex_le (A.comap ι) ((t⁻¹ • B).comap ι)]

end Lattice

section DiscreteValuationRing

variable {O : Type*} (K : Type*) {V : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup V]
  [Module K V] [Module O V] [IsScalarTower O K V]

/-- **The index on subspaces over a discrete valuation ring**: for a uniformizer `ϖ` of `O`, an
integer `d` (of either sign), full lattices `A`, `B` and a subspace `W` of `V`,
`idx(A ⊓ W, B ⊓ W) ≤ d · dim W + length ((ϖ ^ d A + B) ⧸ B)`, where `t ∈ Kˣ` is `ϖ ^ d`. -/
theorem lengthIndex_inf_le_mul_finrank_add {A B : Submodule O V} [A.IsFullLattice K]
    [B.IsFullLattice K] (W : Submodule K V) {ϖ : O} (hϖ : Irreducible ϖ) (d : ℤ) {t : Kˣ}
    (ht : (t : K) = algebraMap O K ϖ ^ d) :
    lengthIndex (A ⊓ W.restrictScalars O) (B ⊓ W.restrictScalars O) ≤
      d * finrank K W + (length O (↥(t • A ⊔ B) ⧸ B.comap (t • A ⊔ B).subtype)).toNat := by
  have h := lengthIndex_inf_le_log_ordFrac_mul_finrank_add K (A := A) (B := B) W t
  rwa [ht, Ring.log_ordFrac_zpow_of_prime hϖ.prime] at h

end DiscreteValuationRing

end Submodule
