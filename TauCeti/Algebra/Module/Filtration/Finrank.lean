/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Module.Filtration.Basic

import Mathlib.Order.OrderIsoNat
import Mathlib.Order.SuccPred.Int
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.LinearMap
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Finiteness and quotient dimensions of filtrations

Let `K` be a division ring, `M` a finite-dimensional `K`-vector space, and
`Fil : ℤ → Submodule K M` a decreasing (`Antitone`) filtration. This file computes the dimension
of the quotient `M ⧸ Fil m` in terms of the dimensions of the graded pieces
`Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype` for `u < m`, and identifies the count of elements
less than `m` in a multiset `J : Multiset ℤ` whose multiplicities match the graded-piece
dimensions. It also records, over any ring, when an increasing (`Monotone`) `ℤ`-indexed filtration
has only finitely many nonzero graded pieces.

For the Hodge filtration on Fontaine's de Rham functor `D_dR(V)`, `J` plays the role of the
multiset of Hodge–Tate jumps (whose multiplicity at `u` is `dim_K gr^u D_dR(V)`), and
`finrank K (M ⧸ Fil 0)` is the tangent-space dimension `dim_K (D_dR(V) / Fil⁰)` appearing in the
Bloch–Kato dimension formula.

## Main results

* `TauCeti.exists_eq_top_of_antitone_iSup_eq_top`: an exhaustive decreasing `ℤ`-indexed filtration
  on a finitely generated module over a semiring reaches `⊤` at some finite index `a : ℤ`.
* `TauCeti.finite_setOf_nontrivial_gradedPiece`: an increasing filtration of a module of finite
  length has only finitely many nonzero graded pieces `TauCeti.GradedPiece F p`.
* `TauCeti.subsingleton_gradedPiece_of_notMem_Ioc`: if the filtration runs from `F a = 0` to
  `F b = M`, the graded pieces outside the degrees `a < p ≤ b` are zero.
* `TauCeti.finrank_gradedPiece_add_finrank`: the dimension of `Fil i` is the sum of the dimensions
  of its graded piece and of `Fil (i + 1)`.
* `TauCeti.finrank_quotient_filtration_Ico`: for a decreasing filtration `Fil` on a
  finite-dimensional vector space and any `a, b : ℤ`,
  `finrank K (Fil a ⧸ (Fil b).comap (Fil a).subtype)` is the sum over `u ∈ Finset.Ico a b` of
  `finrank K (Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype)`.
* `TauCeti.finrank_quotient_filtration_of_eq_top`: when `Fil a = ⊤`,
  `finrank K (M ⧸ Fil m)` is the sum over `u ∈ Finset.Ico a m` of the graded-piece dimensions.
* `TauCeti.card_filter_lt_eq_finrank_quotient_of_antitone`: for an exhaustive decreasing
  filtration on a finite-dimensional vector space and a multiset `J : Multiset ℤ` with
  `J.count u = finrank K (Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype)` for all `u`,
  `(J.filter (· < m)).card = finrank K (M ⧸ Fil m)`.

## Provenance

Original formalization with no external formal source; written directly in Mathlib's `Submodule`
and `Module.finrank` framework.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. **86** (1990), 333–400.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
-/

public section

namespace TauCeti

section Finite

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Module.Finite R M]

/-- An exhaustive decreasing `ℤ`-indexed filtration on a finitely generated module reaches `⊤` at
some finite index `a : ℤ`. -/
theorem exists_eq_top_of_antitone_iSup_eq_top {Fil : ℤ → Submodule R M}
    (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤) : ∃ a : ℤ, Fil a = ⊤ :=
  (Submodule.FG.exists_le_of_le_iSup hFil.directed_le Module.Finite.fg_top htop.ge).imp fun _ h ↦
    top_le_iff.mp h

/-- An increasing `ℤ`-indexed filtration of a module of finite length has only finitely many nonzero
graded pieces. -/
theorem finite_setOf_nontrivial_gradedPiece {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsArtinian R M] {F : ℤ → Submodule R M} (hF : Monotone F) :
    {p | Nontrivial (GradedPiece F p)}.Finite := by
  -- `F` is strictly increasing on this set, whose order is therefore well-founded both ways.
  have hmono : StrictMonoOn F {p | Nontrivial (GradedPiece F p)} := fun p _ r hr hpr ↦ by
    refine (hF (Int.le_sub_one_of_lt hpr)).trans_lt (lt_of_le_not_ge (hF (by omega)) fun h ↦ ?_)
    rw [Set.mem_ofPred_eq, Submodule.Quotient.nontrivial_iff, Ne,
      Submodule.comap_subtype_eq_top] at hr
    exact hr h
  have := hmono.strictMono.wellFoundedLT
  have := hmono.strictMono.wellFoundedGT
  exact Finite.of_wellFoundedLT_of_wellFoundedGT _

/-- For an increasing `ℤ`-indexed filtration running from `F a = 0` to `F b = M`, the graded pieces
outside the degrees `a < p ≤ b` are zero. -/
theorem subsingleton_gradedPiece_of_notMem_Ioc {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {F : ℤ → Submodule R M} (hF : Monotone F) {a b p : ℤ} (ha : F a = ⊥)
    (hb : F b = ⊤) (hp : p ∉ Finset.Ioc a b) : Subsingleton (GradedPiece F p) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hp
  rcases hp with hp | hp
  · exact (hF hp).trans (ha.trans_le bot_le)
  · exact le_top.trans (hb.ge.trans (hF (by omega)))

end Finite

section Finrank

variable {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [Module.Finite K M]

/-- The dimensions of a graded piece of a decreasing filtration and of the next member add up to the
dimension of the member. -/
theorem finrank_gradedPiece_add_finrank {Fil : ℤ → Submodule K M} (hFil : Antitone Fil) (i : ℤ) :
    Module.finrank K (Fil i ⧸ (Fil (i + 1)).comap (Fil i).subtype) +
      Module.finrank K (Fil (i + 1)) = Module.finrank K (Fil i) := by
  rw [← (Submodule.comapSubtypeEquivOfLe (hFil (by omega : i ≤ i + 1))).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- The dimension of `Fil a ⧸ Fil b` for a decreasing filtration `Fil` on a finite-dimensional
vector space is the sum of the graded-piece dimensions over `Finset.Ico a b`. -/
theorem finrank_quotient_filtration_Ico {Fil : ℤ → Submodule K M} (hFil : Antitone Fil)
    (a b : ℤ) :
    Module.finrank K (Fil a ⧸ (Fil b).comap (Fil a).subtype) =
      ∑ u ∈ Finset.Ico a b,
        Module.finrank K (Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype) := by
  by_cases hab : a ≤ b
  · induction b, hab using Int.leInduction with
    | base =>
      rw [Finset.Ico_self, Finset.sum_empty, Submodule.comap_subtype_self]
      exact Module.finrank_zero_of_subsingleton
    | succ k hak ih =>
      rw [← Finset.insert_Ico_right_eq_Ico_add_one hak, Finset.sum_insert (by simp), ← ih]
      have h1 := Submodule.finrank_quotient_add_finrank ((Fil (k + 1)).comap (Fil a).subtype)
      have h2 := Submodule.finrank_quotient_add_finrank ((Fil k).comap (Fil a).subtype)
      have h3 := finrank_gradedPiece_add_finrank hFil k
      have he1 := (Submodule.comapSubtypeEquivOfLe (hFil (by omega : a ≤ k + 1))).finrank_eq
      have he2 := (Submodule.comapSubtypeEquivOfLe (hFil hak)).finrank_eq
      omega
  · have hle : Fil a ≤ Fil b := hFil (le_of_not_ge hab)
    have htop : (Fil b).comap (Fil a).subtype = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ hle x.property
    rw [htop, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact Module.finrank_zero_of_subsingleton

/-- When `Fil a = ⊤`, the dimension of `M ⧸ Fil m` equals the sum of the graded-piece dimensions
over `Finset.Ico a m`. -/
theorem finrank_quotient_filtration_of_eq_top {Fil : ℤ → Submodule K M} (hFil : Antitone Fil)
    {a : ℤ} (ha : Fil a = ⊤) (m : ℤ) :
    Module.finrank K (M ⧸ Fil m) =
      ∑ u ∈ Finset.Ico a m,
        Module.finrank K (Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype) := by
  rw [← finrank_quotient_filtration_Ico hFil a m]
  have h1 := Submodule.finrank_quotient_add_finrank (Fil m)
  have h2 := Submodule.finrank_quotient_add_finrank ((Fil m).comap (Fil a).subtype)
  have he1 : Module.finrank K (Fil a) = Module.finrank K M := by
    rw [ha]; exact finrank_top K M
  have he2 := (Submodule.comapSubtypeEquivOfLe (p := Fil m) (q := Fil a)
    (le_top.trans ha.symm.le)).finrank_eq
  omega

/-- For an exhaustive decreasing filtration `Fil` on a finite-dimensional vector space `M` and a
multiset `J : Multiset ℤ` whose multiplicities match the graded-piece dimensions, the number of
elements of `J` strictly less than `m` (counted with multiplicity) equals `finrank K (M ⧸ Fil m)`.
-/
theorem card_filter_lt_eq_finrank_quotient_of_antitone {Fil : ℤ → Submodule K M}
    (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤) {J : Multiset ℤ}
    (hJ : ∀ u : ℤ, J.count u = Module.finrank K (Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype))
    (m : ℤ) :
    (J.filter (· < m)).card = Module.finrank K (M ⧸ Fil m) := by
  obtain ⟨a, ha⟩ := exists_eq_top_of_antitone_iSup_eq_top hFil htop
  rw [finrank_quotient_filtration_of_eq_top hFil ha m]
  have hsub : ∀ u ∈ J.filter (· < m), u ∈ Finset.Ico a m := by
    intro u hu
    rw [Multiset.mem_filter] at hu
    rw [Finset.mem_Ico]
    refine ⟨?_, hu.right⟩
    by_contra hlt
    push Not at hlt
    have hsucc : Fil (u + 1) = ⊤ := eq_top_iff.mpr (ha.symm.le.trans (hFil hlt))
    have hzero : J.count u = 0 := by
      rw [hJ u, hsucc, Submodule.comap_top]
      exact Module.finrank_zero_of_subsingleton
    exact (Multiset.count_pos.mpr hu.left).ne' hzero
  calc (J.filter (· < m)).card
      = ∑ u ∈ Finset.Ico a m, (J.filter (· < m)).count u :=
        (Multiset.sum_count_eq_card hsub).symm
    _ = ∑ u ∈ Finset.Ico a m, J.count u :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp only [Multiset.count_filter, (Finset.mem_Ico.mp hu).right, ↓reduceIte]
    _ = ∑ u ∈ Finset.Ico a m,
          Module.finrank K (Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype) :=
        Finset.sum_congr rfl fun u _ ↦ hJ u

end Finrank

end TauCeti
