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
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Data.Multiset.Fintype
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Quotient dimensions of decreasing filtrations

Let `K` be a division ring, `M` a finite-dimensional `K`-vector space, and
`Fil : ℤ → Submodule K M` a decreasing (`Antitone`) filtration. This file computes the dimension
of the quotient `M ⧸ Fil m` in terms of the dimensions of the graded pieces
`Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype` for `u < m`, and identifies the count of elements
less than `m` in a multiset `J : Multiset ℤ` whose multiplicities match the graded-piece
dimensions.

For the Hodge filtration on Fontaine's de Rham functor `D_dR(V)`, `J` plays the role of the
multiset of Hodge–Tate jumps (whose multiplicity at `u` is `dim_K gr^u D_dR(V)`), and
`finrank K (M ⧸ Fil 0)` is the tangent-space dimension `dim_K (D_dR(V) / Fil⁰)` appearing in the
Bloch–Kato dimension formula.

## Main results

* `TauCeti.exists_eq_top_of_antitone_iSup_eq_top`: an exhaustive decreasing `ℤ`-indexed filtration
  on a finitely generated module over a semiring reaches `⊤` at some finite index `a : ℤ`.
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
    (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤) : ∃ a : ℤ, Fil a = ⊤ := by
  have hdir : Directed (· ≤ ·) Fil := fun i j ↦
    ⟨min i j, hFil (min_le_left i j), hFil (min_le_right i j)⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (isCompactElement_iff_le_of_directed_sSup_le ⊤).mp
    ((Submodule.fg_iff_compact ⊤).mp Module.Finite.fg_top)
    (Set.range Fil) (Set.range_nonempty Fil) hdir.directedOn_range (by rw [sSup_range, htop])
  exact ⟨a, top_le_iff.mp ha⟩

end Finite

section Finrank

variable {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [Module.Finite K M]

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
      have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp), ← ih]
      have h1 := Submodule.finrank_quotient_add_finrank ((Fil (k + 1)).comap (Fil a).subtype)
      have h2 := Submodule.finrank_quotient_add_finrank ((Fil k).comap (Fil a).subtype)
      have h3 := Submodule.finrank_quotient_add_finrank ((Fil (k + 1)).comap (Fil k).subtype)
      have he1 := (Submodule.comapSubtypeEquivOfLe (hFil (by omega : a ≤ k + 1))).finrank_eq
      have he2 := (Submodule.comapSubtypeEquivOfLe (hFil hak)).finrank_eq
      have he3 := (Submodule.comapSubtypeEquivOfLe (hFil (by omega : k ≤ k + 1))).finrank_eq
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
  have hsub : (J.filter (· < m)).toFinset ⊆ Finset.Ico a m := by
    intro u hu
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hu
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
      = ∑ u ∈ (J.filter (· < m)).toFinset, (J.filter (· < m)).count u :=
        (Multiset.toFinset_sum_count_eq _).symm
    _ = ∑ u ∈ Finset.Ico a m, (J.filter (· < m)).count u :=
        Finset.sum_subset hsub fun u _ hu ↦
          Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hu)
    _ = ∑ u ∈ Finset.Ico a m, J.count u :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp only [Multiset.count_filter, (Finset.mem_Ico.mp hu).right, ↓reduceIte]
    _ = ∑ u ∈ Finset.Ico a m,
          Module.finrank K (Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype) :=
        Finset.sum_congr rfl fun u _ ↦ hJ u

end Finrank

end TauCeti
