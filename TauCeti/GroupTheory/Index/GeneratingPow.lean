/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Bounding an index by the cosets met by a power of a generating set

Let `F` be a generating set of a group `G` containing `1`, and `H` a subgroup. If the products of
`n` elements of `F` meet at most `n` left cosets of `H`, then they meet every left coset, so `H`
has index at most `n`.

The sets `Cⱼ` of cosets met by `Fʲ` increase with `j`, since `1 ∈ F`, and `Cⱼ₊₁ = F • Cⱼ`. A
chain `C₀ ⊊ C₁ ⊊ ⋯ ⊊ Cₙ` would give `Cₙ` at least `n + 1` elements, so `Cⱼ = Cⱼ₊₁` for some
`j ≤ n`. Then each element of `F` maps the finite set `Cⱼ` into itself injectively, hence onto
itself, so the stabilizer of `Cⱼ` contains `F` and is all of `G`; as `Cⱼ` contains the coset `H`, it
is everything.

This is the counting step of the proof of the Margulis lemma, where `F` is the set of elements of a
discrete group moving a point a small distance and `H` is a nilpotent subgroup of the group that
`F` generates.

## Main results

* `Subgroup.image_mk_pow_eq_univ_of_ncard_le`: if `Fⁿ` meets at most `n` cosets of `H`, it meets
  all of them.
* `Subgroup.index_le_of_ncard_image_mk_pow_le`: if the set of cosets of `H` met by `Fⁿ` has
  `Set.ncard` at most `n`, then `H.index ≤ n`. As `Set.ncard` is `0` for an infinite set and
  `Subgroup.index` is `0` for a subgroup of infinite index, this does not say that the index is
  finite.
* `Subgroup.finiteIndex_of_ncard_image_mk_pow_le`: if moreover `Fⁿ` meets only finitely many
  cosets of `H`, then `H` has finite index.
-/

public section

open Pointwise Set

namespace Subgroup

variable {G : Type*} [Group G] {F : Set G} {H : Subgroup G} {n : ℕ}

/-- **Powers of a generating set meeting few cosets.** Let `F` generate `G` and contain `1`. If the
products of `n` elements of `F` meet only finitely many left cosets of `H`, at most `n`, then they
meet every left coset of `H`. -/
theorem image_mk_pow_eq_univ_of_ncard_le (hF : closure F = ⊤) (h1 : 1 ∈ F)
    (hfin : ((↑) '' (F ^ n) : Set (G ⧸ H)).Finite)
    (hn : ((↑) '' (F ^ n) : Set (G ⧸ H)).ncard ≤ n) :
    ((↑) '' (F ^ n) : Set (G ⧸ H)) = univ := by
  set C : ℕ → Set (G ⧸ H) := fun j ↦ (↑) '' (F ^ j) with hC
  have hmono {i j : ℕ} (hij : i ≤ j) : C i ⊆ C j := image_mono (pow_subset_pow_right h1 hij)
  have hsucc (j : ℕ) : C (j + 1) = F • C j := by
    ext x
    simp only [hC, pow_succ', mem_image, mem_smul, mem_mul]
    constructor
    · rintro ⟨_, ⟨f, hf, p, hp, rfl⟩, rfl⟩
      exact ⟨f, hf, _, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨f, hf, _, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨f * p, ⟨f, hf, p, hp, rfl⟩, rfl⟩
  have hone : ((1 : G) : G ⧸ H) ∈ C 0 := ⟨1, by simp, rfl⟩
  -- Some step of the chain `C 0 ⊆ C 1 ⊆ ⋯ ⊆ C n` is an equality.
  obtain ⟨j, hj, hstep⟩ : ∃ j ≤ n, C j = C (j + 1) := by
    by_contra! hne
    have hcard (j : ℕ) (hj : j ≤ n) : j + 1 ≤ (C j).ncard := by
      induction j with
      | zero =>
        have := (ncard_pos (hfin.subset (hmono hj))).2 ⟨_, hone⟩
        omega
      | succ j ih =>
        have hlt := ncard_lt_ncard ((hmono (Nat.le_add_right j 1)).ssubset_of_ne (hne j (by omega)))
          (hfin.subset (hmono hj))
        have := ih (by omega)
        omega
    have hn' : (C n).ncard ≤ n := hn
    have := hcard n le_rfl
    omega
  have hjfin : (C j).Finite := hfin.subset (hmono hj)
  -- Each element of `F` maps the finite set `C j` injectively into itself, hence onto itself.
  have hstab : F ⊆ MulAction.stabilizer G (C j) := fun f hf ↦ by
    refine MulAction.mem_stabilizer_iff.2 (eq_of_subset_of_ncard_le ?_ ?_ hjfin)
    · calc f • C j ⊆ F • C j := smul_set_subset_smul hf
        _ = C j := by rw [← hsucc, ← hstep]
    · rw [ncard_smul_set]
  have htop : ∀ g : G, g • C j = C j := fun g ↦
    MulAction.mem_stabilizer_iff.1 ((closure_le _).2 hstab (hF ▸ mem_top g))
  refine eq_univ_of_subset (hmono hj) (eq_univ_of_forall fun x ↦ ?_)
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [← htop g]
    simpa using smul_mem_smul_set (a := g) (hmono (Nat.zero_le j) hone)

/-- If `F` generates `G`, contains `1`, and the set of left cosets of `H` met by the products of `n`
elements of `F` has `Set.ncard` at most `n`, then `H.index ≤ n`. The hypothesis also holds when
that set is infinite, since its `Set.ncard` is then `0`; in that case `H` has infinite index and
`H.index = 0`. For finiteness of the index see `finiteIndex_of_ncard_image_mk_pow_le`. -/
theorem index_le_of_ncard_image_mk_pow_le (hF : closure F = ⊤) (h1 : 1 ∈ F)
    (hn : ((↑) '' (F ^ n) : Set (G ⧸ H)).ncard ≤ n) : H.index ≤ n := by
  by_cases hfin : ((↑) '' (F ^ n) : Set (G ⧸ H)).Finite
  · rwa [image_mk_pow_eq_univ_of_ncard_le hF h1 hfin hn, ncard_univ] at hn
  · -- Otherwise there are infinitely many cosets, and the index is `0`.
    have : Infinite (G ⧸ H) := infinite_univ_iff.1 (Infinite.mono (subset_univ _) hfin)
    simp [index, Nat.card_eq_zero_of_infinite]

/-- If `F` generates `G`, contains `1`, and the products of `n` elements of `F` meet at most `n`
left cosets of `H`, finitely many, then `H` has finite index. -/
theorem finiteIndex_of_ncard_image_mk_pow_le (hF : closure F = ⊤) (h1 : 1 ∈ F)
    (hfin : ((↑) '' (F ^ n) : Set (G ⧸ H)).Finite)
    (hn : ((↑) '' (F ^ n) : Set (G ⧸ H)).ncard ≤ n) : H.FiniteIndex := by
  rw [image_mk_pow_eq_univ_of_ncard_le hF h1 hfin hn] at hfin
  have : Finite (G ⧸ H) := finite_univ_iff.1 hfin
  exact finiteIndex_of_finite_quotient

end Subgroup
