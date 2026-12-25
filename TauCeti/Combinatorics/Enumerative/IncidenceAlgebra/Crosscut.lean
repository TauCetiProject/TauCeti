/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Order.Atoms.Finite
import TauCeti.Data.Finset.Basic

/-!
# The crosscut theorem

Let `s` and `t` be elements of a locally finite meet-semilattice, and let `f i`, for `i` in a finite
set `X`, be elements that are not above `t`, such that every `u` with `s ≤ u < t` lies below some
`f i`. The crosscut theorem computes the Möbius value `μ(s, t)` as the sum of `(-1) ^ #Y` over the
subsets `Y ⊆ X` for which the meet of `t` and the `f i`, `i ∈ Y`, is `s`. In a bounded
meet-semilattice, `s = ⊥` and `t = ⊤` turn this into Rota's form: if no `f i` is `⊤` and every
`u ≠ ⊤` lies below some `f i`, then `μ(⊥, ⊤)` is the sum of `(-1) ^ #Y` over the `Y ⊆ X` for which
the meet of the `f i`, `i ∈ Y`, is `⊥`, where the meet of the empty family is `⊤`. By
`TauCeti.forall_ne_top_exists_le_iff_coatoms_subset`, a set of elements satisfies these conditions
if and only if it contains all coatoms and does not contain `⊤`.

The coatoms of the interval `[s, t]`, which are the `c ≥ s` covered by `t`, always form such a set.
In the lattice of subgroups of a finite group `G`, the coatoms of `[H, G]` are the maximal subgroups
of `G` that contain `H`, so `μ(H, G)` is a signed count of the sets of maximal subgroups with
intersection `H`.

All statements have dual forms, with joins in join-semilattices and atoms in place of coatoms. The
theorems are stated for indexed families because distinct indices may give the same element, as the
closures of parallel elements of a matroid do; for a finite set of elements, take `f = id`.

## Main results

* `IncidenceAlgebra.mu_eq_sum_crosscut`, `IncidenceAlgebra.mu_eq_sum_crosscut_dual`: the crosscut
  theorem for `μ(s, t)` in a locally finite semilattice.
* `IncidenceAlgebra.mu_top_eq_sum_crosscut`, `IncidenceAlgebra.mu_bot_eq_sum_crosscut_dual`: the
  crosscut theorem for `μ(s, ⊤)` and its dual for `μ(⊥, t)`. Both contain the classical case
  `μ(⊥, ⊤)`.
* `IncidenceAlgebra.mu_eq_sum_coatoms_Icc`, `IncidenceAlgebra.mu_eq_sum_atoms_Icc`: the crosscuts
  formed by the coatoms and by the atoms of an interval.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Corollary 3.9.4.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 2 (1964), 340–368, §5, Proposition 1. The related
  Theorem 3 of §6 is about antichains that meet every maximal chain.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, arXiv:1409.2562,
  Theorem 4.5.6 (the atoms of a lattice).
* C. Defant, AxiomMath, *EnumerativeCombinatorics*,
  `EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>. The theorems here generalize its
  `mu_bot_top_eq_sum_powerset_inf` and `mu_bot_top_eq_sum_powerset_sup` from `[⊥, ⊤]` to `[s, t]`
  and from sets to families, with the Möbius inversion of the proof carried out inside `[s, t]`.
-/

public section

open Finset OrderDual

namespace IncidenceAlgebra

variable {𝕜 L ι : Type*}

section Inf

variable [Ring 𝕜] [SemilatticeInf L] [LocallyFiniteOrder L] [DecidableEq L]

/-- **The crosscut theorem.** In a locally finite meet-semilattice, let `f i`, for `i` in a finite
set `X`, be elements that are not above `t`, such that every `u` with `s ≤ u < t` lies below some
`f i`. Then `μ(s, t)` is the sum of `(-1) ^ #Y` over the subsets `Y ⊆ X` for which the meet of `t`
and the `f i`, `i ∈ Y`, is `s`. -/
theorem mu_eq_sum_crosscut {s t : L} (X : Finset ι) (f : ι → L) (hX : ∀ i ∈ X, ¬t ≤ f i)
    (hcov : ∀ u, s ≤ u → u < t → ∃ i ∈ X, u ≤ f i) :
    mu 𝕜 s t = ∑ Y ∈ X.powerset with Y.fold (· ⊓ ·) t f = s, (-1) ^ #Y := by
  classical
  -- For `a ≤ t`, the `Y ⊆ X` whose meet with `t` lies above `a` are the subsets of
  -- `{i ∈ X | a ≤ f i}`, which is empty for `a = t` and nonempty for `s ≤ a < t`.
  have key : ∀ a ∈ Icc s t, ({i ∈ X | a ≤ f i} : Finset ι) = ∅ ↔ a = t := fun a ha => by
    obtain ⟨hsa, hat⟩ := mem_Icc.1 ha
    refine filter_eq_empty_iff.trans ⟨fun h => ?_, ?_⟩
    · by_contra hne
      obtain ⟨i, hi, hai⟩ := hcov a hsa (hat.lt_of_ne hne)
      exact h hi hai
    · rintro rfl i hi
      exact hX i hi
  symm
  calc ∑ Y ∈ X.powerset with Y.fold (· ⊓ ·) t f = s, (-1) ^ #Y
      = ∑ Y ∈ X.powerset, ∑ a ∈ Icc s (Y.fold (· ⊓ ·) t f), mu 𝕜 s a * (-1) ^ #Y := by
        simp [sum_filter, ← sum_mul, sum_Icc_mu_right, eq_comm]
    _ = ∑ a ∈ Icc s t, ∑ Y ∈ ({i ∈ X | a ≤ f i} : Finset ι).powerset, mu 𝕜 s a * (-1) ^ #Y :=
        sum_comm' fun Y a => by
          simp only [mem_powerset, mem_Icc, mem_filter, subset_iff,
            fold_op_rel_iff_and (r := (· ≤ ·)) le_inf_iff]
          grind
    _ = mu 𝕜 s t := by
        by_cases hst : s ≤ t
        · simp +contextual [← mul_sum, key, hst]
        · simp [apply_eq_zero_of_not_le hst, Icc_eq_empty hst]

/-- **The crosscut theorem** for `μ(s, ⊤)`, which for `s = ⊥` is the classical form. If `f i ≠ ⊤`
for all `i ∈ X` and every `u ≠ ⊤` with `s ≤ u` lies below some `f i` with `i ∈ X`, then `μ(s, ⊤)` is
the sum of `(-1) ^ #Y` over the subsets `Y ⊆ X` for which the meet of the `f i`, `i ∈ Y`, is `s`.
The meet of the empty family is `⊤`. -/
theorem mu_top_eq_sum_crosscut [OrderTop L] {s : L} (X : Finset ι) (f : ι → L)
    (hX : ∀ i ∈ X, f i ≠ ⊤) (hcov : ∀ u, s ≤ u → u ≠ ⊤ → ∃ i ∈ X, u ≤ f i) :
    mu 𝕜 s ⊤ = ∑ Y ∈ X.powerset with Y.inf f = s, (-1) ^ #Y :=
  -- `Finset.inf` is by definition the fold of `⊓` starting from `⊤`.
  mu_eq_sum_crosscut X f (fun i hi h => hX i hi (top_le_iff.1 h)) fun u hsu hu => hcov u hsu hu.ne

/-- The Möbius value `μ(s, t)` is the sum of `(-1) ^ #Y` over the sets `Y` of coatoms of the
interval `[s, t]` for which the meet of `t` and the elements of `Y` is `s`. -/
theorem mu_eq_sum_coatoms_Icc (s t : L) [DecidablePred (· ⋖ t)] :
    mu 𝕜 s t = ∑ Y ∈ ({c ∈ Icc s t | c ⋖ t} : Finset L).powerset with
      Y.fold (· ⊓ ·) t id = s, (-1) ^ #Y := by
  refine mu_eq_sum_crosscut _ id (fun c hc => (mem_filter.1 hc).2.lt.not_ge) fun u hsu hut => ?_
  obtain ⟨c, huc, hct⟩ := exists_le_covBy_of_lt hut
  exact ⟨c, mem_filter.2 ⟨mem_Icc.2 ⟨hsu.trans huc, hct.le⟩, hct⟩, huc⟩

end Inf

section Sup

variable [Ring 𝕜] [SemilatticeSup L] [LocallyFiniteOrder L] [DecidableEq L]

/-- **The crosscut theorem**, dual form. In a locally finite join-semilattice, let `f i`, for `i` in
a finite set `X`, be elements that are not below `s`, such that every `u` with `s < u ≤ t` lies
above some `f i`. Then `μ(s, t)` is the sum of `(-1) ^ #Y` over the subsets `Y ⊆ X` for which the
join of `s` and the `f i`, `i ∈ Y`, is `t`. -/
theorem mu_eq_sum_crosscut_dual {s t : L} (X : Finset ι) (f : ι → L) (hX : ∀ i ∈ X, ¬f i ≤ s)
    (hcov : ∀ u, s < u → u ≤ t → ∃ i ∈ X, f i ≤ u) :
    mu 𝕜 s t = ∑ Y ∈ X.powerset with Y.fold (· ⊔ ·) s f = t, (-1) ^ #Y := by
  rw [← mu_toDual]
  -- The meet of `Lᵒᵈ` is by definition the join of `L`.
  exact mu_eq_sum_crosscut X (toDual ∘ f) hX fun u hut hsu => hcov (ofDual u) hsu hut

/-- **The crosscut theorem** for `μ(⊥, t)`, dual form. If `f i ≠ ⊥` for all `i ∈ X` and every
`u ≠ ⊥` with `u ≤ t` lies above some `f i` with `i ∈ X`, then `μ(⊥, t)` is the sum of `(-1) ^ #Y`
over the subsets `Y ⊆ X` for which the join of the `f i`, `i ∈ Y`, is `t`. The join of the empty
family is `⊥`. -/
theorem mu_bot_eq_sum_crosscut_dual [OrderBot L] {t : L} (X : Finset ι) (f : ι → L)
    (hX : ∀ i ∈ X, f i ≠ ⊥) (hcov : ∀ u, u ≠ ⊥ → u ≤ t → ∃ i ∈ X, f i ≤ u) :
    mu 𝕜 ⊥ t = ∑ Y ∈ X.powerset with Y.sup f = t, (-1) ^ #Y :=
  -- `Finset.sup` is by definition the fold of `⊔` starting from `⊥`.
  mu_eq_sum_crosscut_dual X f (fun i hi h => hX i hi (le_bot_iff.1 h)) fun u hu => hcov u hu.ne'

/-- The Möbius value `μ(s, t)` is the sum of `(-1) ^ #Y` over the sets `Y` of atoms of the interval
`[s, t]` for which the join of `s` and the elements of `Y` is `t`. -/
theorem mu_eq_sum_atoms_Icc (s t : L) [DecidablePred (s ⋖ ·)] :
    mu 𝕜 s t = ∑ Y ∈ ({a ∈ Icc s t | s ⋖ a} : Finset L).powerset with
      Y.fold (· ⊔ ·) s id = t, (-1) ^ #Y := by
  refine mu_eq_sum_crosscut_dual _ id (fun a ha => (mem_filter.1 ha).2.lt.not_ge)
    fun u hsu hut => ?_
  obtain ⟨a, hsa, hau⟩ := exists_covBy_le_of_lt hsu
  exact ⟨a, mem_filter.2 ⟨mem_Icc.2 ⟨hsa.le, hau.trans hut⟩, hsa⟩, hau⟩

end Sup

end IncidenceAlgebra
