/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.Algebra.Order.BigOperators.Majorization
import TauCeti.Algebra.Order.BigOperators.Majorization.RobinHood
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Chains of lattices with bounded elementary divisors

Let `R` be a discrete valuation ring with fraction field `K`, and let `L` and `M` be full lattices
in a `K`-vector space. The elementary divisors of the pair `(L, M)` are *bounded* by an integer
vector `μ` when they are majorized by `μ`, that is, when the sums of the `k` largest elementary
divisors are at most those of `μ`, with equality for the sum of all of them. For `GL_n` this is
the dominance order on the relative positions of two lattices.

A chain `L = Λ 0, Λ 1, …, Λ m = M` of full lattices whose `j`-th step is bounded by `μ j` is a
factorization of the modification from `L` to `M` into bounded steps. This file constructs such
chains: if the elementary divisors of `(L, M)` are bounded by `∑ j, μ j`, then there is a chain
from `L` to `M` whose `j`-th step is bounded by `μ j`. Hence the end points of the bounded chains
include every pair bounded by the sum. There is in general more than one chain.

The converse is not claimed, and it fails for bounds that are not ordered in the same way: scaling
the first vector of a basis of `L` twice by a uniformizer gives two steps bounded by `(1, 0)` and
`(0, 1)`, but the end points have elementary divisors `2, 0` and are not bounded by `(1, 1)`.

The proof has two parts. A vector majorized by `∑ j, μ j` is a sum of vectors `x j` majorized by
`μ j` (`TauCeti.Majorizes.exists_eq_sum`). If `L` has basis `b i` and `M` has basis
`t ^ (∑ j, x j i) • b i`, then the lattices with bases `t ^ (x 0 i + ⋯ + x (j - 1) i) • b i` form
a chain whose `j`-th step has elementary divisors `x j`.

## Main definitions

* `Submodule.IsTypeLE`: the elementary divisors of a pair of full lattices are majorized by a
  given integer vector.

## Main results

* `Submodule.IsTypeLE.forall_latticeElementaryDivisors_le`,
  `Submodule.IsTypeLE.forall_le_latticeElementaryDivisors`: bounds for the entries of `μ` bound the
  elementary divisors of a pair of lattices bounded by `μ`.
* `Submodule.exists_chain_latticeElementaryDivisors_eq`: if the elementary divisors of `(L, M)`
  are the entries of `∑ j, x j`, there is a chain from `L` to `M` whose `j`-th step has elementary
  divisors the entries of `x j`.
* `Submodule.IsTypeLE.exists_chain`: if `(L, M)` is bounded by `∑ j, μ j`, there is a chain from
  `L` to `M` whose `j`-th step is bounded by `μ j`.
* `Submodule.IsTypeLE.exists_between`: the case of two steps.

## References

* P. Scholze, J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics Studies
  207 (2020), Lecture 20, Proposition 20.4.5, for the convolution of Schubert varieties.
-/

public section

open Module TauCeti

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {ι : Type*} [Fintype ι]

variable (K) in
/-- The elementary divisors of the pair `(L, M)` of full lattices are *bounded* by the integer
vector `μ`: they are the entries of a vector majorized by `μ`. The entries of `μ` need not be
ordered.

For the standard lattice and a lattice in `K^ι`, and `μ` with natural entries, this is
`TauCeti.ProjectiveLattice.HasQuotientTypeLE`; see
`TauCeti.ProjectiveLattice.isTypeLE_standard_iff_hasQuotientTypeLE`. -/
def IsTypeLE (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K] (μ : ι → ℤ) : Prop :=
  ∃ a : ι → ℤ, L.latticeElementaryDivisors K M = Finset.univ.val.map a ∧ Majorizes a μ

section API

variable {L M : Submodule R V} [L.IsFullLattice K] [M.IsFullLattice K] {μ ν : ι → ℤ}

/-- The defining property of `Submodule.IsTypeLE`. -/
theorem isTypeLE_iff : L.IsTypeLE K M μ ↔
    ∃ a : ι → ℤ, L.latticeElementaryDivisors K M = Finset.univ.val.map a ∧ Majorizes a μ :=
  Iff.rfl

/-- The bound may be tested on any enumeration of the elementary divisors. -/
theorem isTypeLE_iff_majorizes {a : ι → ℤ}
    (h : L.latticeElementaryDivisors K M = Finset.univ.val.map a) :
    L.IsTypeLE K M μ ↔ Majorizes a μ := by
  refine ⟨fun ⟨a', h', ha'⟩ ↦ ?_, fun ha ↦ ⟨a, h, ha⟩⟩
  obtain ⟨σ, rfl⟩ := Function.exists_perm_of_map_univ_eq (h'.symm.trans h)
  exact (majorizes_comp_perm_left_iff σ).1 ha'

/-- A pair of lattices is bounded by every enumeration of its elementary divisors. -/
theorem isTypeLE_of_latticeElementaryDivisors_eq
    (h : L.latticeElementaryDivisors K M = Finset.univ.val.map μ) : L.IsTypeLE K M μ :=
  ⟨μ, h, .refl μ⟩

/-- A bound may be replaced by a vector majorizing it. -/
theorem IsTypeLE.trans_majorizes (h : L.IsTypeLE K M μ) (hμν : Majorizes μ ν) :
    L.IsTypeLE K M ν :=
  have ⟨a, ha, haμ⟩ := h
  ⟨a, ha, haμ.trans hμν⟩

/-- The bound does not depend on the order of its entries or on the type indexing them. -/
@[simp]
theorem isTypeLE_comp_equiv_iff {κ : Type*} [Fintype κ] (e : κ ≃ ι) :
    L.IsTypeLE K M (μ ∘ e) ↔ L.IsTypeLE K M μ := by
  refine ⟨fun ⟨a, ha, haμ⟩ ↦ ⟨a ∘ e.symm, ?_, ?_⟩, fun ⟨a, ha, haμ⟩ ↦ ⟨a ∘ e, ?_, ?_⟩⟩
  · rw [ha, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  · rwa [← majorizes_comp_equiv_iff e, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  · rw [ha, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  · exact (majorizes_comp_equiv_iff e).2 haμ

/-- The index of a pair of lattices bounded by `μ` is the sum of the entries of `μ`. -/
theorem IsTypeLE.lengthIndex_eq_sum (h : L.IsTypeLE K M μ) : lengthIndex L M = ∑ i, μ i := by
  obtain ⟨a, ha, haμ⟩ := h
  rw [lengthIndex_eq_sum_latticeElementaryDivisors K, ha, Finset.sum_map_val, haμ.sum]

/-- An upper bound for the entries of `μ` bounds the elementary divisors of a pair of lattices
bounded by `μ`. -/
theorem IsTypeLE.forall_latticeElementaryDivisors_le (h : L.IsTypeLE K M μ) {n : ℤ}
    (hn : ∀ i, μ i ≤ n) : ∀ a ∈ L.latticeElementaryDivisors K M, a ≤ n := by
  obtain ⟨a, ha, haμ⟩ := h
  simpa [ha] using haμ.apply_le hn

/-- A lower bound for the entries of `μ` bounds the elementary divisors of a pair of lattices
bounded by `μ` from below. -/
theorem IsTypeLE.forall_le_latticeElementaryDivisors (h : L.IsTypeLE K M μ) {n : ℤ}
    (hn : ∀ i, n ≤ μ i) : ∀ a ∈ L.latticeElementaryDivisors K M, n ≤ a := by
  obtain ⟨a, ha, haμ⟩ := h
  simpa [ha] using haμ.le_apply hn

/-- Two lattices are bounded by the zero vector exactly when they coincide. -/
theorem isTypeLE_zero_iff (hι : Fintype.card ι = finrank K V) :
    L.IsTypeLE K M (0 : ι → ℤ) ↔ L = M := by
  simp [IsTypeLE, ← latticeElementaryDivisors_eq_replicate_zero_iff (K := K) L M, ← hι]

/-- Exchanging the two lattices negates the bound. -/
theorem IsTypeLE.swap (h : L.IsTypeLE K M μ) : M.IsTypeLE K L (-μ) := by
  obtain ⟨a, ha, haμ⟩ := h
  exact ⟨-a, by simp [latticeElementaryDivisors_swap L M, ha], haμ.neg⟩

/-- The pair `(M, L)` is bounded by `-μ` exactly when `(L, M)` is bounded by `μ`. -/
@[simp]
theorem isTypeLE_neg_iff : M.IsTypeLE K L (-μ) ↔ L.IsTypeLE K M μ :=
  ⟨fun h ↦ by simpa using h.swap, .swap⟩

/-- Integral duality exchanges the two lattices: the pair of dual lattices of `(L, M)` is bounded by
`μ` exactly when `(M, L)` is. -/
@[simp]
theorem isTypeLE_dualLattice_iff :
    (L.dualLattice K).IsTypeLE K (M.dualLattice K) μ ↔ M.IsTypeLE K L μ := by
  rw [isTypeLE_iff, latticeElementaryDivisors_dualLattice, ← latticeElementaryDivisors_swap,
    isTypeLE_iff]

/-- The bound is invariant under linear equivalences of the ambient spaces. -/
@[simp]
theorem isTypeLE_map_iff {W : Type*} [AddCommGroup W] [Module R W] [Module K W]
    [IsScalarTower R K W] (f : V ≃ₗ[K] W) :
    letI := isFullLattice_map L f.toLinearMap f.surjective
    letI := isFullLattice_map M f.toLinearMap f.surjective
    (L.map (f.toLinearMap.restrictScalars R)).IsTypeLE K
      (M.map (f.toLinearMap.restrictScalars R)) μ ↔ L.IsTypeLE K M μ := by
  rw [isTypeLE_iff, latticeElementaryDivisors_map, isTypeLE_iff]

end API

variable {L M : Submodule R V} [L.IsFullLattice K] [M.IsFullLattice K]

/-- **Chains with prescribed elementary divisors.** If the elementary divisors of `(L, M)` are the
entries of `∑ j, x j`, then there is a chain `L = Λ 0, Λ 1, …, Λ m = M` of full lattices such that
the elementary divisors of `(Λ j, Λ (j + 1))` are the entries of `x j`. -/
theorem exists_chain_latticeElementaryDivisors_eq {m : ℕ} (x : Fin m → ι → ℤ)
    (h : L.latticeElementaryDivisors K M = Finset.univ.val.map (∑ j, x j)) :
    ∃ (Λ : Fin (m + 1) → Submodule R V) (_ : ∀ j, (Λ j).IsFullLattice K),
      Λ 0 = L ∧ Λ (Fin.last m) = M ∧
        ∀ j : Fin m, (Λ j.castSucc).latticeElementaryDivisors K (Λ j.succ) =
          Finset.univ.val.map (x j) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ht₀ : algebraMap R K t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  obtain ⟨b, c, hbc⟩ := exists_basis_of_latticeElementaryDivisors_eq ht h
  -- `v s` is the basis `t ^ s i • b i` of `V`, and `Λ j` is the span of `v (x 0 + ⋯ + x (j - 1))`.
  obtain ⟨v, hv⟩ : ∃ v : (ι → ℤ) → Basis ι K V,
      ∀ s i, v s i = algebraMap R K t ^ s i • (b i : V) :=
    ⟨fun s ↦ (b.extendOfIsFullLattice K).unitsSMul fun i ↦ Units.mk0 _ ht₀ ^ s i,
      fun s i ↦ by simp [Basis.unitsSMul_apply, Units.smul_def]⟩
  let Λ (j : Fin (m + 1)) : Submodule R V := span R (Set.range (v (Fin.partialSum x j)))
  have hΛ (j) : (Λ j).IsFullLattice K :=
    isFullLattice_span (Set.finite_range _) (v (Fin.partialSum x j)).span_eq
  refine ⟨Λ, hΛ, ?_, ?_, fun j ↦ ?_⟩
  · rw [← b.span_range_extendOfIsFullLattice (K := K)]
    refine congrArg (fun w ↦ span R (Set.range w)) (funext fun i ↦ ?_)
    simp [hv]
  · rw [← c.span_range_extendOfIsFullLattice (K := K)]
    refine congrArg (fun w ↦ span R (Set.range w)) (funext fun i ↦ ?_)
    simp [hv, hbc, Fin.partialSum_last]
  · have hs : v (Fin.partialSum x j.succ) =
        fun i ↦ algebraMap R K t ^ x j i • v (Fin.partialSum x j.castSucc) i := by
      ext i
      rw [hv, hv, smul_smul, ← zpow_add₀ ht₀, Fin.partialSum_succ, Pi.add_apply, add_comm]
    exact latticeElementaryDivisors_eq_of_linearIndependent (L := Λ j.castSucc) (M := Λ j.succ)
      (v (Fin.partialSum x j.castSucc)).linearIndependent rfl ht (x j) (by rw [← hs])

/-- **Bounded chains reach every pair within the summed bound.** If the elementary divisors of
`(L, M)` are bounded by `∑ j, μ j`, then there is a chain `L = Λ 0, Λ 1, …, Λ m = M` of full
lattices such that `(Λ j, Λ (j + 1))` is bounded by `μ j`. -/
theorem IsTypeLE.exists_chain {m : ℕ} {μ : Fin m → ι → ℤ} (h : L.IsTypeLE K M (∑ j, μ j)) :
    ∃ (Λ : Fin (m + 1) → Submodule R V) (_ : ∀ j, (Λ j).IsFullLattice K),
      Λ 0 = L ∧ Λ (Fin.last m) = M ∧ ∀ j : Fin m, (Λ j.castSucc).IsTypeLE K (Λ j.succ) (μ j) := by
  obtain ⟨a, ha, haμ⟩ := h
  obtain ⟨x, rfl, hx⟩ := haμ.exists_eq_sum
  obtain ⟨Λ, hΛ, h₀, hm, hstep⟩ := exists_chain_latticeElementaryDivisors_eq x ha
  exact ⟨Λ, hΛ, h₀, hm, fun j ↦ ⟨x j, hstep j, hx j (Finset.mem_univ j)⟩⟩

/-- If the elementary divisors of `(L, M)` are bounded by `μ + ν`, then there is a full lattice `N`
such that `(L, N)` is bounded by `μ` and `(N, M)` is bounded by `ν`. -/
theorem IsTypeLE.exists_between {μ ν : ι → ℤ} (h : L.IsTypeLE K M (μ + ν)) :
    ∃ (N : Submodule R V) (_ : N.IsFullLattice K), L.IsTypeLE K N μ ∧ N.IsTypeLE K M ν := by
  have h' : L.IsTypeLE K M (∑ j, ![μ, ν] j) := by simpa using h
  obtain ⟨Λ, hΛ, rfl, rfl, hstep⟩ := h'.exists_chain
  exact ⟨Λ 1, hΛ 1, by simpa using hstep 0, by simpa using hstep 1⟩

end Submodule
