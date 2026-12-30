/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.Algebra.Module.Lattice.ValuationRing
public import TauCeti.Algebra.Module.Lattice.ZPowLattice

/-!
# Elementary divisors of intersections and sums of lattices

Let `R` be a discrete valuation ring with uniformizer `t` and fraction field `K`, viewing `t` as a
unit `π` of `K`, and let `L` and `M` be full lattices in a `K`-vector space. In a basis `b` of `L`
for which `t ^ aᵢ • bᵢ` is a basis of `M` (`Submodule.exists_eq_zpowLattice`), every lattice built
from `L` and `M` by rescaling, intersection and sum is again spanned by rescaled vectors
`t ^ eᵢ • bᵢ` (`Module.Basis.zpowLattice`), and the exponents are computed coordinatewise. So the
elementary divisors of `(L, π ^ j M)`, `(L, π ^ n L ⊓ M)` and `(L, π ^ n L ⊔ M)` are those of
`(L, M)` shifted by `j`, raised to at least `n`, and lowered to at most `n`
(`Submodule.latticeElementaryDivisors_zpow_smul`,
`Submodule.latticeElementaryDivisors_zpow_smul_inf`,
`Submodule.latticeElementaryDivisors_zpow_smul_sup`).

These formulas determine certain lattices `N` between `𝔪 L` and `L` from `L` and `M`. Suppose that
the elementary divisors of `(L, N)` are `ωᵢ ∈ {0, 1}`, those of `(N, M)` are `νᵢ`, and those of
`(L, M)` are the sums `ωᵢ + νᵢ`, enumerated by the same index set, and that an integer `k` separates
the two kinds of indices: `νᵢ ≤ k` when `ωᵢ = 0` and `k ≤ νᵢ` when `ωᵢ = 1`. Then
`N = π L ⊔ (L ⊓ π ^ (-k) M)`
(`Submodule.eq_smul_sup_inf_zpow_smul_of_latticeElementaryDivisors_eq`).
For example, if `L` has basis `e₁, e₂` and `M` has basis `t ^ 3 e₁, t e₂`, with `ω = (1, 0)`,
`ν = (2, 1)` and `k = 1`, then `L ⊓ π⁻¹ M` has basis `t ^ 2 e₁, e₂` and `N` has basis `t e₁, e₂`.
This is the first step of the induction showing that a chain of lattices whose end points attain
the sum of the bounds of its steps is determined by its end points.
-/

public section

open Module
open scoped Pointwise

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

variable {L M : Submodule R V} [L.IsFullLattice K] [M.IsFullLattice K] {t : R} (ht : Irreducible t)
  {π : Kˣ} (hπ : (π : K) = algebraMap R K t)
include ht hπ

/-- **Simultaneous diagonal form of two lattices.** There is a basis `B` of `V` in which `L` is
spanned by the vectors `Bᵢ` and `M` by the rescaled vectors `π ^ aᵢ • Bᵢ`, where the `aᵢ` are the
elementary divisors of `(L, M)`. -/
theorem exists_eq_zpowLattice :
    ∃ (a : Fin (finrank K V) → ℤ) (B : Basis (Fin (finrank K V)) K V),
      L.latticeElementaryDivisors K M = Finset.univ.val.map a ∧
        L = B.zpowLattice R π 0 ∧ M = B.zpowLattice R π a := by
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  refine ⟨a, b.extendOfIsFullLattice K, hD, ?_, ?_⟩
  · rw [Basis.zpowLattice_zero, b.span_range_extendOfIsFullLattice (K := K)]
  · rw [Basis.zpowLattice_eq_span hπ, ← c.span_range_extendOfIsFullLattice (K := K)]
    congr 2
    ext i
    simp [hbc]

/-- If `L` is spanned by the vectors `Bᵢ` and `N` by the rescaled vectors `π ^ eᵢ • Bᵢ`, the
elementary divisors of `(L, N)` are the `eᵢ`. The lattices are given by equations so that their
`Submodule.IsFullLattice` instances can be arbitrary. -/
theorem latticeElementaryDivisors_eq_of_eq_zpowLattice {ι : Type*} [Fintype ι]
    {B : Basis ι K V} (hL : L = B.zpowLattice R π 0) {N : Submodule R V} [N.IsFullLattice K]
    {e : ι → ℤ} (hN : N = B.zpowLattice R π e) :
    L.latticeElementaryDivisors K N = Finset.univ.val.map e :=
  latticeElementaryDivisors_eq_of_linearIndependent B.linearIndependent
    (by rw [hL, Basis.zpowLattice_zero]) ht e (by rw [hN, Basis.zpowLattice_eq_span hπ])

/-- Rescaling the second lattice by `π ^ j` adds `j` to every elementary divisor. -/
theorem latticeElementaryDivisors_zpow_smul (j : ℤ) :
    L.latticeElementaryDivisors K (π ^ j • M) = (L.latticeElementaryDivisors K M).map (· + j) := by
  obtain ⟨a, B, hD, hL, hM⟩ := exists_eq_zpowLattice ht hπ (L := L) (M := M)
  rw [latticeElementaryDivisors_eq_of_eq_zpowLattice ht hπ hL
    (by rw [hM, Basis.zpow_smul_zpowLattice]), hD, Multiset.map_map]
  rfl

/-- The elementary divisors of `(L, π ^ n L ⊓ M)` are those of `(L, M)` raised to at least `n`. -/
theorem latticeElementaryDivisors_zpow_smul_inf (n : ℤ) :
    L.latticeElementaryDivisors K (π ^ n • L ⊓ M) =
      (L.latticeElementaryDivisors K M).map (max n) := by
  obtain ⟨a, B, hD, hL, hM⟩ := exists_eq_zpowLattice ht hπ (L := L) (M := M)
  have hN : π ^ n • L ⊓ M = B.zpowLattice R π ((fun _ ↦ n) ⊔ a) := by
    conv_lhs => rw [hL, hM]
    rw [Basis.zpow_smul_zpowLattice, Basis.zpowLattice_inf hπ]
    simp only [Pi.zero_apply, zero_add]
  rw [latticeElementaryDivisors_eq_of_eq_zpowLattice ht hπ hL hN, hD, Multiset.map_map]
  rfl

/-- The elementary divisors of `(L, π ^ n L ⊔ M)` are those of `(L, M)` lowered to at most `n`. -/
theorem latticeElementaryDivisors_zpow_smul_sup (n : ℤ) :
    L.latticeElementaryDivisors K (π ^ n • L ⊔ M) =
      (L.latticeElementaryDivisors K M).map (min n) := by
  obtain ⟨a, B, hD, hL, hM⟩ := exists_eq_zpowLattice ht hπ (L := L) (M := M)
  have hN : π ^ n • L ⊔ M = B.zpowLattice R π ((fun _ ↦ n) ⊓ a) := by
    conv_lhs => rw [hL, hM]
    rw [Basis.zpow_smul_zpowLattice, Basis.zpowLattice_sup hπ]
    simp only [Pi.zero_apply, zero_add]
  rw [latticeElementaryDivisors_eq_of_eq_zpowLattice ht hπ hL hN, hD, Multiset.map_map]
  rfl

omit ht hπ in
/-- A full sublattice `B ≤ A` with the same index as `A` relative to a third full lattice is `A`. -/
private theorem eq_of_le_of_lengthIndex_eq {A B C : Submodule R V} [A.IsFullLattice K]
    [B.IsFullLattice K] [C.IsFullLattice K] (hBA : B ≤ A)
    (h : lengthIndex C A = lengthIndex C B) : B = A :=
  hBA.eq_of_not_lt fun hlt ↦ by
    have hpos := lengthIndex_pos_of_lt K (IsLattice.fg K A) hlt
    have hadd := lengthIndex_add_lengthIndex K C A B
    omega

/-- **A lattice `N` between `𝔪 L` and `L` is determined by `L` and `M`** when the elementary
divisors `ωᵢ ∈ {0, 1}` of `(L, N)` and `νᵢ` of `(N, M)` add up to those of `(L, M)`, and an integer
`k` separates the `νᵢ` with `ωᵢ = 0` from those with `ωᵢ = 1`. Precisely, let the elementary
divisors of `(L, M)` be `ωᵢ + νᵢ`, and let `k` satisfy `νᵢ ≤ k` when `ωᵢ = 0` and `k ≤ νᵢ` when
`ωᵢ = 1`. Then `N = π L ⊔ (L ⊓ π ^ (-k) M)`. -/
theorem eq_smul_sup_inf_zpow_smul_of_latticeElementaryDivisors_eq {ι : Type*} [Fintype ι]
    {N : Submodule R V} [N.IsFullLattice K] {ω ν : ι → ℤ} {k : ℤ}
    (hLN : L.latticeElementaryDivisors K N = Finset.univ.val.map ω)
    (hNM : N.latticeElementaryDivisors K M = Finset.univ.val.map ν)
    (hLM : L.latticeElementaryDivisors K M = Finset.univ.val.map (ω + ν))
    (hk : ∀ i, ω i = 0 ∧ ν i ≤ k ∨ ω i = 1 ∧ k ≤ ν i) :
    N = π • L ⊔ (L ⊓ π ^ (-k) • M) := by
  have hNL : N ≤ L := (forall_latticeElementaryDivisors_nonneg_iff K).1 <| by
    simp only [hLN, Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i
    rcases hk i with h | h <;> omega
  have hπL : π • L ≤ N := by
    rw [← zpow_one π, ← forall_latticeElementaryDivisors_le_iff ht hπ]
    simp only [hLN, Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i
    rcases hk i with h | h <;> omega
  set M' := π ^ (-k) • M
  -- The indices of `L ⊓ M'` and `N ⊓ M'` in `L` agree, so `N ⊓ M' = L ⊓ M'` lies in `N`.
  have hsum (N' : Submodule R V) [N'.IsFullLattice K] {c : ι → ℤ}
      (hc : N'.latticeElementaryDivisors K M = Finset.univ.val.map c) :
      lengthIndex N' (N' ⊓ M') = ∑ i, max 0 (c i + -k) := by
    have h := latticeElementaryDivisors_zpow_smul_inf ht hπ (L := N') (M := M') 0
    rw [latticeElementaryDivisors_zpow_smul ht hπ, hc, Multiset.map_map, Multiset.map_map] at h
    simp only [zpow_zero, one_smul] at h
    rw [lengthIndex_eq_sum_latticeElementaryDivisors K, h]
    rfl
  have hLMN : lengthIndex L (N ⊓ M') = lengthIndex L (L ⊓ M') := by
    rw [← lengthIndex_add_lengthIndex K L N, lengthIndex_eq_sum_latticeElementaryDivisors K L N,
      hLN, hsum N hNM, hsum L hLM, Finset.sum_map_val, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    rcases hk i with h | h <;> omega
  have hinf : N ⊓ M' = L ⊓ M' := eq_of_le_of_lengthIndex_eq (K := K) (inf_le_inf_right _ hNL)
    hLMN.symm
  have hle : π • L ⊔ (L ⊓ M') ≤ N := sup_le hπL (hinf ▸ inf_le_left)
  -- Both lattices have index `∑ ωᵢ` in `L`, so they are equal.
  have hY : L.latticeElementaryDivisors K (π • L ⊔ (L ⊓ M')) = Finset.univ.val.map ω := by
    have h := latticeElementaryDivisors_zpow_smul_inf ht hπ (L := L) (M := M') 0
    simp only [zpow_zero, one_smul] at h
    have h₁ := latticeElementaryDivisors_zpow_smul_sup ht hπ (L := L) (M := L ⊓ M') 1
    simp only [zpow_one] at h₁
    rw [h₁, h, latticeElementaryDivisors_zpow_smul ht hπ, hLM]
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Pi.add_apply]
    rcases hk i with h | h <;> omega
  refine (eq_of_le_of_lengthIndex_eq (K := K) (C := L) hle ?_).symm
  rw [lengthIndex_eq_sum_latticeElementaryDivisors K L N,
    lengthIndex_eq_sum_latticeElementaryDivisors K L (π • L ⊔ (L ⊓ M')), hLN, hY]

end Submodule
