/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.Algebra.Module.Lattice.ValuationRing

/-!
# Elementary divisors of intersections and sums of lattices

Let `R` be a discrete valuation ring with uniformizer `t` and fraction field `K`, viewing `t` as a
unit `π` of `K`, and let `L` and `M` be full lattices in a `K`-vector space. In a basis `b` of `L`
for which `t ^ aᵢ • bᵢ` is a basis of `M`, every lattice built from `L` and `M` by rescaling,
intersection and sum is again spanned by rescaled vectors `t ^ eᵢ • bᵢ`, and the exponents are
computed coordinatewise. So the elementary divisors of `(L, π ^ j M)`, `(L, π ^ n L ⊓ M)` and
`(L, π ^ n L ⊔ M)` are those of `(L, M)` shifted by `j`, raised to at least `n`, and lowered to at
most `n` (`Submodule.latticeElementaryDivisors_zpow_smul`,
`Submodule.latticeElementaryDivisors_zpow_smul_inf`,
`Submodule.latticeElementaryDivisors_zpow_smul_sup`).

These formulas determine a lattice `N` between `L` and `𝔪 L` from its elementary divisors and those
of `(N, M)`, when the elementary divisors of `(L, M)` attain their bound. Suppose that the
elementary divisors of `(L, N)` are `ωᵢ ∈ {0, 1}`, those of `(N, M)` are `νᵢ`, and those of `(L, M)`
are `ωᵢ + νᵢ`, enumerated by the same index set, and that an integer `k` separates the two kinds of
indices: `νᵢ ≤ k` when `ωᵢ = 0` and `k ≤ νᵢ` when `ωᵢ = 1`. Then `N = π L ⊔ (L ⊓ π ^ (-k) M)`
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

section Diagonal

variable {ι : Type*} (B : Basis ι K V) (π : Kˣ)

/-- The lattice with basis `π ^ eᵢ • Bᵢ`. -/
private noncomputable def diagLattice (e : ι → ℤ) : Submodule R V :=
  span R (Set.range (B.unitsSMul fun i ↦ π ^ e i))

variable {B π}

private theorem mem_diagLattice {e : ι → ℤ} {v : V} :
    v ∈ diagLattice (R := R) B π e ↔
      ∀ i, ((π : K) ^ e i)⁻¹ * B.repr v i ∈ Set.range (algebraMap R K) := by
  simp [diagLattice, Basis.mem_span_iff_repr_mem, Basis.repr_unitsSMul, Units.smul_def]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- A larger power of `π` is an integral multiple of a smaller one. -/
private theorem zpow_eq_algebraMap_mul {t : R} (hπ : (π : K) = algebraMap R K t) {a b : ℤ}
    (h : a ≤ b) : (π : K) ^ b = algebraMap R K (t ^ (b - a).toNat) * (π : K) ^ a := by
  rw [map_pow, ← hπ, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h),
    ← zpow_add₀ π.ne_zero, sub_add_cancel]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem diagLattice_anti {t : R} (hπ : (π : K) = algebraMap R K t) {e f : ι → ℤ}
    (h : e ≤ f) : diagLattice (R := R) B π f ≤ diagLattice B π e := by
  rw [diagLattice, span_le]
  rintro _ ⟨i, rfl⟩
  have hi : (B.unitsSMul fun i ↦ π ^ f i) i =
      t ^ (f i - e i).toNat • (B.unitsSMul fun i ↦ π ^ e i) i := by
    simp only [Basis.unitsSMul_apply, Units.smul_def, Units.val_zpow_eq_zpow_val,
      zpow_eq_algebraMap_mul hπ (h i), mul_smul, algebraMap_smul]
  rw [SetLike.mem_coe, hi]
  exact smul_mem _ _ (subset_span ⟨i, rfl⟩)

private theorem diagLattice_inf {t : R} (hπ : (π : K) = algebraMap R K t) (e f : ι → ℤ) :
    diagLattice (R := R) B π e ⊓ diagLattice B π f = diagLattice B π (e ⊔ f) := by
  refine le_antisymm (fun v hv ↦ mem_diagLattice.2 fun i ↦ ?_)
    (le_inf (diagLattice_anti hπ le_sup_left) (diagLattice_anti hπ le_sup_right))
  rw [Pi.sup_apply]
  rcases le_total (e i) (f i) with h | h
  · simpa [max_eq_right h] using mem_diagLattice.1 hv.2 i
  · simpa [max_eq_left h] using mem_diagLattice.1 hv.1 i

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem diagLattice_sup {t : R} (hπ : (π : K) = algebraMap R K t) (e f : ι → ℤ) :
    diagLattice (R := R) B π e ⊔ diagLattice B π f = diagLattice B π (e ⊓ f) := by
  refine le_antisymm
    (sup_le (diagLattice_anti hπ inf_le_left) (diagLattice_anti hπ inf_le_right)) ?_
  refine span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  rcases le_total (e i) (f i) with h | h
  · exact mem_sup_left (subset_span ⟨i, by simp [Basis.unitsSMul_apply, min_eq_left h]⟩)
  · exact mem_sup_right (subset_span ⟨i, by simp [Basis.unitsSMul_apply, min_eq_right h]⟩)

private theorem zpow_smul_diagLattice (j : ℤ) (e : ι → ℤ) :
    π ^ j • diagLattice (R := R) B π e = diagLattice B π fun i ↦ e i + j := by
  ext v
  refine mem_pointwise_smul_iff_inv_smul_mem.trans ?_
  rw [mem_diagLattice, mem_diagLattice]
  refine forall_congr' fun i ↦ ?_
  rw [Units.smul_def, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, ← mul_inv, ← zpow_add₀ π.ne_zero]

end Diagonal

variable {L M : Submodule R V} [L.IsFullLattice K] [M.IsFullLattice K] {t : R} (ht : Irreducible t)
  {π : Kˣ} (hπ : (π : K) = algebraMap R K t)
include ht hπ

/-- In a basis `B` of `V` extended from an adapted basis of `L`, the lattices `L` and `M` are
spanned by the rescaled vectors `π ^ eᵢ • Bᵢ` for `e = 0` and `e` the elementary divisors. -/
private theorem exists_diagLattice_eq :
    ∃ (a : Fin (finrank K V) → ℤ) (B : Basis (Fin (finrank K V)) K V),
      L.latticeElementaryDivisors K M = Finset.univ.val.map a ∧
        L = diagLattice B π 0 ∧ M = diagLattice B π a := by
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  refine ⟨a, b.extendOfIsFullLattice K, hD, ?_, ?_⟩
  · refine (b.span_range_extendOfIsFullLattice (K := K)).symm.trans ?_
    unfold diagLattice
    congr 2
    ext i
    simp [Basis.unitsSMul_apply]
  · refine (c.span_range_extendOfIsFullLattice (K := K)).symm.trans ?_
    unfold diagLattice
    congr 2
    ext i
    simp [Basis.unitsSMul_apply, Units.smul_def, hbc, hπ]

/-- If `L` is spanned by `Bᵢ` and `N` by `π ^ eᵢ • Bᵢ`, the elementary divisors of `(L, N)` are the
`eᵢ`. -/
private theorem latticeElementaryDivisors_eq_of_eq_diagLattice {ι : Type*} [Fintype ι]
    {B : Basis ι K V} (hL : L = diagLattice B π 0) {N : Submodule R V} [N.IsFullLattice K]
    {e : ι → ℤ} (hN : N = diagLattice B π e) :
    L.latticeElementaryDivisors K N = Finset.univ.val.map e := by
  refine latticeElementaryDivisors_eq_of_linearIndependent B.linearIndependent ?_ ht e ?_
  · rw [hL, diagLattice]
    congr 2
    ext i
    simp [Basis.unitsSMul_apply]
  · rw [hN, diagLattice]
    congr 2
    ext i
    simp [Basis.unitsSMul_apply, Units.smul_def, hπ]

/-- Rescaling the second lattice by `π ^ j` adds `j` to every elementary divisor. -/
theorem latticeElementaryDivisors_zpow_smul (j : ℤ) :
    L.latticeElementaryDivisors K (π ^ j • M) = (L.latticeElementaryDivisors K M).map (· + j) := by
  obtain ⟨a, B, hD, hL, hM⟩ := exists_diagLattice_eq ht hπ (L := L) (M := M)
  rw [latticeElementaryDivisors_eq_of_eq_diagLattice ht hπ hL
    (by rw [hM, zpow_smul_diagLattice]), hD, Multiset.map_map]
  rfl

/-- The elementary divisors of `(L, π ^ n L ⊓ M)` are those of `(L, M)` raised to at least `n`. -/
theorem latticeElementaryDivisors_zpow_smul_inf (n : ℤ) :
    L.latticeElementaryDivisors K (π ^ n • L ⊓ M) =
      (L.latticeElementaryDivisors K M).map (max n) := by
  obtain ⟨a, B, hD, hL, hM⟩ := exists_diagLattice_eq ht hπ (L := L) (M := M)
  have hN : π ^ n • L ⊓ M = diagLattice B π ((fun _ ↦ n) ⊔ a) := by
    conv_lhs => rw [hL, hM]
    rw [zpow_smul_diagLattice, diagLattice_inf hπ]
    simp only [Pi.zero_apply, zero_add]
  rw [latticeElementaryDivisors_eq_of_eq_diagLattice ht hπ hL hN, hD, Multiset.map_map]
  rfl

/-- The elementary divisors of `(L, π ^ n L ⊔ M)` are those of `(L, M)` lowered to at most `n`. -/
theorem latticeElementaryDivisors_zpow_smul_sup (n : ℤ) :
    L.latticeElementaryDivisors K (π ^ n • L ⊔ M) =
      (L.latticeElementaryDivisors K M).map (min n) := by
  obtain ⟨a, B, hD, hL, hM⟩ := exists_diagLattice_eq ht hπ (L := L) (M := M)
  have hN : π ^ n • L ⊔ M = diagLattice B π ((fun _ ↦ n) ⊓ a) := by
    conv_lhs => rw [hL, hM]
    rw [zpow_smul_diagLattice, diagLattice_sup hπ]
    simp only [Pi.zero_apply, zero_add]
  rw [latticeElementaryDivisors_eq_of_eq_diagLattice ht hπ hL hN, hD, Multiset.map_map]
  rfl

/-- **A lattice below `L` and above `𝔪 L` is determined by `M`** when the elementary divisors of
`(L, M)` are the sums of those of `(L, N)` and `(N, M)`. Precisely, let the elementary divisors of
`(L, N)` be `ωᵢ ∈ {0, 1}`, those of `(N, M)` be `νᵢ` and those of `(L, M)` be `ωᵢ + νᵢ`, and let
`k` satisfy `νᵢ ≤ k` when `ωᵢ = 0` and `k ≤ νᵢ` when `ωᵢ = 1`. Then `N = π L ⊔ (L ⊓ π ^ (-k) M)`.
-/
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
  have hinf : N ⊓ M' = L ⊓ M' := by
    refine (inf_le_inf_right _ hNL).eq_of_not_lt fun hlt ↦ ?_
    have hpos := lengthIndex_pos_of_lt K (IsLattice.fg K (L ⊓ M')) hlt
    have hadd := lengthIndex_add_lengthIndex K L (L ⊓ M') (N ⊓ M')
    omega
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
  refine (hle.eq_of_not_lt fun hlt ↦ ?_).symm
  have hpos := lengthIndex_pos_of_lt K (IsLattice.fg K N) hlt
  have hadd := lengthIndex_add_lengthIndex K L N (π • L ⊔ (L ⊓ M'))
  rw [lengthIndex_eq_sum_latticeElementaryDivisors K L N,
    lengthIndex_eq_sum_latticeElementaryDivisors K L (π • L ⊔ (L ⊓ M')), hLN, hY] at hadd
  omega

end Submodule
