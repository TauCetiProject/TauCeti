/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal

/-!
# The trace filtration of a pair of lattices

Let `R` be a discrete valuation ring with maximal ideal `𝔪`, uniformizer `t` and fraction field
`K`, and let `L₁`, `L₂` be full lattices in a `K`-vector space `V`. The *trace filtration* of the
bilattice `(V, L₁, L₂)` is the decreasing `ℤ`-indexed filtration of the residue space `L₁ / 𝔪 L₁`
by the subspaces

```text
trFil^i = image ((t ^ i L₂) ∩ L₁ → L₁ / 𝔪 L₁).
```

The intersection is formed in `V` before reducing modulo `𝔪`: the image of `L₂` alone in a
quotient does not see how the two lattices sit relative to each other. Replacing `t` by another
uniformizer does not change the translate `t ^ i L₂`, so the filtration depends only on the two
lattices (`Submodule.restrictScalars_traceFiltration`).

If `b` is a basis of `L₁` such that the vectors `t ^ aⱼ • bⱼ` form a basis of `L₂`, then
`trFil^i` is spanned by the classes of the `bⱼ` with `aⱼ ≤ -i`. Hence the jumps of the filtration
are the negatives `-aⱼ` of the elementary divisors `Submodule.latticeElementaryDivisors`, and the
dimension of `trFil^i` is the number of elementary divisors at most `-i`. For example, in `V = K`
with `L₁ = R` and `L₂ = t ^ a R`, the space `trFil^i` is the whole residue field exactly when
`i ≤ -a`, and zero otherwise. Exchanging the lattices gives the second trace filtration, on
`L₂ / 𝔪 L₂`, whose jumps are the elementary divisors themselves
(`Submodule.latticeElementaryDivisors_swap`).

## Main definitions

* `Submodule.traceFiltration`: the subspace `trFil^i` of `L₁ / 𝔪 L₁` over `R / 𝔪`.

## Main statements

* `Submodule.mem_traceFiltration_iff`: `trFil^i` consists of the classes of the vectors of `L₁`
  lying in `t ^ i L₂`, for any uniformizer `t`.
* `Submodule.traceFiltration_antitone`: the filtration is decreasing.
* `Submodule.traceFiltration_zpow_smul`: replacing `L₂` by `t ^ n L₂` shifts the index by `n`.
* `Submodule.traceFiltration_eq_span_of_basis`: in adapted bases, `trFil^i` is spanned by the
  classes of the `bⱼ` with `aⱼ ≤ -i`.
* `Submodule.finrank_traceFiltration`: the dimension of `trFil^i` is the number of elementary
  divisors at most `-i`.
* `Submodule.traceFiltration_eq_top`, `Submodule.traceFiltration_eq_bot`: the filtration is
  exhaustive and separated, with all jumps in the interval spanned by the negated elementary
  divisors.

## References

* S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge structures I*, §3.2, Definition 3.2.1
  and Lemma 3.2.3, <https://arxiv.org/abs/2308.11065>.
-/

public section

open IsLocalRing Module
open scoped Pointwise

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  (L M : Submodule R V)

variable (R K) in
/-- A discrete valuation ring has a uniformizer, which is a unit of its fraction field. -/
private theorem exists_units_eq_algebraMap_irreducible :
    ∃ π : Kˣ, ∃ ϖ : R, Irreducible ϖ ∧ (π : K) = algebraMap R K ϖ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact ⟨Units.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ.ne_zero), ϖ, hϖ,
    rfl⟩

variable (K) in
/-- The trace filtration `trFil^i` of a pair of lattices `L₁`, `L₂`: the image in the residue
space `L₁ / 𝔪 L₁` of the vectors of `L₁` lying in `t ^ i L₂`, where `t` is a uniformizer of `R`.
It does not depend on the uniformizer (`Submodule.restrictScalars_traceFiltration`). -/
noncomputable def traceFiltration (i : ℤ) :
    Submodule (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) :=
  span (R ⧸ maximalIdeal R)
    ((((exists_units_eq_algebraMap_irreducible R K).choose ^ i • M).comap L.subtype).map
      (maximalIdeal R • (⊤ : Submodule R L)).mkQ : Set (L ⧸ maximalIdeal R • (⊤ : Submodule R L)))

variable {L M}

/-- **Change of uniformizer.** For every uniformizer `ϖ`, viewed as a unit `π` of `K`, the trace
filtration `trFil^i` is, as an `R`-submodule, the image of `L₁ ∩ π ^ i L₂` in `L₁ / 𝔪 L₁`. -/
theorem restrictScalars_traceFiltration {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) (i : ℤ) :
    (L.traceFiltration K M i).restrictScalars R =
      ((π ^ i • M).comap L.subtype).map (maximalIdeal R • (⊤ : Submodule R L)).mkQ := by
  obtain ⟨ϖ₀, hϖ₀, hπ₀⟩ := (exists_units_eq_algebraMap_irreducible R K).choose_spec
  rw [traceFiltration, restrictScalars_span R _ Ideal.Quotient.mk_surjective, span_eq,
    zpow_smul_eq_zpow_smul_of_irreducible hϖ hϖ₀ hπ hπ₀]

/-- A class lies in `trFil^i` exactly when it has a representative in `L₁ ∩ π ^ i L₂`, for any
uniformizer `ϖ` viewed as a unit `π` of `K`. -/
theorem mem_traceFiltration_iff {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) {i : ℤ} {x : L ⧸ maximalIdeal R • (⊤ : Submodule R L)} :
    x ∈ L.traceFiltration K M i ↔
      ∃ v : L, (v : V) ∈ π ^ i • M ∧ Submodule.Quotient.mk v = x := by
  rw [← restrictScalars_mem R, restrictScalars_traceFiltration hϖ hπ]
  simp

/-- The trace filtration is decreasing. -/
theorem traceFiltration_antitone : Antitone (L.traceFiltration K M) := by
  obtain ⟨π, ϖ, hϖ, hπ⟩ := exists_units_eq_algebraMap_irreducible R K
  intro i j hij
  rw [← restrictScalars_le R, restrictScalars_traceFiltration hϖ hπ,
    restrictScalars_traceFiltration hϖ hπ]
  exact map_mono (comap_mono (zpow_smul_le_zpow_smul hπ hij M))

/-- **Tate twist.** Replacing the second lattice `L₂` by `t ^ n L₂` shifts the trace filtration
by `n`. -/
theorem traceFiltration_zpow_smul {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) (n i : ℤ) :
    L.traceFiltration K (π ^ n • M) i = L.traceFiltration K M (i + n) := by
  rw [← restrictScalars_inj R, restrictScalars_traceFiltration hϖ hπ,
    restrictScalars_traceFiltration hϖ hπ, smul_smul, ← zpow_add]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- If `t ^ aⱼ • bⱼ` is a basis of `L₂` for a basis `b` of `L₁`, then `bⱼ` lies in `t ^ i L₂`
whenever `aⱼ ≤ -i`. -/
private theorem coe_mem_zpow_smul_of_le {ι : Type*} {ϖ : R} {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ j, (c j : V) = algebraMap R K ϖ ^ a j • (b j : V)) {i : ℤ} {j : ι} (hj : a j ≤ -i) :
    (b j : V) ∈ π ^ i • M := by
  refine mem_pointwise_smul_iff_inv_smul_mem.2 ?_
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i - a j by omega)
  -- `π⁻ⁱ bⱼ = ϖ ^ m • cⱼ` with `m = -i - aⱼ ≥ 0`.
  have : (π ^ i)⁻¹ • (b j : V) = ϖ ^ m • (c j : V) := by
    rw [h, ← algebraMap_smul K (ϖ ^ m), smul_smul, map_pow, ← hπ, ← zpow_natCast, ← hm,
      Units.smul_def, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, ← zpow_neg,
      ← zpow_add₀ π.ne_zero]
    ring_nf
  rw [this]
  exact M.smul_mem _ (c j).property

variable (K) in
/-- If `t ^ aⱼ • bⱼ` is a basis of `L₂` for a basis `b` of `L₁`, the coordinate along `bⱼ` of a
vector of `L₁ ∩ t ^ i L₂` lies in `𝔪` whenever `aⱼ > -i`. -/
private theorem repr_mem_maximalIdeal [L.IsFullLattice K] {ι : Type*} {ϖ : R}
    (hϖ : Irreducible ϖ) {π : Kˣ} (hπ : (π : K) = algebraMap R K ϖ) (b : Basis ι R L)
    (c : Basis ι R M) (a : ι → ℤ) (h : ∀ j, (c j : V) = algebraMap R K ϖ ^ a j • (b j : V))
    {i : ℤ} {v : L} (hv : (v : V) ∈ π ^ i • M) {j : ι} (hj : -i < a j) :
    b.repr v j ∈ maximalIdeal R := by
  let B := b.extendOfIsFullLattice K
  -- The `K`-basis `π ^ aₖ • bₖ` of `V` spans `L₂` over `R`.
  let B' := B.unitsSMul fun k ↦ π ^ a k
  have hB' : span R (Set.range B') = M := by
    have hrange : Set.range B' = Set.range (M.subtype ∘ c) :=
      congrArg Set.range <| funext fun k ↦ by
        simp [B', B, Basis.unitsSMul_apply, Units.smul_def, h, hπ]
    rw [hrange, Set.range_comp, ← map_span, c.span_eq, map_top, range_subtype]
  have hw : (π ^ i)⁻¹ • (v : V) ∈ M := mem_pointwise_smul_iff_inv_smul_mem.1 hv
  rw [← hB', Basis.mem_span_iff_repr_mem] at hw
  obtain ⟨s, hs⟩ := hw j
  simp only [B', B, Basis.repr_unitsSMul, Units.smul_def, map_smul, Finsupp.smul_apply,
    Basis.extendOfIsFullLattice_repr_coe, smul_eq_mul] at hs
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i + a j by omega)
  have hn0 : n ≠ 0 := by omega
  have hπ0 : (π : K) ≠ 0 := π.ne_zero
  -- In `K`, the coordinate is `π ^ (i + aⱼ)` times the integral coordinate `s`.
  have heq : algebraMap R K (b.repr v j) = algebraMap R K (ϖ ^ n * s) := by
    rw [map_mul, map_pow, ← hπ, hs, ← zpow_natCast, ← hn, Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      zpow_add₀ hπ0]
    field_simp
  rw [IsFractionRing.injective R K heq]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
    ((mem_maximalIdeal _).2 hϖ.not_isUnit) n (Nat.pos_of_ne_zero hn0))

variable (K) in
/-- **The trace filtration in adapted bases.** If `t ^ aⱼ • bⱼ` is a basis of `L₂` for a basis `b`
of `L₁`, then `trFil^i` is spanned by the classes of the `bⱼ` with `aⱼ ≤ -i`. -/
theorem traceFiltration_eq_span_of_basis [L.IsFullLattice K] {ι : Type*} {ϖ : R}
    (hϖ : Irreducible ϖ) (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ j, (c j : V) = algebraMap R K ϖ ^ a j • (b j : V)) (i : ℤ) :
    L.traceFiltration K M i = span (R ⧸ maximalIdeal R)
      ((fun j ↦ Submodule.Quotient.mk (p := maximalIdeal R • (⊤ : Submodule R L)) (b j)) ''
        {j | a j ≤ -i}) := by
  have hϖ0 : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ.ne_zero
  set π := Units.mk0 _ hϖ0
  have hπ : (π : K) = algebraMap R K ϖ := rfl
  apply le_antisymm
  · rw [← restrictScalars_le R, restrictScalars_traceFiltration hϖ hπ,
      restrictScalars_span R _ Ideal.Quotient.mk_surjective, map_le_iff_le_comap]
    rintro v hv
    -- Expand `v` in the basis `b`: the terms with `aⱼ > -i` have coefficients in `𝔪`.
    rw [mem_comap, ← b.linearCombination_repr v, Finsupp.linearCombination_apply, map_finsuppSum]
    refine sum_mem fun j _ ↦ ?_
    dsimp only
    rw [mkQ_apply]
    by_cases hj : a j ≤ -i
    · rw [Quotient.mk_smul]
      exact smul_mem _ _ (subset_span ⟨j, hj, rfl⟩)
    · rw [(Quotient.mk_eq_zero _).2 (smul_mem_smul
        (repr_mem_maximalIdeal K hϖ hπ b c a h hv (by omega)) mem_top)]
      exact zero_mem _
  · rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact (mem_traceFiltration_iff hϖ hπ).2
      ⟨b j, coe_mem_zpow_smul_of_le hπ b c a h hj, rfl⟩

variable [L.IsFullLattice K] [M.IsFullLattice K]

/-- **Jumps of the trace filtration.** The dimension of `trFil^i` over the residue field is the
number of elementary divisors `aⱼ` of the two lattices with `aⱼ ≤ -i`. -/
theorem finrank_traceFiltration (i : ℤ) :
    finrank (R ⧸ maximalIdeal R) (L.traceFiltration K M i) =
      ((L.latticeElementaryDivisors K M).filter (· ≤ -i)).card := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, hD, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  rw [traceFiltration_eq_span_of_basis K ht b c a h, hD, Set.image_eq_range]
  refine (finrank_span_eq_card ((b.linearIndependent_mk_smul_top _).comp _
    Subtype.val_injective)).trans ?_
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    Fintype.card_subtype]
  simp only [Set.mem_ofPred_eq, Function.comp_def]

/-- The trace filtration is everything at indices `i` with every elementary divisor at most
`-i`. -/
theorem traceFiltration_eq_top_of_forall_le {i : ℤ}
    (h : ∀ a ∈ L.latticeElementaryDivisors K M, a ≤ -i) : L.traceFiltration K M i = ⊤ := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  have huniv : {j | a j ≤ -i} = Set.univ :=
    Set.eq_univ_of_forall fun j ↦ h _ (hD ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))
  rw [traceFiltration_eq_span_of_basis K ht b c a hbc, huniv, Set.image_univ,
    ← restrictScalars_inj R, restrictScalars_span R _ Ideal.Quotient.mk_surjective,
    restrictScalars_top]
  have hrange : (Set.range fun j ↦ Submodule.Quotient.mk (p := maximalIdeal R • ⊤) (b j)) =
      (maximalIdeal R • (⊤ : Submodule R L)).mkQ '' Set.range b :=
    Set.range_comp _ _
  rw [hrange, ← map_span, b.span_eq, map_top, range_mkQ]

/-- The trace filtration vanishes at indices `i` with every elementary divisor greater than
`-i`. -/
theorem traceFiltration_eq_bot_of_forall_lt {i : ℤ}
    (h : ∀ a ∈ L.latticeElementaryDivisors K M, -i < a) : L.traceFiltration K M i = ⊥ := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  have hempty : {j | a j ≤ -i} = ∅ :=
    Set.eq_empty_of_forall_notMem fun j ↦
      not_le.2 (h _ (hD ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)))
  rw [traceFiltration_eq_span_of_basis K ht b c a hbc, hempty, Set.image_empty, span_empty]

variable (K L) in
/-- For two equal lattices the trace filtration is everything at nonpositive indices. -/
theorem traceFiltration_self_of_nonpos {i : ℤ} (hi : i ≤ 0) : L.traceFiltration K L i = ⊤ :=
  traceFiltration_eq_top_of_forall_le fun a ha ↦ by
    rw [latticeElementaryDivisors_self] at ha
    rw [Multiset.eq_of_mem_replicate ha]
    omega

variable (K L) in
/-- For two equal lattices the trace filtration vanishes at positive indices, so its only jump
is at `0`. -/
theorem traceFiltration_self_of_pos {i : ℤ} (hi : 0 < i) : L.traceFiltration K L i = ⊥ :=
  traceFiltration_eq_bot_of_forall_lt fun a ha ↦ by
    rw [latticeElementaryDivisors_self] at ha
    rw [Multiset.eq_of_mem_replicate ha]
    omega

end Submodule
