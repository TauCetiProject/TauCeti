/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.RamificationInertia.Galois
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
import TauCeti.GroupTheory.Index.Basic
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Lower ramification groups of a local field extension

For a finite Galois extension `L/K` of nonarchimedean local fields, the canonical lower
ramification group consists of automorphisms acting trivially on the integer ring modulo
the `(i + 1)`-st power of its maximal ideal. The integer index is total: at `i ≤ -1` the
group is the full Galois group.

This is the local field specialization of `TauCeti.IsLocalRing.ramificationGroup`. Besides the
integer-indexed filtration, the file provides the real indexing `G_u = G_{⌈u⌉}` on which the
Herbrand function is built, the largest jump of the filtration, and its compatibility with the
subgroup `Gal(L/K') ≤ Gal(L/K)` of a tower `L/K'/K`.

## Main definitions

* `TauCeti.LocalFieldsRamification.lowerRamificationGroup K L i`: the `i`-th lower-numbering
  ramification group of `L/K`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroupReal K L u`: the same filtration indexed
  by `u : ℝ` through the ceiling.
* `TauCeti.LocalFieldsRamification.LowerJump K L u`: a strict break of the lower filtration.
* `TauCeti.LocalFieldsRamification.largestLowerJump K L`: for a nontrivial Galois group, the
  largest index `t` with `G_t ≠ 1`; it is `-1` by convention when the Galois group is trivial.

## Main results

* `TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff`: the defining congruence
  `σ • x ≡ x mod 𝔪 ^ (i + 1)` on `𝒪[L]`, and
  `TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff_le_lowerIndex`: its reading
  `i + 1 ≤ i(σ)` on Serre's lower index `TauCeti.IsLocalRing.lowerIndex`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroup_eq_top_of_le_neg_one`,
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_zero` and
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_antitone`: the filtration is `⊤` below
  `0`, starts with the inertia group of the maximal ideal, and decreases.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroup_natCast`: at a nonnegative index it is
  `Ideal.ramificationGroup` of the maximal ideal of `𝒪[L]`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroup_zero_eq_map_inertiaSubgroup`: `G_0` is
  Mathlib's `ValuationSubring.inertiaSubgroup` of the valuation subring of `L`.
* `lowerRamificationGroup_eq_map_ramificationGroup_decompositionSubgroup`, in the namespace
  `TauCeti.LocalFieldsRamification`: every `G_i` is the image of the lower ramification group of
  the decomposition group of any prolongation of the valuation subring of `K`, acting on that
  prolongation.
* `TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero` and
  `TauCeti.LocalFieldsRamification.index_lowerRamificationGroup_zero`: `#G_0 = e(L/K)` and
  `[Gal(L/K) : G_0] = f(L/K)`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroup_zero_eq_top_iff`: `G_0` is the whole
  Galois group exactly when `L/K` is totally ramified.
* `TauCeti.LocalFieldsRamification.instNormalLowerRamificationGroup`: each `G_i` is normal.
* `TauCeti.LocalFieldsRamification.exists_forall_lowerRamificationGroup_eq_bot`,
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_eq_bot_iff`, and
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_toNat_largestLowerJump_add_one`:
  `G_i = 1` for large `i`, precisely for `i` past the largest jump when the Galois group is
  nontrivial; `TauCeti.LocalFieldsRamification.exists_forall_lowerRamificationGroup_natCast_eq_bot`
  is the first statement at natural indices.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroupReal_eq_of_sub_one_lt_of_le`: the real
  indexing is constant on each interval `(i - 1, i]`.
* `TauCeti.LocalFieldsRamification.mem_lowerRamificationGroupReal_iff_of_lowerIndex_eq`: when
  `i(σ) = n` is finite, `σ ∈ G_u ↔ u ≤ n - 1`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroupReal_eq_bot_iff`: for a nontrivial
  Galois group, `G_u = 1` exactly for real `u` past the largest jump.
* `TauCeti.LocalFieldsRamification.lowerJump_eq_intCast`: every lower break has an integer index.
* `TauCeti.LocalFieldsRamification.lowerJump_intCast_iff`: an integer is a lower break exactly
  when the adjacent lower groups differ.
* `TauCeti.LocalFieldsRamification.map_restrictScalarsHom_lowerRamificationGroup`: for a tower
  `L/K'/K`, the filtration of `H = Gal(L/K')` is `H ∩ G_i`.
* `TauCeti.LocalFieldsRamification.comap_algAutCongr_lowerRamificationGroup_of_vle_iff`,
  `TauCeti.LocalFieldsRamification.map_algAutCongr_lowerRamificationGroup`, and
  `TauCeti.LocalFieldsRamification.map_autCongr_lowerRamificationGroup`: transport of the lower
  filtration along valuation-preserving or base-continuous ring equivalences and `K`-algebra
  equivalences.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroupReal_eq_ramificationGroupReal` and
  `TauCeti.LocalFieldsRamification.lowerJump_iff_isLocalRingLowerJump`: agreement with the
  `TauCeti.IsLocalRing` lower filtration and lower breaks on `𝒪[L]`.
* `TauCeti.LocalFieldsRamification.ramificationGroup_integerRing_eq_integralClosure`:
  agreement of the lower filtration on `𝒪[L]` with that on `integralClosure 𝒪[K₀] L` for
  `K₀ ⊆ K ⊆ L`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §1.
-/

public section
noncomputable section

open ValuativeRel

namespace TauCeti.LocalFieldsRamification

/-- The interval `[-1, ∞)`, the domain of the Herbrand function and of its inverse. The lower
ramification groups are indexed by real numbers `u ≥ -1`, and `G_u` is the whole automorphism
group for `u ≤ -1`. -/
abbrev RamificationIndexDomain : Set ℝ := Set.Ici (-1 : ℝ)

/-- A natural number lies in the domain `[-1, ∞)` of the Herbrand function. -/
theorem _root_.Nat.cast_mem_ramificationIndexDomain (n : ℕ) :
    (n : ℝ) ∈ RamificationIndexDomain :=
  le_trans (by norm_num : (-1 : ℝ) ≤ 0) (Nat.cast_nonneg n)

section

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L]

/-- The lower-numbering ramification group of a finite extension of local fields. -/
def lowerRamificationGroup (i : ℤ) : Subgroup (L ≃ₐ[K] L) :=
  TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[K] L) 𝒪[L] i

/-- The local-field filtration is the ramification filtration of its integer ring. -/
theorem lowerRamificationGroup_def (i : ℤ) :
    lowerRamificationGroup K L i =
      TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[K] L) 𝒪[L] i :=
  (rfl)

variable {K L} in
/-- The defining membership criterion of the lower ramification groups. -/
@[simp]
theorem mem_lowerRamificationGroup_iff {i : ℤ} {σ : L ≃ₐ[K] L} :
    σ ∈ lowerRamificationGroup K L i ↔
      ∀ x : 𝒪[L], σ • x - x ∈ IsLocalRing.maximalIdeal 𝒪[L] ^ (i + 1).toNat := by
  rw [lowerRamificationGroup_def, TauCeti.IsLocalRing.mem_ramificationGroup_iff]

/-- The lower ramification groups are the superlevel sets of Serre's lower index
`i(σ) = min_{x ∈ 𝒪[L]} v_L(σ x - x)`: `σ ∈ G_i` exactly when `i + 1 ≤ i(σ)`. -/
theorem mem_lowerRamificationGroup_iff_le_lowerIndex {i : ℤ} {σ : L ≃ₐ[K] L} :
    σ ∈ lowerRamificationGroup K L i ↔
      ((i + 1).toNat : ℕ∞) ≤ TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ := by
  rw [lowerRamificationGroup_def, TauCeti.IsLocalRing.mem_ramificationGroup_iff_le_lowerIndex]

/-- Below the index `0` the lower filtration is the whole Galois group. -/
theorem lowerRamificationGroup_eq_top_of_le_neg_one {i : ℤ} (hi : i ≤ -1) :
    lowerRamificationGroup K L i = ⊤ := by
  rw [lowerRamificationGroup_def, TauCeti.IsLocalRing.ramificationGroup_eq_top_of_le_neg_one _ _ hi]

/-- The zeroth lower ramification group is the inertia group of the maximal ideal of `𝒪[L]`. -/
theorem lowerRamificationGroup_zero :
    lowerRamificationGroup K L 0 = Ideal.inertia (L ≃ₐ[K] L) (IsLocalRing.maximalIdeal 𝒪[L]) := by
  rw [lowerRamificationGroup_def, TauCeti.IsLocalRing.ramificationGroup_zero_eq_inertia]

/-- The lower ramification filtration is decreasing. -/
theorem lowerRamificationGroup_antitone : Antitone (lowerRamificationGroup K L) :=
  TauCeti.IsLocalRing.ramificationGroup_antitone _ _

/-- At nonnegative indices, the canonical lower group is the maximal-ideal ramification group. -/
@[simp]
theorem lowerRamificationGroup_natCast (i : ℕ) :
    lowerRamificationGroup K L i =
      (IsLocalRing.maximalIdeal 𝒪[L]).ramificationGroup (L ≃ₐ[K] L) i := by
  rw [lowerRamificationGroup_def, TauCeti.IsLocalRing.ramificationGroup_natCast]

/-- Every lower ramification group is normal in the Galois group. -/
instance instNormalLowerRamificationGroup (i : ℤ) : (lowerRamificationGroup K L i).Normal := by
  rw [lowerRamificationGroup_def]
  infer_instance

/-- **The inertia group has order the ramification index**: `#G_0 = e(L/K)`. -/
theorem natCard_lowerRamificationGroup_zero [IsGalois K L] :
    Nat.card (lowerRamificationGroup K L 0) = ramificationIndex K L := by
  have hunder : 𝓂[L].under 𝒪[K] = 𝓂[K] := Ideal.LiesOver.over.symm
  have hfinite : Finite (𝒪[K] ⧸ 𝓂[K]) := inferInstanceAs (Finite 𝓀[K])
  let _ : Finite (𝒪[K] ⧸ 𝓂[L].under 𝒪[K]) := hunder.symm ▸ hfinite
  let _ : Finite (𝓂[L].under 𝒪[K]).ResidueField := inferInstance
  let _ := Fintype.ofFinite (𝓂[L].under 𝒪[K]).ResidueField
  let _ : PerfectField (𝓂[L].under 𝒪[K]).ResidueField := inferInstance
  rw [lowerRamificationGroup_zero, Ideal.card_inertia_eq_ramificationIdx 𝒪[K] (L ≃ₐ[K] L) 𝓂[L],
    ramificationIndex_eq_ramificationIdx]

/-- In a finite Galois local-field extension, the index of the inertia group `G_0` is the inertia
degree. -/
@[simp]
theorem index_lowerRamificationGroup_zero [IsGalois K L] :
    (lowerRamificationGroup K L 0).index = inertiaDegree K L :=
  index_eq_of_natCard_eq_mul ramificationIndex_pos (natCard_lowerRamificationGroup_zero K L)
    ((IsGalois.card_aut_eq_finrank K L).trans
      (ramificationIndex_mul_inertiaDegree (K := K) (L := L)).symm)

/-- **The inertia group is the whole Galois group exactly in the totally ramified case**:
`G_0 = Gal(L/K)` if and only if `e(L/K) = [L : K]`. -/
theorem lowerRamificationGroup_zero_eq_top_iff [IsGalois K L] :
    lowerRamificationGroup K L 0 = ⊤ ↔ IsTotallyRamified K L := by
  rw [← Subgroup.card_eq_iff_eq_top, natCard_lowerRamificationGroup_zero,
    IsGalois.card_aut_eq_finrank, isTotallyRamified_iff_ramificationIndex_eq_finrank]

variable {K L} in
/-- If a nonnegative lower ramification group is the whole Galois group, the extension is
totally ramified. -/
theorem isTotallyRamified_of_lowerRamificationGroup_eq_top [IsGalois K L] {i : ℤ}
    (hi : 0 ≤ i) (hG : lowerRamificationGroup K L i = ⊤) : IsTotallyRamified K L :=
  (lowerRamificationGroup_zero_eq_top_iff K L).1 <|
    top_le_iff.1 (hG ▸ lowerRamificationGroup_antitone K L hi)

/-! ### Comparison with Mathlib's inertia subgroup of a valuation subring -/

/-- The zeroth lower ramification group is Mathlib's `ValuationSubring.inertiaSubgroup` of the
valuation subring of `L`, viewed inside the decomposition subgroup, which is everything by
`TauCeti.decompositionSubgroup_valuationSubring_eq_top`. -/
theorem lowerRamificationGroup_zero_eq_map_inertiaSubgroup :
    lowerRamificationGroup K L 0 =
      ((valuation L).valuationSubring.inertiaSubgroup K).map
        ((valuation L).valuationSubring.decompositionSubgroup K).subtype := by
  set A := (valuation L).valuationSubring
  -- Both groups are cut out by `v (σ x - x) < 1`. The restatements below close by unfolding:
  -- `A` is built on `Valuation.integer`, so it has the same carrier as `𝒪[L]`, and both actions
  -- are the action of `σ` on `L`.
  have hG : ∀ σ : L ≃ₐ[K] L, σ ∈ lowerRamificationGroup K L 0 ↔
      ∀ x ∈ 𝒪[L], valuation L (σ x - x) < 1 := fun σ ↦ by
    rw [lowerRamificationGroup_def, TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff,
      Subtype.forall]
    exact forall₂_congr fun x hx ↦ Valuation.Integer.not_isUnit_iff_valuation_lt_one
  have hI : ∀ σ : A.decompositionSubgroup K, σ ∈ A.inertiaSubgroup K ↔
      ∀ x ∈ 𝒪[L], valuation L ((σ : L ≃ₐ[K] L) x - x) < 1 := fun σ ↦ by
    rw [← TauCeti.IsLocalRing.ramificationGroup_zero_eq_inertiaSubgroup,
      TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff, Subtype.forall]
    exact forall₂_congr fun x hx ↦ Valuation.mem_maximalIdeal_iff (v := valuation L)
  ext σ
  have hσ : σ ∈ A.decompositionSubgroup K := by
    rw [TauCeti.decompositionSubgroup_valuationSubring_eq_top]
    exact Subgroup.mem_top σ
  refine ⟨fun h ↦ ⟨⟨σ, hσ⟩, (hI _).2 ((hG σ).1 h), rfl⟩, ?_⟩
  rintro ⟨τ, hτ, rfl⟩
  exact (hG _).2 ((hI τ).1 hτ)

variable {K L} in
/-- **The lower filtration through a prolongation of the valuation subring.** Let `L` be a finite
extension of a nonarchimedean local field `K`, and `B` a valuation subring of `L` lying over the
valuation subring of `K` (necessarily that of `L`). Then the lower ramification group `G_i` of
`L / K` is the image of the lower ramification group of the decomposition group of `B` (here all
of `L ≃ₐ[K] L`) acting on `B`. -/
theorem lowerRamificationGroup_eq_map_ramificationGroup_decompositionSubgroup
    {B : ValuationSubring L} (hB : B.comap (algebraMap K L) = (valuation K).valuationSubring)
    (i : ℤ) :
    lowerRamificationGroup K L i =
      (TauCeti.IsLocalRing.ramificationGroup (B.decompositionSubgroup K) B i).map
        (B.decompositionSubgroup K).subtype := by
  obtain rfl := TauCeti.eq_valuationSubring_of_comap_eq hB
  have hD := TauCeti.decompositionSubgroup_valuationSubring_eq_top K L
  -- `Valuation.valuationSubring` is built on `Valuation.integer`, so the valuation subring of `L`
  -- and `𝒪[L]` are the same subring of `L`, and both actions apply the automorphism to elements
  -- of `L`.
  have he : TauCeti.IsLocalRing.ramificationGroup
      ((valuation L).valuationSubring.decompositionSubgroup K) (valuation L).valuationSubring i =
      (TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[K] L) 𝒪[L] i).comap
        ((valuation L).valuationSubring.decompositionSubgroup K).subtype :=
    TauCeti.IsLocalRing.ramificationGroup_eq_comap_of_ringEquiv
      (φ := ((valuation L).valuationSubring.decompositionSubgroup K).subtype)
      (e := RingEquiv.refl 𝒪[L]) (fun _ _ ↦ rfl) i
  rw [he, Subgroup.map_comap_eq_self_of_surjective
      (fun σ ↦ ⟨⟨σ, hD ▸ Subgroup.mem_top σ⟩, rfl⟩), lowerRamificationGroup_def]

/-! ### Eventual triviality and the largest jump -/

/-- The lower ramification filtration separates the automorphisms of `L/K`. -/
theorem iInf_lowerRamificationGroup_eq_bot : ⨅ i : ℤ, lowerRamificationGroup K L i = ⊥ :=
  TauCeti.IsLocalRing.iInf_ramificationGroup_eq_bot _ _

/-- The lower ramification groups are trivial from some index on. -/
theorem exists_forall_lowerRamificationGroup_eq_bot :
    ∃ N : ℤ, ∀ i : ℤ, N ≤ i → lowerRamificationGroup K L i = ⊥ :=
  TauCeti.IsLocalRing.exists_forall_ramificationGroup_eq_bot _ _

/-- The lower ramification groups are trivial from some natural index on. -/
theorem exists_forall_lowerRamificationGroup_natCast_eq_bot :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → lowerRamificationGroup K L i = ⊥ := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_eq_bot K L
  exact ⟨N.toNat, fun i hi ↦ hN _ (by omega)⟩

/-- The **largest jump** `t` of the lower ramification filtration. For a nontrivial Galois group
it is the largest index with `G_t ≠ 1`, so that `G_t ≠ 1` and `G_{t + 1} = 1`
(`lowerRamificationGroup_largestLowerJump_ne_bot` and `lowerRamificationGroup_eq_bot_iff`); it is
at least `-1` because `G_{-1}` is the whole Galois group. When `L ≃ₐ[K] L` is trivial every `G_i`
is trivial and there is no jump; the value is then `-1` by convention. -/
noncomputable def largestLowerJump : ℤ :=
  (sInf {n : ℕ | lowerRamificationGroup K L n = ⊥} : ℕ) - 1

/-- The set of natural indices at which the lower filtration is trivial is nonempty. -/
private theorem nonempty_setOf_lowerRamificationGroup_eq_bot :
    {n : ℕ | lowerRamificationGroup K L n = ⊥}.Nonempty := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_eq_bot K L
  exact ⟨N.toNat, hN _ (Int.self_le_toNat N)⟩

/-- The largest lower jump is at least `-1`. -/
theorem neg_one_le_largestLowerJump : -1 ≤ largestLowerJump K L := by
  rw [largestLowerJump]
  omega

variable {K L} in
/-- The lower ramification groups past the largest jump are trivial. -/
theorem lowerRamificationGroup_eq_bot_of_largestLowerJump_lt {i : ℤ}
    (hi : largestLowerJump K L < i) : lowerRamificationGroup K L i = ⊥ := by
  have hmem := Nat.sInf_mem (nonempty_setOf_lowerRamificationGroup_eq_bot K L)
  rw [largestLowerJump] at hi
  refine eq_bot_iff.2 ((lowerRamificationGroup_antitone K L ?_).trans (eq_bot_iff.1 hmem))
  omega

/-- At `J + 1 = (largestLowerJump K L).toNat + 1`, the lower ramification group of `L/K` is
trivial. -/
theorem lowerRamificationGroup_toNat_largestLowerJump_add_one :
    lowerRamificationGroup K L (((largestLowerJump K L).toNat + 1 : ℕ) : ℤ) = ⊥ :=
  lowerRamificationGroup_eq_bot_of_largestLowerJump_lt (K := K) (L := L)
    (by have := neg_one_le_largestLowerJump K L; omega)

/-- For a nontrivial automorphism group, the lower ramification group at the largest jump is
nontrivial. -/
theorem lowerRamificationGroup_largestLowerJump_ne_bot [Nontrivial (L ≃ₐ[K] L)] :
    lowerRamificationGroup K L (largestLowerJump K L) ≠ ⊥ := by
  rw [largestLowerJump]
  rcases hn : sInf {n : ℕ | lowerRamificationGroup K L n = ⊥} with _ | m
  · rw [Nat.cast_zero, zero_sub, lowerRamificationGroup_eq_top_of_le_neg_one K L le_rfl]
    exact top_ne_bot
  · have hm : m ∉ {n : ℕ | lowerRamificationGroup K L n = ⊥} :=
      Nat.notMem_of_lt_sInf (by omega)
    rwa [Nat.cast_add_one, add_sub_cancel_right]

variable {K L} in
/-- For a nontrivial automorphism group, `G_i` is trivial exactly past the largest lower jump. -/
@[simp]
theorem lowerRamificationGroup_eq_bot_iff [Nontrivial (L ≃ₐ[K] L)] {i : ℤ} :
    lowerRamificationGroup K L i = ⊥ ↔ largestLowerJump K L < i := by
  refine ⟨fun h ↦ ?_, lowerRamificationGroup_eq_bot_of_largestLowerJump_lt⟩
  by_contra! hi
  exact lowerRamificationGroup_largestLowerJump_ne_bot K L
    (eq_bot_iff.2 ((lowerRamificationGroup_antitone K L hi).trans (eq_bot_iff.1 h)))

/-! ### Real indexing -/

/-- The lower ramification filtration indexed by a real number through the ceiling, as needed by
the Herbrand function: `G_u = G_{⌈u⌉}`, a step function constant on each interval `(i - 1, i]`. -/
noncomputable def lowerRamificationGroupReal (u : ℝ) : Subgroup (L ≃ₐ[K] L) :=
  TauCeti.IsLocalRing.ramificationGroupReal (L ≃ₐ[K] L) 𝒪[L] u

/-- The real-indexed lower ramification group at `u` is the integer-indexed one at `⌈u⌉`. -/
theorem lowerRamificationGroupReal_def (u : ℝ) :
    lowerRamificationGroupReal K L u = lowerRamificationGroup K L ⌈u⌉ :=
  TauCeti.IsLocalRing.ramificationGroupReal_def _ _ u

/-- The real-indexed local-field filtration is the real-indexed ramification filtration of the
integer ring. -/
theorem lowerRamificationGroupReal_eq_ramificationGroupReal (u : ℝ) :
    lowerRamificationGroupReal K L u =
      TauCeti.IsLocalRing.ramificationGroupReal (L ≃ₐ[K] L) 𝒪[L] u :=
  (rfl)

variable {K L} in
/-- Membership in the real-indexed lower ramification groups. -/
@[simp]
theorem mem_lowerRamificationGroupReal_iff {u : ℝ} {σ : L ≃ₐ[K] L} :
    σ ∈ lowerRamificationGroupReal K L u ↔ σ ∈ lowerRamificationGroup K L ⌈u⌉ := by
  rw [lowerRamificationGroupReal_def]

/-- At an integer the real indexing agrees with the integer indexing. -/
@[simp]
theorem lowerRamificationGroupReal_intCast (i : ℤ) :
    lowerRamificationGroupReal K L (i : ℝ) = lowerRamificationGroup K L i :=
  TauCeti.IsLocalRing.ramificationGroupReal_intCast _ _ i

variable {K L} in
/-- When Serre's lower index of `σ` is the natural number `n`, `σ ∈ G_u` exactly when
`u ≤ n - 1`. -/
theorem mem_lowerRamificationGroupReal_iff_of_lowerIndex_eq {u : ℝ} {σ : L ≃ₐ[K] L} {n : ℕ}
    (hn : TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ = n) :
    σ ∈ lowerRamificationGroupReal K L u ↔ u ≤ (n : ℝ) - 1 :=
  TauCeti.IsLocalRing.mem_ramificationGroupReal_iff_of_lowerIndex_eq hn

/-- The real-indexed lower filtration is constant on each interval `(i - 1, i]`. -/
theorem lowerRamificationGroupReal_eq_of_sub_one_lt_of_le {i : ℤ} {u : ℝ}
    (hleft : (i : ℝ) - 1 < u) (hright : u ≤ i) :
    lowerRamificationGroupReal K L u = lowerRamificationGroup K L i :=
  TauCeti.IsLocalRing.ramificationGroupReal_eq_of_sub_one_lt_of_le _ _ hleft hright

/-- The real-indexed lower filtration is decreasing. -/
theorem lowerRamificationGroupReal_antitone : Antitone (lowerRamificationGroupReal K L) :=
  TauCeti.IsLocalRing.ramificationGroupReal_antitone _ _

/-! ### Breaks of the lower filtration -/

/-- A lower break: the ramification group at `u` is strictly larger than the group at every
later index. Since lower numbering uses ceilings, its breaks occur at integers. -/
def LowerJump (u : RamificationIndexDomain) : Prop :=
  ∀ v : RamificationIndexDomain, u < v →
    lowerRamificationGroupReal K L v < lowerRamificationGroupReal K L u

/-- A lower break is a strict drop of the lower ramification group at every later index. -/
theorem lowerJump_iff (u : RamificationIndexDomain) :
    LowerJump K L u ↔ ∀ v : RamificationIndexDomain, u < v →
      lowerRamificationGroupReal K L v < lowerRamificationGroupReal K L u := Iff.rfl

/-- `LowerJump` agrees with `TauCeti.IsLocalRing.LowerJump` on `𝒪[L]`. -/
theorem lowerJump_iff_isLocalRingLowerJump (u : RamificationIndexDomain) :
    LowerJump K L u ↔ TauCeti.IsLocalRing.LowerJump (L ≃ₐ[K] L) 𝒪[L] u := by
  rw [lowerJump_iff, TauCeti.IsLocalRing.lowerJump_iff]
  simp_rw [lowerRamificationGroupReal_eq_ramificationGroupReal]
  exact ⟨fun hu v huv ↦ hu ⟨v, u.property.trans huv.le⟩ huv, fun hu v huv ↦ hu v huv⟩

/-- Every lower break occurs at an integer index. -/
theorem lowerJump_eq_intCast {u : RamificationIndexDomain} (h : LowerJump K L u) :
    ∃ i : ℤ, ∃ hi : (-1 : ℝ) ≤ (i : ℝ), u = ⟨i, hi⟩ := by
  obtain ⟨i, hi, hu⟩ :=
    TauCeti.IsLocalRing.lowerJump_eq_intCast ((lowerJump_iff_isLocalRingLowerJump K L u).1 h)
  exact ⟨i, by exact_mod_cast hi, Subtype.ext hu⟩

/-- At an integer `i ≥ -1`, a lower break is exactly a strict decrease from `G_i` to
`G_{i+1}`. -/
@[simp]
theorem lowerJump_intCast_iff {i : ℤ} (hi : (-1 : ℝ) ≤ (i : ℝ)) :
    LowerJump K L ⟨i, hi⟩ ↔
      lowerRamificationGroup K L (i + 1) < lowerRamificationGroup K L i := by
  rw [lowerJump_iff_isLocalRingLowerJump, Subtype.coe_mk, TauCeti.IsLocalRing.lowerJump_intCast_iff,
    lowerRamificationGroup_def, lowerRamificationGroup_def]

variable {K L} in
/-- For a nontrivial automorphism group, `G_u` is trivial exactly for real `u` past the largest
lower jump. -/
@[simp]
theorem lowerRamificationGroupReal_eq_bot_iff [Nontrivial (L ≃ₐ[K] L)] {u : ℝ} :
    lowerRamificationGroupReal K L u = ⊥ ↔ (largestLowerJump K L : ℝ) < u := by
  rw [lowerRamificationGroupReal_def, lowerRamificationGroup_eq_bot_iff, Int.lt_ceil]

/-- Every real-indexed lower ramification group is normal in the Galois group. -/
instance instNormalLowerRamificationGroupReal (u : ℝ) :
    (lowerRamificationGroupReal K L u).Normal := by
  rw [lowerRamificationGroupReal_def]
  infer_instance

/-! ### Compatibility with subgroups

For a tower `L/K'/K`, the group `Gal(L/K')` is the subgroup `H` of `Gal(L/K)` fixing `K'`, embedded
by `AlgEquiv.restrictScalarsHom`. Its lower filtration is the trace of that of `L/K`:
`H_i = H ∩ G_i`. -/

section Tower

variable (K' : Type*) [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
  [ValuativeExtension K' L] [Module.Finite K' L]

variable {K L K'} in
/-- Restricting scalars leaves Serre's lower index unchanged. -/
@[simp]
theorem lowerIndex_restrictScalars (σ : L ≃ₐ[K'] L) :
    TauCeti.IsLocalRing.lowerIndex 𝒪[L] (σ.restrictScalars K) =
      TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ := by
  simp only [TauCeti.IsLocalRing.lowerIndex_def,
    AlgEquiv.restrictScalars_smul_integerRing]

/-- An automorphism of `L/K'` lies in the `i`-th lower ramification group of `L/K'` exactly when
it lies in that of `L/K` after restricting scalars. -/
theorem comap_restrictScalarsHom_lowerRamificationGroup (i : ℤ) :
    (lowerRamificationGroup K L i).comap (AlgEquiv.restrictScalarsHom (S := K') K) =
      lowerRamificationGroup K' L i := by
  ext σ
  simp [AlgEquiv.restrictScalarsHom_apply]

/-- **Compatibility with subgroups**: the image of the lower filtration of `L/K'` in `Gal(L/K)`
is the trace `H ∩ G_i` of the lower filtration of `L/K` on the image `H` of `Gal(L/K')`. -/
theorem map_restrictScalarsHom_lowerRamificationGroup (i : ℤ) :
    (lowerRamificationGroup K' L i).map (AlgEquiv.restrictScalarsHom (S := K') K) =
      (AlgEquiv.restrictScalarsHom (S := K') K).range ⊓ lowerRamificationGroup K L i := by
  rw [← comap_restrictScalarsHom_lowerRamificationGroup K L K', Subgroup.map_comap_eq]

/-- The real-indexed form of `comap_restrictScalarsHom_lowerRamificationGroup`. -/
theorem comap_restrictScalarsHom_lowerRamificationGroupReal (u : ℝ) :
    (lowerRamificationGroupReal K L u).comap (AlgEquiv.restrictScalarsHom (S := K') K) =
      lowerRamificationGroupReal K' L u := by
  rw [lowerRamificationGroupReal_def, lowerRamificationGroupReal_def,
    comap_restrictScalarsHom_lowerRamificationGroup]

/-- The real-indexed form of `map_restrictScalarsHom_lowerRamificationGroup`. -/
theorem map_restrictScalarsHom_lowerRamificationGroupReal (u : ℝ) :
    (lowerRamificationGroupReal K' L u).map (AlgEquiv.restrictScalarsHom (S := K') K) =
      (AlgEquiv.restrictScalarsHom (S := K') K).range ⊓ lowerRamificationGroupReal K L u := by
  rw [← comap_restrictScalarsHom_lowerRamificationGroupReal K L K', Subgroup.map_comap_eq]

end Tower

/-! ### Transport along ring and algebra equivalences -/

section Transport

section RingEquiv

variable {K L} {K' L' : Type*}
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
  [Algebra K' L'] [ValuativeExtension K' L'] [Module.Finite K' L']

/-- **Transport of lower ramification groups along a valuation-preserving ring isomorphism.** Given
ring equivalences `e : K ≃+* K'` and `eL : L ≃+* L'` commuting with `algebraMap` such that `e`
preserves `≤ᵥ`, conjugation `e.algAutCongr eL heL` pulls `G_i(L'/K')` back to `G_i(L/K)`. -/
theorem comap_algAutCongr_lowerRamificationGroup_of_vle_iff
    (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (i : ℤ) :
    (lowerRamificationGroup K' L' i).comap (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      lowerRamificationGroup K L i := by
  have hvle (x y : L) : eL x ≤ᵥ eL y ↔ x ≤ᵥ y :=
    eL.toRingHom.map_vle_map_iff_of_vle_iff e.toRingHom he heL x y
  have hmem (x : L) : x ∈ 𝒪[L] ↔ eL x ∈ 𝒪[L'] := by
    rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, ← map_one (valuation L),
      ← map_one (valuation L'), ← (valuation L).vle_iff_le, ← (valuation L').vle_iff_le,
      ← map_one eL, hvle]
  let fInt : 𝒪[L] ≃+* 𝒪[L'] := eL.restrict 𝒪[L] 𝒪[L'] hmem
  have hpow (n : ℕ) :
      (IsLocalRing.maximalIdeal 𝒪[L'] ^ n).comap (fInt : 𝒪[L] →+* 𝒪[L']) =
        IsLocalRing.maximalIdeal 𝒪[L] ^ n := by
    rw [← Ideal.map_symm, Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal]
  symm
  rw [lowerRamificationGroup_def, lowerRamificationGroup_def]
  refine TauCeti.IsLocalRing.ramificationGroup_eq_comap_of_comap_maximalIdeal_pow
    (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) (fInt : 𝒪[L] →+* 𝒪[L'])
    (fun σ x ↦ ?_) hpow (fun _ y ↦ ⟨fInt.symm y, ?_⟩) i
  · exact Subtype.ext (by simp [fInt])
  · simp

/-- Image form of `comap_algAutCongr_lowerRamificationGroup_of_vle_iff`. -/
theorem map_algAutCongr_lowerRamificationGroup_of_vle_iff
    (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (i : ℤ) :
    (lowerRamificationGroup K L i).map (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      lowerRamificationGroup K' L' i := by
  rw [← comap_algAutCongr_lowerRamificationGroup_of_vle_iff e he eL heL i,
    Subgroup.map_comap_eq_self_of_surjective (e.algAutCongr eL heL).surjective]

/-- **Transport of lower ramification groups along a base-continuous ring isomorphism.** -/
theorem comap_algAutCongr_lowerRamificationGroup (e : K ≃+* K') (he : Continuous e)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (i : ℤ) :
    (lowerRamificationGroup K' L' i).comap (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      lowerRamificationGroup K L i :=
  comap_algAutCongr_lowerRamificationGroup_of_vle_iff e
    (e.toRingHom.map_vle_map_iff_of_continuous he) eL heL i

/-- Image form of `comap_algAutCongr_lowerRamificationGroup`. -/
theorem map_algAutCongr_lowerRamificationGroup (e : K ≃+* K') (he : Continuous e)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (i : ℤ) :
    (lowerRamificationGroup K L i).map (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      lowerRamificationGroup K' L' i :=
  map_algAutCongr_lowerRamificationGroup_of_vle_iff e
    (e.toRingHom.map_vle_map_iff_of_continuous he) eL heL i

end RingEquiv

section AlgEquiv

variable {K L} {L' : Type*}
  [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
  [Algebra K L'] [ValuativeExtension K L'] [Module.Finite K L']

/-- **Transport of lower ramification groups along a `K`-algebra isomorphism `φ : L ≃ₐ[K] L'`.** -/
theorem comap_autCongr_lowerRamificationGroup (φ : L ≃ₐ[K] L') (i : ℤ) :
    (lowerRamificationGroup K L' i).comap (AlgEquiv.autCongr φ : (L ≃ₐ[K] L) →* (L' ≃ₐ[K] L')) =
      lowerRamificationGroup K L i := by
  rw [← RingEquiv.algAutCongr_refl_toRingEquiv φ φ.commutes]
  exact comap_algAutCongr_lowerRamificationGroup (RingEquiv.refl K) continuous_id
    (φ : L ≃+* L') φ.commutes i

/-- Image form of `comap_autCongr_lowerRamificationGroup`. -/
theorem map_autCongr_lowerRamificationGroup (φ : L ≃ₐ[K] L') (i : ℤ) :
    (lowerRamificationGroup K L i).map (AlgEquiv.autCongr φ : (L ≃ₐ[K] L) →* (L' ≃ₐ[K] L')) =
      lowerRamificationGroup K L' i := by
  rw [← comap_autCongr_lowerRamificationGroup φ i,
    Subgroup.map_comap_eq_self_of_surjective (AlgEquiv.autCongr φ).surjective]

end AlgEquiv

end Transport

end

section IntegralClosure

open TauCeti.IsLocalRing in
/-- For a tower `K₀ ⊆ K ⊆ L` of nonarchimedean local fields, the lower ramification filtration
of `Gal(L/K)` on `𝒪[L]` equals its lower ramification filtration on `integralClosure 𝒪[K₀] L`. -/
theorem ramificationGroup_integerRing_eq_integralClosure (K₀ K L : Type*)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [ValuativeExtension K₀ L] [ValuativeExtension K L]
    [Module.Finite K L] [Algebra.IsAlgebraic K₀ L]
    [IsScalarTower 𝒪[K₀] K L] [IsLocalRing (integralClosure 𝒪[K₀] L)] (i : ℤ) :
    ramificationGroup (L ≃ₐ[K] L) 𝒪[L] i =
      ramificationGroup (L ≃ₐ[K] L) (integralClosure 𝒪[K₀] L) i := by
  simpa only [Subgroup.comap_id] using ramificationGroup_eq_comap_of_ringEquiv
    (φ := MonoidHom.id (L ≃ₐ[K] L))
    (e := (TauCeti.integerRingEquivIntegralClosure K₀ L).toRingEquiv)
    (fun _ _ ↦ Subtype.ext (by simp)) i

end IntegralClosure

end TauCeti.LocalFieldsRamification
