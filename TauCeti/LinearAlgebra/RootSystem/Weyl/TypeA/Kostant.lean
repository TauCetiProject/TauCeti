/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Kostant
public import TauCeti.GroupTheory.Perm.Parabolic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Presentation
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Kostant's representatives in type `A`

Let `b` be a base of type `A_n`, labelled by `e : b.support ≃ Fin n` so that its Cartan matrix is
`CartanMatrix.A n`, and identify the Weyl group with the symmetric group on `n + 1` letters through
`RootPairing.typeAWeylGroupEquiv`, which sends the reflection in the simple root labelled `k` to
the transposition of `k` and `k + 1`. For the Levi subgroup of two blocks, whose simple roots are
those labelled `k` with `k + 1 ≠ p` (for `GL_(n+1)` and `p ≤ n + 1`, the Levi subgroup
`GL_p × GL_(n+1-p)`), Kostant's representatives `^MW`, the minimal elements of the cosets `W_M w`,
are the shuffles:

* `w ∈ ^MW` exactly when the permutation of `w⁻¹` is increasing on the letters below `p` and on
  the others (`RootPairing.isMinimalCosetRep_inv_iff_strictMonoOn`);
* for `p ≤ n + 1` there are `(n + 1).choose p` of them
  (`RootPairing.natCard_isMinimalCosetRep_inv_typeA`);
* their lengths are exactly `0, 1, …, p (n + 1 - p)`
  (`RootPairing.image_length_setOf_isMinimalCosetRep_inv_typeA`). This holds for every `p`, and for
  `p ≤ n + 1` the top length `p (n + 1 - p)` is the dimension of the Grassmannian of `p`-planes in
  `n + 1` dimensions.

In type `A₂` with `W_M = ⟨s₁⟩`, for `s₁` and `s₂` the reflections in the simple roots `α₁` and
`α₂` labelled `0` and `1`, the representatives are `1`, `s₂` and `s₂ s₁`
(`RootPairing.setOf_isMinimalCosetRep_inv_typeATwo`). Kostant's cone criterion holds for `s₂`,
since `⟨α₁, α₂^∨⟩ = -1` and so `s₂⁻¹ α₁ = α₁ + α₂ > 0`
(`RootPairing.kostantCriterion_typeATwo_ofIdx_one`), and fails for `s₁`, since `s₁ α₁ = -α₁`; a
dominant weight `ϖ` with `⟨ϖ, α₁^∨⟩ = 1` witnesses the failure
(`TauCeti.kostantCriterion_ofIdx_self`). The half-space `⟨λ, α₁^∨⟩ ≥ 0` is the union of the
chambers `C`, `s₂ C` and `s₂ s₁ C` (`RootPairing.leviDominantChamber_typeATwo`).

## Main results

* `RootPairing.isMinimalCosetRep_inv_iff_strictMonoOn`: Kostant's representatives for two blocks
  are the shuffles.
* `RootPairing.natCard_isMinimalCosetRep_inv_typeA`: for `p ≤ n + 1`, there are
  `(n + 1).choose p` of them.
* `RootPairing.image_length_setOf_isMinimalCosetRep_inv_typeA`: their lengths are
  `0, 1, …, p (n + 1 - p)`.
* `RootPairing.setOf_isMinimalCosetRep_inv_typeATwo`: in `A₂`, `^MW = {1, s₂, s₂ s₁}`.
* `RootPairing.leviDominantChamber_typeATwo`: in `A₂`, `X^{+,M} = C ∪ s₂ C ∪ s₂ s₁ C`.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Definition 1.3.1 and
  §1.3.3.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 2.4.
-/

public section

open Finset TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

section TypeA

variable [CharZero R] [IsDomain R] {n : ℕ} (e : b.support ≃ Fin n)
  (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))

/-- **Minimal coset representatives in type `A`.** `u` is the minimal representative of its coset
`u W_J` exactly when its permutation keeps the letters `e j` and `e j + 1` in order for every
`j ∈ J`. -/
theorem isMinimalCosetRep_iff_typeAWeylGroupEquiv {J : Set b.support} {u : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep J u ↔
      ∀ j ∈ J, P.typeAWeylGroupEquiv b e he u (e j).castSucc <
        P.typeAWeylGroupEquiv b e he u (e j).succ := by
  simp only [isMinimalCosetRep_iff_forall_mem_isPos,
    isPos_weylGroupToPerm_iff_typeAWeylGroupEquiv P b e he]

/-! ### The Levi subgroup of two blocks -/

/-- The simple roots labelled `k` with `k + 1 ≠ p` are those of the Levi subgroup of the two
blocks of `TauCeti.twoBlockPartition (n + 1) p`: `u` is minimal in `u W_J` exactly when its
permutation is minimal for the stabilizer of the two blocks. -/
private theorem isMinimalCosetRep_iff_levelParabolicSet {p : ℕ} {u : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} u ↔
      (permCoxeterSystem (n + 1)).IsMinimalCosetRep
        (levelParabolicSet (twoBlockPartition (n + 1) p)) (P.typeAWeylGroupEquiv b e he u) := by
  rw [CoxeterSystem.isMinimalCosetRep_iff, CoxeterSystem.isMinimalCosetRep_iff]
  refine e.forall_congr fun i ↦ ?_
  rw [Set.mem_ofPred_eq, mem_levelParabolicSet_twoBlockPartition,
    isRightDescent_typeAWeylGroupEquiv_iff]

/-- **Kostant's representatives for the Levi subgroup of two blocks are the shuffles.** For the
Levi subgroup of the simple roots labelled `k` with `k + 1 ≠ p`, which for `GL_(n+1)` and
`p ≤ n + 1` is `GL_p × GL_(n + 1 - p)`, `w` is the minimal element of its coset `W_M w` exactly
when the permutation of `w⁻¹` is increasing on the letters below `p` and on the others. -/
theorem isMinimalCosetRep_inv_iff_strictMonoOn {p : ℕ} {w : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} w⁻¹ ↔
      StrictMonoOn ⇑(P.typeAWeylGroupEquiv b e he w)⁻¹ {a | (a : ℕ) < p} ∧
        StrictMonoOn ⇑(P.typeAWeylGroupEquiv b e he w)⁻¹ {a | p ≤ (a : ℕ)} := by
  rw [isMinimalCosetRep_iff_levelParabolicSet P b e he, map_inv,
    isMinimalCosetRep_levelParabolicSet_iff (monotone_twoBlockPartition p)]
  simp only [StrictMonoOn, Set.mem_ofPred_eq, twoBlockPartition_eq_twoBlockPartition_iff]
  refine ⟨fun h ↦ ⟨fun a ha c hc hac ↦ h hac (iff_of_true ha hc),
    fun a ha c hc hac ↦ h hac (iff_of_false (not_lt.mpr ha) (not_lt.mpr hc))⟩,
    fun ⟨h₁, h₂⟩ a c hac hp ↦ ?_⟩
  by_cases ha : (a : ℕ) < p
  · exact h₁ ha (hp.mp ha) hac
  · exact h₂ (not_lt.mp ha) (not_lt.mp (hp.not.mp ha)) hac

include he in
/-- **For `p ≤ n + 1` there are `(n + 1).choose p` Kostant representatives for the Levi subgroup of
two blocks**, one for each `p`-element set of letters: the minimal coset representatives and the
subgroup `S_p × S_(n + 1 - p)` of permutations preserving the blocks factor the `(n + 1)!`
permutations. -/
theorem natCard_isMinimalCosetRep_inv_typeA {p : ℕ} (hp : p ≤ n + 1) :
    Nat.card {w : P.weylGroup //
      (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} w⁻¹} =
        (n + 1).choose p := by
  classical
  have hequiv := Nat.card_congr (((Equiv.inv P.weylGroup).trans
    (P.typeAWeylGroupEquiv b e he).toEquiv).subtypeEquiv
      fun w ↦ isMinimalCosetRep_iff_levelParabolicSet P b e he (p := p) (u := w⁻¹))
  have hcount := Nat.card_congr ((permCoxeterSystem (n + 1)).minimalCosetRepProdParabolicEquiv
    (levelParabolicSet (twoBlockPartition (n + 1) p)))
  have h₀ : #{a : Fin (n + 1) | twoBlockPartition (n + 1) p a = 0} = p :=
    by simpa only [Nat.min_eq_right hp] using card_twoBlockPartition_zero (n + 1) p
  have h₁ : #{a : Fin (n + 1) | twoBlockPartition (n + 1) p a = 1} = n + 1 - p :=
    by simpa only [Nat.min_eq_right hp] using card_twoBlockPartition_one (n + 1) p
  rw [Nat.card_prod, parabolic_levelParabolicSet_eq_fiberSubgroup (monotone_twoBlockPartition p),
    natCard_fiberSubgroup, Fin.prod_univ_two, h₀, h₁, Nat.card_perm,
    Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin,
    ← Nat.choose_mul_factorial_mul_factorial hp] at hcount
  rw [hequiv]
  refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < p.factorial * (n + 1 - p).factorial) ?_
  rw [hcount, mul_assoc]

include he in
/-- **Kostant's representatives for the Levi subgroup of two blocks have length at most
`p (n + 1 - p)`**, which for `p ≤ n + 1` is the dimension of the Grassmannian of `p`-planes in
`n + 1` dimensions: the permutation of `w⁻¹` is a shuffle, and its inversions are pairs of letters
in different blocks. -/
theorem length_le_of_isMinimalCosetRep_inv_typeA {p : ℕ} {w : P.weylGroup}
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} w⁻¹) :
    (weylCoxeterSystem P b).length w ≤ p * (n + 1 - p) := by
  rw [← CoxeterSystem.length_inv, ← length_typeAWeylGroupEquiv P b e he,
    permCoxeterSystem_length_eq_card_of_isMinimalCosetRep_levelParabolicSet
      (monotone_twoBlockPartition p) ((isMinimalCosetRep_iff_levelParabolicSet P b e he).mp hw),
    ← card_filter_twoBlockPartition_lt p]
  exact card_le_card fun q hq ↦ by
    simp only [mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩

include he in
/-- **The bound `p (n + 1 - p)` is attained**: the Kostant representative `w` such that the
permutation of `w⁻¹`, a power of the rotation `finRotate (n + 1)`, moves the letters below `p`
past the others has length `p (n + 1 - p)`. -/
theorem exists_isMinimalCosetRep_inv_length_eq_typeA (p : ℕ) :
    ∃ w : P.weylGroup, (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} w⁻¹ ∧
      (weylCoxeterSystem P b).length w = p * (n + 1 - p) := by
  set d := finRotate (n + 1) ^ (n + 1 - p)
  have hd (a : Fin (n + 1)) : (d a : ℕ) = if (a : ℕ) < p then a + (n + 1 - p) else a - p := by
    have := a.isLt
    rw [Fin.coe_finRotate_pow]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hmin : (permCoxeterSystem (n + 1)).IsMinimalCosetRep
      (levelParabolicSet (twoBlockPartition (n + 1) p)) d := by
    refine (isMinimalCosetRep_levelParabolicSet_iff (monotone_twoBlockPartition p)).mpr
      fun a c hac hf ↦ ?_
    rw [twoBlockPartition_eq_twoBlockPartition_iff] at hf
    rw [Fin.lt_def] at hac ⊢
    rw [hd, hd]
    split_ifs <;> omega
  refine ⟨((P.typeAWeylGroupEquiv b e he).symm d)⁻¹, ?_, ?_⟩
  · rw [inv_inv, isMinimalCosetRep_iff_levelParabolicSet P b e he, MulEquiv.apply_symm_apply]
    exact hmin
  · rw [CoxeterSystem.length_inv, ← length_typeAWeylGroupEquiv P b e he,
      MulEquiv.apply_symm_apply, ← card_filter_twoBlockPartition_lt p,
      ← card_filter_lt_and_lt_add_permCoxeterSystem_length (monotone_twoBlockPartition p) hmin]
    -- No pair of letters in different blocks is kept in order.
    suffices h : #{q : Fin (n + 1) × Fin (n + 1) |
        twoBlockPartition (n + 1) p q.1 < twoBlockPartition (n + 1) p q.2 ∧ d q.1 < d q.2} = 0 by
      omega
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro q - ⟨hlt, hdq⟩
    rw [twoBlockPartition_lt_twoBlockPartition_iff] at hlt
    rw [Fin.lt_def, hd, hd] at hdq
    split_ifs at hdq <;> omega

include he in
/-- **The lengths of Kostant's representatives for the Levi subgroup of two blocks are
`0, 1, …, p (n + 1 - p)`.** -/
theorem image_length_setOf_isMinimalCosetRep_inv_typeA (p : ℕ) :
    (weylCoxeterSystem P b).length ''
        {w | (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} w⁻¹} =
      Set.Iic (p * (n + 1 - p)) := by
  refine Set.Subset.antisymm ?_ fun k hk ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact length_le_of_isMinimalCosetRep_inv_typeA P b e he hw
  · obtain ⟨w, hw, hlen⟩ := exists_isMinimalCosetRep_inv_length_eq_typeA P b e he p
    exact (weylCoxeterSystem P b).exists_isMinimalCosetRep_inv_length_eq_of_le hw
      (hlen ▸ hk)

end TypeA

/-! ### Type `A₂` with `W_M = ⟨s₁⟩`

Write `α₁, α₂` for the simple roots labelled `0, 1`, and `s₁, s₂` for their reflections. -/

section TypeATwo

variable (e : b.support ≃ Fin 2) (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A 2 (e i) (e j))

section Domain

variable [CharZero R] [IsDomain R]

/-- In type `A₂` the marked isomorphism sends `s₁` and `s₂` to the transpositions `(0 1)` and
`(1 2)`. -/
private theorem typeAWeylGroupEquiv_ofIdx_typeATwo :
    P.typeAWeylGroupEquiv b e he (weylGroup.ofIdx P (e.symm 0 : ι)) = Equiv.swap 0 1 ∧
      P.typeAWeylGroupEquiv b e he (weylGroup.ofIdx P (e.symm 1 : ι)) = Equiv.swap 1 2 := by
  rw [typeAWeylGroupEquiv_ofIdx, typeAWeylGroupEquiv_ofIdx, e.apply_symm_apply,
    e.apply_symm_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
    Fin.succ_one_eq_two]
  exact ⟨rfl, rfl⟩

include he in
/-- **Kostant's representatives of `A₂` for `W_M = ⟨s₁⟩`** are `1`, `s₂` and `s₂ s₁`. -/
theorem setOf_isMinimalCosetRep_inv_typeATwo :
    {w : P.weylGroup | (weylCoxeterSystem P b).IsMinimalCosetRep {e.symm 0} w⁻¹} =
      {1, weylGroup.ofIdx P (e.symm 1 : ι),
        weylGroup.ofIdx P (e.symm 1 : ι) * weylGroup.ofIdx P (e.symm 0 : ι)} := by
  obtain ⟨hs₁, hs₂⟩ := typeAWeylGroupEquiv_ofIdx_typeATwo P b e he
  set σ := P.typeAWeylGroupEquiv b e he
  have hJ : ({e.symm 0} : Set b.support) = {i | (e i : ℕ) + 1 ≠ 2} := by
    ext i
    have := (e i).isLt
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Equiv.eq_symm_apply, Fin.ext_iff,
      Fin.val_zero]
    omega
  have hmem (w : P.weylGroup) :
      (weylCoxeterSystem P b).IsMinimalCosetRep {e.symm 0} w⁻¹ ↔ (σ w)⁻¹ 0 < (σ w)⁻¹ 1 := by
    rw [isMinimalCosetRep_iff_typeAWeylGroupEquiv P b e he]
    simp only [Set.mem_singleton_iff, forall_eq, e.apply_symm_apply, map_inv, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
    exact Iff.rfl
  have hne {x y : P.weylGroup} (h : σ x ≠ σ y) : x ≠ y := fun hxy ↦ h (congrArg σ hxy)
  have := P.finite_weylGroup_of_base b
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
  · rintro w (rfl | rfl | rfl)
    · exact (hmem 1).mpr (by rw [map_one]; decide)
    · exact (hmem _).mpr (by rw [hs₂]; decide)
    · exact (hmem _).mpr (by rw [map_mul, hs₁, hs₂]; decide)
  · have hcard := natCard_isMinimalCosetRep_inv_typeA P b e he (p := 2) (by omega)
    rw [← hJ] at hcard
    rw [← Nat.card_coe_set_eq, Set.coe_ofPred, hcard]
    have h₁₂ : weylGroup.ofIdx P (e.symm 1 : ι) ≠
        weylGroup.ofIdx P (e.symm 1 : ι) * weylGroup.ofIdx P (e.symm 0 : ι) :=
      hne (by rw [map_mul, hs₁, hs₂]; decide)
    have h₀₁ : (1 : P.weylGroup) ≠ weylGroup.ofIdx P (e.symm 1 : ι) :=
      hne (by rw [map_one, hs₂]; decide)
    have h₀₂ : (1 : P.weylGroup) ≠
        weylGroup.ofIdx P (e.symm 1 : ι) * weylGroup.ofIdx P (e.symm 0 : ι) :=
      hne (by rw [map_one, map_mul, hs₁, hs₂]; decide)
    rw [Set.ncard_insert_of_notMem (by simp [h₀₁, h₀₂]), Set.ncard_pair h₁₂]
    decide

end Domain

section Ordered

variable [LinearOrder R] [IsStrictOrderedRing R]

omit [Finite ι] [P.IsReduced] in
include he in
/-- **Kostant's cone criterion in `A₂` with `W_M = ⟨s₁⟩`: `s₂` passes it.** In `A₂`,
`⟨α₁, α₂^∨⟩ = -1`, so `s₂⁻¹ α₁ = α₁ + α₂` is a positive root, and `s₂` maps the dominant chamber
into the half-space `⟨λ, α₁^∨⟩ ≥ 0` (`TauCeti.kostantCriterion_ofIdx_of_pairing_eq_neg_one`). -/
theorem kostantCriterion_typeATwo_ofIdx_one :
    P.root (P.weylGroupToPerm (weylGroup.ofIdx P (e.symm 1 : ι))⁻¹ (e.symm 0)) =
        P.root (e.symm 0) + P.root (e.symm 1) ∧
      b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P (e.symm 1 : ι))⁻¹ (e.symm 0)) ∧
      weylChamber P b (weylGroup.ofIdx P (e.symm 1 : ι)) ⊆
        P.leviDominantChamber b {e.symm 0} := by
  refine kostantCriterion_ofIdx_of_pairing_eq_neg_one ?_
  have h : b.cartanMatrixIn ℤ (e.symm 0) (e.symm 1) = -1 :=
    (he _ _).trans (by simp [CartanMatrix.A])
  rw [← b.algebraMap_cartanMatrixIn_apply ℤ, h, map_neg, map_one]

include he in
/-- **The Levi dominant cone of `A₂` with `W_M = ⟨s₁⟩`**: the half-space `⟨λ, α₁^∨⟩ ≥ 0` is the
union of the closed chambers `C`, `s₂ C` and `s₂ s₁ C`. -/
theorem leviDominantChamber_typeATwo :
    P.leviDominantChamber b {e.symm 0} =
      dominantChamber P b ∪ weylChamber P b (weylGroup.ofIdx P (e.symm 1 : ι)) ∪
        weylChamber P b
          (weylGroup.ofIdx P (e.symm 1 : ι) * weylGroup.ofIdx P (e.symm 0 : ι)) := by
  rw [← biUnion_weylChamber_eq_leviDominantChamber, setOf_isMinimalCosetRep_inv_typeATwo P b e he,
    Set.biUnion_insert, Set.biUnion_pair, weylChamber_one, Set.union_assoc]

end Ordered

end TypeATwo

end RootPairing
