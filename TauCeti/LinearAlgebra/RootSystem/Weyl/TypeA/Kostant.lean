/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Kostant
public import TauCeti.GroupTheory.Perm.Parabolic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Presentation
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Kostant's representatives in type `A`

Let `b` be a base of type `A_n`, labelled by `e : b.support ≃ Fin n` so that its Cartan matrix is
`CartanMatrix.A n`, and identify the Weyl group with the symmetric group on `n + 1` letters through
`RootPairing.typeAWeylGroupEquiv`, which sends the reflection in the simple root labelled `k` to
the transposition of `k` and `k + 1`. For the Levi subgroup of two blocks, whose simple roots are
those not labelled `p - 1` (for `GL_(n+1)` the Levi subgroup `GL_p × GL_(n+1-p)`), Kostant's
representatives `^MW`, the minimal elements of the cosets `W_M w`, are the shuffles:

* `w ∈ ^MW` exactly when the permutation of `w⁻¹` is increasing on the first `p` letters and on the
  last `n + 1 - p` (`RootPairing.isMinimalCosetRep_inv_iff_strictMonoOn`);
* there are `(n + 1).choose p` of them (`RootPairing.natCard_isMinimalCosetRep_inv_typeA`);
* their lengths are exactly `0, 1, …, p (n + 1 - p)`, up to the dimension of the Grassmannian of
  `p`-planes in `n + 1` dimensions (`RootPairing.image_length_setOf_isMinimalCosetRep_inv_typeA`).

In type `A₂` with `W_M = ⟨s₁⟩`, for `s₁` and `s₂` the reflections in the simple roots `α₁` and
`α₂` labelled `0` and `1`, the representatives are `1`, `s₂` and `s₂ s₁`
(`RootPairing.setOf_isMinimalCosetRep_inv_typeATwo`). Kostant's cone criterion holds for `s₂`,
since `s₂⁻¹ α₁ = α₁ + α₂ > 0`, and fails for `s₁`, since `s₁ α₁ = -α₁`; a dominant weight `ϖ` with
`⟨ϖ, α₁^∨⟩ = 1` witnesses the failure. The half-space `⟨λ, α₁^∨⟩ ≥ 0` is the union of the chambers
`C`, `s₂ C` and `s₂ s₁ C` (`RootPairing.leviDominantChamber_typeATwo`).

## Main results

* `RootPairing.isMinimalCosetRep_inv_iff_strictMonoOn`: Kostant's representatives for two blocks
  are the shuffles.
* `RootPairing.natCard_isMinimalCosetRep_inv_typeA`: there are `(n + 1).choose p` of them.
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

/-- **The marked isomorphism preserves length**: the length of a Weyl group element is the Coxeter
length of its permutation. -/
@[simp]
theorem length_typeAWeylGroupEquiv (u : P.weylGroup) :
    (permCoxeterSystem (n + 1)).length (P.typeAWeylGroupEquiv b e he u) =
      (weylCoxeterSystem P b).length u := by
  rw [permCoxeterSystem_length_eq_card_inversion, length_weylCoxeterSystem_eq,
    ncard_inversions_eq_card_typeAWeylGroupEquiv]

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

/-- The level function of the two blocks `{0, …, p - 1}` and `{p, …, n}` of letters. -/
private def blockLevel (p : ℕ) (a : Fin (n + 1)) : Bool := decide (p ≤ (a : ℕ))

private theorem monotone_blockLevel (p : ℕ) : Monotone (blockLevel (n := n) p) :=
  fun a c h ↦ by
    simp only [blockLevel, Bool.le_iff_imp, decide_eq_true_eq]
    exact fun ha ↦ ha.trans (Fin.le_def.mp h)

/-- The pairs of letters `x < y` in different blocks are the `p * (n + 1 - p)` pairs of a letter of
the first block and a letter of the second. -/
private theorem card_filter_blockLevel_lt (p : ℕ) :
    #{q : Fin (n + 1) × Fin (n + 1) | blockLevel p q.1 < blockLevel p q.2} = p * (n + 1 - p) := by
  have hlt : #{a : Fin (n + 1) | (a : ℕ) < p} = min (n + 1) p := Fin.card_filter_val_lt
  have hge : #{a : Fin (n + 1) | ¬ (a : ℕ) < p} = n + 1 - p := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), hlt, card_univ, Fintype.card_fin]
    omega
  have hprod :
      ({q | blockLevel p q.1 < blockLevel p q.2} : Finset (Fin (n + 1) × Fin (n + 1))) =
        ({a | (a : ℕ) < p} : Finset (Fin (n + 1))) ×ˢ
          ({a | ¬ (a : ℕ) < p} : Finset (Fin (n + 1))) := by
    ext q
    simp [blockLevel, Bool.lt_iff]
  rw [hprod, card_product, hlt, hge]
  rcases le_total p (n + 1) with h | h
  · rw [min_eq_right h]
  · rw [Nat.sub_eq_zero_of_le h, mul_zero, mul_zero]

/-- The simple roots other than the one labelled `p - 1` are those of the Levi subgroup of the two
blocks: `u` is minimal in `u W_J` exactly when its permutation is minimal for the stabilizer of the
two blocks. -/
private theorem isMinimalCosetRep_iff_levelParabolicSet {p : ℕ} {u : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} u ↔
      (permCoxeterSystem (n + 1)).IsMinimalCosetRep (levelParabolicSet (blockLevel p))
        (P.typeAWeylGroupEquiv b e he u) := by
  set σ := P.typeAWeylGroupEquiv b e he u
  have hs (k : Fin n) : BraidGroup.strand (n := n + 1) k = k.castSucc := Fin.ext (by simp)
  have hs' (k : Fin n) : BraidGroup.strandSucc (n := n + 1) k = k.succ := Fin.ext (by simp)
  have hlevel (k : Fin n) : blockLevel p k.castSucc = blockLevel p k.succ ↔ (k : ℕ) + 1 ≠ p := by
    simp only [blockLevel, Fin.val_castSucc, Fin.val_succ, decide_eq_decide]
    omega
  rw [isMinimalCosetRep_iff_typeAWeylGroupEquiv P b e he, CoxeterSystem.isMinimalCosetRep_iff]
  refine ⟨fun h k hk hd ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [mem_levelParabolicSet, hs, hs', hlevel] at hk
    rw [isRightDescent_permCoxeterSystem_iff, hs, hs'] at hd
    have hlt := h (e.symm k) (by simpa using hk)
    rw [e.apply_symm_apply] at hlt
    exact lt_asymm hlt hd
  · have hd := h (e j) (by rw [mem_levelParabolicSet, hs, hs', hlevel]; exact hj)
    rw [isRightDescent_permCoxeterSystem_iff, hs, hs', not_lt] at hd
    exact lt_of_le_of_ne hd (σ.injective.ne Fin.castSucc_lt_succ.ne)

/-- **Kostant's representatives for the Levi subgroup of two blocks are the shuffles.** For the
Levi subgroup of the simple roots other than the one labelled `p - 1`, which for `GL_(n+1)` is
`GL_p × GL_(n + 1 - p)`, `w` is the minimal element of its coset `W_M w` exactly when the
permutation of `w⁻¹` is increasing on the first `p` letters and on the last `n + 1 - p`. -/
theorem isMinimalCosetRep_inv_iff_strictMonoOn {p : ℕ} {w : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} w⁻¹ ↔
      StrictMonoOn ⇑(P.typeAWeylGroupEquiv b e he w)⁻¹ {a | (a : ℕ) < p} ∧
        StrictMonoOn ⇑(P.typeAWeylGroupEquiv b e he w)⁻¹ {a | p ≤ (a : ℕ)} := by
  rw [isMinimalCosetRep_iff_levelParabolicSet P b e he, map_inv,
    isMinimalCosetRep_levelParabolicSet_iff (monotone_blockLevel p)]
  simp only [blockLevel, decide_eq_decide]
  refine ⟨fun h ↦ ⟨fun a ha c hc hac ↦ h hac ?_, fun a ha c hc hac ↦ h hac ?_⟩,
    fun ⟨h₁, h₂⟩ a c hac hp ↦ ?_⟩
  · have ha : (a : ℕ) < p := ha
    have hc : (c : ℕ) < p := hc
    omega
  · have ha : p ≤ (a : ℕ) := ha
    have hc : p ≤ (c : ℕ) := hc
    omega
  · by_cases ha : (a : ℕ) < p
    · exact h₁ ha (show (c : ℕ) < p by omega) hac
    · exact h₂ (show p ≤ (a : ℕ) by omega) (show p ≤ (c : ℕ) by omega) hac

include he in
/-- **There are `(n + 1).choose p` Kostant representatives for the Levi subgroup of two blocks**,
one for each `p`-element set of letters: the minimal coset representatives and the subgroup
`S_p × S_(n + 1 - p)` of permutations preserving the blocks factor the `(n + 1)!` permutations. -/
theorem natCard_isMinimalCosetRep_inv_typeA {p : ℕ} (hp : p ≤ n + 1) :
    Nat.card {w : P.weylGroup //
      (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} w⁻¹} =
        (n + 1).choose p := by
  classical
  have hequiv := Nat.card_congr (((Equiv.inv P.weylGroup).trans
    (P.typeAWeylGroupEquiv b e he).toEquiv).subtypeEquiv
      fun w ↦ isMinimalCosetRep_iff_levelParabolicSet P b e he (p := p) (u := w⁻¹))
  have hcount := Nat.card_congr ((permCoxeterSystem (n + 1)).minimalCosetRepProdParabolicEquiv
    (levelParabolicSet (blockLevel p)))
  have hlt : #{a : Fin (n + 1) | blockLevel p a = false} = p := by
    simp only [blockLevel, decide_eq_false_iff_not, not_le]
    rw [Fin.card_filter_val_lt]
    omega
  have hge : #{a : Fin (n + 1) | blockLevel p a = true} = n + 1 - p := by
    have h := card_filter_add_card_filter_not (s := univ)
      fun a : Fin (n + 1) ↦ blockLevel p a = true
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
    omega
  rw [Nat.card_prod, parabolic_levelParabolicSet_eq_fiberSubgroup (monotone_blockLevel p),
    natCard_fiberSubgroup, Fintype.prod_bool, hge, hlt, Nat.card_perm,
    Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin,
    ← Nat.choose_mul_factorial_mul_factorial hp] at hcount
  rw [hequiv]
  refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (n + 1 - p).factorial * p.factorial) ?_
  rw [hcount]
  ring

include he in
/-- **Kostant's representatives for the Levi subgroup of two blocks have length at most
`p (n + 1 - p)`**, the dimension of the Grassmannian of `p`-planes in `n + 1` dimensions: the
inversions of a shuffle are pairs of letters in different blocks. -/
theorem length_le_of_isMinimalCosetRep_inv_typeA {p : ℕ} {w : P.weylGroup}
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep {i | (e i : ℕ) + 1 ≠ p} w⁻¹) :
    (weylCoxeterSystem P b).length w ≤ p * (n + 1 - p) := by
  rw [← CoxeterSystem.length_inv, ← length_typeAWeylGroupEquiv P b e he,
    permCoxeterSystem_length_eq_card_of_isMinimalCosetRep_levelParabolicSet
      (monotone_blockLevel p) ((isMinimalCosetRep_iff_levelParabolicSet P b e he).mp hw),
    ← card_filter_blockLevel_lt p]
  exact card_le_card fun q hq ↦ by
    simp only [mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩

include he in
/-- **The bound `p (n + 1 - p)` is attained**: the Kostant representative whose permutation moves
the first block of letters past the second, a power of the rotation `finRotate (n + 1)`, has
length `p (n + 1 - p)`. -/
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
      (levelParabolicSet (blockLevel p)) d := by
    refine (isMinimalCosetRep_levelParabolicSet_iff (monotone_blockLevel p)).mpr
      fun a c hac hf ↦ ?_
    simp only [blockLevel, decide_eq_decide] at hf
    rw [Fin.lt_def] at hac ⊢
    rw [hd, hd]
    split_ifs <;> omega
  refine ⟨((P.typeAWeylGroupEquiv b e he).symm d)⁻¹, ?_, ?_⟩
  · rw [inv_inv, isMinimalCosetRep_iff_levelParabolicSet P b e he, MulEquiv.apply_symm_apply]
    exact hmin
  · rw [CoxeterSystem.length_inv, ← length_typeAWeylGroupEquiv P b e he,
      MulEquiv.apply_symm_apply, ← card_filter_blockLevel_lt p,
      ← card_filter_lt_and_lt_add_permCoxeterSystem_length (monotone_blockLevel p) hmin]
    -- No pair of letters in different blocks is kept in order.
    suffices h : #{q : Fin (n + 1) × Fin (n + 1) |
        blockLevel p q.1 < blockLevel p q.2 ∧ d q.1 < d q.2} = 0 by omega
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro q - ⟨hlt, hdq⟩
    simp only [blockLevel, Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq,
      not_le] at hlt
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

include he in
/-- **Kostant's cone criterion in `A₂` with `W_M = ⟨s₁⟩`: `s₂` passes it.** `s₂⁻¹ α₁ = α₁ + α₂`
is a positive root, and `s₂` maps the dominant chamber into the half-space `⟨λ, α₁^∨⟩ ≥ 0`. -/
theorem kostantCriterion_typeATwo_ofIdx_one :
    P.root (P.weylGroupToPerm (weylGroup.ofIdx P (e.symm 1 : ι))⁻¹ (e.symm 0)) =
        P.root (e.symm 0) + P.root (e.symm 1) ∧
      b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P (e.symm 1 : ι))⁻¹ (e.symm 0)) ∧
      weylChamber P b (weylGroup.ofIdx P (e.symm 1 : ι)) ⊆
        leviDominantChamber P b {e.symm 0} := by
  have hpair : P.pairing (e.symm 0 : ι) (e.symm 1 : ι) = -1 := by
    have h : b.cartanMatrixIn ℤ (e.symm 0) (e.symm 1) = -1 :=
      (he _ _).trans (by simp [CartanMatrix.A])
    rw [← b.algebraMap_cartanMatrixIn_apply ℤ, h, map_neg, map_one]
  refine ⟨?_, ?_, weylChamber_subset_leviDominantChamber_iff.mpr ?_⟩
  · rw [weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply, root_reflectionPerm,
      reflection_apply_root, hpair, neg_smul, one_smul, sub_neg_eq_add]
  · rw [isPos_weylGroupToPerm_iff_typeAWeylGroupEquiv P b e he, weylGroup.ofIdx_inv_eq,
      (typeAWeylGroupEquiv_ofIdx_typeATwo P b e he).2, e.apply_symm_apply]
    decide
  · have h := setOf_isMinimalCosetRep_inv_typeATwo P b e he
    rw [Set.ext_iff] at h
    exact (h _).mpr (Or.inr (Or.inl rfl))

include he in
/-- **Kostant's cone criterion in `A₂` with `W_M = ⟨s₁⟩`: `s₁` fails it.** `s₁⁻¹ α₁ = -α₁` is a
negative root; and for a dominant weight `ϖ` with `⟨ϖ, α₁^∨⟩ = 1`, such as the fundamental weight
`ϖ₁`, the weight `s₁ ϖ = ϖ - α₁` of the chamber `s₁ C` has `⟨s₁ ϖ, α₁^∨⟩ = -1`, so `s₁ C` leaves
the half-space `⟨λ, α₁^∨⟩ ≥ 0`. -/
theorem kostantCriterion_typeATwo_ofIdx_zero {x : M} (hx : x ∈ dominantChamber P b)
    (hx₁ : P.coroot' (e.symm 0) x = 1) :
    P.root (P.weylGroupToPerm (weylGroup.ofIdx P (e.symm 0 : ι))⁻¹ (e.symm 0)) =
        -P.root (e.symm 0) ∧
      ¬ b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P (e.symm 0 : ι))⁻¹ (e.symm 0)) ∧
      weylGroup.ofIdx P (e.symm 0 : ι) • x = x - P.root (e.symm 0) ∧
      P.coroot' (e.symm 0) (weylGroup.ofIdx P (e.symm 0 : ι) • x) = -1 ∧
      weylGroup.ofIdx P (e.symm 0 : ι) • x ∈ weylChamber P b (weylGroup.ofIdx P (e.symm 0 : ι)) ∧
      ¬ weylChamber P b (weylGroup.ofIdx P (e.symm 0 : ι)) ⊆
        leviDominantChamber P b {e.symm 0} := by
  have hc : P.coroot' (e.symm 0) (weylGroup.ofIdx P (e.symm 0 : ι) • x) = -1 := by
    rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, coroot'_reflection_self, hx₁]
  have hmem : weylGroup.ofIdx P (e.symm 0 : ι) • x ∈
      weylChamber P b (weylGroup.ofIdx P (e.symm 0 : ι)) := by
    rwa [mem_weylChamber, inv_smul_smul]
  refine ⟨?_, ?_, ?_, hc, hmem, fun h ↦ ?_⟩
  · rw [weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply, root_reflectionPerm,
      reflection_apply_self]
  · rw [isPos_weylGroupToPerm_iff_typeAWeylGroupEquiv P b e he, weylGroup.ofIdx_inv_eq,
      (typeAWeylGroupEquiv_ofIdx_typeATwo P b e he).1, e.apply_symm_apply]
    decide
  · rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply, hx₁, one_smul]
  · have h0 := (mem_leviDominantChamber.mp (h hmem)) (e.symm 0) rfl
    rw [hc] at h0
    exact not_le.mpr neg_one_lt_zero h0

include he in
/-- **The Levi dominant cone of `A₂` with `W_M = ⟨s₁⟩`**: the half-space `⟨λ, α₁^∨⟩ ≥ 0` is the
union of the closed chambers `C`, `s₂ C` and `s₂ s₁ C`. -/
theorem leviDominantChamber_typeATwo :
    leviDominantChamber P b {e.symm 0} =
      dominantChamber P b ∪ weylChamber P b (weylGroup.ofIdx P (e.symm 1 : ι)) ∪
        weylChamber P b
          (weylGroup.ofIdx P (e.symm 1 : ι) * weylGroup.ofIdx P (e.symm 0 : ι)) := by
  have h := setOf_isMinimalCosetRep_inv_typeATwo P b e he
  rw [Set.ext_iff] at h
  ext x
  rw [← iUnion_weylChamber_eq_leviDominantChamber, Set.mem_iUnion₂, ← weylChamber_one]
  constructor
  · rintro ⟨w, hw, hx⟩
    rcases (h w).mp hw with rfl | rfl | rfl
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · rintro ((hx | hx) | hx)
    · exact ⟨1, (h 1).mpr (Or.inl rfl), hx⟩
    · exact ⟨_, (h _).mpr (Or.inr (Or.inl rfl)), hx⟩
    · exact ⟨_, (h _).mpr (Or.inr (Or.inr rfl)), hx⟩

end Ordered

end TypeATwo

end RootPairing
