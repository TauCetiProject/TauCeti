/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Fusion
public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Negligible

/-!
# Completeness of the fusion morphisms modulo negligible morphisms

Write `f_n` for the Jones–Wenzl projection, and `p_j` and `i_j` for the projections and inclusions
between `f_a ⊗ f_b` and `f_(a+b-2j)` (`TauCeti.TLCat.fusionProj`, `TauCeti.TLCat.fusionIncl`). When
`[1], …, [a]`, `[1], …, [b]` and `[1], …, [a + b - 2 j]` are units, `i_j ≫ p_j = θ_j f_(a+b-2j)`
for an explicit scalar `θ_j` (`TauCeti.TLCat.fusionIncl_comp_fusionProj`). When `[1], …, [a + b]`
are units, the composites `θ_j⁻¹ p_j ≫ i_j` over `0 ≤ j ≤ min a b` add up to `f_a ⊗ f_b`
(`TauCeti.TLCat.sum_smul_fusionProj_comp_fusionIncl`).
This file proves the version of this at a root of unity. Let `[1], …, [n]` be units and
`[n + 1] = 0`. Then, for all `a` and `b`,

`f_a ⊗ f_b = ∑_j θ_j⁻¹ p_j ≫ i_j`, over `a + b + 1 - n ≤ j ≤ min a b`,

up to a negligible morphism. If `n ≤ a` or `n ≤ b`, then the sum is empty and `f_a ⊗ f_b` is
negligible. For `a, b < n` the targets of these `p_j` are the `f_c` with
`c = |a - b|, |a - b| + 2, …, min (a + b) (2 n - 2 - a - b)`, so this is the truncated fusion rule
as a relation between morphisms. It holds over every commutative ring.

For the indices `j` of the sum, the scalar `θ_j` is still a unit
(`TauCeti.TLCat.isUnit_fusionScalar`). For `a + b < n` the statement is the generic one. For the
remaining `a, b < n` the proof is by induction. The step from `a` and `b` to `a + 1 < n` and
`b + 1 < n` is as follows.

* As in the generic case, the terms with `j ≥ 1` for `a + 1` and `b + 1` come from the terms for `a`
  and `b`, by inserting the morphisms `P` and `I` of `TauCeti.TLCat.fusionCapMid` and
  `TauCeti.TLCat.fusionCupMid`. But if `n < a + b + 2`, one term for `a` and `b`, with
  `j = a + b + 1 - n`, is dropped.
* The dropped term does not matter: the next projection `p_(j+1)` for `a + 1` and `b + 1` has
  `θ_(j+1) = 0`, because `[n + 1]` is a factor. For `a, b < n`, a projection `p_j` with `θ_j = 0` is
  negligible: if `j ≤ min a b`, then every morphism from `f_(a+b-2j)` to `f_a ⊗ f_b` is a multiple
  of `i_j`, and if `j > min a b`, then already `p_j = 0`.
* So the difference `D` of `f_(a+1) ⊗ f_(b+1)` and the sum is negligible after composition with `P`,
  and hence after composition with every generator. As `n ≤ a + b + 2`, also `f_(a+b+2)` is
  negligible (`TauCeti.TLCat.jonesWenzlHom_mem_of_le`), and so `D` is negligible
  (`TauCeti.TLCat.mem_of_comp_asHom_e_mem`).

## Main results

* `TauCeti.TLCat.fusionProj_mem_negligibleIdeal`, `TauCeti.TLCat.fusionIncl_mem_negligibleIdeal`:
  `p_j` and `i_j` are negligible if `θ_j [a + b - 2 j + 1] = 0`, when `[1], …, [a]` and
  `[1], …, [b]` are units.
* `TauCeti.TLCat.tensorHom_jonesWenzlHom_sub_sum_mem_negligibleIdeal`: completeness modulo
  negligible morphisms.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Theorem 5.4.4,
  p. 44, and Theorem 5.4.5, p. 47, for the truncated fusion rule over the complex numbers.
* F. M. Goodman, H. Wenzl, *Ideals in the Temperley Lieb category*, arXiv:math/0206301.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R} {a b j n : ℕ}

/-! ### Negligible projections and inclusions -/

/-- **The projection `p_j` is negligible when `θ_j [a + b - 2 j + 1] = 0`**, if `[1], …, [a]` and
`[1], …, [b]` are units. This covers the case `θ_j = 0` and the case `[a + b - 2 j + 1] = 0`. In the
second case already the target `f_(a+b-2j)` is negligible. For `j ≤ min a b`, a morphism from
`f_(a+b-2j)` back to `f_a ⊗ f_b` is a multiple of `i_j`, and the trace of
`i_j ≫ p_j = θ_j f_(a+b-2j)` is `θ_j [a + b - 2 j + 1]`. For `j > min a b` already `p_j` is zero. -/
theorem fusionProj_mem_negligibleIdeal
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k))
    (hθ : fusionScalar δ a b j * qInt R δ (a + b - 2 * j + 1) = 0) :
    fusionProj δ a b j ∈ (negligibleIdeal R δ).hom (of a ⊗ of b) (of (a + b - 2 * j)) := by
  by_cases hj : min a b < j
  · rw [fusionProj_eq_zero_of_min_lt hj]
    exact zero_mem _
  have h := isUnit_qInt_of_fusionScalar_mul_qInt_eq_zero ha hb hθ
  rw [mem_negligibleIdeal_iff_isLeftNegligible, isLeftNegligible_iff]
  intro g
  obtain ⟨r, hr⟩ := exists_jonesWenzlHom_comp_comp_tensorHom_eq_smul_fusionIncl (a := a) (b := b)
    (j := j) (by omega) ha hb h g
  calc leftTrace (fusionProj δ a b j ≫ g)
    _ = leftTrace ((jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) ≫
          (fusionProj δ a b j ≫ jonesWenzlHom δ (a + b - 2 * j)) ≫ g) := by
      rw [fusionProj_comp_jonesWenzlHom j (isUnit_qInt_of_le (Nat.sub_le _ _) h),
        tensorHom_jonesWenzlHom_comp_fusionProj_assoc j (isUnit_qInt_of_le (Nat.sub_le _ _) ha)
          (isUnit_qInt_of_le (Nat.sub_le _ _) hb) fun hj ↦ isUnit_qInt_of_le (by omega) h]
    _ = leftTrace (fusionProj δ a b j ≫ jonesWenzlHom δ (a + b - 2 * j) ≫ g ≫
          (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b)) := by
      rw [leftTrace_comm]
      simp only [Category.assoc]
    _ = r • leftTrace (fusionIncl δ a b j ≫ fusionProj δ a b j) := by
      rw [hr, Linear.comp_smul, leftTrace_smul, leftTrace_comm]
    _ = 0 := by
      rw [fusionIncl_comp_fusionProj j (isUnit_qInt_of_le (min_le_left _ _) ha)
        (isUnit_qInt_of_le (min_le_left _ _) hb) (isUnit_qInt_of_le (min_le_left _ _) h),
        ((isLeftNegligible_smul_jonesWenzlHom_iff h).2 hθ).leftTrace_eq_zero, smul_zero]

/-- **The inclusion `i_j` is negligible when `θ_j [a + b - 2 j + 1] = 0`**, if `[1], …, [a]` and
`[1], …, [b]` are units. This is `fusionProj_mem_negligibleIdeal` upside down. -/
theorem fusionIncl_mem_negligibleIdeal
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k))
    (hθ : fusionScalar δ a b j * qInt R δ (a + b - 2 * j + 1) = 0) :
    fusionIncl δ a b j ∈ (negligibleIdeal R δ).hom (of (a + b - 2 * j)) (of a ⊗ of b) := by
  rw [← dagger_fusionProj, dagger_mem_negligibleIdeal_iff]
  exact fusionProj_mem_negligibleIdeal ha hb hθ

/-! ### Completeness modulo negligible morphisms -/

/-- The first half of the inductive step. Let `P` and `I` be `fusionCapMid δ a b` and
`fusionCupMid δ a b`. Suppose that `[1], …, [a + 1]` and `[1], …, [b + 1]` are units and that
`f_(a+b+2)` is negligible. If `P - P ≫ w ≫ I ≫ P` is negligible, then so is
`f_(a+1) ⊗ f_(b+1) - P ≫ w ≫ I`. -/
private theorem tensorHom_jonesWenzlHom_sub_mem_negligibleIdeal
    (ha : ∀ k ∈ Finset.Icc 1 (a + 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k))
    (hf : jonesWenzlHom δ (a + 1 + (b + 1)) ∈ (negligibleIdeal R δ).hom _ _)
    {w : (of a ⊗ of b : TLCat R δ) ⟶ of a ⊗ of b}
    (hw : fusionCapMid δ a b - fusionCapMid δ a b ≫ w ≫ fusionCupMid δ a b ≫ fusionCapMid δ a b ∈
      (negligibleIdeal R δ).hom _ _) :
    (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) -
      fusionCapMid δ a b ≫ w ≫ fusionCupMid δ a b ∈ (negligibleIdeal R δ).hom _ _ := by
  have ha' := isUnit_qInt_of_le a.le_succ ha
  have hb' := isUnit_qInt_of_le b.le_succ hb
  refine mem_of_comp_asHom_e_mem ((negligibleIdeal R δ).comp_mem_left _ hf) fun i ↦ ?_
  -- The composite with a generator factors through the composite with `P`.
  obtain ⟨y, hy⟩ := exists_tensorHom_jonesWenzlHom_comp_asHom_e_eq ha hb i
  have hD : ((jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) -
      fusionCapMid δ a b ≫ w ≫ fusionCupMid δ a b) ≫ (TLAlg.e R δ i).asHom =
        (fusionCapMid δ a b - fusionCapMid δ a b ≫ w ≫ fusionCupMid δ a b ≫
          fusionCapMid δ a b) ≫ y := by
    rw [← tensorHom_jonesWenzlHom_comp_self (a := a + 1) (b := b + 1) ha' hb',
      ← fusionCupMid_comp_tensorHom_jonesWenzlHom ha' hb']
    simp only [Preadditive.sub_comp, Category.assoc, hy,
      fusionCupMid_comp_tensorHom_jonesWenzlHom_assoc ha' hb',
      tensorHom_jonesWenzlHom_comp_fusionCapMid_assoc ha' hb']
  exact hD ▸ (negligibleIdeal R δ).comp_mem_right y hw

/-- The second half of the inductive step. Let `P` be `fusionCapMid δ a b`. Suppose that
`[1], …, [n]` are units, that `[n + 1] = 0`, and that `a, b < n`. If truncated completeness holds
for `a` and `b`, then `P` is, up to a negligible morphism, its composite with the sum over
`a + b + 2 - n ≤ j ≤ min a b`. This sum may have one term fewer, and `P` sends that term to a
negligible morphism. -/
private theorem fusionCapMid_sub_comp_sum_mem_negligibleIdeal (ha : a + 1 ≤ n) (hb : b + 1 ≤ n)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (h0 : qInt R δ (n + 1) = 0)
    (hS : (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) -
        ∑ j ∈ Finset.Icc (a + b + 1 - n) (min a b), Ring.inverse (fusionScalar δ a b j) •
          (fusionProj δ a b j ≫ fusionIncl δ a b j) ∈ (negligibleIdeal R δ).hom _ _) :
    fusionCapMid δ a b - fusionCapMid δ a b ≫
        ∑ j ∈ Finset.Icc (a + b + 2 - n) (min a b), Ring.inverse (fusionScalar δ a b j) •
          (fusionProj δ a b j ≫ fusionIncl δ a b j) ∈ (negligibleIdeal R δ).hom _ _ := by
  replace hS := (negligibleIdeal R δ).comp_mem_left (fusionCapMid δ a b) hS
  rw [Preadditive.comp_sub, fusionCapMid_comp_tensorHom_jonesWenzlHom
    (isUnit_qInt_of_le (by omega) h) (isUnit_qInt_of_le (by omega) h)] at hS
  obtain hab | hab := le_or_gt (a + b + 2) n
  · rwa [show a + b + 2 - n = a + b + 1 - n by omega]
  -- The additional term has the index `j = a + b + 1 - n`, and `θ_(j+1)` for `a + 1` and `b + 1`
  -- has the factor `[n + 1]`.
  have ht : fusionCapMid δ a b ≫ fusionProj δ a b (a + b + 1 - n) ∈
      (negligibleIdeal R δ).hom _ _ := by
    have hp := fusionProj_mem_negligibleIdeal (δ := δ) (a := a + 1) (b := b + 1)
      (j := a + b + 1 - n + 1) (isUnit_qInt_of_le ha h) (isUnit_qInt_of_le hb h)
      (by rw [fusionScalar_eq_zero_of_qInt_eq_zero (i := 0) (by omega)
        (by rwa [show a + 1 + (b + 1) + 1 - (a + b + 1 - n + 1) - 0 = n + 1 by omega]), zero_mul])
    rw [fusionProj_succ, ← Category.assoc] at hp
    simpa using (negligibleIdeal R δ).comp_mem_right (eqToHom (congrArg of
      (by omega : a + 1 + (b + 1) - 2 * (a + b + 1 - n + 1) = a + b - 2 * (a + b + 1 - n)))) hp
  have ht' : fusionCapMid δ a b ≫ (Ring.inverse (fusionScalar δ a b (a + b + 1 - n)) •
      (fusionProj δ a b (a + b + 1 - n) ≫ fusionIncl δ a b (a + b + 1 - n))) ∈
        (negligibleIdeal R δ).hom _ _ := by
    rw [Linear.comp_smul, ← Category.assoc]
    exact MorphismIdeal.smul_mem _ _ ((negligibleIdeal R δ).comp_mem_right _ ht)
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega), ← Finset.Icc_add_one_left_eq_Ioc,
    show a + b + 1 - n + 1 = a + b + 2 - n by omega, Preadditive.comp_add, ← sub_sub,
    sub_right_comm] at hS
  simpa only [sub_add_cancel] using add_mem hS ht'

/-- **Truncated completeness**: if `[1], …, [n]` are units and `[n + 1] = 0`, then `f_a ⊗ f_b` is
the sum of the composites `θ_j⁻¹ p_j ≫ i_j` over `a + b + 1 - n ≤ j ≤ min a b`, up to a negligible
morphism. This is of interest for `a, b < n`: otherwise `f_a ⊗ f_b` is negligible and the sum is
empty. -/
theorem tensorHom_jonesWenzlHom_sub_sum_mem_negligibleIdeal (a b : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (h0 : qInt R δ (n + 1) = 0) :
    (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) -
        ∑ j ∈ Finset.Icc (a + b + 1 - n) (min a b), Ring.inverse (fusionScalar δ a b j) •
          (fusionProj δ a b j ≫ fusionIncl δ a b j) ∈
      (negligibleIdeal R δ).hom (of a ⊗ of b) (of a ⊗ of b) := by
  have hf {m : ℕ} (hm : n ≤ m) : jonesWenzlHom δ m ∈ (negligibleIdeal R δ).hom _ _ :=
    jonesWenzlHom_mem_of_le hm ((jonesWenzlHom_mem_negligibleIdeal_iff h).2 h0)
  by_cases hab : n ≤ a ∨ n ≤ b
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero]
    exact hab.elim (fun ha ↦ (negligibleIdeal R δ).tensorHom_mem_right _ (hf ha))
      fun hb ↦ (negligibleIdeal R δ).tensorHom_mem_left _ (hf hb)
  by_cases hab' : a + b < n
  · -- This is the generic rule.
    rw [show a + b + 1 - n = 0 by omega, ← Nat.range_succ_eq_Icc_zero,
      sum_smul_fusionProj_comp_fusionIncl _ _ (isUnit_qInt_of_le hab'.le h), sub_self]
    exact zero_mem _
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
  -- The sum is `P ≫ w ≫ I` for the sum `w` over the terms for `a` and `b`.
  have hs : ∑ j ∈ Finset.Icc (a + 1 + (b + 1) + 1 - n) (min (a + 1) (b + 1)),
      Ring.inverse (fusionScalar δ (a + 1) (b + 1) j) •
        (fusionProj δ (a + 1) (b + 1) j ≫ fusionIncl δ (a + 1) (b + 1) j) =
      fusionCapMid δ a b ≫ (∑ j ∈ Finset.Icc (a + b + 2 - n) (min a b),
        Ring.inverse (fusionScalar δ (a + 1) (b + 1) (j + 1)) •
          (fusionProj δ a b j ≫ fusionIncl δ a b j)) ≫ fusionCupMid δ a b := by
    rw [Nat.succ_min_succ, show a + 1 + (b + 1) + 1 - n = a + b + 2 - n + 1 by omega,
      ← Finset.map_add_right_Icc, Finset.sum_map, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [addRightEmbedding_apply, Linear.smul_comp, Linear.comp_smul,
      fusionCapMid_comp_fusionProj_comp_fusionIncl_comp_fusionCupMid]
  rw [hs]
  refine tensorHom_jonesWenzlHom_sub_mem_negligibleIdeal (isUnit_qInt_of_le (by omega) h)
    (isUnit_qInt_of_le (by omega) h) (hf (by omega)) ?_
  rw [Preadditive.sum_comp, Finset.sum_congr rfl fun j hj ↦
    smul_fusionProj_comp_fusionIncl_comp_fusionCupMid_comp_fusionCapMid j
      (isUnit_qInt_of_le (by rw [Finset.mem_Icc] at hj; omega) h)
      (isUnit_qInt_of_le (by omega) h) (isUnit_qInt_of_le (by omega) h)
      (h _ (by rw [Finset.mem_Icc] at hj ⊢; omega))]
  exact fusionCapMid_sub_comp_sum_mem_negligibleIdeal (by omega) (by omega) h h0
    (tensorHom_jonesWenzlHom_sub_sum_mem_negligibleIdeal a b h h0)
termination_by a

end TauCeti.TLCat
