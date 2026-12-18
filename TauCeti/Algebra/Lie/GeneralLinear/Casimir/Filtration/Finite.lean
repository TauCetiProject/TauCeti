/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary

import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
import TauCeti.Algebra.Lie.GeneralLinear.KHighest.Existence
import TauCeti.Algebra.Lie.Matrix.Single

/-!
# Finite-dimensional steps of the compact block filtration

Compact adjointness bounds the lengths of lowering words by their integer height.
Finiteness then propagates through the finitely many matrix-unit images at each step.

The lowering-word argument follows the proof of `New.HCParam.IsKHighest.finite_filtration`
in `Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration` of grh-lean (Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

open Finset Matrix
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev LoweringPair (ε : n → Bool) (l : n → ℤ) :=
  {p : n × n // ε p.1 = ε p.2 ∧ l p.1 < l p.2}

section Lowering

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M} {ε : n → Bool} {l : n → ℤ}
  {ν : n → R} {x : M}

private def loweringWord (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (x : M)
    (w : List (LoweringPair ε l)) : M :=
  matrixWordAction ρ (w.map Subtype.val) x

@[simp]
private theorem loweringWord_nil :
    loweringWord (ε := ε) (l := l) ρ x [] = x := by
  simp only [loweringWord, List.map_nil, matrixWordAction_nil]

@[simp]
private theorem loweringWord_cons (p : LoweringPair ε l) (w : List (LoweringPair ε l)) :
    loweringWord ρ x (p :: w) = ρ (single p.val.1 p.val.2 1) (loweringWord ρ x w) := by
  simp only [loweringWord, List.map_cons, matrixWordAction_cons]

private theorem loweringWord_mem (w : List (LoweringPair ε l)) :
    loweringWord ρ x w ∈ glBlockSpan ρ ε x := by
  induction w with
  | nil =>
    rw [loweringWord_nil]
    exact self_mem_glBlockSpan ρ ε x
  | cons p w ih =>
    rw [loweringWord_cons]
    exact map_single_mem_glBlockSpan ρ p.property.1 ih

private theorem glBlockSpan_le_span_loweringWords (hx : IsKHighest ρ ε l ν x)
    (hl : ∀ a b, ε a = ε b → l a = l b → a = b) :
    glBlockSpan ρ ε x ≤ Submodule.span R (Set.range (loweringWord ρ x :
      List (LoweringPair ε l) → M)) := by
  let S := Submodule.span R (Set.range (loweringWord ρ x : List (LoweringPair ε l) → M))
  have hword (w : List (LoweringPair ε l)) : loweringWord ρ x w ∈ S :=
    Submodule.subset_span ⟨w, rfl⟩
  have hxword : x ∈ S := by simpa only [loweringWord_nil] using hword []
  have hlower (p : LoweringPair ε l) :
      Set.MapsTo (ρ (single p.val.1 p.val.2 1)) (S : Set M) S := by
    apply Submodule.mapsTo_span
    rintro _ ⟨w, rfl⟩
    exact ⟨p :: w, loweringWord_cons p w⟩
  have hcompact (w : List (LoweringPair ε l)) (a b : n) (hab : ε a = ε b) :
      ρ (single a b 1) (loweringWord ρ x w) ∈ S := by
    induction w generalizing a b with
    | nil =>
      rw [loweringWord_nil]
      rcases lt_trichotomy (l a) (l b) with hlt | heq | hgt
      · exact hlower ⟨(a, b), hab, hlt⟩ hxword
      · obtain rfl := hl a b hab heq
        rw [hx.map_single_self_apply]
        exact S.smul_mem _ hxword
      · rw [hx.map_single_apply_eq_zero hab hgt]
        exact S.zero_mem
    | cons p w ih =>
      rw [loweringWord_cons]
      obtain ⟨⟨c, d⟩, hcd, hlt⟩ := p
      rw [sub_eq_iff_eq_add'.mp (ρ.map_single_mul_sub_mul_apply a b c d (loweringWord ρ x w))]
      refine S.add_mem (hlower ⟨(c, d), hcd, hlt⟩ (ih a b hab)) (S.sub_mem ?_ ?_)
      · split_ifs with hbc
        · exact ih a d (hab.trans (hbc ▸ hcd))
        · exact S.zero_mem
      · split_ifs with hda
        · exact ih c b (hcd.trans (hda ▸ hab))
        · exact S.zero_mem
  refine glBlockSpan_le hxword fun a b hab ↦ ?_
  have hle : S ≤ S.comap (ρ (single a b 1)) := Submodule.span_le.mpr (by
    rintro _ ⟨w, rfl⟩
    exact hcompact w a b hab)
  exact fun y hy ↦ hle hy

/-- The compact span of a highest vector lies in any submodule containing the vector and
preserved by the compact lowering matrix units. -/
theorem IsKHighest.glBlockSpan_le_of_lowering_stable (hx : IsKHighest ρ ε l ν x)
    (hl : ∀ a b, ε a = ε b → l a = l b → a = b) {S : Submodule R M} (hxS : x ∈ S)
    (hS : ∀ a b, ε a = ε b → l a < l b → Set.MapsTo (ρ (single a b 1)) (S : Set M) S) :
    glBlockSpan ρ ε x ≤ S := by
  refine (glBlockSpan_le_span_loweringWords hx hl).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil =>
    rw [loweringWord_nil]
    change x ∈ S
    exact hxS
  | cons p w ih => simpa only [loweringWord_cons] using hS _ _ p.property.1 p.property.2 ih

end Lowering

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {l : n → ℤ}
  {ν : n → ℂ} {x : H}

private def loweringWeight (ν : n → ℂ) (w : List (LoweringPair ε l)) : n → ℂ :=
  w.foldr (fun p μ ↦ μ + (Pi.single p.val.1 1 - Pi.single p.val.2 1)) ν

omit [Fintype n] in
@[simp]
private theorem loweringWeight_cons (p : LoweringPair ε l) (w : List (LoweringPair ε l)) :
    loweringWeight ν (p :: w) = loweringWeight ν w + (Pi.single p.val.1 1 - Pi.single p.val.2 1) :=
  rfl

private theorem norm_weight_le {y : H} {c : ℂ} {μ : n → ℂ}
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    (hc : glBlockCasimir ρ ε y = c • y) (hy : y ≠ 0)
    (hμ : ∀ i, ρ (single i i 1) y = μ i • y) (i : n) : ‖μ i‖ ≤ |c.re| + 1 := by
  have hnorm : ‖ρ (single i i 1) y‖ ^ 2 ≤ RCLike.re ⟪y, glBlockCasimir ρ ε y⟫_ℂ := by
    rw [glBlockCasimir_def, inner_glRelationCasimir hρ]
    rw [RCLike.ofReal_re]
    have hsum (a : n) : (∑ b ∈ univ.filter (fun b ↦ ε a = ε b),
        (if ε a = ε b then (1 : ℝ) else -1) * ‖ρ (single b a 1) y‖ ^ 2) =
        ∑ b ∈ univ.filter (fun b ↦ ε a = ε b), ‖ρ (single b a 1) y‖ ^ 2 :=
      sum_congr rfl fun b hb ↦ by rw [ite_eq_left (mem_filter.mp hb).2, one_mul]
    simp only [hsum]
    refine le_trans ?_ (single_le_sum (fun a _ ↦ sum_nonneg fun b _ ↦ sq_nonneg
      ‖ρ (single b a 1) y‖) (mem_univ i))
    exact single_le_sum (f := fun b ↦ ‖ρ (single b i 1) y‖ ^ 2)
      (fun b _ ↦ sq_nonneg _) (by simp)
  rw [hμ i, norm_smul, mul_pow, hc, inner_smul_right, inner_self_eq_norm_sq_to_K] at hnorm
  rw [← RCLike.ofReal_pow, RCLike.re_mul_ofReal, RCLike.re_eq_complex_re] at hnorm
  have hsq := le_of_mul_le_mul_right hnorm (pow_pos (norm_pos_iff.mpr hy) 2)
  nlinarith [norm_nonneg (μ i), le_abs_self c.re, abs_nonneg c.re]

private theorem loweringWeight_height_add_length_le {ν : n → ℂ} (w : List (LoweringPair ε l)) :
    realWeightHeight l (loweringWeight ν w) + (w.length : ℝ) ≤ realWeightHeight l ν  := by
  induction w with
  | nil => simp [loweringWeight]
  | cons p w ih =>
    have hp : l p.val.1 + 1 ≤ l p.val.2 := p.property.2
    have hp' : (l p.val.1 : ℝ) + 1 ≤ l p.val.2 := by exact_mod_cast hp
    rw [loweringWeight_cons, List.length_cons, realWeightHeight_add_root,
      Nat.cast_add, Nat.cast_one]
    linarith

/-- With compact adjointness and a block-injective integer order, the compact cyclic span of a
highest vector is finite-dimensional. The weight can have arbitrary complex coordinates. -/
theorem IsKHighest.finite_glBlockSpan (hx : IsKHighest ρ ε l ν x)
    (hl : ∀ a b, ε a = ε b → l a = l b → a = b)
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) :
    Module.Finite ℂ (glBlockSpan ρ ε x) := by
  -- Lowering words span the cyclic module. Their weights bound the lengths of nonzero words.
  let c := glBlockCasimirEigenvalue l ε ν
  have hweight (w : List (LoweringPair ε l)) :
      ∀ i, ρ (single i i 1) (loweringWord ρ x w) = loweringWeight ν w i • loweringWord ρ x w := by
    induction w with
    | nil =>
      simpa only [loweringWord_nil, loweringWeight, List.foldr_nil] using hx.map_single_self_apply
    | cons p w ih =>
      simpa only [loweringWord_cons, loweringWeight_cons] using
        map_single_self_map_single_eq_smul ρ ih p.val.1 p.val.2
  let B := ∑ i, |(l i : ℝ)| * (|c.re| + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (realWeightHeight l ν + B)
  let S : Set H := loweringWord ρ x '' {w : List (LoweringPair ε l) | w.length ≤ N}
  have hS : S.Finite := (List.finite_length_le _ N).image _
  have hbound (w : List (LoweringPair ε l)) (hw : loweringWord ρ x w ≠ 0) :
      w.length ≤ N := by
    have hc := glBlockCasimir_apply_eq_smul_of_mem_glBlockSpan (hx.glBlockCasimir_apply hl)
      (loweringWord_mem w)
    have hcoord (i : n) : ‖loweringWeight ν w i‖ ≤ |c.re| + 1 :=
      norm_weight_le hρ hc hw (hweight w) i
    have hlow : -B ≤ realWeightHeight l (loweringWeight ν w) := by
      rw [show -B = ∑ i, -(|(l i : ℝ)| * (|c.re| + 1)) by simp [B, sum_neg_distrib],
        realWeightHeight_def]
      refine sum_le_sum fun i _ ↦ (neg_abs_le _).trans' ?_
      rw [abs_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans (hcoord i)) (abs_nonneg _)
    have hlen : (w.length : ℝ) ≤ N := by
      linarith [loweringWeight_height_add_length_le (ν := ν) w]
    exact_mod_cast hlen
  have hle : glBlockSpan ρ ε x ≤ Submodule.span ℂ S :=
    (glBlockSpan_le_span_loweringWords hx hl).trans (Submodule.span_le.mpr (by
      rintro _ ⟨w, rfl⟩
      by_cases hw : loweringWord ρ x w = 0
      · rw [hw]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨w, hbound w hw, rfl⟩))
  have hge : Submodule.span ℂ S ≤ glBlockSpan ρ ε x := Submodule.span_le.mpr (by
    rintro _ ⟨w, _, rfl⟩
    exact loweringWord_mem w)
  rw [le_antisymm hle hge]
  exact Module.Finite.span_of_finite ℂ hS

/-- Every fixed step of the filtration generated by a compact highest vector is finite-dimensional
under the compact adjoint identities. -/
theorem IsKHighest.finite_glBlockFiltration (hx : IsKHighest ρ ε l ν x)
    (hl : ∀ a b, ε a = ε b → l a = l b → a = b)
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) (s : ℕ) :
    Module.Finite ℂ (glBlockFiltration ρ ε x s) :=
  Module.Finite.of_fg (fg_glBlockFiltration_of_fg_span
    (Module.Finite.iff_fg.mp (hx.finite_glBlockSpan hl hρ)) s)

end Complex

end TauCeti
