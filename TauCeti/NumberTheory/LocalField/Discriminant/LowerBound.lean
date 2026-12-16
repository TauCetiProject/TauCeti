/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Discriminant.Integral
import TauCeti.Algebra.Order.BigOperators.Sum.Geometric
import Mathlib.Tactic.Ring

/-!
# Discriminant bounds from upper ramification

For a subextension `L/K` of a Galois extension `M/K`, sample the upper ramification
groups of `M/K` acting on the embeddings of `L` into `M`. A right-endpoint sum in
`TauCeti.discriminantExponent_eq_integral` gives a lower bound for the discriminant
exponent of `L/K`, including the inertia term on `(-1, 0]`. When `M = L`, the orbit
counts are simply subgroup indices.

In a tower with upper groups of geometrically increasing size as the index decreases,
the sum of the subgroup indices at positive sample points is at most the degree. This
lower bound on the discriminant per degree compensates for division by the degree
when estimating normalized traces.
-/

public section

open ValuativeRel IsLocalRing MeasureTheory Module TauCeti.LocalFieldsRamification

namespace TauCeti

attribute [local instance] finite_of_valuativeExtension

section Subextension

variable (K L M : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra K L] [ValuativeExtension K L]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M] [ValuativeExtension K M]
    [IsGalois K M]

/-- On `(-1, 0]` the orbit count is the inertia degree. Keeping this contribution
accounts for rounding in the normalized trace bound. -/
private theorem inertia_add_integral_le_discriminantExponent {b : ℝ} (hb : 0 ≤ b) :
    letI := Algebra.isSeparable_tower_bot_of_isSeparable K L M
    (finrank K L : ℝ) - inertiaDegree K L +
      (∫ u in (0 : ℝ)..b, (finrank K L : ℝ) -
        embeddingOrbitCount K L M ⟨max u (-1), le_max_right u (-1)⟩) ≤
          discriminantExponent K L := by
  have := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  let f (u : ℝ) := (finrank K L : ℝ) -
    embeddingOrbitCount K L M ⟨max u (-1), le_max_right u (-1)⟩
  have hi (a c : ℝ) : IntervalIntegrable f volume a c :=
    intervalIntegrable_finrank_sub_embeddingOrbitCount K L M _ _
  have hzero : (finrank K L : ℝ) - inertiaDegree K L ≤ ∫ u in (-1 : ℝ)..0, f u := by
    calc
      _ = ∫ _ in (-1 : ℝ)..0, (finrank K L : ℝ) - inertiaDegree K L := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        simp
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on (neg_nonpos.mpr zero_le_one)
          intervalIntegrable_const (hi _ _)
        intro u hu
        apply sub_le_sub_left
        apply Nat.cast_le.mpr
        rw [← embeddingOrbitCount_zero K L M]
        exact embeddingOrbitCount_mono K L M
          (Subtype.mk_le_mk.mpr (max_le hu.2 (neg_nonpos.mpr zero_le_one)))
  refine (add_le_add hzero (le_refl (∫ u in (0 : ℝ)..b, f u))).trans ?_
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    discriminantExponent_eq_integral K L M,
    intervalIntegral.integral_of_le ((neg_nonpos.mpr zero_le_one).trans hb)]
  apply setIntegral_mono_set (integrableOn_finrank_sub_embeddingOrbitCount_Ioi K L M)
  · exact Filter.Eventually.of_forall fun _ ↦
      sub_nonneg.mpr (Nat.cast_le.mpr (embeddingOrbitCount_le_finrank K L M _))
  · exact Filter.Eventually.of_forall fun _ hu ↦ hu.1

/-- A lower sum for the discriminant exponent of `L/K`, using orbit counts at the right
endpoints `e, 2e, …, me` in the upper numbering of a Galois overfield `M/K`. -/
theorem mul_finrank_le_discriminantExponent_add_sum_embeddingOrbitCount (e m : ℕ) :
    letI := Algebra.isSeparable_tower_bot_of_isSeparable K L M
    (e * m + 1) * finrank K L ≤ discriminantExponent K L + inertiaDegree K L +
      e * ∑ j ∈ Finset.range m,
        embeddingOrbitCount K L M ⟨↑(e * (j + 1)), Nat.cast_mem_ramificationIndexDomain _⟩ := by
  have := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  let D := finrank K L
  let f (u : ℝ) := (D : ℝ) -
    embeddingOrbitCount K L M ⟨max u (-1), le_max_right u (-1)⟩
  let t (j : ℕ) : ℝ := ↑(e * j)
  let a (j : ℕ) := embeddingOrbitCount K L M
    ⟨↑(e * (j + 1)), Nat.cast_mem_ramificationIndexDomain _⟩
  have ht (j : ℕ) : 0 ≤ t j := Nat.cast_nonneg _
  have hi (j : ℕ) : IntervalIntegrable f volume (t j) (t (j + 1)) :=
    intervalIntegrable_finrank_sub_embeddingOrbitCount K L M _ _
  have hseg (j : ℕ) : (e : ℝ) * ((D : ℝ) - a j) ≤
      ∫ u in t j..t (j + 1), f u := by
    have hle : t j ≤ t (j + 1) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.le_succ j))
    calc
      _ = ∫ _ in t j..t (j + 1), ((D : ℝ) - a j) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        simp only [t, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hle intervalIntegrable_const (hi j)
        intro u hu
        apply sub_le_sub_left
        apply Nat.cast_le.mpr
        exact embeddingOrbitCount_mono K L M (Subtype.mk_le_mk.mpr
          (max_le hu.2 ((neg_nonpos.mpr zero_le_one).trans (ht _))))
  have hsum := Finset.sum_le_sum (s := Finset.range m) (fun j _ ↦ hseg j)
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ ↦ hi j)] at hsum
  rw [show t 0 = 0 by simp [t], ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc] at hsum
  have hh := (add_le_add (le_refl ((D : ℝ) - inertiaDegree K L)) hsum).trans
    (inertia_add_integral_le_discriminantExponent K L M (ht m))
  rw [sub_add_sub_comm, sub_le_iff_le_add, ← add_assoc] at hh
  rw [add_mul, one_mul, add_comm _ (finrank K L)]
  exact_mod_cast hh

end Subextension

/-- If the upper ramification group at `e * j` has size at least `p ^ (N - j)` for
`0 < j < N`, the discriminant per degree is at least `e * N - 2 * e` plus `1 - 1/r`,
where `r` is the ramification index. No commutativity or primality of `p` is required. -/
theorem mul_finrank_le_discriminantExponent_add_of_card_upperRamificationGroup
    (K E : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra K E] [ValuativeExtension K E]
    [IsGalois K E] {p e N : ℕ} (hp : 2 ≤ p)
    (h : ∀ j, 0 < j → j < N → p ^ (N - j) ≤ Nat.card (upperRamificationGroup K E
      ⟨↑(e * j), Nat.cast_mem_ramificationIndexDomain _⟩)) :
    (e * N + 1) * finrank K E ≤ discriminantExponent K E + inertiaDegree K E +
      (2 * e) * finrank K E := by
  cases N with
  | zero =>
    have hzero := mul_finrank_le_discriminantExponent_add_sum_embeddingOrbitCount K E E e 0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at hzero
    exact hzero.trans (Nat.le_add_right _ _)
  | succ m =>
    let a (j : ℕ) := embeddingOrbitCount K E E
      ⟨↑(e * (j + 1)), Nat.cast_mem_ramificationIndexDomain _⟩
    have ha (j : ℕ) (hj : j < m) : p ^ (m - j) * a j ≤ finrank K E := by
      let G := upperRamificationGroup K E
        ⟨↑(e * (j + 1)), Nat.cast_mem_ramificationIndexDomain _⟩
      have hG : p ^ (m - j) ≤ Nat.card G := by
        simpa only [Nat.succ_sub_succ_eq_sub] using
          h (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
      unfold a
      rw [embeddingOrbitCount_self_right, mul_comm]
      exact (Nat.mul_le_mul_left _ hG).trans_eq
        (G.index_mul_card.trans (IsGalois.card_aut_eq_finrank K E))
    have hb := sum_range_le_of_pow_mul_le hp a ha
    have hs := (mul_finrank_le_discriminantExponent_add_sum_embeddingOrbitCount K E E e m).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left e hb) _)
    calc
      _ = (e * m + 1) * finrank K E + e * finrank K E := by ring
      _ ≤ discriminantExponent K E + inertiaDegree K E + e * finrank K E +
          e * finrank K E :=
        Nat.add_le_add_right hs _
      _ = _ := by ring

end TauCeti
