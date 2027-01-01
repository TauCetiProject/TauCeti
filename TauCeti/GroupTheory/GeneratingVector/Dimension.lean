/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import TauCeti.GroupTheory.GeneratingVector.Signature

/-!
# The numerical dimension of a family of generating vectors

This file establishes the numerical part of §4.2 of the GroupActionsOnRiemannSurfaces roadmap.
For a hyperbolic signature `σ = (h; m₁, …, m_r)` the dimension of the family of generating vectors
with signature `σ` is `dim σ = 3h - 3 + r`.  We prove:

* `Signature.dim_nonneg`: `0 ≤ dim σ` for hyperbolic `σ`;
* `Signature.dim_eq_zero_iff`: `dim σ = 0` exactly for the rigid triangle signatures `h = 0, r = 3`;
* `GenVector.dim_le_two_mul_genus_sub_one`, `GenVector.dim_le_three_mul_genus_sub_three`: for a
  finite group `G` with `2 ≤ |G|` acting with integer genus `g ≥ 2`, `dim ≤ 2g - 1 - h ≤ 3g - 3`;
* `GenVector.dim_eq_three_mul_genus_sub_three_iff`: equality `dim = 3g - 3` for `|G| ≥ 2` occurs
  exactly when `|G| = 2`, `g = 2`, `h = 0` and `r = 6` (the numerical signature of the
  hyperelliptic involution);
* `GenVector.dim_of_subsingleton`: for the trivial group, `r = 0`, `h = g` and `dim = 3g - 3`.

The geometric statements of §4.2 (the Teichmüller space of the marked cone orbifold and its
biholomorphism onto the fixed locus), the topological invariance of §4.1, and the integrality of the
genus (§2.5) are not part of this file; the integer genus `g` is a hypothesis below.
-/

public section

open TauCeti

namespace TauCeti

namespace Signature

/-- The dimension `3h - 3 + r` of the family of generating vectors with signature `σ`. -/
@[expose] def dim (σ : Signature) : ℤ := 3 * (σ.h : ℤ) - 3 + (σ.r : ℤ)

/-- The dimension of σ is definitionally 3h - 3 + r. -/
theorem dim_def (σ : Signature) : σ.dim = 3 * (σ.h : ℤ) - 3 + (σ.r : ℤ) := rfl

/-- The dimension of a hyperbolic signature is nonnegative. -/
theorem dim_nonneg {σ : Signature} (hσ : σ.IsHyperbolic) : 0 ≤ σ.dim := by
  unfold dim
  by_cases h0 : σ.h = 0
  · have hr : 3 ≤ σ.r := by
      by_contra h
      exact (not_isHyperbolic_of_r_le_two h0 (by omega)) hσ
    omega
  · by_cases h1 : σ.h = 1
    · have hr : 0 < σ.r := (isHyperbolic_iff_r_pos h1).mp hσ
      omega
    · have h2 : 2 ≤ σ.h := by omega
      omega

/-- Hyperbolic signatures of dimension zero are exactly the rigid triangle signatures. -/
theorem dim_eq_zero_iff {σ : Signature} (hσ : σ.IsHyperbolic) :
    σ.dim = 0 ↔ σ.h = 0 ∧ σ.r = 3 := by
  constructor
  · intro hd
    by_cases h0 : σ.h = 0
    · have hr : σ.r = 3 := by
        unfold dim at hd
        omega
      exact ⟨h0, hr⟩
    · by_cases h1 : σ.h = 1
      · have hr : 0 < σ.r := (isHyperbolic_iff_r_pos h1).mp hσ
        unfold dim at hd
        omega
      · have h2 : 2 ≤ σ.h := by omega
        unfold dim at hd
        omega
  · rintro ⟨h0, hr⟩
    unfold dim
    omega

end Signature

namespace GenVector

/-- The dimension of the family of deformations of a generating vector `v`, namely
`3h - 3 + r` for the signature of `v`. -/
@[expose] def dim {G : Type*} [Group G] {σ : Signature} (_v : GenVector G σ) : ℤ := σ.dim

/-- The dimension of a generating vector is the dimension of its signature. -/
theorem dim_def {G : Type*} [Group G] {σ : Signature} (v : GenVector G σ) :
    v.dim = 3 * (σ.h : ℤ) - 3 + (σ.r : ℤ) := rfl

private theorem dim_cast {G : Type*} [Group G] {σ : Signature} (v : GenVector G σ) :
    (v.dim : ℚ) = 3 * (σ.h : ℚ) - 3 + (σ.r : ℚ) := by
  rw [dim_def]
  push_cast
  ring

/-- **Upper bound `dim ≤ 2g - 1 - h`.**  For a finite group `G` of order `n ≥ 2` with a generating
vector `v` of hyperbolic signature `σ` and integer genus `g`, `dim v ≤ 2g - 1 - h`. -/
theorem dim_le_two_mul_genus_sub_one {G : Type*} [Group G] [Finite G] {σ : Signature}
    (v : GenVector G σ) (hσ : σ.IsHyperbolic) {g : ℕ}
    (hg : σ.genusOfOrder (Nat.card G) = g) (hn : 2 ≤ Nat.card G) :
    (v.dim : ℚ) ≤ 2 * (g : ℚ) - 1 - (σ.h : ℚ) := by
  have hnpos : 0 < Nat.card G := by omega
  have hnq : (0 : ℚ) < Nat.card G := by exact_mod_cast hnpos
  have hn2 : (2 : ℚ) ≤ Nat.card G := by exact_mod_cast hn
  have hmu_pos : 0 < σ.mu := (Signature.isHyperbolic_iff σ).mp hσ
  have hle := σ.le_mu
  have hgen := σ.two_mul_genusOfOrder_sub_two (Nat.card G)
  rw [hg] at hgen
  rw [dim_cast]
  -- It remains to show `4h - 4 + r ≤ 2g - 2 = n μ`.
  have hmain : (4 : ℚ) * (σ.h : ℚ) - 4 + (σ.r : ℚ) ≤ (Nat.card G : ℚ) * σ.mu := by
    rcases Nat.eq_zero_or_pos σ.h with h0 | h0
    · have hr3 : 3 ≤ σ.r := by
        by_contra h
        exact (Signature.not_isHyperbolic_of_r_le_two h0 (by omega)) hσ
      by_cases hr : σ.r = 3
      · -- Here the right side is `-1`, and `n μ > 0`.
        have hpos : 0 < (Nat.card G : ℚ) * σ.mu := mul_pos hnq hmu_pos
        have hh : (σ.h : ℚ) = 0 := by rw [h0]; norm_num
        rw [hh, hr]
        norm_num
        linarith
      · have hr4 : 4 ≤ σ.r := by omega
        have hnn : (2 : ℚ) ≤ Nat.card G := hn2
        have hhr : (4 : ℚ) ≤ (σ.r : ℚ) := by exact_mod_cast hr4
        nlinarith [hle, hnn, hhr]
    · by_cases hh1 : σ.h = 1
      · have hhr : (1 : ℚ) ≤ (σ.r : ℚ) := by
          have := (Signature.isHyperbolic_iff_r_pos hh1).mp hσ
          exact_mod_cast this
        nlinarith [hle, hn2, hhr]
      · have hh2 : 2 ≤ σ.h := by omega
        have hhq : (2 : ℚ) ≤ (σ.h : ℚ) := by exact_mod_cast hh2
        nlinarith [hle, hn2, hhq]
  linarith [hgen, hmain]

/-- **Upper bound `dim ≤ 3g - 3`.**  For a finite group `G` of order `n ≥ 2` with a generating
vector of hyperbolic signature and integer genus `g ≥ 2`, `dim v ≤ 3g - 3`. -/
theorem dim_le_three_mul_genus_sub_three {G : Type*} [Group G] [Finite G] {σ : Signature}
    (v : GenVector G σ) (hσ : σ.IsHyperbolic) {g : ℕ}
    (hg : σ.genusOfOrder (Nat.card G) = g) (hn : 2 ≤ Nat.card G) (hg2 : 2 ≤ g) :
    (v.dim : ℚ) ≤ 3 * (g : ℚ) - 3 := by
  have h1 := dim_le_two_mul_genus_sub_one v hσ hg hn
  have hgq : (2 : ℚ) ≤ g := by exact_mod_cast hg2
  have hhq : (0 : ℚ) ≤ (σ.h : ℚ) := by positivity
  have h2 : 2 * (g : ℚ) - 1 - (σ.h : ℚ) ≤ 3 * (g : ℚ) - 3 := by nlinarith [hhq, hgq]
  linarith [h1, h2]

/-- **Equality in the dimension bound.**  For a finite group `G` of order `n ≥ 2`, an integer genus
`g ≥ 2`, and a generating vector `v` with `genusOfOrder σ |G| = g`, one has `dim v = 3g - 3`
exactly when `|G| = 2`, `g = 2`, `h = 0` and `r = 6`. -/
theorem dim_eq_three_mul_genus_sub_three_iff {G : Type*} [Group G] [Finite G] {σ : Signature}
    (v : GenVector G σ) (hσ : σ.IsHyperbolic) {g : ℕ}
    (hg : σ.genusOfOrder (Nat.card G) = g) (hn : 2 ≤ Nat.card G) (hg2 : 2 ≤ g) :
    (v.dim : ℚ) = 3 * (g : ℚ) - 3 ↔
      Nat.card G = 2 ∧ g = 2 ∧ σ.h = 0 ∧ σ.r = 6 := by
  constructor
  · intro heq
    have h1 := dim_le_two_mul_genus_sub_one v hσ hg hn
    rw [heq] at h1
    have hh0 : σ.h = 0 := by
      by_contra hh
      have hhpos : (1 : ℚ) ≤ (σ.h : ℚ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hh)
      have hgq : (2 : ℚ) ≤ g := by exact_mod_cast hg2
      nlinarith
    have hg_eq : g = 2 := by
      have hhq : (σ.h : ℚ) = 0 := by rw [hh0]; norm_num
      rw [hhq] at h1
      have hle2 : (g : ℚ) ≤ 2 := by linarith
      have hle2n : g ≤ 2 := by exact_mod_cast hle2
      omega
    have hr6 : σ.r = 6 := by
      have hdim := dim_cast v
      rw [hdim, hh0, hg_eq] at heq
      norm_num at heq
      have : (σ.r : ℚ) = 6 := by linarith
      exact_mod_cast this
    have hn_eq : Nat.card G = 2 := by
      have hle := σ.le_mu
      have hgen := σ.two_mul_genusOfOrder_sub_two (Nat.card G)
      rw [hg, hg_eq] at hgen
      norm_num at hgen
      have hmu1 : (1 : ℚ) ≤ σ.mu := by
        -- `μ ≥ 2h - 2 + r/2 = -2 + 3 = 1`.
        have h := hle
        rw [hh0, hr6] at h
        norm_num at h
        exact h
      have hnm : (Nat.card G : ℚ) ≤ (Nat.card G : ℚ) * σ.mu := by
        simpa using mul_le_mul_of_nonneg_left hmu1 (by positivity : (0 : ℚ) ≤ Nat.card G)
      have hnle : (Nat.card G : ℚ) ≤ 2 := by linarith
      have hnle_n : Nat.card G ≤ 2 := by exact_mod_cast hnle
      omega
    exact ⟨hn_eq, hg_eq, hh0, hr6⟩
  · rintro ⟨_, hg_eq, hh0, hr6⟩
    rw [dim_cast, hh0, hg_eq, hr6]
    norm_num

/-- **The trivial group.**  For `G = 1`, a generating vector has `r = 0`, quotient genus `h = g`,
and dimension `3g - 3`. -/
theorem dim_of_subsingleton {G : Type*} [Group G] [Subsingleton G] {σ : Signature}
    (v : GenVector G σ) {g : ℕ} (hg : σ.genusOfOrder (Nat.card G) = g) :
    v.dim = 3 * (g : ℤ) - 3 := by
  have hcard : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  have hr0 : σ.r = 0 := by
    by_contra hr
    have hpos : 0 < σ.r := Nat.pos_of_ne_zero hr
    let j : Fin σ.r := ⟨0, hpos⟩
    have hdvd : σ.m j ∣ Nat.card G := v.m_dvd_natCard j
    rw [hcard] at hdvd
    have hle1 : σ.m j ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    have h2 : 2 ≤ σ.m j := σ.two_le j
    omega
  have hmu : σ.mu = 2 * (σ.h : ℚ) - 2 := by
    simp [Signature.mu_def, hr0]
  have hgq : (g : ℚ) = (σ.h : ℚ) := by
    rw [← hg, Signature.genusOfOrder_def, hmu, hcard]
    norm_num
    ring
  have hgn : g = σ.h := by exact_mod_cast hgq
  rw [dim_def, hr0, hgn]
  ring

end GenVector

end TauCeti
