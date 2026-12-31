/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import TauCeti.GroupTheory.GeneratingVector.Signature
import TauCeti.GroupTheory.GroupAction.Orbit.CycleType

/-!
# Integrality of the genus of a generating vector

This file proves `GenVector.exists_genus_eq`: for a finite group `G`, a hyperbolic signature `σ`,
and a generating vector `v : GenVector G σ`, the rational genus

`σ.genusOfOrder (Nat.card G) = 1 + |G| * μ(σ) / 2`

is a natural number at least `2`.  It supplies the integer genus `g` that the numerical dimension
and bound results about actions of `G` take as a hypothesis.

The proof is purely combinatorial.  Writing `n = |G|` and `m_j = σ.m j`, Riemann–Hurwitz gives

`n μ(σ) = 2 n (h - 1) + Σ_j (n - n / m_j)`.

The parity of `Σ_j (n - n / m_j)` is read off from the sign of the left-regular permutation action
of `G` on itself: by `MulAction.sign_toPerm_self`, the sign of left multiplication by an entry of
order `m_j` is `(-1)^(n + n / m_j)`, and the product relation of a generating vector makes the
product of these signs `1`.  Hence the sum is even and `n μ(σ)` is an even integer, so
`1 + n μ(σ) / 2` is an integer; hyperbolicity makes `n μ(σ) > 0`, so it is a natural number
`g ≥ 2`.

No Riemann existence theorem, surface-kernel torsion-freeness, or geometry is used here.
-/

public section

open TauCeti
open scoped commutatorElement

namespace TauCeti

namespace GenVector

variable {G : Type*} [Group G]

/-- The rational genus formula in the form used for integrality:
`n μ = 2 n (h - 1) + Σ_j (n - n / m_j)`. -/
private theorem nat_mu_eq (v : GenVector G σ) :
    (Nat.card G : ℚ) * σ.mu =
      2 * (Nat.card G : ℚ) * ((σ.h : ℚ) - 1) +
        ∑ j : Fin σ.r, ((Nat.card G : ℚ) - (Nat.card G / σ.m j : ℕ)) := by
  rw [Signature.mu_def]
  have hsum : (Nat.card G : ℚ) * (∑ j : Fin σ.r, (1 - (σ.m j : ℚ)⁻¹)) =
      ∑ j : Fin σ.r, ((Nat.card G : ℚ) - (Nat.card G / σ.m j : ℕ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hdiv := v.m_dvd_natCard j
    have hcast : (↑(Nat.card G / σ.m j) : ℚ) = (Nat.card G : ℚ) / (σ.m j : ℚ) :=
      Nat.cast_div_charZero hdiv
    rw [hcast]
    have hm : (σ.m j : ℚ) ≠ 0 := by
      exact_mod_cast (show σ.m j ≠ 0 by have := σ.two_le j; omega)
    field_simp [hm]
  calc
    (Nat.card G : ℚ) * (2 * (σ.h : ℚ) - 2 + ∑ j : Fin σ.r, (1 - (σ.m j : ℚ)⁻¹)) =
        (Nat.card G : ℚ) * (2 * (σ.h : ℚ) - 2) +
          (Nat.card G : ℚ) * ∑ j : Fin σ.r, (1 - (σ.m j : ℚ)⁻¹) := by ring
    _ = 2 * (Nat.card G : ℚ) * ((σ.h : ℚ) - 1) +
        ∑ j : Fin σ.r, ((Nat.card G : ℚ) - (Nat.card G / σ.m j : ℕ)) := by
      rw [hsum]
      ring

/-- The parity relation coming from the sign of the regular action: the sum
`∑ j, (|G| - |G| / m_j)` over the branch entries is even. In particular, when `|G|` is even,
the number of entries whose order contains the full 2-part of `|G|` is even. -/
private theorem even_sum_minus (v : GenVector G σ) :
    Even (∑ j : Fin σ.r, (Nat.card G - Nat.card G / σ.m j)) := by
  classical
  rcases Nat.eq_zero_or_pos (Nat.card G) with hzero | hpos
  · simp [hzero]
  have : Finite G := Nat.finite_of_card_ne_zero hpos.ne'
  have : Fintype G := Fintype.ofFinite G
  let φ : G →* ℤˣ :=
    (Equiv.Perm.sign : Equiv.Perm G →* ℤˣ).comp (MulAction.toPermHom G G)
  have hsign : ∀ j : Fin σ.r,
      φ (v.c j) = (-1 : ℤˣ) ^ (Nat.card G + Nat.card G / σ.m j) := by
    intro j
    rw [MonoidHom.comp_apply, MulAction.toPermHom_apply, MulAction.sign_toPerm_self,
      v.orderOf_c j, Nat.card_eq_fintype_card]
  have hcomm : ∀ a b : G, φ ⁅a, b⁆ = 1 := by
    intro a b
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  have hrelφ : φ ((List.ofFn fun i => ⁅v.a i, v.b i⁆).prod * (List.ofFn v.c).prod) = 1 := by
    rw [v.rel, map_one]
  rw [map_mul, map_list_prod, map_list_prod] at hrelφ
  have hcommprod : (List.map φ (List.ofFn fun i => ⁅v.a i, v.b i⁆)).prod = 1 := by
    rw [List.map_ofFn, List.prod_ofFn]
    simp [hcomm]
  have hcprod : (List.map φ (List.ofFn v.c)).prod = ∏ j : Fin σ.r, φ (v.c j) := by
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rw [hcommprod, one_mul, hcprod] at hrelφ
  have hprod : (∏ j : Fin σ.r, (-1 : ℤˣ) ^ (Nat.card G + Nat.card G / σ.m j)) = 1 := by
    simpa only [hsign] using hrelφ
  rw [Finset.prod_pow_eq_pow_sum] at hprod
  have hplus : Even (∑ j : Fin σ.r, (Nat.card G + Nat.card G / σ.m j)) :=
    (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).mp hprod
  obtain ⟨k, hk⟩ := hplus
  have hsumdiff : (∑ j : Fin σ.r, (Nat.card G - Nat.card G / σ.m j)) +
      2 * (∑ j : Fin σ.r, Nat.card G / σ.m j) =
      ∑ j : Fin σ.r, (Nat.card G + Nat.card G / σ.m j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hle : Nat.card G / σ.m j ≤ Nat.card G := Nat.div_le_self _ _
    omega
  refine ⟨k - ∑ j : Fin σ.r, Nat.card G / σ.m j, ?_⟩
  omega

/-- **Integrality of the genus of a generating vector.**  For a finite group `G`, a hyperbolic
signature `σ` and a generating vector `v : GenVector G σ`, the rational genus
`genusOfOrder σ |G|` is a natural number at least `2`. -/
theorem exists_genus_eq {G : Type*} [Group G] [Finite G] {σ : Signature}
    (v : GenVector G σ) (hσ : σ.IsHyperbolic) :
    ∃ g : ℕ, 2 ≤ g ∧ (g : ℚ) = σ.genusOfOrder (Nat.card G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨S, hS⟩ := even_sum_minus v
  have hnpos : 0 < Nat.card G := Nat.card_pos
  let gZ : ℤ := (Nat.card G : ℤ) * ((σ.h : ℤ) - 1) + (S : ℤ) + 1
  have hnat : (Nat.card G : ℚ) * σ.mu =
      2 * ((Nat.card G : ℚ) * ((σ.h : ℚ) - 1) + (S : ℚ)) := by
    have h := nat_mu_eq v
    have hSq : (∑ j : Fin σ.r, ((Nat.card G : ℚ) - (Nat.card G / σ.m j : ℕ))) =
        (S : ℚ) + (S : ℚ) := by
      have hcast := congrArg (fun x : ℕ => (x : ℚ)) hS
      rw [Nat.cast_sum] at hcast
      push_cast at hcast
      calc
        (∑ j : Fin σ.r, ((Nat.card G : ℚ) - (Nat.card G / σ.m j : ℕ))) =
            ∑ j : Fin σ.r, ((Nat.card G - Nat.card G / σ.m j : ℕ) : ℚ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.cast_sub (Nat.div_le_self _ _)]
        _ = (S : ℚ) + (S : ℚ) := hcast
    rw [hSq] at h
    linarith
  have hgZ : (gZ : ℚ) = σ.genusOfOrder (Nat.card G) := by
    rw [Signature.genusOfOrder_def]
    have hgZq : (gZ : ℚ) = (Nat.card G : ℚ) * ((σ.h : ℚ) - 1) + (S : ℚ) + 1 := by
      simp [gZ]
    rw [hgZq, hnat]
    ring
  have hgt : (1 : ℚ) < (gZ : ℚ) := by
    rw [hgZ]
    exact (Signature.one_lt_genusOfOrder_iff σ hnpos).mpr hσ
  have hgZ2 : 2 ≤ gZ := by
    have : (1 : ℤ) < gZ := by exact_mod_cast hgt
    omega
  refine ⟨gZ.toNat, ?_, ?_⟩
  · have hcast : (gZ.toNat : ℤ) = gZ := Int.toNat_of_nonneg (by omega)
    omega
  · have hcast : (gZ.toNat : ℚ) = (gZ : ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ gZ))
    rw [hcast, hgZ]

end GenVector

end TauCeti
