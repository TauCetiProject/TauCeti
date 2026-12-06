/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.LinearSubstitution
import Mathlib.Data.Matrix.Block
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Coupling divisibility under charged direction substitutions

For a substitution that keeps places and rows separate, the caller checks divisibility of
pairings for which both charges are zero. When `π` divides `p`, positive charges on either
direction supply divisibility automatically. The coefficient norm bound from divisibility in
the closed unit ball feeds the normal-form substitution estimate for theta jets.

The matrix and pairing reduction adapt `New.directionSubst`,
`New.dvd_subst_coupling_directionSubst` and `New.dvd_subst_coupling_directionSubst_of_charges`
in `grh/src/New/Derivatives/Divisibility/Count.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

namespace TauCeti

variable {Φ ρ κ ι R : Type*} [DecidableEq Φ] [DecidableEq ρ] [Semiring R]

/-- The rectangular substitution matrix for a family of directions `b`. The form at place `τ`,
row `r` and original coordinate `a` uses only variables in the same place and row. Its coefficient
at direction `i` is `p ^ (w τ r i)` times the `a`-coordinate of that direction. -/
def chargedDirectionMatrix (p : ℕ) (w : Φ → ρ → ι → ℕ) (b : Φ → ι → κ → R) :
    Matrix (Φ × (ρ × κ)) (Φ × (ρ × ι)) R :=
  (Matrix.blockDiagonal (fun tr : Φ × ρ ↦
    Matrix.of fun (a : κ) (i : ι) ↦ (p : R) ^ w tr.1 tr.2 i * b tr.1 i a)).submatrix
      (fun x ↦ (x.2.2, (x.1, x.2.1))) (fun y ↦ (y.2.2, (y.1, y.2.1)))

/-- The entry of the charged direction substitution vanishes off its place and row. -/
@[simp] theorem chargedDirectionMatrix_apply (p : ℕ) (w : Φ → ρ → ι → ℕ)
    (b : Φ → ι → κ → R) (x : Φ × (ρ × κ)) (y : Φ × (ρ × ι)) :
    chargedDirectionMatrix p w b x y = if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      (p : R) ^ w x.1 x.2.1 y.2.2 * b x.1 y.2.2 x.2.2 else 0 := by
  simp only [chargedDirectionMatrix, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    Prod.mk.injEq, Matrix.of_apply]

/-- Changing coefficient rings maps the direction entries and preserves the charges. -/
@[simp] theorem chargedDirectionMatrix_map {S : Type*} [Semiring S] (f : R →+* S)
    (p : ℕ) (w : Φ → ρ → ι → ℕ) (b : Φ → ι → κ → R) :
    (chargedDirectionMatrix p w b).map f =
      chargedDirectionMatrix p w (fun τ i a ↦ f (b τ i a)) := by
  rw [chargedDirectionMatrix, chargedDirectionMatrix, ← Matrix.submatrix_map,
    Matrix.blockDiagonal_map _ f (map_zero f)]
  congr 2
  funext tr
  ext a i
  simp only [Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]

/-- A row of the charged matrix is a linear form in only the directions of its place and row. -/
theorem chargedDirectionMatrix_toMvPolynomial {R : Type*} [CommSemiring R]
    [Fintype Φ] [Fintype ρ] [Fintype ι] (p : ℕ) (w : Φ → ρ → ι → ℕ)
    (b : Φ → ι → κ → R) (τ : Φ) (r : ρ) (a : κ) :
    (chargedDirectionMatrix p w b).toMvPolynomial (τ, r, a) =
      ∑ i, ((p : R) ^ w τ r i * b τ i a) • MvPolynomial.X (τ, r, i) := by
  rw [Matrix.toMvPolynomial_eq_sum_smul_X]
  simp only [Fintype.sum_prod_type, chargedDirectionMatrix_apply, ite_and, ite_smul, zero_smul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A row of the transpose is the original-coordinate direction form scaled by its charge. -/
theorem chargedDirectionMatrix_transpose_toMvPolynomial {R : Type*} [CommSemiring R]
    [Fintype Φ] [Fintype ρ] [Fintype κ] (p : ℕ) (w : Φ → ρ → ι → ℕ)
    (b : Φ → ι → κ → R) (τ : Φ) (r : ρ) (i : ι) :
    (chargedDirectionMatrix p w b).transpose.toMvPolynomial (τ, r, i) =
      (p : R) ^ w τ r i • ∑ a, b τ i a • MvPolynomial.X (τ, r, a) := by
  rw [Matrix.toMvPolynomial_eq_sum_smul_X, Finset.smul_sum]
  simp only [Fintype.sum_prod_type, Matrix.transpose_apply, chargedDirectionMatrix_apply,
    ite_and, ite_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_smul]

end TauCeti

namespace MvPowerSeries

open TauCeti

/-- Contracting two charged columns with a partner rule gives zero outside paired blocks,
and the product of their charge factors times the direction pairing inside paired blocks. -/
private theorem chargedDirectionMatrix_pairing {Φ ρ κ ι R : Type*}
    [Fintype Φ] [Fintype ρ] [Fintype κ] [DecidableEq Φ] [DecidableEq ρ] [CommSemiring R]
    (p n : ℕ) (hn : n ≠ 0) (pr : Φ → Φ) (w : Φ → ρ → ι → ℕ) (b : Φ → ι → κ → R)
    (τ σ : Φ) (r s : ρ) (i j : ι) :
    (∑ x : Φ × (ρ × κ), chargedDirectionMatrix p w b x (τ, r, i) ^ n *
      chargedDirectionMatrix p w b (pr x.1, x.2) (σ, s, j)) =
      if pr τ = σ ∧ r = s then
        (((p : R) ^ w τ r i) ^ n * (p : R) ^ w (pr τ) r j) *
          ∑ a, b τ i a ^ n * b (pr τ) j a else 0 := by
  classical
  simp only [Fintype.sum_prod_type, chargedDirectionMatrix_apply]
  -- Only the source block `(τ,r)` contributes, and the partner must be `(σ,s)`.
  simp only [ite_pow, zero_pow (hn), ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  by_cases h₁ : pr τ = σ <;> by_cases h₂ : r = s <;>
    simp only [h₁, h₂, ite_true, ite_false, mul_zero, Finset.sum_const_zero, mul_pow]
  subst σ
  subst s
  have hfactor : (∑ a, ((p : R) ^ w τ r i) ^ n * b τ i a ^ n *
      ((p : R) ^ w (pr τ) r j * b (pr τ) j a)) =
      (((p : R) ^ w τ r i) ^ n * (p : R) ^ w (pr τ) r j) *
        ∑ a, b τ i a ^ n * b (pr τ) j a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  exact hfactor

/-- Under the charged direction substitution, a coupling is divisible by the modulus `π` if
all direction pairings for which both charges are zero are divisible by `π`. Positive charges
supply divisibility automatically since `π` divides `p`. -/
theorem C_dvd_subst_coupling_chargedDirectionMatrix_of_dvd_pairings {Φ ρ κ ι R : Type*}
    [Fintype Φ] [Fintype ρ] [Fintype κ] [Fintype ι] [DecidableEq Φ] [DecidableEq ρ]
    [CommRing R] {p : ℕ} (hp : p.Prime) {π : R}
    (hπ : π ∣ (p : R)) (pr : ℕ → Φ → Φ) (e : ℕ) (w : Φ → ρ → ι → ℕ)
    (b : Φ → ι → κ → R)
    (hb : ∀ τ r i j, w τ r i = 0 → w (pr e τ) r j = 0 →
      π ∣ ∑ a, b τ i a ^ p ^ e * b (pr e τ) j a) :
    C π ∣ (coupling p pr e : MvPowerSeries (Φ × (ρ × κ)) R).subst
      (fun x ↦ ((chargedDirectionMatrix p w b).toMvPolynomial x :
        MvPowerSeries (Φ × (ρ × ι)) R)) := by
  classical
  apply C_dvd_subst_coupling_of_dvd_pairings hp hπ
  rintro ⟨τ, r, i⟩ ⟨σ, s, j⟩
  rw [chargedDirectionMatrix_pairing p (p ^ e) (pow_ne_zero _ hp.ne_zero)]
  split_ifs
  · by_cases hi : w τ r i = 0
    · by_cases hj : w (pr e τ) r j = 0
      · exact (hb τ r i j hi hj).mul_left _
      · exact ((hπ.trans (dvd_pow_self _ hj)).mul_left _).mul_right _
    · exact (((hπ.trans (dvd_pow_self _ hi)).trans
        (dvd_pow_self _ (pow_ne_zero _ hp.ne_zero))).mul_right _).mul_right _
  · exact dvd_zero _

end MvPowerSeries
