/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Data.ZMod.Units
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Basic

/-!
# The residues of coprime integer pairs

Mathlib's `EisensteinSeries.gammaSet N 1 a` is the set of coprime integer pairs reducing to
`a : Fin 2 → ZMod N`. This file characterizes the residues `a` for which it is nonempty: they are
exactly the coprime pairs in `ZMod N`, equivalently the bottom rows modulo `N` of the inverses of
matrices in `SL(2, ℤ)` (the form in which primitive residue pairs modulo simultaneous negation
index the cusps of `Γ(N)`), and equivalently the residues of integer pairs whose gcd is prime to
`N`. It also records how nonemptiness behaves under scalar multiplication, negation and reduction
modulo one or two divisors of the level, and at prime levels.

## Main results

* `TauCeti.EisensteinSeries.nonempty_gammaSet_iff_isCoprime`: `gammaSet N 1 a` is nonempty exactly
  when `a 0` and `a 1` are coprime in `ZMod N`.
* `TauCeti.EisensteinSeries.nonempty_gammaSet_iff`: `gammaSet N 1 a` is nonempty exactly when `a`
  is the bottom row modulo `N` of `γ⁻¹` for some `γ ∈ SL(2, ℤ)`.
* `TauCeti.EisensteinSeries.nonempty_gammaSet_intCast_iff`: the residue of an integer pair `x`
  lifts to a coprime pair exactly when `gcd(x₀, x₁)` is prime to `N`.
* `TauCeti.EisensteinSeries.nonempty_gammaSet_castHom_iff_coprime_val`: the reduction modulo a
  divisor `d ∣ N` of a residue pair lifts to a coprime pair exactly when the gcd of its `ZMod.val`s
  is prime to `d`.
* `TauCeti.EisensteinSeries.nonempty_gammaSet_iff_coprime_val`: the same at level `N`.
* `TauCeti.EisensteinSeries.nonempty_gammaSet_smul_iff`: `c • a` lifts to a coprime pair exactly
  when `c` is a unit and `a` lifts to a coprime pair.
* `TauCeti.EisensteinSeries.nonempty_gammaSet_neg_iff`,
  `TauCeti.EisensteinSeries.exists_mem_gammaSet_neg_iff`: `gammaSet N r (-a)` is nonempty exactly
  when `gammaSet N r a` is.
* `TauCeti.EisensteinSeries.nonempty_gammaSet_iff_of_dvd_mul`: for divisors `M` and `K` of `N`
  with `N ∣ M * K`, a residue pair modulo `N` lifts to a coprime pair exactly when its reductions
  modulo `M` and modulo `K` both do.
* `TauCeti.EisensteinSeries.nonempty_gammaSet_iff_ne_zero`: modulo a prime `p`, a residue pair
  lifts to a coprime pair exactly when it is nonzero.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open _root_.EisensteinSeries
open scoped MatrixGroups

namespace TauCeti.EisensteinSeries

variable {N : ℕ}

/-- A residue pair lifts to a coprime integer pair exactly when its entries are coprime in
`ZMod N`. -/
theorem nonempty_gammaSet_iff_isCoprime (a : Fin 2 → ZMod N) :
    Nonempty (gammaSet N 1 a) ↔ IsCoprime (a 0) (a 1) := by
  constructor
  · rintro ⟨x, hx1, hx2⟩
    simpa [← hx1] using (Int.isCoprime_iff_gcd_eq_one.mpr hx2).map (Int.castRingHom (ZMod N))
  · intro h
    obtain ⟨a₀, c₀, ha₀, hc₀, hac⟩ := h.exists_int_lifts
    refine ⟨⟨![a₀, c₀], ?_, Int.isCoprime_iff_gcd_eq_one.mp hac⟩⟩
    ext i
    fin_cases i <;> simp [ha₀, hc₀]

/-- A residue pair lifts to a coprime integer pair exactly when it is the bottom row modulo `N`
of the inverse of a matrix in `SL(2, ℤ)`. -/
theorem nonempty_gammaSet_iff (a : Fin 2 → ZMod N) :
    Nonempty (gammaSet N 1 a) ↔
      ∃ γ : SL(2, ℤ), ((![0, 1] : Fin 2 → ZMod N) ᵥ* (γ⁻¹ : SL(2, ℤ)) : Fin 2 → ZMod N) = a := by
  rw [nonempty_gammaSet_iff_isCoprime, ← exists_SL2_row_intCast_eq_iff_isCoprime 1]
  refine (Equiv.inv SL(2, ℤ)).exists_congr fun γ ↦ ?_
  simp [funext_iff, Fin.forall_fin_two, vecMul, dotProduct]

/-- An integer pair is congruent modulo `N` to a coprime pair exactly when the gcd of its entries
is prime to `N`. -/
theorem nonempty_gammaSet_intCast_iff (x : Fin 2 → ℤ) :
    Nonempty (gammaSet N 1 ((↑) ∘ x)) ↔ Nat.Coprime ((x 0).gcd (x 1)) N :=
  (nonempty_gammaSet_iff_isCoprime _).trans ZMod.isCoprime_intCast_iff_coprime_gcd

/-- The reduction modulo a divisor `d ∣ N` of a residue pair lifts to a coprime integer pair
exactly when the gcd of the pair's `ZMod.val`s (the least nonnegative representatives for `N ≠ 0`,
the absolute values at level `0`) is prime to `d`. -/
theorem nonempty_gammaSet_castHom_iff_coprime_val {d : ℕ} (hd : d ∣ N) (a : Fin 2 → ZMod N) :
    Nonempty (gammaSet d 1 (ZMod.castHom hd (ZMod d) ∘ a)) ↔
      Nat.Coprime ((a 0).val.gcd (a 1).val) d := by
  have ha : ((↑) : ℤ → ZMod d) ∘ (fun i ↦ (ZMod.cast (a i) : ℤ)) =
      ZMod.castHom hd (ZMod d) ∘ a := by
    ext i
    simp only [Function.comp_apply, ← map_intCast (ZMod.castHom hd (ZMod d)),
      ZMod.intCast_zmod_cast]
  rw [← ha, nonempty_gammaSet_intCast_iff, Int.gcd_eq_natAbs, ZMod.natAbs_cast, ZMod.natAbs_cast]

/-- A residue pair lifts to a coprime integer pair exactly when the gcd of its `ZMod.val`s (the
least nonnegative representatives for `N ≠ 0`, the absolute values at level `0`) is prime to `N`. -/
theorem nonempty_gammaSet_iff_coprime_val (a : Fin 2 → ZMod N) :
    Nonempty (gammaSet N 1 a) ↔ Nat.Coprime ((a 0).val.gcd (a 1).val) N := by
  simpa [ZMod.castHom_self] using nonempty_gammaSet_castHom_iff_coprime_val dvd_rfl a

/-- Scaling a residue pair by `c : ZMod N` produces the residue of a coprime integer pair exactly
when `c` is a unit and the pair itself lifts to a coprime integer pair. -/
theorem nonempty_gammaSet_smul_iff (c : ZMod N) (a : Fin 2 → ZMod N) :
    Nonempty (gammaSet N 1 (c • a)) ↔ IsUnit c ∧ Nonempty (gammaSet N 1 a) := by
  rw [nonempty_gammaSet_iff_isCoprime, nonempty_gammaSet_iff_isCoprime]
  refine ⟨fun h ↦ ?_, fun ⟨hc, ha⟩ ↦ (isCoprime_mul_unit_left hc (a 0) (a 1)).mpr ha⟩
  have hc : IsUnit c := h.isUnit_of_dvd' (dvd_mul_right c (a 0)) (dvd_mul_right c (a 1))
  exact ⟨hc, (isCoprime_mul_unit_left hc (a 0) (a 1)).mp h⟩

-- Not `@[simp]`: Mathlib's simp lemma `nonempty_subtype` simplifies
-- `Nonempty ↑(gammaSet N r (-a))` to `∃ x, x ∈ gammaSet N r (-a)` first; the simp normal form is
-- `exists_mem_gammaSet_neg_iff` below.
/-- The residues of integer pairs of a given gcd are closed under negation. -/
theorem nonempty_gammaSet_neg_iff {r : ℕ} (a : Fin 2 → ZMod N) :
    Nonempty (gammaSet N r (-a)) ↔ Nonempty (gammaSet N r a) := by
  suffices ∀ a : Fin 2 → ZMod N, Nonempty (gammaSet N r a) → Nonempty (gammaSet N r (-a)) from
    ⟨fun ha ↦ neg_neg a ▸ this _ ha, this a⟩
  rintro a ⟨x, hx1, hx2⟩
  refine ⟨⟨-x, ?_, by simpa using hx2⟩⟩
  ext i
  simpa using congrArg Neg.neg (congrFun hx1 i)

/-- Some integer pair of gcd `r` reduces to `-a` exactly when some such pair reduces to `a`: the
simp normal form of `nonempty_gammaSet_neg_iff`. -/
@[simp]
theorem exists_mem_gammaSet_neg_iff {r : ℕ} (a : Fin 2 → ZMod N) :
    (∃ x, x ∈ gammaSet N r (-a)) ↔ ∃ x, x ∈ gammaSet N r a := by
  simpa only [nonempty_subtype] using nonempty_gammaSet_neg_iff a

/-- If `M` and `K` divide `N` and `N` divides `M * K`, a residue pair modulo `N` lifts to a coprime
integer pair exactly when its reductions modulo `M` and modulo `K` both do. This covers both
`N = M * K` and `N = lcm M K`. -/
theorem nonempty_gammaSet_iff_of_dvd_mul {M K : ℕ} (hM : M ∣ N) (hK : K ∣ N) (hN : N ∣ M * K)
    (c : Fin 2 → ZMod N) :
    Nonempty (gammaSet N 1 c) ↔
      Nonempty (gammaSet M 1 (ZMod.castHom hM (ZMod M) ∘ c)) ∧
        Nonempty (gammaSet K 1 (ZMod.castHom hK (ZMod K) ∘ c)) := by
  rw [nonempty_gammaSet_iff_coprime_val, nonempty_gammaSet_castHom_iff_coprime_val hM,
    nonempty_gammaSet_castHom_iff_coprime_val hK]
  exact ⟨fun h ↦ ⟨h.coprime_dvd_right hM, h.coprime_dvd_right hK⟩,
    fun h ↦ (h.1.mul_right h.2).coprime_dvd_right hN⟩

/-- Modulo a prime `p`, a residue pair lifts to a coprime integer pair exactly when it is
nonzero. -/
theorem nonempty_gammaSet_iff_ne_zero {p : ℕ} (hp : p.Prime) (a : Fin 2 → ZMod p) :
    Nonempty (gammaSet p 1 a) ↔ a ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [nonempty_gammaSet_iff_isCoprime, Semifield.isCoprime_iff, Ne, funext_iff,
    Fin.forall_fin_two, Pi.zero_apply, not_and_or]

end TauCeti.EisensteinSeries
