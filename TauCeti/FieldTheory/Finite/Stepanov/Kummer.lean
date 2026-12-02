/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Real.Sqrt

import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.GroupWithZero.Units.PowerTwist
import TauCeti.FieldTheory.Finite.Stepanov.PointCount

/-!
# Stepanov's square-root bound for Kummer curves

For fixed `d` and degree bound `m`, the number of affine points on `y^d = f(x)` differs from
the field order by at most a constant times its square root. The constant is uniform in the
base field, the polynomial and its finite extensions.

Stepanov interpolation bounds the number of nonzero power values in each unit twist.
Double counting these twists gives the lower bound for the affine curve. For arbitrary positive
`d`, the argument uses `gcd(d, Q - 1)` in the
multiplicative group of the field of order `Q`.

## References

* S. A. Stepanov, *On the number of points of a hyperelliptic curve over a finite prime field*,
  Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969), 1171–1181.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer (1976), Chapter I.
-/

public section

open Finset Polynomial
open scoped Polynomial

namespace Polynomial

/-- A scalar-power decomposition after extension would give one in the algebraic closure
by applying a field embedding to its coefficients. -/
private theorem map_ne_C_mul_pow_of_map_ne {F E Ω : Type*} [Field F] [Field E] [Field Ω]
    [Algebra F E] [Algebra F Ω] (ι : E →ₐ[F] Ω) {f : F[X]} {n : ℕ}
    (hf : ∀ (b : Ω) (h : Ω[X]), f.map (algebraMap F Ω) ≠ C b * h ^ n)
    (b : E) (h : E[X]) : f.map (algebraMap F E) ≠ C b * h ^ n := by
  intro he
  apply hf (ι.toRingHom b) (h.map ι.toRingHom)
  have hmap := congrArg (Polynomial.map ι.toRingHom) he
  have hι : ι.toRingHom.comp (algebraMap F E) = algebraMap F Ω := RingHom.ext ι.commutes
  simpa only [map_map, hι, Polynomial.map_mul, map_C, Polynomial.map_pow] using hmap

/-- The same estimate holds in every power coset, by applying the interpolation bound to
each scalar multiple of the polynomial. -/
private theorem card_twisted_filter_eval_pow_le_sqrt {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] {e d m : ℕ} (he : e ∣ Nat.card E - 1) (hle : e ≤ d)
    (f : E[X]) (hm : f.natDegree ≤ m)
    (hf : ∀ (b : E) (h : E[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ e → f ≠ C b * h ^ ℓ)
    (hq : (4 * (d + 1) * (m + 2)) ^ 2 ≤ Nat.card E) (t : Eˣ) :
    e * (univ.filter fun x : E ↦ ((t : E) * f.eval x) ^ ((Nat.card E - 1) / e) = 1).card ≤
      Nat.card E + 8 * (d + 1) * (m + 2) * (m + 1) * ((Nat.card E).sqrt + 1) := by
  let g := C (t : E) * f
  have hdg : g.natDegree = f.natDegree := natDegree_C_mul t.ne_zero
  have hg (b : E) (h : E[X]) (ℓ : ℕ) (hℓ : 1 < ℓ) (hdiv : ℓ ∣ e) :
      g ≠ C b * h ^ ℓ := by
    intro hpow
    apply hf ((↑t⁻¹ : E) * b) h ℓ hℓ hdiv
    calc
      f = C (↑t⁻¹ : E) * g := by simp [g, ← mul_assoc, ← C_mul]
      _ = _ := by rw [hpow, ← mul_assoc, ← C_mul]
  have hQg : (4 * (e + 1) * (g.natDegree + 2)) ^ 2 ≤ Nat.card E := by
    rw [hdg]
    exact le_trans (by gcongr) hq
  have hb := mul_card_filter_eval_pow_eq_one_le_add_sqrt he g hg hQg
  rw [hdg] at hb
  simp only [g, eval_mul, eval_C] at hb
  exact hb.trans (by gcongr)

/-- Turn the integer error bound into a uniform real square-root bound. -/
private theorem kummer_error_le_sqrt {q e d m : ℕ} (hq : 1 ≤ q) (he : e ≤ d) :
    (e * (m + 8 * (d + 1) * (m + 2) * (m + 1) * (q.sqrt + 1)) : ℕ) ≤
      (d * (m + 16 * (d + 1) * (m + 2) * (m + 1)) : ℕ) * Real.sqrt q := by
  have hs : (q.sqrt : ℝ) ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' q)
  have hone : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  push_cast
  calc
    _ ≤ (d : ℝ) * (m * Real.sqrt q + 8 * (d + 1) * (m + 2) * (m + 1) *
        (Real.sqrt q + Real.sqrt q)) := by
      gcongr
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hone
    _ = _ := by ring

/-- For the zero polynomial, the single point over each abscissa has ordinate zero. -/
private theorem natCard_kummer_zero {F : Type*} [Field F] {d : ℕ} (hd : d ≠ 0) :
    Nat.card {p : F × F // p.2 ^ d = 0} = Nat.card F := by
  let e : {p : F × F // p.2 ^ d = 0} ≃ F :=
    { toFun := fun p ↦ p.val.1
      invFun := fun x ↦ ⟨(x, 0), zero_pow hd⟩
      left_inv := fun ⟨⟨x, y⟩, hy⟩ ↦ by
        have : y = 0 := eq_zero_of_pow_eq_zero hy
        subst y
        rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr e

/-- Stepanov's square-root bound for the number of affine points on `y^d = f(x)`
over a single finite field. -/
private theorem abs_card_pow_eq_eval_sub_card_le_of_large {E : Type*} [Field E] [Finite E]
    {d m : ℕ} (hd : d ≠ 0) (f : E[X]) (hm : f.natDegree ≤ m)
    (hf : ∀ (b : E) (h : E[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ (Nat.card E - 1).gcd d →
      f ≠ C b * h ^ ℓ)
    (hq : (4 * (d + 1) * (m + 2)) ^ 2 ≤ Nat.card E) :
    |(Nat.card {p : E × E // p.2 ^ d = f.eval p.1} : ℝ) - Nat.card E| ≤
      (d * (m + 16 * (d + 1) * (m + 2) * (m + 1)) : ℕ) * Real.sqrt (Nat.card E) := by
  classical
  let := Fintype.ofFinite E
  by_cases hzero : f = 0
  · subst f
    simp only [eval_zero, natCard_kummer_zero hd, sub_self, abs_zero]
    positivity
  let q := Nat.card E
  let e := (q - 1).gcd d
  let B := 8 * (d + 1) * (m + 2) * (m + 1) * (q.sqrt + 1)
  let N := Nat.card {p : E × E // p.2 ^ d = f.eval p.1}
  have he : e ∣ q - 1 := Nat.gcd_dvd_left ..
  have hed : e ∣ d := Nat.gcd_dvd_right ..
  have hz : (univ.filter fun x : E ↦ f.eval x = 0).card ≤ m :=
    (card_filter_eval_comp_eq_zero_le (f := id) hzero Function.injective_id.injOn).trans hm
  obtain ⟨h₁, h₂⟩ := TauCeti.card_pow_eq_bounds_of_twist_bounds (B := B) hd
    (fun x ↦ f.eval x) hz (card_twisted_filter_eval_pow_le_sqrt he
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hed) f hm hf hq)
  have herr := kummer_error_le_sqrt (m := m) (Nat.one_le_of_lt (Finite.one_lt_card (α := E)))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hed)
  refine le_trans ?_ herr
  rw [abs_le]
  change -((e * (m + B) : ℕ) : ℝ) ≤ (N : ℝ) - q ∧ (N : ℝ) - q ≤ (e * (m + B) : ℕ)
  have hu : (N : ℝ) ≤ q + (e * (m + B) : ℕ) := by exact_mod_cast h₁
  have hl : (q : ℝ) ≤ N + (e * (m + B) : ℕ) := by exact_mod_cast h₂
  constructor <;> linarith

/-- An explicit bound for the deviation in the number of points on a Kummer curve over
a finite field. For small fields, a direct bound on the size of each fiber suffices. -/
theorem abs_card_pow_eq_eval_sub_card_le {E : Type*} [Field E] [Finite E]
    {d m : ℕ} (hd : d ≠ 0) (f : E[X]) (hm : f.natDegree ≤ m)
    (hf : ∀ (b : E) (h : E[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ (Nat.card E - 1).gcd d →
      f ≠ C b * h ^ ℓ) :
    |(Nat.card {p : E × E // p.2 ^ d = f.eval p.1} : ℝ) - Nat.card E| ≤
      (d * (m + 16 * (d + 1) * (m + 2) * (m + 1)) : ℕ) * Real.sqrt (Nat.card E) := by
  classical
  by_cases hq : (4 * (d + 1) * (m + 2)) ^ 2 ≤ Nat.card E
  · exact abs_card_pow_eq_eval_sub_card_le_of_large hd f hm hf hq
  let := Fintype.ofFinite E
  let q := Nat.card E
  let N := Nat.card {p : E × E // p.2 ^ d = f.eval p.1}
  have hcard (s : Finset E) : s.card ≤ q := by
    simpa only [q, Nat.card_eq_fintype_card] using card_le_univ s
  have hN : N ≤ q + d * q := by
    dsimp only [N]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      TauCeti.card_filter_pow_eq_eq_card_filter_zero_add_mul hd (fun x : E ↦ f.eval x)]
    exact Nat.add_le_add (hcard _) (Nat.mul_le_mul (Nat.gcd_le_right _ (Nat.pos_of_ne_zero hd))
      (hcard _))
  have hN' : (N : ℝ) ≤ q + (d : ℝ) * q := by exact_mod_cast hN
  have hdq : (q : ℝ) ≤ (d : ℝ) * q :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hd)
  have hs : Real.sqrt q ≤ (4 * (d + 1) * (m + 2) : ℕ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hq))⟩
  have hconst : 4 * (d + 1) * (m + 2) ≤ m + 16 * (d + 1) * (m + 2) * (m + 1) := by
    ring_nf
    omega
  calc
    |(N : ℝ) - q| ≤ (d : ℝ) * q := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) N],
      by linarith⟩
    _ = ((d : ℝ) * Real.sqrt q) * Real.sqrt q := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ ≤ ((d : ℝ) * (m + 16 * (d + 1) * (m + 2) * (m + 1) : ℕ)) * Real.sqrt q := by
      gcongr
      exact hs.trans (by exact_mod_cast hconst)
    _ = _ := by push_cast; ring

universe u v

/-- **Stepanov's bound for Kummer curves.** For fixed exponent `d > 0` and degree bound `m`,
there is a constant `C` such that over every finite extension of order `Q`
the affine curve `y^d = f(x)` has between `Q - C√Q` and `Q + C√Q` points. The polynomial
`f` must have degree at most `m` and cannot be a scalar times an `ℓ`-th power over the
algebraic closure for any divisor `ℓ > 1` of `d` that is nonzero in the base field. -/
theorem stepanov_kummer {d : ℕ} (hd : d ≠ 0) (m : ℕ) :
    ∃ C : ℕ, ∀ (F : Type u) [Field F] (f : F[X]), f.natDegree ≤ m →
      (∀ (b : AlgebraicClosure F) (h : (AlgebraicClosure F)[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ d →
        (ℓ : F) ≠ 0 → f.map (algebraMap F (AlgebraicClosure F)) ≠ Polynomial.C b * h ^ ℓ) →
      ∀ (E : Type v) [Field E] [Finite E] [Algebra F E],
        |(Nat.card {p : E × E // p.2 ^ d = aeval p.1 f} : ℝ) - Nat.card E| ≤
          C * Real.sqrt (Nat.card E) := by
  classical
  refine ⟨d * (m + 16 * (d + 1) * (m + 2) * (m + 1)), ?_⟩
  intro F _ f hm hf E _ _ _
  let ι : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hdeg : (f.map (algebraMap F E)).natDegree ≤ m := natDegree_map_le.trans hm
  have hpow (b : E) (h : E[X]) (ℓ : ℕ) (hℓ : 1 < ℓ) (hdvd : ℓ ∣ (Nat.card E - 1).gcd d) :
      f.map (algebraMap F E) ≠ C b * h ^ ℓ := by
    have hq : ((Nat.card E - 1 : ℕ) : E) = -1 := by
      let := Fintype.ofFinite E
      rw [Nat.cast_sub (Nat.one_le_of_lt (Finite.one_lt_card (α := E))),
        Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
    have hchar : (ℓ : F) ≠ 0 := by
      intro hzero
      obtain ⟨k, hk⟩ := hdvd.trans (Nat.gcd_dvd_left ..)
      have he : (ℓ : E) = 0 := by simpa using congrArg (algebraMap F E) hzero
      simp [hk, he] at hq
    exact map_ne_C_mul_pow_of_map_ne ι
      (fun c g ↦ hf c g ℓ hℓ (hdvd.trans (Nat.gcd_dvd_right ..)) hchar) b h
  simpa only [eval_map_algebraMap] using abs_card_pow_eq_eval_sub_card_le hd _ hdeg hpow

end Polynomial
