/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Polynomial.Cubic.Basic

/-!
# Davenport–Heilbronn sets for local cubic maximality

The lemma `TauCeti.Cubic.mem_davenportHeilbronnSet_iff_of_map_eq` shows that membership is
determined modulo `p²`.

Using the twisted action from `TauCeti.Algebra.Polynomial.Cubic.BinaryForm`, we define
`TauCeti.Cubic.davenportHeilbronnSet`, describe membership by coefficient divisibility, and prove
invariance under `GL₂(ℤ)`. For prime `p` this is the local sieve set `Uₚ` of Bhargava,
Shankar and Tsimerman, *On the Davenport–Heilbronn theorems and second order terms*, §3.
-/

public section

open scoped MatrixGroups Pointwise

namespace TauCeti.Cubic

/-- An integral binary cubic form lies in the Davenport–Heilbronn set at `p` if its
reduction modulo `p` is nonzero and no integral `GL₂`-translate has its first two
coefficients divisible by `p²` and `p`, respectively. -/
def davenportHeilbronnSet (p : ℕ) : Set (Cubic ℤ) :=
  {P | P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
    ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b)}

/-- An integral cubic reduces to zero modulo `p` exactly when `p` divides each coefficient. -/
theorem _root_.Cubic.map_intCast_zmod_eq_zero_iff (P : Cubic ℤ) (p : ℕ) :
    P.map (Int.castRingHom (ZMod p)) = 0 ↔
      (p : ℤ) ∣ P.a ∧ (p : ℤ) ∣ P.b ∧ (p : ℤ) ∣ P.c ∧ (p : ℤ) ∣ P.d := by
  rw [Cubic.ext_iff]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd P.a p).and
    ((ZMod.intCast_zmod_eq_zero_iff_dvd P.b p).and
      ((ZMod.intCast_zmod_eq_zero_iff_dvd P.c p).and
        (ZMod.intCast_zmod_eq_zero_iff_dvd P.d p)))

/-- Membership in `davenportHeilbronnSet p` excludes simultaneous divisibility of the
four coefficients by `p`, and the two leading-coefficient divisibilities on every translate.
Use this lemma explicitly to expand membership; `simp` instead removes translates with
`smul_mem_davenportHeilbronnSet_iff` without expanding the coefficients. -/
theorem mem_davenportHeilbronnSet_iff {p : ℕ} {P : Cubic ℤ} :
    P ∈ davenportHeilbronnSet p ↔
      (¬ ((p : ℤ) ∣ P.a ∧ (p : ℤ) ∣ P.b ∧ (p : ℤ) ∣ P.c ∧ (p : ℤ) ∣ P.d)) ∧
      ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b) :=
  (P.map_intCast_zmod_eq_zero_iff p).not.and Iff.rfl

/-- Two integral binary cubics with the same reduction modulo `p²` have equivalent membership
in `davenportHeilbronnSet p`. No primality assumption on `p` is needed.
This is not a `simp` rule: neither form is a canonical representative of the reduction. -/
theorem mem_davenportHeilbronnSet_iff_of_map_eq {p : ℕ} {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod (p ^ 2))) = Q.map (Int.castRingHom (ZMod (p ^ 2)))) :
    P ∈ davenportHeilbronnSet p ↔ Q ∈ davenportHeilbronnSet p := by
  have hp : p ∣ p ^ 2 := dvd_pow_self p (by decide)
  have reduce {F G : Cubic ℤ}
      (hFG : F.map (Int.castRingHom (ZMod (p ^ 2))) = G.map (Int.castRingHom (ZMod (p ^ 2)))) :
      F.map (Int.castRingHom (ZMod p)) = G.map (Int.castRingHom (ZMod p)) := by
    simpa only [Cubic.ext_iff, Cubic.map_a, Cubic.map_b, Cubic.map_c, Cubic.map_d,
      Int.coe_castRingHom, map_intCast] using congrArg (Cubic.map (ZMod.castHom hp (ZMod p))) hFG
  refine (iff_of_eq (congrArg (· ≠ 0) (reduce h))).and (forall_congr' fun g ↦ ?_)
  have hg : (g • P).map (Int.castRingHom (ZMod (p ^ 2))) =
      (g • Q).map (Int.castRingHom (ZMod (p ^ 2))) := by
    rw [← Cubic.smul_map, ← Cubic.smul_map, h]
  have ha : ((g • P).a : ZMod (p ^ 2)) = (g • Q).a := by
    simpa only [Cubic.map_a, Int.coe_castRingHom] using congrArg Cubic.a hg
  have hb : ((g • P).b : ZMod p) = (g • Q).b := by
    simpa only [Cubic.map_b, Int.coe_castRingHom] using congrArg Cubic.b (reduce hg)
  have ha_dvd (a : ℤ) : (p : ℤ) ^ 2 ∣ a ↔ (a : ZMod (p ^ 2)) = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (p ^ 2)).symm
  simp only [ha_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ha, hb]

/-- An integral matrix translate belongs to the Davenport–Heilbronn set at `p` exactly when
the original form does. -/
@[simp] theorem smul_mem_davenportHeilbronnSet_iff {p : ℕ} (g : GL (Fin 2) ℤ) {P : Cubic ℤ} :
    g • P ∈ davenportHeilbronnSet p ↔ P ∈ davenportHeilbronnSet p := by
  simp only [mem_davenportHeilbronnSet_iff, ← Cubic.map_intCast_zmod_eq_zero_iff,
    ← Cubic.smul_map, Cubic.smul_eq_zero_iff, ← mul_smul]
  exact Iff.rfl.and ((Group.mulRight_bijective g).surjective.forall
    (p := fun k ↦ ¬ ((p : ℤ) ^ 2 ∣ (k • P).a ∧ (p : ℤ) ∣ (k • P).b))).symm

/-- The Davenport–Heilbronn set at `p` is fixed under the pointwise action of every
integral `GL₂` matrix. -/
@[simp] theorem smul_davenportHeilbronnSet (p : ℕ) (g : GL (Fin 2) ℤ) :
    g • davenportHeilbronnSet p = davenportHeilbronnSet p := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_davenportHeilbronnSet_iff]

end TauCeti.Cubic
