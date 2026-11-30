/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.ZMod
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.QuadraticAlgebra.Ideal
import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.Algebra.QuadraticAlgebra.Discriminant

/-!
# Reduction of an integral quadratic algebra modulo `m`

Let `ℤ[ω] = QuadraticAlgebra ℤ a b`, so `ω² = a + b ω`. Reduction modulo a natural number `m` is
the coefficientwise map `mapRingHom (Int.castRingHom (ZMod m)) a b : ℤ[ω] → (ℤ/m)[ω]`. This file
identifies its kernel with the principal ideal `(m)`, through the kernel of a general change of
coefficients (`QuadraticAlgebra.ker_mapRingHom`), and deduces that `ℤ[ω]/(m)` is the quadratic
algebra over `ℤ/m` with the reduced parameters, of cardinality `m²`. Every `m` is allowed: at
`m = 0` the reduction is the identity on coordinates and the quotient is `ℤ[ω]` itself, which is
infinite, and at `m = 1` the quotient is the zero ring.

## Main results

* `QuadraticAlgebra.mem_span_natCast_iff`, `QuadraticAlgebra.sub_mem_span_natCast_iff`:
  `z ∈ (m)` exactly when `m` divides both coordinates of `z`, and `z ≡ w` modulo `(m)` exactly
  when the coordinates are congruent modulo `m`.
* `QuadraticAlgebra.ker_mapRingHom_intCastRingHom`: the kernel of reduction modulo `m` is `(m)`.
* `Int.units_map_zmod_two_neg_one_surjective`: when `a = -1`, every unit modulo `2` lifts to an
  integral unit for any linear coefficient `b`.
* `QuadraticAlgebra.quotientSpanNatCastEquiv`: the ring isomorphism
  `ℤ[ω]/(m) ≃+* (ℤ/m)[ω]` induced by reduction modulo `m`.
* `QuadraticAlgebra.card_quotient_span_natCast`: `ℤ[ω]/(m)` has `m²` elements, read as `0`
  for the infinite quotient at `m = 0`; `QuadraticAlgebra.finite_quotient_span_natCast_iff`:
  the quotient is finite exactly when `m ≠ 0`.
* `QuadraticAlgebra.ker_unitsMap_quotient_span_natCast`: for negative discriminant and `N ≠ 0`,
  the kernel of `(ℤ[ω])ˣ →* (ℤ[ω]/(N))ˣ` is `⊤` at `N = 1`, `Subgroup.zpowers (-1)` at `N = 2`,
  and `⊥` for `3 ≤ N`.

## References

* J. S. Milne, *Algebraic Number Theory*, proof of Theorem 3.41, which identifies `A/pA` with
  `𝔽_p[X]/(X² - bX - a)`, the coefficients read modulo `p`. This is the prime case of
  `quotientSpanNatCastEquiv`.
-/

public section

namespace QuadraticAlgebra

variable {a b : ℤ} {m n : ℕ}

/-- **Membership in `(m)`.** An element of `ℤ[ω]` lies in the principal ideal `(m)` exactly when
`m` divides both of its coordinates. -/
theorem mem_span_natCast_iff {z : QuadraticAlgebra ℤ a b} :
    z ∈ Ideal.span {(m : QuadraticAlgebra ℤ a b)} ↔ (m : ℤ) ∣ z.re ∧ (m : ℤ) ∣ z.im := by
  rw [Ideal.mem_span_singleton, ← map_natCast (algebraMap ℤ (QuadraticAlgebra ℤ a b)) m,
    algebraMap_dvd_iff]

/-- **Congruence modulo `(m)`.** Two elements of `ℤ[ω]` are congruent modulo `(m)` exactly when
their coordinates are congruent modulo `m`. -/
theorem sub_mem_span_natCast_iff {z w : QuadraticAlgebra ℤ a b} :
    z - w ∈ Ideal.span {(m : QuadraticAlgebra ℤ a b)} ↔
      z.re ≡ w.re [ZMOD m] ∧ z.im ≡ w.im [ZMOD m] := by
  rw [mem_span_natCast_iff, re_sub, im_sub]
  exact and_congr (by rw [Int.modEq_iff_dvd, dvd_sub_comm])
    (by rw [Int.modEq_iff_dvd, dvd_sub_comm])

/-- **Equality in `ℤ[ω]/(m)`.** Two elements of `ℤ[ω]` have the same class modulo `(m)` exactly
when their coordinates are congruent modulo `m`. -/
theorem mk_eq_mk_span_natCast_iff {z w : QuadraticAlgebra ℤ a b} :
    Ideal.Quotient.mk (Ideal.span {(m : QuadraticAlgebra ℤ a b)}) z =
        Ideal.Quotient.mk (Ideal.span {(m : QuadraticAlgebra ℤ a b)}) w ↔
      z.re ≡ w.re [ZMOD m] ∧ z.im ≡ w.im [ZMOD m] := by
  rw [Ideal.Quotient.eq, sub_mem_span_natCast_iff]

/-- Reduction modulo `m` is surjective. -/
theorem mapRingHom_intCastRingHom_surjective (a b : ℤ) (m : ℕ) :
    Function.Surjective (mapRingHom (Int.castRingHom (ZMod m)) a b) :=
  mapRingHom_surjective _ a b ZMod.intCast_surjective

/-- Every unit modulo `2` in an integral quadratic algebra with constant coefficient `-1`
lifts to an integral unit. The lifts are `1`, `omegaUnit b`, and `(omegaUnit b)²`. -/
theorem _root_.Int.units_map_zmod_two_neg_one_surjective (b : ℤ) :
    Function.Surjective (Units.map
      (mapRingHom (Int.castRingHom (ZMod 2)) (-1) b).toMonoidHom) := by
  intro u
  have hu := isUnit_iff_norm_isUnit.mp u.isUnit
  have key : ∀ c t s : ZMod 2, IsUnit (t ^ 2 + c * t * s + s ^ 2) →
      (t = 1 ∧ s = 0) ∨ (t = 0 ∧ s = 1) ∨ (c = 1 ∧ t = 1 ∧ s = 1) := by decide
  have hn : IsUnit (u.val.re ^ 2 + (b : ZMod 2) * u.val.re * u.val.im +
      u.val.im ^ 2) := by
    simpa [norm_def, sq, sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using hu
  have hωval := mapRingHom_omega (Int.castRingHom (ZMod 2)) (-1) b
  rcases key _ _ _ hn with h | h | h
  · refine ⟨1, Units.ext ?_⟩
    ext <;> simp [h.1, h.2]
  · refine ⟨TauCeti.QuadraticAlgebra.omegaUnit b, Units.ext ?_⟩
    ext <;> simp [hωval, h.1, h.2]
  · refine ⟨TauCeti.QuadraticAlgebra.omegaUnit b ^ 2, Units.ext ?_⟩
    ext <;> simp [hωval, h.1, h.2.1, h.2.2, sq, ZMod.neg_eq_self_mod_two]

/-- **The kernel of reduction modulo `m`.** Coefficientwise reduction
`ℤ[ω] → (ℤ/m)[ω]` has kernel the principal ideal `(m)`, for every `m`, including `m = 0`. -/
theorem ker_mapRingHom_intCastRingHom (a b : ℤ) (m : ℕ) :
    RingHom.ker (mapRingHom (Int.castRingHom (ZMod m)) a b) =
      Ideal.span {(m : QuadraticAlgebra ℤ a b)} := by
  rw [ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast]

/-- An element of `ℤ[ω]` reduces to zero modulo `m` exactly when `m` divides both of its
coordinates. -/
theorem mapRingHom_intCastRingHom_eq_zero_iff {z : QuadraticAlgebra ℤ a b} :
    mapRingHom (Int.castRingHom (ZMod m)) a b z = 0 ↔ (m : ℤ) ∣ z.re ∧ (m : ℤ) ∣ z.im := by
  rw [← RingHom.mem_ker, ker_mapRingHom_intCastRingHom, mem_span_natCast_iff]

/-- Two elements of `ℤ[ω]` have the same reduction modulo `m` exactly when their coordinates are
congruent modulo `m`. -/
theorem mapRingHom_intCastRingHom_eq_iff {z w : QuadraticAlgebra ℤ a b} :
    mapRingHom (Int.castRingHom (ZMod m)) a b z = mapRingHom (Int.castRingHom (ZMod m)) a b w ↔
      z.re ≡ w.re [ZMOD m] ∧ z.im ≡ w.im [ZMOD m] := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_mapRingHom_intCastRingHom,
    sub_mem_span_natCast_iff]

/-- The first coordinate of the reduction modulo `m` is the reduction of the first coordinate.

Mathlib's `re_mapRingHom_apply` does not fire under `simp` at `f = Int.castRingHom (ZMod m)`,
since `Int.coe_castRingHom` first rewrites the reduced parameters `Int.castRingHom (ZMod m) a`
in the type of the coercion to `(a : ZMod m)`. This lemma is stated in that rewritten form. -/
@[simp]
theorem re_mapRingHom_intCastRingHom (z : QuadraticAlgebra ℤ a b) :
    (DFunLike.coe (F := QuadraticAlgebra ℤ a b →+* QuadraticAlgebra (ZMod m) a b)
      (mapRingHom (Int.castRingHom (ZMod m)) a b) z).re = z.re := by
  rw [re_mapRingHom_apply, eq_intCast]

/-- The second coordinate of the reduction modulo `m` is the reduction of the second coordinate;
see `re_mapRingHom_intCastRingHom` for the form of the statement. -/
@[simp]
theorem im_mapRingHom_intCastRingHom (z : QuadraticAlgebra ℤ a b) :
    (DFunLike.coe (F := QuadraticAlgebra ℤ a b →+* QuadraticAlgebra (ZMod m) a b)
      (mapRingHom (Int.castRingHom (ZMod m)) a b) z).im = z.im := by
  rw [im_mapRingHom_apply, eq_intCast]

/-- The reduction modulo `m` of the generator is the generator; see
`re_mapRingHom_intCastRingHom` for the form of the statement. -/
@[simp]
theorem mapRingHom_intCastRingHom_omega :
    DFunLike.coe (F := QuadraticAlgebra ℤ a b →+* QuadraticAlgebra (ZMod m) a b)
      (mapRingHom (Int.castRingHom (ZMod m)) a b) ω = ω :=
  mapRingHom_omega _ a b

variable (a b m) in
/-- **The quotient `ℤ[ω]/(m)`.** Reduction modulo `m` induces a ring isomorphism between
`ℤ[ω]/(m)` and the quadratic algebra over `ℤ/m` with the reduced parameters. -/
noncomputable def quotientSpanNatCastEquiv :
    QuadraticAlgebra ℤ a b ⧸ Ideal.span {(m : QuadraticAlgebra ℤ a b)} ≃+*
      QuadraticAlgebra (ZMod m) (a : ZMod m) (b : ZMod m) :=
  (Ideal.quotEquivOfEq (ker_mapRingHom_intCastRingHom a b m).symm).trans
    (RingHom.quotientKerEquivOfSurjective (mapRingHom_intCastRingHom_surjective a b m))

/-- `quotientSpanNatCastEquiv` sends the class of `z` to its reduction modulo `m`. -/
@[simp]
theorem quotientSpanNatCastEquiv_mk (z : QuadraticAlgebra ℤ a b) :
    quotientSpanNatCastEquiv a b m (Ideal.Quotient.mk _ z) =
      mapRingHom (Int.castRingHom (ZMod m)) a b z := by
  rw [quotientSpanNatCastEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- **Change of modulus.** For `m ∣ n`, the quotient map `ℤ[ω]/(n) → ℤ[ω]/(m)` corresponds under
`quotientSpanNatCastEquiv` to reducing both coordinates from `ℤ/n` to `ℤ/m`. -/
theorem quotientSpanNatCastEquiv_factor (h : m ∣ n)
    (x : QuadraticAlgebra ℤ a b ⧸ Ideal.span {(n : QuadraticAlgebra ℤ a b)}) :
    quotientSpanNatCastEquiv a b m (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast h)) x) =
      ⟨ZMod.castHom h (ZMod m) (quotientSpanNatCastEquiv a b n x).re,
        ZMod.castHom h (ZMod m) (quotientSpanNatCastEquiv a b n x).im⟩ := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  ext <;> simp

/-- **The cardinality of `ℤ[ω]/(m)`.** The quotient has `m²` elements. At `m = 0` both sides
vanish: the quotient is `ℤ[ω]`, which is infinite. -/
theorem card_quotient_span_natCast (a b : ℤ) (m : ℕ) :
    Nat.card (QuadraticAlgebra ℤ a b ⧸ Ideal.span {(m : QuadraticAlgebra ℤ a b)}) = m ^ 2 := by
  rw [Nat.card_congr (quotientSpanNatCastEquiv a b m).toEquiv,
    Nat.card_congr (equivProd _ _), Nat.card_prod, Nat.card_zmod, sq]

/-- The quotient `ℤ[ω]/(m)` is finite exactly when `m ≠ 0`. -/
theorem finite_quotient_span_natCast_iff :
    Finite (QuadraticAlgebra ℤ a b ⧸ Ideal.span {(m : QuadraticAlgebra ℤ a b)}) ↔ m ≠ 0 := by
  rw [← pow_ne_zero_iff two_ne_zero, ← card_quotient_span_natCast a b m, Nat.card_ne_zero]
  exact ⟨fun h => ⟨inferInstance, h⟩, And.right⟩

instance [NeZero m] :
    Finite (QuadraticAlgebra ℤ a b ⧸ Ideal.span {(m : QuadraticAlgebra ℤ a b)}) :=
  finite_quotient_span_natCast_iff.mpr (NeZero.ne m)

/-- **Kernel of unit reduction modulo `(N)` for `discr a b < 0`**: for `N ≠ 0`, the units of
`QuadraticAlgebra ℤ a b` congruent to `1` modulo `(N)` are all units for `N = 1`, `{±1}` for
`N = 2`, and `{1}` for `3 ≤ N` — including at discriminants `-3` and `-4`. -/
theorem ker_unitsMap_quotient_span_natCast (hd : discr a b < 0) {N : ℕ} (hN : N ≠ 0) :
    (Units.map (Ideal.Quotient.mk (Ideal.span {(N : QuadraticAlgebra ℤ a b)}) :
        QuadraticAlgebra ℤ a b →*
          QuadraticAlgebra ℤ a b ⧸ Ideal.span {(N : QuadraticAlgebra ℤ a b)})).ker =
      if N = 1 then ⊤ else if N = 2 then Subgroup.zpowers (-1) else ⊥ := by
  have hmem (u : (QuadraticAlgebra ℤ a b)ˣ) :
      u ∈ (Units.map (Ideal.Quotient.mk (Ideal.span {(N : QuadraticAlgebra ℤ a b)}) :
          QuadraticAlgebra ℤ a b →*
            QuadraticAlgebra ℤ a b ⧸ Ideal.span {(N : QuadraticAlgebra ℤ a b)})).ker ↔
        (N : ℤ) ∣ ((u : QuadraticAlgebra ℤ a b).re - 1) ∧
          (N : ℤ) ∣ (u : QuadraticAlgebra ℤ a b).im := by
    rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one,
      ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_span_natCast_iff]
    simp
  split_ifs with h1 h2
  · subst h1; rw [Subgroup.eq_top_iff']; exact fun u ↦ (hmem u).mpr (by simp)
  · subst h2
    refine le_antisymm (fun u hu ↦ ?_) (Subgroup.zpowers_le.mpr ((hmem _).mpr (by simp)))
    obtain ⟨_, him⟩ := (hmem u).mp hu
    rcases units_re_or_im_of_discr_lt_zero hd u with (rfl | rfl) | (him1 | him1)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · rw [him1] at him; omega
    · rw [him1] at him; omega
  · have hN3 : 3 ≤ N := by omega
    rw [Subgroup.eq_bot_iff_forall]
    intro u hu
    obtain ⟨hre, him⟩ := (hmem u).mp hu
    rcases units_re_or_im_of_discr_lt_zero hd u with (rfl | rfl) | (him1 | him1)
    · rfl
    · simp only [Units.val_neg, Units.val_one, re_neg, re_one] at hre
      have h2 : (N : ℤ) ∣ 2 := by
        simpa [show -(-1 - 1 : ℤ) = 2 by omega] using dvd_neg.mpr hre
      have := Int.le_of_dvd (by omega) h2; omega
    · rw [him1] at him; have := Int.le_of_dvd (by omega) him; omega
    · rw [him1] at him; have := Int.le_of_dvd (by omega) (dvd_neg.mpr him); omega

end QuadraticAlgebra
