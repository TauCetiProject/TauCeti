/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The finite adele `y / N` supported on a finite set of places

Let `E` be a number field, `P` a finite set of finite places of `E` and `N` a natural number. For
`y : P → ZMod N` the finite adele `y / N` (`TauCeti.residueOverN`) is `y_w / N` at each place `w`
of `P` and `0` at the other places. For `N > 0`, `y_w` is read as an integer in `[0, N)`; for
`N = 0` the finite adele `y / N` is `0`, as division by `0` in `E` gives `0`.

When every place `w` of `P` has absolute norm `N` and `N` is a uniformiser at `w`, each residue
field at `w` is canonically `ZMod N`, so for any finite adele `z` whose `N`-multiple is integral
on `P` there is a unique `y : P → ZMod N` making `z - y / N` integral on `P`
(`TauCeti.exists_sub_residueOverN_mem_iff`).

## Main results

* `TauCeti.residueOverN_apply_of_mem`: at a place `w` of `P`, `y / N` is `y_w / N`.
* `TauCeti.residueOverN_apply_of_notMem`: `y / N` vanishes outside `P`.
* `TauCeti.exists_sub_residueOverN_mem_iff`: integrality of `z - y / N` on `P` is equivalent to
  integrality of `N * z` on `P` together with equality of `y` to a unique residue family.

## Provenance

Adapted from `New.residueOverN` in `grh/src/New/UpperBound/Objects/LiftLawsModuloN.lean` and
`New.IsSplitLevel.exists_sub_residueOverN_mem_iff` in `grh/src/New/UpperBound/Objects/Columns.lean`
of grh-lean (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

/-- The finite adele `y / N` for `y : P → ZMod N`: at each place `w` of `P` it is `y_w / N`, and at
the other places it is `0`. For `N > 0`, `y_w` is read as an integer in `[0, N)`; for `N = 0` the
finite adele `y / N` is `0`, as division by `0` in `E` gives `0`. -/
noncomputable def residueOverN (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (y : P → ZMod N) :
    𝔸ᶠ[E] :=
  ∑ w : P, single E (w : HeightOneSpectrum (𝓞 E)) (algebraMap E _ (((y w).val : E) / N))

variable {P : Finset (HeightOneSpectrum (𝓞 E))} {N : ℕ}

/-- `y / N` is the sum over the places `w` of `P` of the finite adeles supported at `w` with
component `y_w / N`. -/
theorem residueOverN_def (y : P → ZMod N) : residueOverN P N y =
    ∑ w : P, single E (w : HeightOneSpectrum (𝓞 E)) (algebraMap E _ (((y w).val : E) / N)) :=
  (rfl)

/-- `0 / N = 0`. -/
@[simp]
theorem residueOverN_zero : residueOverN P N 0 = 0 := by
  simp [residueOverN_def]

/-- `y / N` vanishes at every place outside `P`. -/
@[simp]
theorem residueOverN_apply_of_notMem (y : P → ZMod N) {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ P) :
    residueOverN P N y v = 0 := by
  rw [residueOverN_def, ← proj_apply, map_sum]
  simp only [proj_apply]
  exact Finset.sum_eq_zero fun w _ ↦ single_apply_of_ne (fun h ↦ hv (by rw [h]; exact w.property)) _

/-- At a place `w` of `P`, `y / N` is `y_w / N`. -/
@[simp]
theorem residueOverN_apply_of_mem (y : P → ZMod N) (w : P) :
    residueOverN P N y w =
      algebraMap E ((w : HeightOneSpectrum (𝓞 E)).adicCompletion E) (((y w).val : E) / N) := by
  rw [residueOverN_def, ← proj_apply, map_sum]
  simp only [proj_apply]
  rw [Finset.sum_eq_single w
    (fun w' _ hw' ↦ single_apply_of_ne (fun h ↦ hw' (Subtype.ext h.symm)) _)
    (fun h ↦ (h (Finset.mem_univ w)).elim)]
  exact single_apply_self _ _

/-- At a finite place `w` of absolute norm `N` where `N` is a uniformiser, `N` is prime and
equals the characteristic of the residue field of `w`. -/
private theorem prime_and_charP_residueField {w : HeightOneSpectrum (𝓞 E)}
    (habs : w.asIdeal.absNorm = N)
    (hval : Valued.v (N : w.adicCompletion E) = WithZero.exp (-1 : ℤ)) :
    N.Prime ∧ CharP (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) N := by
  have hcard : Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) = N := by
    rw [w.natCard_residueField_adicCompletionIntegers_eq_absNorm, habs]
  have hNne : N ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.cast_zero, map_zero] at hval; exact WithZero.zero_ne_coe hval
  have : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (hcard.symm ▸ hNne)
  let : Fintype (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) := Fintype.ofFinite _
  set p := ringChar (IsLocalRing.ResidueField (w.adicCompletionIntegers E))
  have hp_prime : p.Prime :=
    (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField (w.adicCompletionIntegers E))
      p).resolve_right (CharP.ringChar_ne_zero_of_finite _)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨n, hpf⟩ := FiniteField.card (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) p
  have hp_mem : (p : w.adicCompletionIntegers E) ∈
      IsLocalRing.maximalIdeal (w.adicCompletionIntegers E) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hp_le : Valued.v (p : w.adicCompletion E) ≤ WithZero.exp (-1 : ℤ) :=
    lt_one_iff_le_exp_neg_one.1 (by
      simpa using (Valuation.mem_maximalIdeal_iff _ _).1 hp_mem)
  have hN_eq : N = p ^ (n : ℕ) := by rw [← hcard, Nat.card_eq_fintype_card, hpf.2]
  have hval_le : WithZero.exp (-1 : ℤ) ≤ WithZero.exp (-((n : ℕ) : ℤ)) := by
    rw [← hval, hN_eq, Nat.cast_pow, map_pow]
    calc Valued.v (p : w.adicCompletion E) ^ (n : ℕ)
        ≤ WithZero.exp (-1 : ℤ) ^ (n : ℕ) := pow_le_pow_left₀ zero_le hp_le _
      _ = WithZero.exp (-((n : ℕ) : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
  have hn1 : (n : ℕ) = 1 := by
    have h1 : -1 ≤ -((n : ℕ) : ℤ) := WithZero.exp_le_exp.1 hval_le
    have h2 : 0 < (n : ℕ) := n.pos
    omega
  rw [hN_eq, hn1, pow_one]
  exact ⟨hp_prime, ringChar.charP _⟩

/-- Local integrality criterion at a place `w` where `N` is a uniformiser. -/
private theorem sub_div_natCast_mem_iff_residue {w : HeightOneSpectrum (𝓞 E)}
    (hval : Valued.v (N : w.adicCompletion E) = WithZero.exp (-1 : ℤ))
    (x : w.adicCompletion E) (y : ZMod N) :
    x - algebraMap E (w.adicCompletion E) ((y.val : E) / N) ∈ w.adicCompletionIntegers E ↔
      (N : w.adicCompletion E) * x ∈ w.adicCompletionIntegers E ∧
        ∀ (hx : (N : w.adicCompletion E) * x ∈ w.adicCompletionIntegers E),
          IsLocalRing.residue (w.adicCompletionIntegers E) ⟨_, hx⟩ =
            (y.val : IsLocalRing.ResidueField (w.adicCompletionIntegers E)) := by
  have hNne : (N : w.adicCompletion E) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hval; exact WithZero.zero_ne_coe hval
  have hmul : (N : w.adicCompletion E) *
      (x - algebraMap E (w.adicCompletion E) ((y.val : E) / N)) =
        (N : w.adicCompletion E) * x - (y.val : w.adicCompletion E) := by
    rw [mul_sub, map_div₀, map_natCast, map_natCast, mul_div_cancel₀ _ hNne]
  constructor
  · intro h
    have hlt : Valued.v ((N : w.adicCompletion E) * x - (y.val : w.adicCompletion E)) < 1 := by
      rw [← hmul, map_mul, hval]
      calc WithZero.exp (-1 : ℤ) * Valued.v _
          ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul_of_nonneg_left h zero_le
        _ < 1 := by rw [mul_one]; exact WithZero.exp_lt_one_iff.2 (by norm_num)
    have hNx : (N : w.adicCompletion E) * x ∈ w.adicCompletionIntegers E := by
      simpa using add_mem (le_of_lt hlt : _ ∈ w.adicCompletionIntegers E)
        (natCast_mem (w.adicCompletionIntegers E) y.val)
    refine ⟨hNx, fun _ ↦ ?_⟩
    let d : w.adicCompletionIntegers E := ⟨(N : w.adicCompletion E) * x, hNx⟩ - y.val
    have hmax : d ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers E) :=
      (Valuation.mem_maximalIdeal_iff _ _).2 (by simpa [d] using hlt)
    have hres := (IsLocalRing.residue_eq_zero_iff d).2 hmax
    rw [map_sub, map_natCast, sub_eq_zero] at hres
    exact hres
  · rintro ⟨hNx, hres⟩
    let d : w.adicCompletionIntegers E := ⟨(N : w.adicCompletion E) * x, hNx⟩ - y.val
    have hmax : d ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers E) := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_natCast, hres hNx, sub_self]
    have hle : Valued.v ((N : w.adicCompletion E) * x - (y.val : w.adicCompletion E)) ≤
        WithZero.exp (-1 : ℤ) :=
      lt_one_iff_le_exp_neg_one.1 (by simpa [d] using (Valuation.mem_maximalIdeal_iff _ _).1 hmax)
    rw [← hmul, map_mul, hval] at hle
    exact (mul_le_iff_le_one_right WithZero.exp_pos).1 hle

/-- Local version of `exists_sub_residueOverN_mem_iff` at a single finite place `w`. -/
private theorem exists_sub_div_natCast_mem_iff {w : HeightOneSpectrum (𝓞 E)}
    (habs : w.asIdeal.absNorm = N)
    (hval : Valued.v (N : w.adicCompletion E) = WithZero.exp (-1 : ℤ))
    (x : w.adicCompletion E) :
    ∃ b : ZMod N, ∀ y : ZMod N,
      x - algebraMap E (w.adicCompletion E) ((y.val : E) / N) ∈ w.adicCompletionIntegers E ↔
        (N : w.adicCompletion E) * x ∈ w.adicCompletionIntegers E ∧ b = y := by
  obtain ⟨hNprime, hchar⟩ := prime_and_charP_residueField habs hval
  have : Fact N.Prime := ⟨hNprime⟩
  have : NeZero N := ⟨hNprime.ne_zero⟩
  have hcard : Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) = N := by
    rw [w.natCard_residueField_adicCompletionIntegers_eq_absNorm, habs]
  have : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (hcard.symm ▸ hNprime.ne_zero)
  let : Fintype (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) := Fintype.ofFinite _
  let f : ZMod N →+* IsLocalRing.ResidueField (w.adicCompletionIntegers E) :=
    ZMod.castHom (dvd_refl N) _
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨f.injective, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩
  by_cases hNx : (N : w.adicCompletion E) * x ∈ w.adicCompletionIntegers E
  · obtain ⟨b, hb⟩ := hbij.2 (IsLocalRing.residue (w.adicCompletionIntegers E) ⟨_, hNx⟩)
    refine ⟨b, fun y ↦ (sub_div_natCast_mem_iff_residue hval x y).trans ?_⟩
    have hfy : f y = (y.val : IsLocalRing.ResidueField (w.adicCompletionIntegers E)) := by simp [f]
    simp only [hNx, true_and, forall_const, ← hb, ← hfy, hbij.1.eq_iff]
  · exact ⟨0, fun y ↦ (sub_div_natCast_mem_iff_residue hval x y).trans (by simp [hNx])⟩

/-- Suppose every place `w ∈ P` has absolute norm `N` and `N` is a uniformiser at `w`. Then for
any finite adele `z`, there is a residue family `b : P → ZMod N` such that `z - y / N` is
integral at `P` if and only if `N * z` is integral at `P` and `b = y`. -/
theorem exists_sub_residueOverN_mem_iff
    (habs : ∀ w ∈ P, w.asIdeal.absNorm = N)
    (hval : ∀ w ∈ P, Valued.v (N : w.adicCompletion E) = WithZero.exp (-1 : ℤ))
    (z : 𝔸ᶠ[E]) :
    ∃ b : P → ZMod N, ∀ y : P → ZMod N,
      indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E))) * (z - residueOverN P N y) ∈
          integralAdeles (𝓞 E) E ↔
        indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E))) * ((N : 𝔸ᶠ[E]) * z) ∈
          integralAdeles (𝓞 E) E ∧ b = y := by
  classical
  choose b hb using fun w : P ↦
    exists_sub_div_natCast_mem_iff (habs w.val w.property) (hval w.val w.property) (z w.val)
  have hNapply (w : HeightOneSpectrum (𝓞 E)) : ((N : 𝔸ᶠ[E]) w : w.adicCompletion E) = N := by
    simpa only [proj_apply] using map_natCast (proj E w) N
  refine ⟨b, fun y ↦ ?_⟩
  rw [indicatorOne_mul_mem_integralAdeles_iff, indicatorOne_mul_mem_integralAdeles_iff]
  simp only [Finset.mem_coe, FiniteAdeleRing.sub_apply, FiniteAdeleRing.mul_apply, hNapply]
  constructor
  · intro h
    refine ⟨fun w hw ↦ ((hb ⟨w, hw⟩ (y ⟨w, hw⟩)).1 ?_).1,
      funext fun w ↦ ((hb w (y w)).1 ?_).2⟩
    · simpa [residueOverN_apply_of_mem y ⟨w, hw⟩] using h w hw
    · simpa [residueOverN_apply_of_mem y w] using h w.val w.property
  · rintro ⟨hNz, rfl⟩ w hw
    simpa [residueOverN_apply_of_mem b ⟨w, hw⟩] using (hb ⟨w, hw⟩ (b ⟨w, hw⟩)).2 ⟨hNz w hw, rfl⟩

end TauCeti
