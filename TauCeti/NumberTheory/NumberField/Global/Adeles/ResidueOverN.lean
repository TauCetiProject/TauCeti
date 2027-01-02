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
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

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
* `TauCeti.residueOverN_add_sub_mem_integralAdeles`: `c / N + c' / N - (c + c') / N` is integral.
* `TauCeti.residueOverN_apply_of_notMem`: `y / N` vanishes outside `P`.
* `TauCeti.indicatorOne_mul_residueOverN`: multiplying `y / N` by the indicator of `P` leaves it
  unchanged.
* `TauCeti.mul_residueOverN_mem_integralAdeles`: multiplying `y / N` by any finite adele whose
  valuation on `P` is at most that of `N` produces an integral finite adele.
* `TauCeti.exists_sub_residueOverN_mem_iff`: integrality of `z - y / N` on `P` is equivalent to
  integrality of `N * z` on `P` together with `y = b`, for some residue family `b : P → ZMod N`
  depending only on `z` (unique when `N * z` is integral on `P`).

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

/-- Multiplying `y / N` by the indicator of `P` leaves it unchanged, as it is supported on `P`. -/
theorem indicatorOne_mul_residueOverN (y : P → ZMod N) :
    indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E))) * residueOverN P N y =
      residueOverN P N y :=
  indicatorOne_mul_eq_of_forall fun _ hw ↦ residueOverN_apply_of_notMem y hw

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

/-- The finite adele `c / N + c' / N - (c + c') / N` is integral. For `N > 0`, at a place `w` of
`P` it is the carry `⌊(c_w + c'_w) / N⌋`, `c_w` and `c'_w` read in `[0, N)`, and it vanishes
elsewhere; for `N = 0` all three terms are `0`. -/
theorem residueOverN_add_sub_mem_integralAdeles (c c' : P → ZMod N) :
    residueOverN P N c + residueOverN P N c' - residueOverN P N (c + c') ∈
      integralAdeles (𝓞 E) E := by
  refine mem_integralAdeles.2 fun v ↦ ?_
  by_cases hv : v ∈ P
  · obtain ⟨w, rfl⟩ : ∃ w : P, (w : HeightOneSpectrum (𝓞 E)) = v := ⟨⟨v, hv⟩, rfl⟩
    have key : ((c w).val : E) / N + ((c' w).val : E) / N - (((c + c') w).val : E) / N =
        (((c w).val + (c' w).val) / N : ℕ) := by
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      have : NeZero N := ⟨hN⟩
      have hmod := congrArg (Nat.cast : ℕ → E) (Nat.mod_add_div ((c w).val + (c' w).val) N)
      push_cast at hmod
      rw [Pi.add_apply, ZMod.val_add]
      field_simp
      linear_combination -hmod
    rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.add_apply, residueOverN_apply_of_mem,
      residueOverN_apply_of_mem, residueOverN_apply_of_mem, ← map_add, ← map_sub, key,
      map_natCast]
    exact natCast_mem _ _
  · rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.add_apply, residueOverN_apply_of_notMem _ hv,
      residueOverN_apply_of_notMem _ hv, residueOverN_apply_of_notMem _ hv, add_zero, sub_zero]
    exact zero_mem _

/-- If a finite adele `a` has valuation at most that of `N` at every place of `P`, then
`a * residueOverN P N y` is integral. -/
theorem mul_residueOverN_mem_integralAdeles {a : 𝔸ᶠ[E]}
    (ha : ∀ w ∈ P, Valued.v (a w) ≤ Valued.v (N : w.adicCompletion E))
    (y : P → ZMod N) :
    a * residueOverN P N y ∈ integralAdeles (𝓞 E) E := by
  rw [mem_integralAdeles]
  intro w
  rw [FiniteAdeleRing.mul_apply]
  by_cases hw : w ∈ P
  · rw [residueOverN_apply_of_mem y ⟨w, hw⟩, HeightOneSpectrum.mem_adicCompletionIntegers,
      map_div₀, map_natCast, map_natCast]
    by_cases hN : (N : w.adicCompletion E) = 0
    · simp [hN]
    · have hNne : Valued.v (N : w.adicCompletion E) ≠ 0 := (Valuation.ne_zero_iff _).2 hN
      rw [map_mul, map_div₀, ← mul_div_assoc, div_le_one₀ (pos_iff_ne_zero.2 hNne)]
      simpa only [mul_one] using
        mul_le_mul' (ha w hw)
          ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1
            (natCast_mem (w.adicCompletionIntegers E) (y ⟨w, hw⟩).val))
  · rw [residueOverN_apply_of_notMem y hw, mul_zero]
    exact zero_mem _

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
    w.val.exists_sub_div_natCast_mem_adicCompletionIntegers_iff
      (habs w.val w.property) (hval w.val w.property) (z w.val)
  refine ⟨b, fun y ↦ ?_⟩
  rw [indicatorOne_mul_mem_integralAdeles_iff, indicatorOne_mul_mem_integralAdeles_iff]
  simp only [Finset.mem_coe, FiniteAdeleRing.sub_apply, FiniteAdeleRing.mul_apply,
    FiniteAdeleRing.natCast_apply]
  constructor
  · intro h
    refine ⟨fun w hw ↦ ((hb ⟨w, hw⟩ (y ⟨w, hw⟩)).1 ?_).1,
      funext fun w ↦ ((hb w (y w)).1 ?_).2⟩
    · simpa [residueOverN_apply_of_mem y ⟨w, hw⟩] using h w hw
    · simpa [residueOverN_apply_of_mem y w] using h w.val w.property
  · rintro ⟨hNz, rfl⟩ w hw
    simpa [residueOverN_apply_of_mem b ⟨w, hw⟩] using (hb ⟨w, hw⟩ (b ⟨w, hw⟩)).2 ⟨hNz w hw, rfl⟩
end TauCeti
