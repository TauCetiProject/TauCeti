/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Twisting an element of local norm `-1` by a real element to a local square

Let `E` be a CM field whose integers contain a square root `i` of `-1`, let `k ≠ 0`, and let
`α ∈ 𝓞 E` satisfy `α * conj α ≡ -1` modulo `w ^ k` for every finite place `w` in a set `S`. We find
a nonzero integer `t` with `conj t = t` such that at every split place `w ∈ S` (`conj w ≠ w`) the
product `α * t` is the inverse of a square modulo `w ^ k`, and at every `w ∈ S` it is prime to `w`.

For `4 ∉ w ^ k` the first property makes every decomposition group at `w` fix a square root of
`α * t` (`TauCeti.apply_eq_self_of_sub_mul_sq_mem_pow`), so that `w` splits in `E(√(α t))`; the
second makes `E(√(α t))` unramified at the places of `S` prime to `2`.

The element is `t = s * conj s`, where `s ≡ 1` at one place of each pair `{w, conj w}` and `s ≡ α`
at the other, so that `α * t ≡ α * conj α ≡ -1` at the first and `α * t ≡ α ^ 2` at the second;
`s ≡ 1` at the places with `conj w = w`. The set `S` need not be finite or stable under
conjugation: the hypothesis on `α` holds at only finitely many places, as `α * conj α ≠ -1`
(`TauCeti.NumberField.IsCMField.mul_complexConj_ne_neg_one`), and at the conjugates of these places.

## Main results

* The real twist:
  `TauCeti.NumberField.IsCMField.exists_ringOfIntegersComplexConj_eq_forall_one_sub_mul_sq_mem_pow`.

## Provenance

Adapted from `New.GaloisRep.exists_real_twist` in `src/Lib/GaloisRep/Main/QuadraticStep.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There `E`
contains the `5040`-th roots of unity, `α * conj α` is an integer `D` and `S` is the set of places
dividing an integer `n`; the conclusion at a place with `conj w = w` also records that `w` is prime
to `2`, which follows there from the roots of unity in `E`.
-/

public section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField

namespace TauCeti.NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- For `k ≠ 0`, the finite places `w` with `x * conj x + 1 ∈ w ^ k` form a finite set, stable under
conjugation: `x * conj x ≠ -1`, and the condition is symmetric in `x` and `conj x`. -/
private theorem finite_and_conjPlace_mem_setOf_mul_add_one_mem_pow {k : ℕ} (hk : k ≠ 0)
    (x : 𝓞 E) :
    {w : HeightOneSpectrum (𝓞 E) | x * ringOfIntegersComplexConj E x + 1 ∈ w.asIdeal ^ k}.Finite ∧
      ∀ w : HeightOneSpectrum (𝓞 E), x * ringOfIntegersComplexConj E x + 1 ∈ w.asIdeal ^ k →
        x * ringOfIntegersComplexConj E x + 1 ∈ w.conjPlace.asIdeal ^ k := by
  have hne : x * ringOfIntegersComplexConj E x + 1 ≠ 0 := fun h ↦
    mul_complexConj_ne_neg_one (x : E) <| by
      rw [← coe_ringOfIntegersComplexConj]
      exact_mod_cast congrArg ((↑) : 𝓞 E → E) (eq_neg_of_add_eq_zero_left h)
  refine ⟨(TauCeti.finite_setOf_mem_asIdeal hne).subset fun w hw ↦ Ideal.pow_le_self hk hw,
    fun w hw ↦ ?_⟩
  rw [mem_asIdeal_conjPlace_pow_iff]
  simpa [mul_comm] using hw

/-- **A real twist to a local square.** Let `i ^ 2 = -1` in `𝓞 E`, `k ≠ 0`, and let `α ∈ 𝓞 E` have
`α * conj α + 1 ∈ w ^ k` for every finite place `w` in a set `S`. Then there is a nonzero `t` with
`conj t = t` such that `1 - α * t * u ^ 2 ∈ w ^ k` for some `u` at every `w ∈ S` with
`conj w ≠ w`, and `α * t ∉ w` for every `w ∈ S`. -/
theorem exists_ringOfIntegersComplexConj_eq_forall_one_sub_mul_sq_mem_pow {i : 𝓞 E}
    (hi : i ^ 2 = -1) {S : Set (HeightOneSpectrum (𝓞 E))} {k : ℕ} (hk : k ≠ 0) {α : 𝓞 E}
    (hα : ∀ w ∈ S, α * ringOfIntegersComplexConj E α + 1 ∈ w.asIdeal ^ k) :
    ∃ t : 𝓞 E, t ≠ 0 ∧ ringOfIntegersComplexConj E t = t ∧
      (∀ w ∈ S, w.conjPlace ≠ w → ∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∧
      ∀ w ∈ S, α * t ∉ w.asIdeal := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, one_ne_zero, map_one _, by simp, by simp⟩
  -- Enlarge `S` to the finite set `T` of places containing `α * conj α + 1`, which is stable
  -- under conjugation.
  let T := {w : HeightOneSpectrum (𝓞 E) | α * ringOfIntegersComplexConj E α + 1 ∈ w.asIdeal ^ k}
  obtain ⟨hT, hTc⟩ : T.Finite ∧ ∀ w ∈ T, w.conjPlace ∈ T :=
    finite_and_conjPlace_mem_setOf_mul_add_one_mem_pow hk α
  have hST : S ⊆ T := hα
  -- Choose one place in each pair `{w, conj w}` by a linear order on the finite places, and
  -- take `s ≡ α` at the chosen places and `s ≡ 1` at the others.
  let _ : LinearOrder (HeightOneSpectrum (𝓞 E)) := linearOrderOfSTO WellOrderingRel
  let a (w : HeightOneSpectrum (𝓞 E)) : 𝓞 E := if w.conjPlace < w then α else 1
  obtain ⟨s, hs⟩ : ∃ s : 𝓞 E, ∀ w ∈ T, s - a w ∈ w.asIdeal ^ k := by
    simpa using exists_forall_sub_mem_ideal (s := hT.toFinset) asIdeal (fun _ ↦ k)
      (fun w _ ↦ w.prime) (fun _ _ _ _ hne h ↦ hne (HeightOneSpectrum.ext h)) fun w ↦ a w
  -- The residues of `α`, `s` and `conj s` modulo `w ^ k`.
  have hres (w) (hw : w ∈ T) :
      Ideal.Quotient.mk (w.asIdeal ^ k) α *
        Ideal.Quotient.mk (w.asIdeal ^ k) (ringOfIntegersComplexConj E α) = -1 ∧
      Ideal.Quotient.mk (w.asIdeal ^ k) s = Ideal.Quotient.mk (w.asIdeal ^ k) (a w) ∧
      Ideal.Quotient.mk (w.asIdeal ^ k) (ringOfIntegersComplexConj E s) =
        Ideal.Quotient.mk (w.asIdeal ^ k) (ringOfIntegersComplexConj E (a w.conjPlace)) := by
    refine ⟨?_, Ideal.Quotient.eq.mpr (hs w hw), Ideal.Quotient.eq.mpr ?_⟩
    · rw [← map_mul, eq_neg_iff_add_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_add,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hw
    · rw [← map_sub, ← mem_asIdeal_conjPlace_pow_iff]
      exact hs _ (hTc w hw)
  -- At a split place, `α * s * conj s` is `-1` or `α ^ 2` modulo `w ^ k`.
  have hsq (w) (hw : w ∈ T) (hsplit : w.conjPlace ≠ w) :
      ∃ u : 𝓞 E, 1 - α * (s * ringOfIntegersComplexConj E s) * u ^ 2 ∈ w.asIdeal ^ k := by
    obtain ⟨hαα, hs₁, hs₂⟩ := hres w hw
    rcases lt_or_gt_of_ne hsplit with hlt | hgt
    · refine ⟨ringOfIntegersComplexConj E α, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
      simp only [a, conjPlace_conjPlace, hlt, hlt.not_gt, ↓reduceIte, map_one] at hs₁ hs₂
      simp only [map_sub, map_mul, map_pow, map_one, hs₁, hs₂]
      linear_combination (1 - Ideal.Quotient.mk (w.asIdeal ^ k) α *
        Ideal.Quotient.mk (w.asIdeal ^ k) (ringOfIntegersComplexConj E α)) * hαα
    · refine ⟨i, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
      simp only [a, conjPlace_conjPlace, hgt, hgt.not_gt, ↓reduceIte, map_one] at hs₁ hs₂
      rw [hi]
      simp only [map_sub, map_mul, map_neg, map_one, hs₁, hs₂]
      linear_combination hαα
  -- At every place of `T`, `α * s * conj s` is a unit modulo `w ^ k`.
  have hunit (w) (hw : w ∈ T) :
      ∃ y : 𝓞 E, 1 - α * (s * ringOfIntegersComplexConj E s) * y ∈ w.asIdeal ^ k := by
    by_cases hsplit : w.conjPlace = w
    · obtain ⟨hαα, hs₁, hs₂⟩ := hres w hw
      refine ⟨-ringOfIntegersComplexConj E α, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
      simp only [a, hsplit, lt_irrefl, ↓reduceIte, map_one] at hs₁ hs₂
      simp only [map_sub, map_mul, map_neg, map_one, hs₁, hs₂]
      linear_combination hαα
    · obtain ⟨u, hu⟩ := hsq w hw hsplit
      exact ⟨u ^ 2, hu⟩
  have hnotMem (w) (hw : w ∈ T) : α * (s * ringOfIntegersComplexConj E s) ∉ w.asIdeal := fun h ↦ by
    obtain ⟨y, hy⟩ := hunit w hw
    exact w.isPrime.one_notMem ((Submodule.sub_mem_iff_left _ (w.asIdeal.mul_mem_right y h)).mp
      (Ideal.pow_le_self hk hy))
  refine ⟨s * ringOfIntegersComplexConj E s, fun h ↦ hnotMem w₀ (hST hw₀) (by simp [h]), ?_,
    fun w hw ↦ hsq w (hST hw), fun w hw ↦ hnotMem w (hST hw)⟩
  rw [map_mul, ringOfIntegersComplexConj_apply_apply, mul_comm]

end TauCeti.NumberField.IsCMField
