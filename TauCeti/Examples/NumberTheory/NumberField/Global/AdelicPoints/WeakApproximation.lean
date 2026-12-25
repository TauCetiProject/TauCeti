/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.Basic

/-!
# `μ₂` does not have weak approximation

The group `μ₂` of square roots of unity is the diagonalizable group `Spec K[ℤˣ]` with character
group `ℤˣ = {±1}`: a point with values in `A` is a homomorphism `ℤˣ → Aˣ`, determined by the image
`a` of `-1`, which can be any element with `a² = 1`. Over a field of characteristic zero its points
are `±1`.

This file shows that `μ₂` fails weak approximation with respect to every finite set of places of
`K` containing an infinite place `w` and a finite place `v`. The local point that is `1` at `w` and
`-1` at `v` cannot be approximated: a rational point is `1` or `-1`, with the same sign at every
place, and `1 ≠ -1` in both completions. For `K = ℚ` and the places `∞` and `2` this is the failure
of weak approximation for `μ₂` at `S = {∞, 2}`. Any infinite place forces `K` to have characteristic
zero, so no assumption on `K` is needed.

## Main declarations

* `TauCeti.WeakApproximationExamples.not_hasWeakApproximation_monoidAlgebra_units_int`: `μ₂` fails
  weak approximation for every finite set of places containing an infinite and a finite place.
* `TauCeti.WeakApproximationExamples.not_hasWeakApproximation_rat_infinitePlace_two`: `μ₂` over `ℚ`
  fails weak approximation at `S = {∞, 2}`.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  §7.1.
-/

public section

open IsDedekindDomain NumberField WithConv TauCeti.AdelicPoints

namespace TauCeti.WeakApproximationExamples

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **`μ₂` fails weak approximation.** For every finite set of places containing an infinite place
`w` and a finite place `v`, the group `μ₂ = Spec K[ℤˣ]` does not have weak approximation: no
rational point approximates the local point that is `1` at `w` and `-1` at `v`. -/
theorem not_hasWeakApproximation_monoidAlgebra_units_int {Sinf : Finset (InfinitePlace K)}
    {Sf : Finset (HeightOneSpectrum R)} {w : InfinitePlace K} (hw : w ∈ Sinf)
    {v : HeightOneSpectrum R} (hv : v ∈ Sf) :
    ¬ HasWeakApproximation R K (MonoidAlgebra K ℤˣ) Sinf Sf := by
  have : CharZero K := w.embedding.charZero
  have : CharZero w.Completion :=
    charZero_of_injective_algebraMap (algebraMap K w.Completion).injective
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  -- The coordinate of `-1 ∈ ℤˣ`; a point of `μ₂` is determined by its value there.
  set e : MonoidAlgebra K ℤˣ := MonoidAlgebra.of K ℤˣ (-1)
  -- The local points with value `(u : K_v)` at `u ∈ ℤˣ`, so with value `-1` at `e`.
  let sign (v' : Sf) : LocalPoints R K (MonoidAlgebra K ℤˣ) v'.val :=
    toConv (MonoidAlgebra.lift K (v'.val.adicCompletion K) ℤˣ
      ((Int.castRingHom (v'.val.adicCompletion K)).toMonoidHom.comp (Units.coeHom ℤ)))
  have hsign (v' : Sf) : (sign v').ofConv e = -1 := by
    simp [sign, e]
  rw [hasWeakApproximation_iff_denseRange_pi]
  intro hd
  -- The open set of local points whose value at `e` is not `-1` at `w` and not `1` at `v`.
  let U : Set ((∀ w : Sinf, WithConv (MonoidAlgebra K ℤˣ →ₐ[K] w.val.Completion)) ×
      (∀ v : Sf, LocalPoints R K (MonoidAlgebra K ℤˣ) v.val)) :=
    {y | (y.1 ⟨w, hw⟩).ofConv e ≠ -1} ∩ {y | (y.2 ⟨v, hv⟩).ofConv e ≠ 1}
  have hU : IsOpen U :=
    (isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop)
      continuous_const)
  obtain ⟨γ, hγw, hγv⟩ := hd.exists_mem_open hU ⟨(1, sign), by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, Pi.one_apply, AlgHom.convOne_apply, e,
        MonoidAlgebra.of_apply, MonoidAlgebra.isGroupLikeElem_single_one,
        IsGroupLikeElem.counit_eq_one, map_one]
      norm_num
    · simp only [Set.mem_ofPred_eq, hsign]
      norm_num⟩
  -- A rational point takes the value `±1` at `e`, as `e² = 1`.
  have hγ : γ.ofConv e * γ.ofConv e = 1 := by
    rw [← map_mul, show e * e = 1 by simp [e, MonoidAlgebra.one_def], map_one]
  simp only [ne_eq, AlgHom.mapValue_apply, Set.mem_ofPred_eq, AlgHom.coe_comp, Algebra.coe_ofId,
    Function.comp_apply, FaithfulSMul.algebraMap_eq_one_iff] at hγw hγv
  rcases mul_self_eq_one_iff.1 hγ with h | h
  · exact hγv (by simp [h])
  · exact hγw (by simp [h])

/-- **`μ₂` over `ℚ` fails weak approximation at `S = {∞, 2}`.** -/
theorem not_hasWeakApproximation_rat_infinitePlace_two :
    ¬ HasWeakApproximation (𝓞 ℚ) ℚ (MonoidAlgebra ℚ ℤˣ) {Rat.infinitePlace}
      {Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩} :=
  not_hasWeakApproximation_monoidAlgebra_units_int (Finset.mem_singleton_self _)
    (Finset.mem_singleton_self _)

end TauCeti.WeakApproximationExamples
