/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Analysis.Real.PowerClasses
import TauCeti.FieldTheory.IsAlgClosed.PowerClasses

/-!
# Power classes at the places of a number field

Let `K` be a number field and `n ≥ 1`. At every place `v` of `K`, finite or infinite, the number
of `n`-th power classes of the completion is

`#(K_vˣ ⧸ (K_vˣ)ⁿ) · ‖n‖_v = n · #μ_n(K_v)`,

where `‖·‖_v` is the normalized absolute value `TauCeti.GlobalNumberFields.normalizedAbsValue` and
`μ_n(K_v)` is the group of `n`-th roots of unity of `K_v`. At a finite place this is the local count
`TauCeti.card_powerClasses_eq_mul_inv_normalizedAbsoluteValue`, once the norm of `K_v` is
identified with the normalized absolute value of `K_v` as a nonarchimedean local field. At a real
place it is `TauCeti.card_powerClasses_real`, `#(ℝˣ ⧸ (ℝˣ)ⁿ) = #μ_n(ℝ)`, and at a complex place it
is `TauCeti.card_powerClasses_of_isAlgClosed`: every unit is an `n`-th power.

If `K` contains the `n`-th roots of unity, every factor `#μ_n(K_v)` is `n`. Let `S` be a finite
set of finite places containing those above the primes dividing `n`. Then `‖n‖_v = 1` at the finite
places outside `S`, so the product formula turns the local counts into the global identity

`∏_{v ∈ S} #(K_vˣ ⧸ (K_vˣ)ⁿ) · ∏_{w | ∞} #(K_wˣ ⧸ (K_wˣ)ⁿ) = n ^ (2 (#S + r₁ + r₂))`.

The left side is the index, in the `S`-ideles, of the subgroup of ideles that are `n`-th powers at
the places of `S` and at the infinite places and units elsewhere. That index is the local input to
the Kummer case of the second fundamental inequality and of the global existence theorem, where it
is compared with the index `n ^ (#S + r₁ + r₂)` of the `n`-th powers in the `S`-units.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.card_powerClasses_adicCompletion_mul_normalizedAbsValue`
  and `NumberField.InfinitePlace.card_powerClasses_completion_mul_normalizedAbsValue`: the local
  count `#(K_vˣ ⧸ (K_vˣ)ⁿ) · ‖n‖_v = n · #μ_n(K_v)` at a finite and at an infinite place.
* `IsDedekindDomain.HeightOneSpectrum.card_powerClasses_adicCompletion_le`: with no assumption on
  the roots of unity, `#(K_vˣ ⧸ (K_vˣ)ⁿ) ≤ n² · N(v) ^ a` at a finite place `v`, where `a` is the
  exponent of `v` in `(n)`; in absolute-value form
  `card_powerClasses_adicCompletion_mul_normalizedAbsValue_le`.
* `TauCeti.GlobalNumberFields.prod_card_powerClasses_adicCompletion_le`: for `n ≠ 0` and any finite
  set `S` of finite places, `∏_{v ∈ S} #(K_vˣ ⧸ (K_vˣ)ⁿ) ≤ n ^ (2 #S + [K : ℚ])`.
* `TauCeti.GlobalNumberFields.prod_card_powerClasses`: the product of the local counts over `S`
  and the infinite places is `n ^ (2 (#S + r₁ + r₂))` when `μ_n ⊆ K`.

## References

* J. S. Milne, *Class Field Theory*, VII, §5 (the second inequality in the Kummer case).
* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter VII, §6.
-/

public section

open IsDedekindDomain NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

open TauCeti TauCeti.GlobalNumberFields in
/-- **The power classes at a finite place.** For `n ≠ 0` and a finite place `v` of a number field
`K`, `#(K_vˣ ⧸ (K_vˣ)ⁿ) · ‖n‖_v = n · #μ_n(K_v)`. -/
theorem card_powerClasses_adicCompletion_mul_normalizedAbsValue (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ} (hn : n ≠ 0) :
    (Nat.card ((v.adicCompletion K)ˣ ⧸ (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range) : ℝ) *
        normalizedAbsValue (.inl v) (n : K) =
      n * Nat.card (rootsOfUnity n (v.adicCompletion K)) := by
  have hn' : (n : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h := congrArg ((↑) : ℚ≥0 → ℝ) (card_powerClasses_eq_mul_inv_normalizedAbsoluteValue hn')
  have h0 : (normalizedAbsoluteValue (v.adicCompletion K) (n : v.adicCompletion K) : ℝ) ≠ 0 := by
    simpa using hn'
  have hnorm : (normalizedAbsoluteValue (v.adicCompletion K) (n : v.adicCompletion K) : ℝ) =
      ‖(n : v.adicCompletion K)‖ :=
    congrArg ((↑) : NNReal → ℝ) (v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm _)
  push_cast at h
  rw [normalizedAbsValue_inl, ← FinitePlace.norm_embedding, map_natCast, ← hnorm, h, mul_assoc,
    inv_mul_cancel₀ h0, mul_one]

open TauCeti.GlobalNumberFields in
/-- **The power classes at a finite place, bound with the absolute value.** For every `n` and
every finite place `v` of a number field `K`, `#(K_vˣ ⧸ (K_vˣ)ⁿ) · ‖n‖_v ≤ n²`. -/
theorem card_powerClasses_adicCompletion_mul_normalizedAbsValue_le (v : HeightOneSpectrum (𝓞 K))
    (n : ℕ) :
    (Nat.card ((v.adicCompletion K)ˣ ⧸ (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range) : ℝ) *
        normalizedAbsValue (.inl v) (n : K) ≤ n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  rw [v.card_powerClasses_adicCompletion_mul_normalizedAbsValue hn, sq]
  gcongr
  exact_mod_cast card_rootsOfUnity _ n

open TauCeti.GlobalNumberFields in
/-- **The power classes at a finite place, bound with the norm.** For every `n` and every finite
place `v` of a number field `K`, `#(K_vˣ ⧸ (K_vˣ)ⁿ) ≤ n² · N(v) ^ a`, where `a` is the exponent of
`v` in the ideal `(n)` of `𝓞 K`. For `n ≠ 0` the left side is nonzero, since `(K_vˣ)ⁿ` has finite
index (`TauCeti.finiteIndex_range_powMonoidHom`); for `n = 0` both sides are `0`. -/
theorem card_powerClasses_adicCompletion_le (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    Nat.card ((v.adicCompletion K)ˣ ⧸ (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range) ≤
      n ^ 2 * Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)}) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- The `0`-th powers are trivial, and `K_vˣ` is infinite.
    have h0 : (powMonoidHom 0 : (v.adicCompletion K)ˣ →* _).range = ⊥ := by
      ext x
      simp [eq_comm]
    simp [← Subgroup.index_eq_card, h0]
  have hn' : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have habs : normalizedAbsValue (.inl v) (n : K) =
      ((Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)}) : ℕ) : ℝ)⁻¹ := by
    simpa using normalizedAbsValue_inl_algebraMap_eq_absNorm_zpow v _ hn'
  have hpos := normalizedAbsValue_pos (.inl v) (Nat.cast_ne_zero.2 hn : (n : K) ≠ 0)
  rw [habs, inv_pos] at hpos
  have h := v.card_powerClasses_adicCompletion_mul_normalizedAbsValue_le n
  rw [habs, ← div_eq_mul_inv, div_le_iff₀ hpos] at h
  exact_mod_cast h

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

open TauCeti TauCeti.GlobalNumberFields in
/-- **The power classes at an infinite place.** For `n ≠ 0` and an infinite place `w` of a number
field `K`, `#(K_wˣ ⧸ (K_wˣ)ⁿ) · ‖n‖_w = n · #μ_n(K_w)`, where `‖n‖_w` is `n` at a real place and
`n ^ 2` at a complex place. -/
theorem card_powerClasses_completion_mul_normalizedAbsValue (w : InfinitePlace K) {n : ℕ}
    (hn : n ≠ 0) :
    (Nat.card (w.Completionˣ ⧸ (powMonoidHom n : w.Completionˣ →* _).range) : ℝ) *
        normalizedAbsValue (.inr w) (n : K) =
      n * Nat.card (rootsOfUnity n w.Completion) := by
  have : NeZero n := ⟨hn⟩
  -- The number of power classes and of roots of unity only depend on the field up to isomorphism.
  have hcard {F : Type} [Field F] (e : w.Completion ≃+* F) :
      Nat.card (w.Completionˣ ⧸ (powMonoidHom n : w.Completionˣ →* _).range) =
        Nat.card (Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) := by
    rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card,
      ← Subgroup.index_map_equiv _ (Units.mapEquiv e.toMulEquiv),
      MulEquiv.map_range_powMonoidHom]
  have hroots {F : Type} [Field F] (e : w.Completion ≃+* F) :
      Nat.card (rootsOfUnity n w.Completion) = Nat.card (rootsOfUnity n F) :=
    Nat.card_congr (e.restrictRootsOfUnity n).toEquiv
  rw [normalizedAbsValue_inr, ← norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rcases w.isReal_or_isComplex with hw | hw
  · let e := Completion.ringEquivRealOfIsReal hw
    rw [hw.mult_eq_one, pow_one, hcard e, card_powerClasses_real hn, hroots e, mul_comm]
  · let e := Completion.ringEquivComplexOfIsComplex hw
    rw [hw.mult_eq_two, hcard e, card_powerClasses_of_isAlgClosed hn, hroots e,
      Complex.card_rootsOfUnity]
    push_cast
    ring

end NumberField.InfinitePlace

namespace TauCeti

namespace GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **The product of the local power indices, bounded.** For `n ≠ 0` and a finite set `S` of
finite places of a number field `K`, `∏_{v ∈ S} #(K_vˣ ⧸ (K_vˣ)ⁿ) ≤ n ^ (2 #S + [K : ℚ])`. No
assumption is made on the roots of unity in `K` or on the places in `S`. -/
theorem prod_card_powerClasses_adicCompletion_le (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ}
    (hn : n ≠ 0) :
    ∏ v ∈ S, Nat.card ((v.adicCompletion K)ˣ ⧸
        (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range) ≤
      n ^ (2 * S.card + Module.finrank ℚ K) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpos : 0 < ∏ v ∈ S, normalizedAbsValue (.inl v) (n : K) :=
    Finset.prod_pos fun v _ ↦ normalizedAbsValue_pos _ hnK
  -- The finite part of the product formula bounds the product of the `‖n‖_v` from below.
  have hlow := inv_abs_norm_le_prod_normalizedAbsValue_inl (n : 𝓞 K) S
  have hnorm : Algebra.norm ℚ (algebraMap (𝓞 K) K n) = (n : ℚ) ^ Module.finrank ℚ K := by
    rw [map_natCast, ← map_natCast (algebraMap ℚ K), Algebra.norm_algebraMap]
  rw [hnorm, map_natCast] at hlow
  have hinv : (∏ v ∈ S, normalizedAbsValue (.inl v) (n : K))⁻¹ ≤ (n : ℝ) ^ Module.finrank ℚ K :=
    inv_le_of_inv_le₀ (by positivity) (by simpa using hlow)
  -- The local bounds, multiplied over `S`.
  have hup : (∏ v ∈ S, (Nat.card ((v.adicCompletion K)ˣ ⧸
      (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range) : ℝ)) *
        ∏ v ∈ S, normalizedAbsValue (.inl v) (n : K) ≤ ((n : ℝ) ^ 2) ^ S.card := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const (s := S) ((n : ℝ) ^ 2)]
    exact Finset.prod_le_prod₀
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (normalizedAbsValue_nonneg _ _))
      fun v _ ↦ v.card_powerClasses_adicCompletion_mul_normalizedAbsValue_le n
  rw [← le_div_iff₀ hpos, div_eq_mul_inv] at hup
  have key : _ ≤ (n : ℝ) ^ (2 * S.card + Module.finrank ℚ K) :=
    (hup.trans (mul_le_mul_of_nonneg_left hinv (by positivity))).trans_eq (by ring)
  exact_mod_cast key

/-- **The product of the local power indices.** Let `K` be a number field containing the `n`-th
roots of unity and let `S` be a finite set of finite places of `K` containing every place above a
prime dividing `n`. Then the product of the numbers of `n`-th power classes of the completions of
`K` at the places of `S` and at the infinite places is `n ^ (2 (#S + r₁ + r₂))`, where
`r₁ + r₂` is the number of infinite places. -/
theorem prod_card_powerClasses (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    (∏ v ∈ S,
        Nat.card ((v.adicCompletion K)ˣ ⧸ (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range)) *
      ∏ w : InfinitePlace K,
        Nat.card (w.Completionˣ ⧸ (powMonoidHom n : w.Completionˣ →* _).range) =
      n ^ (2 * (S.card + Fintype.card (InfinitePlace K))) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  -- Each completion contains the image of a primitive `n`-th root of unity of `K`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hfin (v : HeightOneSpectrum (𝓞 K)) : Nat.card (rootsOfUnity n (v.adicCompletion K)) = n :=
    (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective).card_rootsOfUnity
  have hinf (w : InfinitePlace K) : Nat.card (rootsOfUnity n w.Completion) = n :=
    (hζ.map_of_injective (algebraMap K w.Completion).injective).card_rootsOfUnity
  -- The normalized absolute value of `n` is `1` at the finite places outside `S`.
  have hsupp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      normalizedAbsValue (.inl v) (n : K)) ⊆ S := by
    intro v hv
    by_contra hvS
    refine hv ?_
    simpa using (normalizedAbsValue_inl_algebraMap_eq_one_iff v (n : 𝓞 K)).2
      fun h ↦ hvS (hS v h)
  -- The product formula, with the finite part restricted to `S`.
  have hformula : (∏ v ∈ S, normalizedAbsValue (.inl v) (n : K)) *
      ∏ w : InfinitePlace K, normalizedAbsValue (.inr w) (n : K) = 1 := by
    rw [← finprod_eq_prod_of_mulSupport_subset _ hsupp, finprod_normalizedAbsValue_inl hnK]
    simp only [normalizedAbsValue_inr]
    have h0 : |(Algebra.norm ℚ) (n : K)| ≠ 0 := by simpa [Algebra.norm_eq_zero_iff] using hnK
    rw [InfinitePlace.prod_eq_abs_norm, ← Rat.cast_mul, inv_mul_cancel₀ h0, Rat.cast_one]
  -- At every place of `S` and every infinite place the local count is `n ^ 2`.
  have hfin' : ∏ v ∈ S, ((Nat.card ((v.adicCompletion K)ˣ ⧸
      (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range) : ℝ) *
        normalizedAbsValue (.inl v) (n : K)) = ((n : ℝ) ^ 2) ^ S.card := by
    rw [Finset.prod_congr (g := fun _ ↦ (n : ℝ) ^ 2) rfl fun v _ ↦ by
      rw [v.card_powerClasses_adicCompletion_mul_normalizedAbsValue hn, hfin, sq],
      Finset.prod_const]
  have hinf' : ∏ w : InfinitePlace K, ((Nat.card (w.Completionˣ ⧸
      (powMonoidHom n : w.Completionˣ →* _).range) : ℝ) *
        normalizedAbsValue (.inr w) (n : K)) = ((n : ℝ) ^ 2) ^ Fintype.card (InfinitePlace K) := by
    rw [Finset.prod_congr (g := fun _ ↦ (n : ℝ) ^ 2) rfl fun w _ ↦ by
      rw [w.card_powerClasses_completion_mul_normalizedAbsValue hn, hinf, sq],
      Finset.prod_const, Finset.card_univ]
  have h := congrArg₂ (· * ·) hfin' hinf'
  simp only [Finset.prod_mul_distrib] at h
  rw [mul_mul_mul_comm, hformula, mul_one] at h
  exact_mod_cast h.trans (by ring : _ = (n : ℝ) ^ (2 * (S.card + Fintype.card (InfinitePlace K))))

end GlobalNumberFields

end TauCeti
