/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.NumberTheory.Height.SInteger
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.SmallInteger
import TauCeti.NumberTheory.NumberField.InfinitePlace.PrimitiveElement

/-!
# Relative minima of a number field

A *relative minimum* of a number field `K` is a nonzero algebraic integer `α ∈ K` below which, at
every infinite place at once, only `0` lies: an algebraic integer `β` with `w β < w α` at every
infinite place `w` is `0`. Units and their products with roots of unity are relative minima, and
the relative minima of `ℚ` are `1` and `-1`; but a relative minimum need not be a unit (`1 + √3`
in `ℚ(√3)`, of norm `-2`).

Relative minima are the algebraic integers that cannot be shrunk at every infinite place at once,
which is what makes them rigid: a quantity attached to a relative minimum `α` that is an algebraic
integer and smaller than `α` at every infinite place must vanish. Below every nonzero algebraic
integer lies a relative minimum.

Minkowski's theorem places relative minima of small height in boxes elongated at one infinite place
`w₀`: a relative minimum `α` that is at most `e⁻¹` at every infinite place `w ≠ w₀`, of absolute
logarithmic height at most `1 + log |D_K| / (2 [K : ℚ])`. Such an `α` is larger at `w₀` than
elsewhere, so it generates `K` over every subfield `k` that the embedding of `w₀` does not send into
`ℝ` (unless `w₀` is real). This is how a field containing `√-1` is generated over `ℚ(√-1)` by an
algebraic integer of small height.

## Main definitions and results

* `TauCeti.NumberField.IsRelativeMinimum`: relative minima of a number field.
* `TauCeti.NumberField.isRelativeMinimum_coe_of_isUnit`: units are relative minima.
* `TauCeti.NumberField.IsRelativeMinimum.mul_of_isOfFinOrder`,
  `TauCeti.NumberField.isRelativeMinimum_map_iff`: relative minima are preserved by roots of unity
  and by isomorphisms of fields.
* `TauCeti.NumberField.isRelativeMinimum_rat_iff`: the relative minima of `ℚ` are `±1`.
* `TauCeti.NumberField.exists_isRelativeMinimum_forall_le`: every nonzero algebraic integer lies
  above a relative minimum at every infinite place.
* `TauCeti.NumberField.exists_isRelativeMinimum_adjoin_eq_top_absLogHeight_le`: a relative minimum
  of small height that generates `K` over a subfield.
* `TauCeti.NumberField.exists_isRelativeMinimum_adjoin_pair_eq_top_absLogHeight_le`: its form for a
  field containing `√-1`, generated over `ℚ(√-1)`.

## References

* L. Sernau, with Claude, *abc-lean*, GitHub repository `lsernau/abc-lean`, commit
  `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, 2026: `src/Lib/NumberField/House/SmallGenerator.lean`
  (`NumberField.IsRelativeMinimum`, `NumberField.exists_isRelativeMinimum`), whose definition is
  followed here; its proof of the small generator uses an adelic form of Minkowski's theorem in
  place of Mathlib's.
-/

public section

open Module NumberField NumberField.InfinitePlace Real

namespace TauCeti.NumberField

variable {K L : Type*} [Field K] [Field L]

/-- An element `α` of a number field `K` is a **relative minimum** if it is a nonzero algebraic
integer and every algebraic integer `β ∈ K` with `w β < w α` at every infinite place `w` of `K`
is `0`. -/
structure IsRelativeMinimum (α : K) : Prop where
  /-- A relative minimum is an algebraic integer. -/
  isIntegral : IsIntegral ℤ α
  /-- A relative minimum is nonzero. -/
  ne_zero : α ≠ 0
  /-- Only `0` lies below a relative minimum at every infinite place. -/
  eq_zero_of_forall_lt ⦃β : K⦄ : IsIntegral ℤ β → (∀ w : InfinitePlace K, w β < w α) → β = 0

/-- `IsRelativeMinimum` unfolded. -/
theorem isRelativeMinimum_iff {α : K} :
    IsRelativeMinimum α ↔ IsIntegral ℤ α ∧ α ≠ 0 ∧
      ∀ β : K, IsIntegral ℤ β → (∀ w : InfinitePlace K, w β < w α) → β = 0 :=
  ⟨fun h ↦ ⟨h.isIntegral, h.ne_zero, fun _ hβ hlt ↦ h.eq_zero_of_forall_lt hβ hlt⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Units are relative minima.** -/
theorem isRelativeMinimum_coe_of_isUnit [NumberField K] {u : 𝓞 K} (hu : IsUnit u) :
    IsRelativeMinimum (u : K) := by
  refine ⟨u.isIntegral_coe, RingOfIntegers.coe_ne_zero_iff.2 hu.ne_zero, fun β hβ hlt ↦ ?_⟩
  -- Otherwise `β / u` is a nonzero algebraic integer smaller than `1` at every infinite place,
  -- whose norm cannot be a nonzero integer.
  by_contra hβ0
  obtain ⟨v, rfl⟩ := hu
  let b : 𝓞 K := ⟨β, (mem_integralClosure_iff ℤ K).2 hβ⟩ * ↑v⁻¹
  have hb0 : b ≠ 0 :=
    mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.1 (by simpa using hβ0)) (Units.ne_zero _)
  -- `b = β / v` is smaller than `1` at every infinite place.
  have hb : ∀ w : InfinitePlace K, w (b : K) < 1 := fun w ↦ by
    have hv : w ((v : 𝓞 K) : K) * w ((↑v⁻¹ : 𝓞 K) : K) = 1 := by
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← map_mul,
        Units.mul_inv, map_one, map_one]
    have hb' : (b : K) = β * ((↑v⁻¹ : 𝓞 K) : K) := by
      rw [RingOfIntegers.coe_eq_algebraMap]
      exact (map_mul (algebraMap (𝓞 K) K) _ _).trans (by rw [RingOfIntegers.map_mk])
    rw [hb', map_mul, ← hv]
    exact mul_lt_mul_of_pos_right (hlt w)
      (pos_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero _)))
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact (one_le_of_lt_one hb0 fun z _ ↦ hb z).not_gt (hb w)

/-- `1` is a relative minimum. -/
@[simp]
theorem isRelativeMinimum_one [NumberField K] : IsRelativeMinimum (1 : K) := by
  simpa using isRelativeMinimum_coe_of_isUnit (isUnit_one (M := 𝓞 K))

namespace IsRelativeMinimum

variable {α : K}

/-- **A root of unity times a relative minimum is a relative minimum.** -/
theorem mul_of_isOfFinOrder (h : IsRelativeMinimum α) {ζ : K} (hζ : IsOfFinOrder ζ) :
    IsRelativeMinimum (ζ * α) := by
  obtain ⟨n, hn, hζn⟩ := hζ.exists_pow_eq_one
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at hζn
  have hw (w : InfinitePlace K) : w ζ = 1 :=
    (pow_eq_one_iff_of_nonneg (apply_nonneg w ζ) hn.ne').1 (by rw [← map_pow, hζn, map_one])
  have hζi : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [hζn]⟩
  refine ⟨hζi.mul h.isIntegral, mul_ne_zero hζ0 h.ne_zero, fun β hβ hlt ↦ ?_⟩
  exact h.eq_zero_of_forall_lt hβ fun w ↦ by simpa [map_mul, hw] using hlt w

/-- The negative of a relative minimum is a relative minimum. -/
theorem neg (h : IsRelativeMinimum α) : IsRelativeMinimum (-α) := by
  simpa using
    h.mul_of_isOfFinOrder (ζ := -1) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩)

/-- **A field isomorphism carries relative minima to relative minima.** -/
theorem map (h : IsRelativeMinimum α) (e : K ≃+* L) : IsRelativeMinimum (e α) := by
  refine ⟨h.isIntegral.map (e : K →+* L).toIntAlgHom, by simpa using h.ne_zero,
    fun β hβ hlt ↦ ?_⟩
  -- Pull `β` back to `K`, comparing at the infinite places of `K` read through `e.symm`.
  have hβ' : e.symm β = 0 := h.eq_zero_of_forall_lt (hβ.map (e.symm : L →+* K).toIntAlgHom)
    fun w ↦ by simpa [comap_apply] using hlt (w.comap (e.symm : L →+* K))
  simpa using hβ'

end IsRelativeMinimum

/-- Relative minima correspond under a field isomorphism. -/
@[simp]
theorem isRelativeMinimum_map_iff (e : K ≃+* L) {α : K} :
    IsRelativeMinimum (e α) ↔ IsRelativeMinimum α :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

/-- `-α` is a relative minimum exactly when `α` is. -/
@[simp]
theorem isRelativeMinimum_neg_iff {α : K} : IsRelativeMinimum (-α) ↔ IsRelativeMinimum α :=
  ⟨fun h ↦ by simpa using h.neg, IsRelativeMinimum.neg⟩

/-- **The relative minima of `ℚ` are `1` and `-1`.** -/
theorem isRelativeMinimum_rat_iff {q : ℚ} : IsRelativeMinimum q ↔ q = 1 ∨ q = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h.isIntegral
    have hn0 : n ≠ 0 := by simpa using h.ne_zero
    -- If `|n| ≥ 2`, then `1` lies below `n` at the infinite place.
    have hn : |n| ≤ 1 := by
      by_contra hn
      have h1 := h.eq_zero_of_forall_lt isIntegral_one fun w ↦ by
        rw [Rat.infinitePlace_apply, Rat.infinitePlace_apply, abs_one, eq_intCast,
          ← Int.cast_abs]
        exact_mod_cast not_le.1 hn
      exact one_ne_zero h1
    have : n = 1 ∨ n = -1 := by
      have := abs_le.1 hn
      omega
    rcases this with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact isRelativeMinimum_one
    · exact isRelativeMinimum_one.neg

/-- **Every nonzero algebraic integer lies above a relative minimum**: for a nonzero algebraic
integer `β` there is a relative minimum `α` with `w α ≤ w β` at every infinite place `w`. -/
theorem exists_isRelativeMinimum_forall_le [NumberField K] {β : K} (hβ : IsIntegral ℤ β)
    (hβ0 : β ≠ 0) :
    ∃ α : K, IsRelativeMinimum α ∧ ∀ w : InfinitePlace K, w α ≤ w β := by
  classical
  -- The nonzero algebraic integers below `β` form a finite set; take one with least sum of
  -- absolute values at the infinite places.
  let S : Set K := {γ | IsIntegral ℤ γ ∧ γ ≠ 0 ∧ ∀ w : InfinitePlace K, w γ ≤ w β}
  have hS : S.Finite := by
    refine (Embeddings.finite_of_norm_le K ℂ (∑ w : InfinitePlace K, w β)).subset
      fun γ ⟨hγ, _, hγβ⟩ ↦ ⟨hγ, fun φ ↦ ?_⟩
    rw [← apply]
    exact (hγβ _).trans (Finset.single_le_sum (fun w _ ↦ apply_nonneg w β)
      (Finset.mem_univ (mk φ)))
  obtain ⟨α, ⟨hα, hα0, hαβ⟩, hmin⟩ :=
    Set.exists_min_image S (fun γ ↦ ∑ w : InfinitePlace K, w γ) hS ⟨β, hβ, hβ0, fun _ ↦ le_rfl⟩
  refine ⟨α, ⟨hα, hα0, fun γ hγ hlt ↦ ?_⟩, hαβ⟩
  by_contra hγ0
  have hγS : γ ∈ S := ⟨hγ, hγ0, fun w ↦ (hlt w).le.trans (hαβ w)⟩
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ ↦ hlt w).not_ge
    (hmin γ hγS)

/-- **A generating relative minimum of small height.** Let `K` be a number field of degree `n`,
`φ : K →+* ℂ` an embedding defining the infinite place `w₀`, and `k` a subfield of `K` that `φ`
does not send into `ℝ` unless `w₀` is real. Then `K = k(α)` for a relative minimum `α` of `K` with
`w α ≤ e⁻¹` at every infinite place `w ≠ w₀` and absolute logarithmic height
`h(α) ≤ 1 + log |D_K| / (2n)`.

The condition on `k` cannot be dropped: the relative minima of `ℚ(√-5)` are `±1`, which do not
generate it over `ℚ`. -/
theorem exists_isRelativeMinimum_adjoin_eq_top_absLogHeight_le [NumberField K] (φ : K →+* ℂ)
    (k : IntermediateField ℚ K) (hk : ¬(InfinitePlace.mk φ).IsReal → ∃ x ∈ k, (φ x).im ≠ 0) :
    ∃ α : K, IsRelativeMinimum α ∧ IntermediateField.adjoin k {α} = ⊤ ∧
      (∀ w : InfinitePlace K, w ≠ InfinitePlace.mk φ → w α ≤ exp (-1)) ∧
      absLogHeight₁ α ≤ 1 + log |(discr K : ℝ)| / (2 * finrank ℚ K) := by
  classical
  set w₀ := InfinitePlace.mk φ
  set n : ℝ := (finrank ℚ K : ℝ)
  set D : ℝ := log |(discr K : ℝ)|
  have hn : 0 < n := Nat.cast_pos.2 finrank_pos
  have hm : (0 : ℝ) < w₀.mult := Nat.cast_pos.2 mult_pos
  -- The box: `w < exp (c w)`, with `c w₀ = (n + D / 2) / mult w₀` and `c w = -1` elsewhere.
  set c : InfinitePlace K → ℝ := fun w ↦ (if w = w₀ then (n + D / 2) / w₀.mult + 1 else 0) - 1
  have hc : ∑ w, (w.mult : ℝ) * c w = D / 2 + w₀.mult := by
    simp only [c, mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Nat.cast_sum, sum_mult_eq, mul_add, mul_div_cancel₀ _ hm.ne']
    ring
  have hbox : √|(discr K : ℝ)| < ∏ w, exp (c w) ^ w.mult := by
    have hd : 0 < |(discr K : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd]
    simp_rw [← exp_natCast_mul, ← exp_sum, hc]
    exact exp_lt_exp.2 (by linarith)
  obtain ⟨β, hβ0, hβ⟩ :=
    exists_ne_zero_forall_infinitePlace_lt_of_sqrt_abs_discr_lt (fun _ ↦ (exp_pos _).le) hbox
  obtain ⟨α, hα, hαβ⟩ := exists_isRelativeMinimum_forall_le β.isIntegral_coe
    (RingOfIntegers.coe_ne_zero_iff.2 hβ0)
  have hlt (w : InfinitePlace K) : w α < exp (c w) := (hαβ w).trans_lt (hβ w)
  have hsmall (w : InfinitePlace K) (hw : w ≠ w₀) : w α < exp (-1) := by
    simpa [c, hw] using hlt w
  have hsmall' (w : InfinitePlace K) (hw : w ≠ w₀) : w α < 1 :=
    (hsmall w hw).trans (Real.exp_lt_one_iff.2 (by norm_num))
  -- `α` is at least `1` at `w₀`, as its norm is a nonzero integer.
  have hone : 1 ≤ w₀ α :=
    one_le_of_lt_one (a := ⟨α, (mem_integralClosure_iff ℤ K).2 hα.isIntegral⟩)
      (RingOfIntegers.coe_ne_zero_iff.1 (by simpa using hα.ne_zero))
      fun w hw ↦ hsmall' w hw
  refine ⟨α, hα, adjoin_simple_eq_top_of_forall_infinitePlace_lt φ k hk fun w hw ↦
    (hsmall' w hw).trans_le hone, fun w hw ↦ (hsmall w hw).le, ?_⟩
  rw [absLogHeight₁_eq_of_forall_le_one hα.isIntegral w₀ fun w hw ↦ (hsmall' w hw).le,
    posLog_eq_log (hone.trans (le_abs_self _))]
  -- `mult w₀ · log (w₀ α) < mult w₀ · c w₀ = n + D / 2`.
  have hlog : w₀.mult * log (w₀ α) ≤ n + D / 2 := by
    have := (log_lt_iff_lt_exp (by linarith)).2 (hlt w₀)
    simp only [c, ↓reduceIte, add_sub_cancel_right] at this
    rw [lt_div_iff₀ hm, mul_comm] at this
    exact this.le
  rw [div_le_iff₀ hn]
  calc _ ≤ n + D / 2 := hlog
    _ = _ := by field_simp

/-- **A generating relative minimum of small height in a field containing `√-1`.** If a number
field `K` of degree `n` contains `i` with `i ^ 2 = -1`, then `K = ℚ(i, α)` for a relative minimum
`α` of `K` with `h(α) ≤ 8 (1 + log n) + log |D_K| / n + 1`. -/
theorem exists_isRelativeMinimum_adjoin_pair_eq_top_absLogHeight_le [NumberField K] {i : K}
    (hi : i ^ 2 = -1) :
    ∃ α : K, IsRelativeMinimum α ∧ IntermediateField.adjoin ℚ {i, α} = ⊤ ∧
      absLogHeight₁ α ≤ 8 * (1 + log (finrank ℚ K)) + log |(discr K : ℝ)| / finrank ℚ K + 1 := by
  let φ : K →+* ℂ := (Classical.arbitrary (InfinitePlace K)).embedding
  -- `φ i = ±√-1` is not real.
  have hk : ∃ x ∈ IntermediateField.adjoin ℚ {i}, (φ x).im ≠ 0 := by
    refine ⟨i, IntermediateField.mem_adjoin_simple_self ℚ i, fun him ↦ ?_⟩
    have h := congrArg Complex.re (congrArg φ hi)
    simp [sq, Complex.mul_re, him] at h
    nlinarith [mul_self_nonneg (φ i).re]
  obtain ⟨α, hα, hgen, -, hh⟩ :=
    exists_isRelativeMinimum_adjoin_eq_top_absLogHeight_le φ _ fun _ ↦ hk
  refine ⟨α, hα, ?_, hh.trans ?_⟩
  · rw [← IntermediateField.adjoin_simple_adjoin_simple, hgen,
      IntermediateField.restrictScalars_top]
  · have hn : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
    have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
    have hD : 0 ≤ log |(discr K : ℝ)| := log_nonneg hd
    have hlog : 0 ≤ log (finrank ℚ K : ℝ) := log_nonneg hn
    have : log |(discr K : ℝ)| / (2 * finrank ℚ K) ≤ log |(discr K : ℝ)| / finrank ℚ K :=
      div_le_div_of_nonneg_left hD (by linarith) (by linarith)
    linarith

end TauCeti.NumberField
