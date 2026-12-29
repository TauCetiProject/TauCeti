/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.QuantumGroups.TwoSidedBoson.Basic
import TauCeti.Algebra.Field.GeomSum
import TauCeti.QuantumGroups.QuantumInteger.FiniteOrder

/-!
# Decomposing the kernel of the left removal operator into strings

For a two-sided boson action with parameter `p`, let `κ_s = TauCeti.TwoSidedBoson.adString c s` be
the vectors built from a vector `c` with the operator `r - l S`. Suppose that `p` is not a root of
unity and that `r - l S` is locally nilpotent on the kernel of the left removal operator `L`. This
file shows that every weight vector of this kernel that is killed by a power of the right removal
operator `R` is a sum of vectors `κ_s (c s)` with `c s` primitive.

In the half algebra the nilpotence comes from the quantum Serre relations. The parameter `p = 0` is
allowed; in this case the statement says that `x` is primitive.

## Main definitions

* `TauCeti.TwoSidedBoson.IsAdLocallyNilpotentOnKer`: `r - l S` is locally nilpotent on the
  kernel of `L`.

## Main results

In all of them `M.IsAdLocallyNilpotentOnKer` holds. The first three assume that `p` is not a root of
unity, and the last two that `M` has Kashiwara's operators for the left strings.

* `TauCeti.TwoSidedBoson.IsAdLocallyNilpotentOnKer.eq_zero_of_isPrimitive`: primitive vectors of
  negative weight vanish.
* `TauCeti.TwoSidedBoson.IsAdLocallyNilpotentOnKer.adString_eq_zero`: `κ_(m+1) = 0` for a
  primitive vector of weight `m ≥ 0`.
* `TauCeti.TwoSidedBoson.IsAdLocallyNilpotentOnKer.exists_eq_sum_adString`: the decomposition.
* `TauCeti.TwoSidedBoson.IsStringOperators.eq_zero_of_isPrimitive`,
  `TauCeti.TwoSidedBoson.IsStringOperators.adString_eq_zero`: the first two results for every `p`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3, for the decomposition of a module over the boson algebra of one side.

The decomposition of the kernel of one removal operator under the operators of the other side is
proved here directly from the relations.
-/

public section

noncomputable section

namespace TauCeti

namespace TwoSidedBoson

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K}

/-- `r - l S` is locally nilpotent on the kernel of the left removal operator. -/
def IsAdLocallyNilpotentOnKer (M : TwoSidedBoson p V) : Prop :=
  ∀ x, M.removeLeft x = 0 → ∃ n, ((M.mulRight - M.mulLeft * M.scale) ^ n) x = 0

theorem isAdLocallyNilpotentOnKer_iff {M : TwoSidedBoson p V} : M.IsAdLocallyNilpotentOnKer ↔
    ∀ x, M.removeLeft x = 0 → ∃ n, ((M.mulRight - M.mulLeft * M.scale) ^ n) x = 0 := Iff.rfl

variable {M : TwoSidedBoson p V}

namespace IsAdLocallyNilpotentOnKer

/-- A vector `x` of negative weight in the kernel of `L` with `p⁻² (r - l S) (R x) = 0`
vanishes. -/
private theorem eq_zero_of_neg (h : M.IsAdLocallyNilpotentOnKer) (hp : ¬IsOfFinOrder p) {x : V}
    {w : ℤ} (hw : w < 0) (hL : M.removeLeft x = 0) (hx : M.scale x = p ^ w • x)
    (hR : p ^ (-2 : ℤ) • (M.mulRight - M.mulLeft * M.scale) (M.removeRight x) = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := isAdLocallyNilpotentOnKer_iff.1 h x hL
  rw [pow_apply_eq_iterate] at hn
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    have h1 := removeRight_ad_iterate_succ hR hx n
    rw [hn, map_zero, eq_comm, smul_eq_zero] at h1
    exact ih (h1.resolve_left (geom_sum_zpow_mul_one_sub_ne_zero hp (by norm_num) (by omega)))

/-- Primitive vectors of negative weight vanish. -/
theorem eq_zero_of_isPrimitive (h : M.IsAdLocallyNilpotentOnKer) (hp : ¬IsOfFinOrder p) {c : V}
    {w : ℤ} (hw : w < 0) (hc : M.IsPrimitive w c) : c = 0 :=
  h.eq_zero_of_neg hp hw hc.removeLeft_eq_zero hc.scale_eq
    (by rw [hc.removeRight_eq_zero, map_zero, smul_zero])

/-- For a primitive vector of weight `m ≥ 0`, the vector `κ_(m+1)` vanishes. -/
theorem adString_eq_zero (h : M.IsAdLocallyNilpotentOnKer) (hp : ¬IsOfFinOrder p) {c : V} {m : ℕ}
    (hc : M.IsPrimitive m c) : M.adString c (m + 1) = 0 :=
  h.eq_zero_of_isPrimitive hp (by omega) hc.adString_succ

end IsAdLocallyNilpotentOnKer

namespace IsStringOperators

variable {F E : Module.End K V}

/-- If the left strings have operators `F` and `E`, then primitive vectors of negative weight
vanish, for every `p`. -/
theorem eq_zero_of_isPrimitive (hFE : M.IsStringOperators F E) (h : M.IsAdLocallyNilpotentOnKer)
    {c : V} {w : ℤ} (hw : w < 0) (hc : M.IsPrimitive w c) : c = 0 := by
  by_contra h0
  exact h0 (h.eq_zero_of_isPrimitive (isGenericQuantumParameter_iff_ne_zero_and_not_isOfFinOrder.1
    (hFE.isGenericQuantumParameter hc.removeLeft_eq_zero h0)).2 hw hc)

/-- If the left strings have operators `F` and `E`, then the vector `κ_(m+1)` vanishes for a
primitive vector of weight `m ≥ 0`, for every `p`. -/
theorem adString_eq_zero (hFE : M.IsStringOperators F E) (h : M.IsAdLocallyNilpotentOnKer)
    {c : V} {m : ℕ} (hc : M.IsPrimitive m c) : M.adString c (m + 1) = 0 := by
  rcases eq_or_ne c 0 with rfl | h0
  · exact M.adString_zero_left _
  · exact h.adString_eq_zero (isGenericQuantumParameter_iff_ne_zero_and_not_isOfFinOrder.1
      (hFE.isGenericQuantumParameter hc.removeLeft_eq_zero h0)).2 hc

end IsStringOperators

/-- The factor in `R κ_(s+1) = u κ_s` for a primitive vector of weight `w + 2(s + 1)`. -/
private def removalFactor (p : K) (w : ℤ) (s : ℕ) : K :=
  p ^ (-s : ℤ) * (1 - p ^ (2 * (w + 2 * (s + 1 : ℕ) - s)))

/-- For `p ≠ 0`, the factor vanishes exactly for primitive vectors of weight `s`. -/
private theorem removalFactor_eq_zero_iff (h0 : p ≠ 0) (hp : ¬IsOfFinOrder p) {w : ℤ} {s : ℕ} :
    removalFactor p w s = 0 ↔ w + 2 * (s + 1 : ℕ) = s := by
  rw [removalFactor, mul_eq_zero_iff_left (zpow_ne_zero _ h0), sub_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, sub_self, mul_zero, zpow_zero]⟩
  by_contra hne
  exact hp (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, by omega, h.symm⟩)

open Classical in
/-- Let `R x = ∑ κ_s (d s)` with `d s` primitive. The vector `x - ∑ κ_(s+1) (u_s⁻¹ d s)` is in the
kernel of `L`, has the weight of `x`, and `R` maps it to the sum of the `κ_s (d s)` with
`u_s = 0`. -/
private theorem sub_sum_adString (hp : ∀ n, quantumFactorial p n ≠ 0) {j : ℕ} {x : V} {w : ℤ}
    (hL : M.removeLeft x = 0) (hx : M.scale x = p ^ w • x) {d : ℕ → V}
    (hd : ∀ s : ℕ, M.IsPrimitive (w + 2 * (s + 1 : ℕ)) (d s))
    (hsum : M.removeRight x = ∑ s ∈ range j, M.adString (d s) s) {y : V}
    (hy : y = x - ∑ s ∈ range j, M.adString ((removalFactor p w s)⁻¹ • d s) (s + 1)) :
    M.removeLeft y = 0 ∧ M.scale y = p ^ w • y ∧ M.removeRight y =
      ∑ s ∈ range j, if removalFactor p w s = 0 then M.adString (d s) s else 0 := by
  subst hy
  have hprim (s : ℕ) := (hd s).smul (removalFactor p w s)⁻¹
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_sub, map_sum, hL, zero_sub, neg_eq_zero]
    exact sum_eq_zero fun s _ => removeLeft_adString (hprim s).removeLeft_eq_zero _
  · simp only [map_sub, map_sum, hx, smul_sub, smul_sum]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [scale_adString (hprim s).scale_eq, add_sub_cancel_right]
  · simp only [map_sub, map_sum]
    rw [hsum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [removeRight_adString_succ (hp _) (hprim s).removeRight_eq_zero (hprim s).scale_eq,
      ← removalFactor, adString_smul, smul_smul]
    split_ifs with hs
    · simp [hs]
    · rw [mul_inv_cancel₀ hs, one_smul, sub_self]

open Classical in
/-- A vector `y` of weight `w` in the kernel of `L`, whose image under `R` is the sum of the
`κ_s (d s)` with `u_s = 0`, is primitive, and it is zero if `w < 0`. -/
private theorem IsAdLocallyNilpotentOnKer.isPrimitive_of_removeRight_eq_sum
    (h : M.IsAdLocallyNilpotentOnKer) (h0 : p ≠ 0) (hp : ¬IsOfFinOrder p) {j : ℕ} {w : ℤ}
    {d : ℕ → V} (hd : ∀ s : ℕ, M.IsPrimitive (w + 2 * (s + 1 : ℕ)) (d s)) {y : V}
    (hL : M.removeLeft y = 0) (hS : M.scale y = p ^ w • y) (hR : M.removeRight y =
      ∑ s ∈ range j, if removalFactor p w s = 0 then M.adString (d s) s else 0) :
    M.IsPrimitive w y ∧ (w < 0 → y = 0) := by
  -- `r - l S` kills `R y`: it maps `κ_s (d s)` to a multiple of `κ_(s+1) (d s)`, and this is `0` if
  -- `d s` has weight `s`.
  have hA : (M.mulRight - M.mulLeft * M.scale) (M.removeRight y) = 0 := by
    rw [hR, map_sum]
    refine sum_eq_zero fun s _ => ?_
    split_ifs with hs
    · have hm := hd s
      rw [(removalFactor_eq_zero_iff h0 hp).1 hs] at hm
      have h1 := h.adString_eq_zero hp hm
      rw [adString_succ, smul_eq_zero] at h1
      rw [LinearMap.sub_apply, mul_apply_eq_comp]
      refine h1.resolve_left (inv_ne_zero (quantumInteger_ne_zero ?_ (by omega)))
      exact isGenericQuantumParameter_iff_ne_zero_and_not_isOfFinOrder.2 ⟨h0, hp⟩
    · rw [map_zero]
  have hw (hw : w < 0) : y = 0 := h.eq_zero_of_neg hp hw hL hS (by rw [hA, smul_zero])
  refine ⟨⟨hL, ?_, hS⟩, hw⟩
  rcases lt_or_ge w 0 with hw' | hw'
  · rw [hw hw', map_zero]
  · rw [hR]
    refine sum_eq_zero fun s _ => ite_eq_right fun hs => ?_
    have := (removalFactor_eq_zero_iff h0 hp).1 hs
    omega

/-- The case `p = 0` of the decomposition: the vector itself is primitive. -/
private theorem IsAdLocallyNilpotentOnKer.exists_eq_sum_adString_of_eq_zero
    (h : M.IsAdLocallyNilpotentOnKer) (h0 : p = 0) (j : ℕ) {x : V} {w : ℤ}
    (hL : M.removeLeft x = 0) (hx : M.scale x = p ^ w • x) :
    ∃ c : ℕ → V, (∀ s : ℕ, M.IsPrimitive (w + 2 * s) (c s)) ∧ (∀ s : ℕ, w + 2 * s < s → c s = 0) ∧
      x = ∑ s ∈ range (j + 1), M.adString (c s) s := by
  subst h0
  have hp : ¬IsOfFinOrder (0 : K) := fun h1 => by simpa using h1.isUnit
  -- If `w ≠ 0`, then `S x = 0`, and `x = 0` by nilpotence. If `w = 0`, then `S x = x`, and
  -- `R S = 0`.
  have hR : M.removeRight x = 0 := by
    rcases eq_or_ne w 0 with rfl | hw
    · have h1 := M.removeRight_scale x
      rwa [hx, zpow_zero, one_smul, zero_zpow _ (by norm_num), zero_smul] at h1
    · have hx' : M.scale x = (0 : K) ^ (-1 : ℤ) • x := by
        rw [hx, zero_zpow _ hw, zero_zpow _ (by norm_num)]
      rw [h.eq_zero_of_neg hp (by norm_num) hL hx'
        (by rw [zero_zpow _ (by norm_num), zero_smul]), map_zero]
  have hc : M.IsPrimitive w x := ⟨hL, hR, hx⟩
  refine ⟨Pi.single 0 x, ?_, ?_, ?_⟩
  · rintro (_ | s)
    · simpa using hc
    · simp
  · rintro (_ | s) hs
    · simpa using h.eq_zero_of_isPrimitive hp (by simpa using hs) hc
    · simp
  · rw [sum_range_succ', sum_eq_zero (by simp)]
    simp

/-- **The kernel of `L` is the sum of the strings `κ_s`.** Let `p` be not a root of unity and let
`r - l S` be locally nilpotent on the kernel of `L`. A vector of weight `w` in the kernel of `L`,
killed by `Rʲ`, is `∑ κ_s (c s)` with `c s` primitive of weight `w + 2s`, and zero if
`w + 2s < s`. -/
theorem IsAdLocallyNilpotentOnKer.exists_eq_sum_adString (h : M.IsAdLocallyNilpotentOnKer)
    (hp : ¬IsOfFinOrder p) (j : ℕ) {x : V} {w : ℤ} (hL : M.removeLeft x = 0)
    (hx : M.scale x = p ^ w • x) (hR : (M.removeRight ^ j) x = 0) :
    ∃ c : ℕ → V, (∀ s : ℕ, M.IsPrimitive (w + 2 * s) (c s)) ∧ (∀ s : ℕ, w + 2 * s < s → c s = 0) ∧
      x = ∑ s ∈ range j, M.adString (c s) s := by
  induction j generalizing x w with
  | zero => exact ⟨0, fun s => M.isPrimitive_zero _, fun _ _ => rfl, by simpa using hR⟩
  | succ j ih =>
    rcases eq_or_ne p 0 with h0 | h0
    · exact h.exists_eq_sum_adString_of_eq_zero h0 j hL hx
    obtain ⟨d, hd, hd0, hsum⟩ := ih (x := M.removeRight x) (w := w + 2)
      (by rw [M.removeLeft_removeRight, hL, map_zero]) (scale_removeRight h0 hx)
      (by rwa [pow_succ, mul_apply_eq_comp] at hR)
    have hw (s : ℕ) : w + 2 + 2 * (s : ℤ) = w + 2 * (s + 1 : ℕ) := by push_cast; ring
    simp only [hw] at hd hd0
    obtain ⟨y, hy⟩ : ∃ y, y = x - ∑ s ∈ range j,
      M.adString ((removalFactor p w s)⁻¹ • d s) (s + 1) := ⟨_, rfl⟩
    obtain ⟨hyL, hyS, hyR⟩ := sub_sum_adString
      (quantumFactorial_ne_zero
        (isGenericQuantumParameter_iff_ne_zero_and_not_isOfFinOrder.2 ⟨h0, hp⟩))
      hL hx hd hsum hy
    obtain ⟨hyc, hyw⟩ := h.isPrimitive_of_removeRight_eq_sum h0 hp hd hyL hyS hyR
    refine ⟨fun s => Nat.casesOn s y fun s => (removalFactor p w s)⁻¹ • d s, ?_, ?_, ?_⟩
    · rintro (_ | s)
      exacts [by simpa using hyc, (hd s).smul _]
    · rintro (_ | s) hs
      · exact hyw (by simpa using hs)
      · by_cases hs' : w + 2 * (s + 1 : ℕ) < s
        · simp [hd0 s hs']
        · simp [(removalFactor_eq_zero_iff h0 hp).2 (show w + 2 * (s + 1 : ℕ) = s by omega)]
    · rw [sum_range_succ']
      simp [hy]

end TwoSidedBoson

end TauCeti
