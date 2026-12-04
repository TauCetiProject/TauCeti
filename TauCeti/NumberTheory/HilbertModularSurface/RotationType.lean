/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung
public import TauCeti.LowDimTopology.Plumbing.String

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.DivMod

/-!
# Rotation types, Hirzebruch–Jung strings and local Chern cycles

A cyclic quotient surface singularity `ℂ² / ⟨(ζ_q, ζ_q^r)⟩`, with `ζ_q = exp(2πi/q)` and `r`
prime to `q`, has **type** `(q; 1, r)`. These are the singularities of a Hilbert modular surface
at its elliptic points. The minimal resolution of a singularity of type `(q; 1, r)` replaces it
by a string of smooth rational curves `C₁, …, Cₗ` with `Cᵢ² = -bᵢ`, where
`q / r = [[b₁, …, bₗ]]` is the Hirzebruch–Jung continued fraction. The canonical class of the
resolution differs from the pullback of the canonical class of the singular surface by the
**local Chern cycle** `Z = ∑ᵢ (xᵢ + yᵢ - 1) Cᵢ`, where the points `Pᵢ = (xᵢ, yᵢ)` are given by
`P₀ = (1, 0)`, `P₁ = (r / q, 1 / q)`, `Pᵢ₊₁ = bᵢ Pᵢ - Pᵢ₋₁`. Its self-intersection
`c(q; 1, r) = Z · Z` and the length `ℓ(q; 1, r)` are the local contributions of an elliptic point
of type `(q; 1, r)` to Hirzebruch's formulas for `c₁²` and `c₂` of a Hilbert modular surface.

This file constructs these data from the arithmetic of the type alone. The key facts are that
`P_{ℓ+1} = (0, 1)`, so that the coefficients of `Z` vanish one step beyond both ends of the
string, and the adjunction equations `Z · Cⱼ = bⱼ - 2`, which characterize `Z` because the string
is negative definite. Swapping the two tangent directions replaces `r` by its inverse modulo `q`,
reverses the string, and leaves `c` and `ℓ` unchanged.

## Main definitions

* `TauCeti.RotationType`: a type `(q; 1, r)` with `q ≥ 2`, `r < q` and `r` prime to `q`.
* `TauCeti.RotationType.hjString`, `TauCeti.RotationType.resolutionLength`: the digits
  `[b₁, …, bₗ]` of `q / r` and their number `ℓ(q; 1, r)`.
* `TauCeti.RotationType.chernPoint`: the points `Pᵢ`.
* `TauCeti.RotationType.chernCoefficients`: the coefficients `xᵢ + yᵢ - 1` of `Z` on the curves
  of the string `TauCeti.stringPlumbing t.hjString`.
* `TauCeti.RotationType.localChernSelfIntersection`: `c(q; 1, r) = Z · Z`.
* `TauCeti.RotationType.IsSwap`: `(q; 1, r)` and `(q; 1, r')` with `r r' ≡ 1 mod q`, the same
  singularity with its tangent factors swapped.

## Main results

* `TauCeti.RotationType.isNegativeDefinite_stringPlumbing`: the resolution string is negative
  definite.
* `TauCeti.RotationType.chernPoint_length_add_one`: `P_{ℓ+1} = (0, 1)`.
* `TauCeti.RotationType.intersectionMatrix_mulVec_chernCoefficients`: the adjunction equations
  `Z · Cⱼ = bⱼ - 2`.
* `TauCeti.RotationType.intersectionMatrix_mulVec_eq_iff_eq_chernCoefficients`: they determine
  `Z`.
* `TauCeti.RotationType.localChernSelfIntersection_eq_sum`: `Z · Z = ∑ⱼ zⱼ (bⱼ - 2)`.
* `TauCeti.RotationType.IsSwap.hjString_eq`, `TauCeti.RotationType.IsSwap.resolutionLength_eq`,
  `TauCeti.RotationType.IsSwap.localChernSelfIntersection_eq`: a swap reverses the string and
  preserves `ℓ` and `c`.
* `TauCeti.RotationType.resolutionLength_of_r_eq_q_sub_one`,
  `TauCeti.RotationType.localChernSelfIntersection_of_r_eq_q_sub_one`: `ℓ(q; 1, q - 1) = q - 1` and
  `c(q; 1, q - 1) = 0`, the `A_{q-1}` singularity.
* `TauCeti.RotationType.hjString_of_r_eq_one`,
  `TauCeti.RotationType.localChernSelfIntersection_of_r_eq_one`: the string of `(q; 1, 1)` is
  `[q]`, so `ℓ = 1`, and `c(q; 1, 1) = -(q - 2)² / q`.
* `TauCeti.RotationType.localChernSelfIntersection_of_q_eq_five_of_r_eq_two`,
  `TauCeti.RotationType.localChernSelfIntersection_of_q_eq_five_of_r_eq_three`,
  `TauCeti.RotationType.localChernSelfIntersection_of_q_eq_twelve_of_r_eq_five`,
  `TauCeti.RotationType.localChernSelfIntersection_of_q_eq_twelve_of_r_eq_seven`: the values
  `c(5; 1, 2) = c(5; 1, 3) = -2/5`, `c(12; 1, 5) = -1` and `c(12; 1, 7) = -4/3`.

## References

* E. Assaf, A. Babei, B. Breen, E. Costa, J. Duque-Rosero, A. Horawa, J. Kieffer, A. Kulkarni,
  G. Molnar, S. Schiavone, J. Voight, *A database of basic numerical invariants of Hilbert
  modular surfaces*, Contemp. Math. 796 (2024), §4.4, equation (4.4.1).
* G. van der Geer, *Hilbert Modular Surfaces*, Springer (1988), Chapter II, §6.
* F. Hirzebruch, *Hilbert modular surfaces*, L'Enseignement Mathématique 19 (1973), §3.
* W. Fulton, *Introduction to Toric Varieties*, Princeton Univ. Press (1993), §2.6.
-/

open scoped Matrix

public section

namespace TauCeti

open HirzebruchJung

/-- A **rotation type** `(q; 1, r)`: the type of the cyclic quotient singularity
`ℂ² / ⟨(ζ_q, ζ_q^r)⟩`, with `q ≥ 2` and `0 < r < q` prime to `q`. A generator of the cyclic group
acts on the two tangent directions by `ζ_q` and `ζ_q^r`; the order of the two directions is part
of the data. -/
@[ext]
structure RotationType where
  /-- The order of the cyclic group. -/
  q : ℕ
  /-- The exponent of the rotation factor on the second tangent direction. -/
  r : ℕ
  /-- The group is nontrivial. -/
  two_le_q : 2 ≤ q
  /-- The exponent is reduced modulo `q`. -/
  r_lt_q : r < q
  /-- The rotation factor `ζ_q^r` is again a primitive `q`-th root of unity. -/
  coprime : r.Coprime q

namespace RotationType

variable (t : RotationType)

theorem r_pos : 0 < t.r := by
  rcases Nat.eq_zero_or_pos t.r with h | h
  · have hc := t.coprime
    rw [h, Nat.coprime_zero_left] at hc
    have := t.two_le_q
    omega
  · exact h

/-! ### The Hirzebruch–Jung string -/

/-- The **Hirzebruch–Jung string** `[b₁, …, bₗ]` of the type `(q; 1, r)`: the minus continued
fraction digits of `q / r`. The minimal resolution has a curve of self-intersection `-bᵢ` for
each digit. -/
def hjString : List ℕ := hjExpansion t.q t.r

theorem hjString_def : t.hjString = hjExpansion t.q t.r := (rfl)

/-- The **resolution length** `ℓ(q; 1, r)`: the number of curves in the minimal resolution. -/
def resolutionLength : ℕ := hjLength t.q t.r

@[simp]
theorem resolutionLength_eq_length : t.resolutionLength = t.hjString.length :=
  hjLength_eq_length _ _

theorem two_le_of_mem_hjString {b : ℕ} (hb : b ∈ t.hjString) : 2 ≤ b :=
  two_le_of_mem_hjExpansion hb

theorem hjString_ne_nil : t.hjString ≠ [] :=
  hjExpansion_ne_nil t.r_pos t.r_lt_q

theorem resolutionLength_pos : 0 < t.resolutionLength :=
  hjLength_pos t.r_pos t.r_lt_q

/-- The resolution string of a rotation type is negative definite, as it must be for an
exceptional configuration. -/
theorem isNegativeDefinite_stringPlumbing : (stringPlumbing t.hjString).IsNegativeDefinite :=
  TauCeti.isNegativeDefinite_stringPlumbing fun _ => t.two_le_of_mem_hjString

/-! ### The points `Pᵢ` -/

/-- The points `P₀ = (1, 0)`, `P₁ = (r / q, 1 / q)`, `Pᵢ₊₁ = bᵢ Pᵢ - Pᵢ₋₁` of the type `(q; 1, r)`,
meaningful for `0 ≤ i ≤ ℓ + 1` (past `ℓ + 1` the sequence is totalized). They are the lattice
points of `ℤ² + ℤ (r / q, 1 / q)` spanning the rays of the toric resolution of the positive
quadrant; the coordinates of `P_{i+1}` give the coefficient of the `i`-th curve in the local Chern
cycle. -/
def chernPoint : ℕ → ℚ × ℚ :=
  hjSeq t.hjString (1, 0) ((t.r : ℚ) / t.q, 1 / (t.q : ℚ))

theorem chernPoint_def :
    t.chernPoint = hjSeq t.hjString (1, 0) ((t.r : ℚ) / t.q, 1 / (t.q : ℚ)) := (rfl)

@[simp]
theorem chernPoint_zero : t.chernPoint 0 = (1, 0) :=
  hjSeq_zero _ _ _

@[simp]
theorem chernPoint_one : t.chernPoint 1 = ((t.r : ℚ) / t.q, 1 / (t.q : ℚ)) :=
  hjSeq_one _ _ _

theorem chernPoint_add_two {i : ℕ} (h : i < t.hjString.length) :
    t.chernPoint (i + 2) = t.hjString[i] • t.chernPoint (i + 1) - t.chernPoint i :=
  hjSeq_add_two h _ _

/-- The points have denominator `q`: `q Pᵢ` is the integral solution `(Xᵢ, Yᵢ)` of the recurrence
with `(X₀, Y₀) = (q, 0)` and `(X₁, Y₁) = (r, 1)`. -/
theorem chernPoint_eq (i : ℕ) :
    t.chernPoint i = (((hjSeq t.hjString (t.q : ℤ) t.r i : ℤ) : ℚ) / t.q,
      ((hjSeq t.hjString (0 : ℤ) 1 i : ℤ) : ℚ) / t.q) := by
  have hq : (t.q : ℚ) ≠ 0 := by have := t.two_le_q; positivity
  let f : ℤ →+ ℚ := (AddMonoidHom.mulLeft ((t.q : ℚ)⁻¹)).comp (Int.castAddHom ℚ)
  have hX := map_hjSeq f t.hjString (t.q : ℤ) t.r i
  have hY := map_hjSeq f t.hjString (0 : ℤ) 1 i
  have hP₁ := map_hjSeq (AddMonoidHom.fst ℚ ℚ) t.hjString (1, 0)
    ((t.r : ℚ) / t.q, 1 / (t.q : ℚ)) i
  have hP₂ := map_hjSeq (AddMonoidHom.snd ℚ ℚ) t.hjString (1, 0)
    ((t.r : ℚ) / t.q, 1 / (t.q : ℚ)) i
  simp only [f, AddMonoidHom.coe_comp, Function.comp_apply, Int.cast_natCast,
    AddMonoidHom.coe_mulLeft, Int.cast_zero, mul_zero, Int.cast_one, mul_one,
    inv_mul_cancel₀ hq, Int.coe_castAddHom] at hX hY
  simp only [AddMonoidHom.coe_fst, AddMonoidHom.coe_snd] at hP₁ hP₂
  refine Prod.ext ?_ ?_
  · rw [chernPoint, hP₁]
    simp only [div_eq_inv_mul]
    rw [hX]
  · rw [chernPoint, hP₂]
    simp only [div_eq_inv_mul, mul_one]
    rw [hY]

/-- **The last point.** One step after the end of the string the points reach
`P_{ℓ+1} = (0, 1)`. -/
theorem chernPoint_length_add_one : t.chernPoint (t.hjString.length + 1) = (0, 1) := by
  -- The remainders of the Hirzebruch–Jung algorithm end at `gcd(q, r) = 1` and then `0`, and the
  -- determinant of two solutions of the recurrence is constant.
  have hq : (t.q : ℚ) ≠ 0 := by have := t.two_le_q; positivity
  have hX₁ := hjSeq_hjExpansion_length_add_one t.r_lt_q
  have hX₀ := hjSeq_hjExpansion_length t.r_lt_q
  have hdet := hjSeq_mul_sub_mul (le_refl (hjExpansion t.q t.r).length) (t.q : ℤ) t.r 0 1
  rw [hX₀, hX₁, Nat.Coprime.gcd_eq_one t.coprime.symm, Nat.cast_one] at hdet
  rw [chernPoint_eq, hjString_def, hX₁]
  have hY : hjSeq (hjExpansion t.q t.r) (0 : ℤ) 1 ((hjExpansion t.q t.r).length + 1) = t.q := by
    linear_combination hdet
  rw [hY]
  simp [hq]

/-! ### The local Chern cycle -/

/-- The coefficients `zᵢ = xᵢ + yᵢ - 1` of the **local Chern cycle** `Z = ∑ᵢ zᵢ Cᵢ` on the curves of
the resolution string, indexed from `0`, so that the coefficient of the sphere `i` is read from
the point `P_{i+1}`. -/
def chernCoefficients : Fin t.hjString.length → ℚ := fun i =>
  (t.chernPoint (i + 1)).1 + (t.chernPoint (i + 1)).2 - 1

theorem chernCoefficients_apply (i : Fin t.hjString.length) :
    t.chernCoefficients i = (t.chernPoint (i + 1)).1 + (t.chernPoint (i + 1)).2 - 1 := (rfl)

/-- **The adjunction equations** `Z · Cⱼ = bⱼ - 2 = -2 - Cⱼ²`. -/
theorem intersectionMatrix_mulVec_chernCoefficients :
    (stringPlumbing t.hjString).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
        t.chernCoefficients = fun j => ((t.hjString[j] : ℕ) : ℚ) - 2 := by
  set f : ℕ → ℚ := fun k => (t.chernPoint k).1 + (t.chernPoint k).2 - 1 with hf
  have h₀ : f 0 = 0 := by simp [hf]
  have hℓ : f (t.hjString.length + 1) = 0 := by simp [hf, t.chernPoint_length_add_one]
  ext j
  have hz : t.chernCoefficients = fun i : Fin t.hjString.length => f ((i : ℕ) + 1) := (rfl)
  rw [hz, stringPlumbing_mulVec_apply _ h₀ hℓ]
  have hrec := t.chernPoint_add_two j.isLt
  simp only [hf, hrec, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Fin.getElem_fin]
  simp only [nsmul_eq_mul]
  ring

/-- **The adjunction equations determine the local Chern cycle**: a rational cycle `z` on the
string satisfies `z · Cⱼ = bⱼ - 2` for every `j` exactly when it is `Z`, since the string is
negative definite. -/
theorem intersectionMatrix_mulVec_eq_iff_eq_chernCoefficients (z : Fin t.hjString.length → ℚ) :
    (stringPlumbing t.hjString).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z =
        (fun j => ((t.hjString[j] : ℕ) : ℚ) - 2) ↔ z = t.chernCoefficients := by
  refine ⟨fun h => ?_, fun h => h ▸ t.intersectionMatrix_mulVec_chernCoefficients⟩
  exact t.isNegativeDefinite_stringPlumbing.mulVec_map_intCast_injective
    (h.trans t.intersectionMatrix_mulVec_chernCoefficients.symm)

/-- The **local Chern self-intersection** `c(q; 1, r) = Z · Z` of the type. -/
def localChernSelfIntersection : ℚ :=
  t.chernCoefficients ⬝ᵥ
    ((stringPlumbing t.hjString).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ t.chernCoefficients)

theorem localChernSelfIntersection_def :
    t.localChernSelfIntersection = t.chernCoefficients ⬝ᵥ
      ((stringPlumbing t.hjString).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
        t.chernCoefficients) := (rfl)

/-- By adjunction, `Z · Z = ∑ⱼ zⱼ (bⱼ - 2)`. -/
theorem localChernSelfIntersection_eq_sum :
    t.localChernSelfIntersection =
      ∑ j, t.chernCoefficients j * (((t.hjString[j] : ℕ) : ℚ) - 2) := by
  rw [localChernSelfIntersection_def, intersectionMatrix_mulVec_chernCoefficients, dotProduct]

/-- `Z · Z` as a sum over `j < ℓ` of the points and digits, the form in which it is computed. -/
theorem localChernSelfIntersection_eq_sum_range :
    t.localChernSelfIntersection = ∑ j ∈ Finset.range t.hjString.length,
      ((t.chernPoint (j + 1)).1 + (t.chernPoint (j + 1)).2 - 1) *
        ((t.hjString.getD j 0 : ℚ) - 2) := by
  rw [localChernSelfIntersection_eq_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chernCoefficients_apply, List.getD_eq_getElem _ _ j.isLt, Fin.getElem_fin]

/-! ### Swapping the tangent directions -/

/-- `t'` is the **swap** of `t`: the same singularity with its tangent factors interchanged,
`(q; 1, r')` with `r r' ≡ 1 mod q`. -/
def IsSwap (t t' : RotationType) : Prop :=
  t'.q = t.q ∧ t.r * t'.r ≡ 1 [MOD t.q]

variable {t}

theorem isSwap_iff {t' : RotationType} : t.IsSwap t' ↔ t'.q = t.q ∧ t.r * t'.r ≡ 1 [MOD t.q] :=
  Iff.rfl

theorem IsSwap.q_eq {t' : RotationType} (h : t.IsSwap t') : t'.q = t.q :=
  (isSwap_iff.mp h).1

theorem IsSwap.mul_modEq {t' : RotationType} (h : t.IsSwap t') : t.r * t'.r ≡ 1 [MOD t.q] :=
  (isSwap_iff.mp h).2

theorem IsSwap.symm {t' : RotationType} (h : t.IsSwap t') : t'.IsSwap t :=
  isSwap_iff.mpr ⟨h.q_eq.symm, by rw [h.q_eq, mul_comm]; exact h.mul_modEq⟩

variable (t) in
/-- Every rotation type has a swap, with `r'` the inverse of `r` modulo `q`. -/
theorem exists_isSwap : ∃ t' : RotationType, t.IsSwap t' := by
  have : NeZero t.q := ⟨by have := t.two_le_q; omega⟩
  set u : (ZMod t.q)ˣ := (ZMod.unitOfCoprime t.r t.coprime)⁻¹
  refine ⟨⟨t.q, (u : ZMod t.q).val, t.two_le_q, ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩,
    isSwap_iff.mpr ⟨rfl, ?_⟩⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one,
    ← ZMod.coe_unitOfCoprime t.r t.coprime, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- A swap reverses the Hirzebruch–Jung string. -/
theorem IsSwap.hjString_eq {t' : RotationType} (h : t.IsSwap t') :
    t'.hjString = t.hjString.reverse := by
  have hr' : t'.r < t.q := h.q_eq ▸ t'.r_lt_q
  rw [hjString_def, hjString_def, h.q_eq]
  exact hjExpansion_reverse t.r_lt_q hr' h.mul_modEq

/-- A swap preserves the resolution length. -/
theorem IsSwap.resolutionLength_eq {t' : RotationType} (h : t.IsSwap t') :
    t'.resolutionLength = t.resolutionLength := by
  simp [h.hjString_eq]

/-- On a string and on its reverse, the sums `∑ⱼ zⱼ (bⱼ - 2)` of the solutions of the adjunction
equations agree: the solution on the reverse is the reversed solution. -/
private theorem sum_mul_sub_two_eq_of_eq_reverse {L L' : List ℕ} (hLL : L' = L.reverse)
    (hL : ∀ b ∈ L, 2 ≤ b) {z : Fin L.length → ℚ} {z' : Fin L'.length → ℚ}
    (hz : (stringPlumbing L).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z =
      fun j => ((L[j] : ℕ) : ℚ) - 2)
    (hz' : (stringPlumbing L').intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z' =
      fun j => ((L'[j] : ℕ) : ℚ) - 2) :
    ∑ j, z' j * (((L'[j] : ℕ) : ℚ) - 2) = ∑ j, z j * (((L[j] : ℕ) : ℚ) - 2) := by
  subst hLL
  set e := stringReverseEquiv L
  have hrev (j : Fin L.reverse.length) : L.reverse[j] = L[e j] := by
    have he : (e j : ℕ) = L.length - 1 - j := val_stringReverseEquiv_apply L j
    simp only [Fin.getElem_fin, List.getElem_reverse, he]
  have key : z' = z ∘ e := by
    apply (TauCeti.isNegativeDefinite_stringPlumbing (L := L.reverse)
      (by simpa using hL)).mulVec_map_intCast_injective
    rw [hz', intersectionMatrix_stringPlumbing_reverse, ← Matrix.submatrix_map,
      Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id, hz]
    funext j
    simp only [Function.comp_apply, hrev, e]
  rw [key]
  exact Fintype.sum_equiv e _ _ fun j => by simp only [Function.comp_apply, hrev]

/-- **A swap preserves the local Chern self-intersection**: `c(q; 1, r') = c(q; 1, r)` for
`r r' ≡ 1 mod q`. -/
theorem IsSwap.localChernSelfIntersection_eq {t' : RotationType} (h : t.IsSwap t') :
    t'.localChernSelfIntersection = t.localChernSelfIntersection := by
  rw [localChernSelfIntersection_eq_sum, localChernSelfIntersection_eq_sum]
  exact sum_mul_sub_two_eq_of_eq_reverse h.hjString_eq (fun _ => t.two_le_of_mem_hjString)
    t.intersectionMatrix_mulVec_chernCoefficients t'.intersectionMatrix_mulVec_chernCoefficients

/-! ### The families `(q; 1, q - 1)` and `(q; 1, 1)` -/

/-- The type `(q; 1, q - 1)` is the `A_{q-1}` singularity: its string is `q - 1` digits `2`. -/
theorem hjString_of_r_eq_q_sub_one (h : t.r = t.q - 1) :
    t.hjString = List.replicate (t.q - 1) 2 := by
  rw [hjString_def, h, hjExpansion_self_sub_one]

/-- The resolution of `(q; 1, q - 1)` has `q - 1` curves. -/
theorem resolutionLength_of_r_eq_q_sub_one (h : t.r = t.q - 1) :
    t.resolutionLength = t.q - 1 := by
  simp [hjString_of_r_eq_q_sub_one h]

/-- The local Chern cycle of an `A_{q-1}` singularity vanishes: it is a canonical singularity. -/
theorem chernCoefficients_of_r_eq_q_sub_one (h : t.r = t.q - 1) : t.chernCoefficients = 0 := by
  refine ((t.intersectionMatrix_mulVec_eq_iff_eq_chernCoefficients 0).mp ?_).symm
  funext j
  have hj : t.hjString[(j : ℕ)] = 2 := List.eq_of_mem_replicate (by
    rw [← hjString_of_r_eq_q_sub_one h]
    exact List.getElem_mem _)
  simp [hj]

/-- `c(q; 1, q - 1) = 0`: the local Chern cycle of the `A_{q-1}` singularity vanishes. -/
theorem localChernSelfIntersection_of_r_eq_q_sub_one (h : t.r = t.q - 1) :
    t.localChernSelfIntersection = 0 := by
  simp [localChernSelfIntersection_def, chernCoefficients_of_r_eq_q_sub_one h]

/-- The type `(q; 1, 1)` is resolved by a single curve of self-intersection `-q`. -/
theorem hjString_of_r_eq_one (h : t.r = 1) : t.hjString = [t.q] := by
  rw [hjString_def, h, hjExpansion_one_right (by have := t.two_le_q; omega)]

/-- `c(q; 1, 1) = -(q - 2)² / q`: the single coefficient is `2 / q - 1`. -/
theorem localChernSelfIntersection_of_r_eq_one (h : t.r = 1) :
    t.localChernSelfIntersection = -((t.q : ℚ) - 2) ^ 2 / t.q := by
  have hq : (t.q : ℚ) ≠ 0 := by have := t.two_le_q; positivity
  rw [localChernSelfIntersection_eq_sum_range, hjString_of_r_eq_one h]
  simp only [List.length_singleton, Finset.sum_range_one, zero_add, chernPoint_one, h,
    Nat.cast_one, List.getD_cons_zero]
  field_simp
  ring

/-! ### The sporadic types of order five and twelve -/

/-- `(5; 1, 2)` is resolved by the string `[3, 2]`. -/
theorem hjString_of_q_eq_five_of_r_eq_two (hq : t.q = 5) (hr : t.r = 2) :
    t.hjString = [3, 2] := by
  rw [hjString_def, hq, hr]
  norm_num [hjExpansion_of_lt, Nat.ceilDiv_eq_add_pred_div]

/-- `c(5; 1, 2) = -2/5`. -/
theorem localChernSelfIntersection_of_q_eq_five_of_r_eq_two (hq : t.q = 5) (hr : t.r = 2) :
    t.localChernSelfIntersection = -2 / 5 := by
  rw [localChernSelfIntersection_eq_sum_range, chernPoint_def,
    hjString_of_q_eq_five_of_r_eq_two hq hr, hq, hr]
  norm_num [Finset.sum_range_succ]

/-- `(5; 1, 3)` is the swap of `(5; 1, 2)`, so its string is reversed. -/
theorem hjString_of_q_eq_five_of_r_eq_three (hq : t.q = 5) (hr : t.r = 3) :
    t.hjString = [2, 3] := by
  have h : (⟨5, 2, by norm_num, by norm_num, by norm_num⟩ : RotationType).IsSwap t :=
    isSwap_iff.mpr ⟨hq, by rw [hr]; decide⟩
  rw [h.hjString_eq, hjString_of_q_eq_five_of_r_eq_two rfl rfl, List.reverse_cons,
    List.reverse_singleton, List.singleton_append]

/-- `c(5; 1, 3) = -2/5`, as for its swap `(5; 1, 2)`. -/
theorem localChernSelfIntersection_of_q_eq_five_of_r_eq_three (hq : t.q = 5) (hr : t.r = 3) :
    t.localChernSelfIntersection = -2 / 5 := by
  have h : (⟨5, 2, by norm_num, by norm_num, by norm_num⟩ : RotationType).IsSwap t :=
    isSwap_iff.mpr ⟨hq, by rw [hr]; decide⟩
  rw [h.localChernSelfIntersection_eq, localChernSelfIntersection_of_q_eq_five_of_r_eq_two rfl rfl]

/-- `(12; 1, 5)` is resolved by the string `[3, 2, 3]`. -/
theorem hjString_of_q_eq_twelve_of_r_eq_five (hq : t.q = 12) (hr : t.r = 5) :
    t.hjString = [3, 2, 3] := by
  rw [hjString_def, hq, hr]
  norm_num [hjExpansion_of_lt, Nat.ceilDiv_eq_add_pred_div]

/-- `c(12; 1, 5) = -1`. -/
theorem localChernSelfIntersection_of_q_eq_twelve_of_r_eq_five (hq : t.q = 12) (hr : t.r = 5) :
    t.localChernSelfIntersection = -1 := by
  rw [localChernSelfIntersection_eq_sum_range, chernPoint_def,
    hjString_of_q_eq_twelve_of_r_eq_five hq hr, hq, hr]
  norm_num [Finset.sum_range_succ]

/-- `(12; 1, 7)` is resolved by the string `[2, 4, 2]`. -/
theorem hjString_of_q_eq_twelve_of_r_eq_seven (hq : t.q = 12) (hr : t.r = 7) :
    t.hjString = [2, 4, 2] := by
  rw [hjString_def, hq, hr]
  norm_num [hjExpansion_of_lt, Nat.ceilDiv_eq_add_pred_div]

/-- `c(12; 1, 7) = -4/3`. -/
theorem localChernSelfIntersection_of_q_eq_twelve_of_r_eq_seven (hq : t.q = 12) (hr : t.r = 7) :
    t.localChernSelfIntersection = -4 / 3 := by
  rw [localChernSelfIntersection_eq_sum_range, chernPoint_def,
    hjString_of_q_eq_twelve_of_r_eq_seven hq hr, hq, hr]
  norm_num [Finset.sum_range_succ]

end RotationType

end TauCeti
