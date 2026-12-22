/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RationalWeylGroup
public import TauCeti.QuantumGroups.RootOfUnity.ReductiveAlcove

/-!
# The level-`ℓ` alcove of `GL_n`

The root datum of `GL_(n+1)` is not semisimple: the weight `(1, …, 1)` of the determinant is killed
by every coroot. Its level-`ℓ` alcove is `RootPairing.Base.rootLevelAlcove`, with the symmetrizer
`1`. An integral weight is a vector `x ∈ ℤ^(n+1)`, and for `ℓ ≥ 1` it lies in the alcove exactly
when `x₀ ≥ x₁ ≥ ⋯ ≥ x_n` and `x₀ - x_n ≤ ℓ - (n + 1)`.

## Main results

* `TauCeti.GeneralLinear.integralWeight_mem_rootLevelAlcove_iff`: the integral weights in the
  alcove of `GL_(n+1)`.
* `TauCeti.GeneralLinear.rootLevelAlcove_eq_empty_iff`: **the alcove of `GL_(n+1)` is empty exactly
  when `ℓ < n + 1`**, for `ℓ ≥ 1`.
* `TauCeti.GeneralLinear.infinite_setOf_integralWeight_mem_rootLevelAlcove`: when it is not empty,
  it contains infinitely many integral weights.

## References

* H. H. Andersen, C. Stroppel, *Fusion rings for quantum groups*, Algebr. Represent. Theory 17
  (2014), §3.1.
-/

public section

open RootPairing

namespace TauCeti.GeneralLinear

universe u

variable {n ℓ : ℕ}

/-- The coroot of `e_a - e_b` takes `x + ρ` to `x_a - x_b + (b - a)`. -/
private theorem coroot'_integralWeight_add_weylVector (p : DiagonalRootIndex.{u} (n + 1))
    (x : Fin (n + 1) → ℤ) :
    (rationalRootPairing.{u} n).coroot' p
        (integralWeight x + weylVector (rationalRootPairing n) (rationalRootBase n)) =
      ((x p.val.1.down - x p.val.2.down +
        (((p.val.2.down : ℕ) : ℤ) - ((p.val.1.down : ℕ) : ℤ)) : ℤ) : ℚ) := by
  rw [weylVector_rationalRootBase, map_add, map_smul, coroot'_integralWeight,
    coroot'_integralWeight, smul_eq_mul]
  push_cast
  ring

/-- An integral weight takes natural number values on the simple coroots exactly when it is
decreasing. -/
private theorem forall_exists_coroot'_integralWeight_eq_natCast_iff (x : Fin (n + 1) → ℤ) :
    (∀ i ∈ (rationalRootBase.{u} n).support, ∃ m : ℕ,
      (rationalRootPairing.{u} n).coroot' i (integralWeight x) = m) ↔ Antitone x := by
  have hx (p : DiagonalRootIndex.{u} (n + 1)) :
      (∃ m : ℕ, (rationalRootPairing.{u} n).coroot' p (integralWeight x) = m) ↔
        x p.val.2.down ≤ x p.val.1.down := by
    rw [coroot'_integralWeight]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ⟨(x p.val.1.down - x p.val.2.down).toNat, ?_⟩⟩
    · have : x p.val.1.down - x p.val.2.down = m := by exact_mod_cast hm
      omega
    · exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr h)).symm
  simp only [hx]
  rw [Fin.antitone_iff_succ_le]
  refine ⟨fun h k ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa using h _ ((rationalSupportEquiv.{u} n).symm k).property
  · obtain ⟨k, hk⟩ := (rationalSupportEquiv.{u} n).symm.surjective ⟨i, hi⟩
    obtain rfl : diagonalSimpleRootIndex n k = i := by
      rw [← coe_rationalSupportEquiv_symm, hk]
    simpa using h k

/-- The positive roots of `GL_(n+1)` are the `e_a - e_b` with `a < b`. -/
private theorem isPos_rationalRootBase_iff (p : DiagonalRootIndex.{u} (n + 1)) :
    (rationalRootBase.{u} n).IsPos p ↔ p.val.1.down < p.val.2.down :=
  ((diagonalRootBase.{u} n).isPos_baseChange_iff ℚ p).trans (diagonalRootBase_isPos_iff n p)

/-- **The integral weights in the level-`ℓ` alcove of `GL_(n+1)`** are the decreasing vectors `x`
with `x₀ - x_n ≤ ℓ - (n + 1)`. For `GL₁` there are no roots, and the alcove contains every weight;
the formula says so because `ℓ ≥ 1`. -/
theorem integralWeight_mem_rootLevelAlcove_iff (hℓ : ℓ ≠ 0) (x : Fin (n + 1) → ℤ) :
    integralWeight.{u} x ∈ (rationalRootBase n).rootLevelAlcove (fun _ ↦ 1) ℓ ↔
      Antitone x ∧ x 0 - x (Fin.last n) + (n + 1) ≤ ℓ := by
  have hl (p : DiagonalRootIndex.{u} (n + 1)) : rootLevel (fun _ ↦ 1) ℓ p = ℓ :=
    rootLevel_of_coprime (Nat.coprime_one_right ℓ)
  rw [Base.mem_rootLevelAlcove_iff, forall_exists_coroot'_integralWeight_eq_natCast_iff]
  simp only [isPos_rationalRootBase_iff, coroot'_integralWeight_add_weylVector, hl,
    ← Int.cast_natCast (R := ℚ) ℓ, Int.cast_lt]
  refine and_congr_right fun hx ↦ ⟨fun h ↦ ?_, fun h p _ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := Nat.pos_of_ne_zero hℓ
      rw [Fin.last_zero, sub_self]
      omega
    · have h0 : (0 : Fin (n + 1)) < Fin.last n := hn
      have := h ⟨(ULift.up 0, ULift.up (Fin.last n)), fun h' ↦ h0.ne (ULift.up_injective h')⟩ h0
      simp only [Fin.val_last, Fin.val_zero] at this
      omega
  · have h1 := hx (Fin.zero_le p.val.1.down)
    have h2 := hx (Fin.le_last p.val.2.down)
    omega

/-- **The level-`ℓ` alcove of `GL_(n+1)` is empty exactly when `ℓ < n + 1`.** So for `GL₃` and
`ℓ = 2` it is empty, hence finite, although `GL₃` is not semisimple. -/
theorem rootLevelAlcove_eq_empty_iff (hℓ : ℓ ≠ 0) :
    (rationalRootBase.{u} n).rootLevelAlcove (fun _ ↦ 1) ℓ = ∅ ↔ ℓ < n + 1 := by
  rw [← Set.not_nonempty_iff_eq_empty, Base.nonempty_rootLevelAlcove_iff,
    ← map_zero (integralWeight.{u} (n := n)), integralWeight_mem_rootLevelAlcove_iff hℓ]
  simp only [Pi.zero_apply, sub_self, zero_add, not_and, not_le]
  exact ⟨fun h ↦ by exact_mod_cast h antitone_const, fun h _ ↦ by exact_mod_cast h⟩

/-- **When the level-`ℓ` alcove of `GL_(n+1)` is not empty, it contains infinitely many integral
weights**: it is stable under adding multiples of `(1, …, 1)`, the weight of the determinant. -/
theorem infinite_setOf_integralWeight_mem_rootLevelAlcove (h : n + 1 ≤ ℓ) :
    {x | integralWeight.{u} x ∈ (rationalRootBase n).rootLevelAlcove (fun _ ↦ 1) ℓ}.Infinite := by
  refine (Set.infinite_range_of_injective (f := fun c : ℤ ↦ fun _ : Fin (n + 1) ↦ c)
    fun a b hab ↦ congrFun hab 0).mono ?_
  rintro _ ⟨c, rfl⟩
  exact (integralWeight_mem_rootLevelAlcove_iff (by omega) _).mpr
    ⟨antitone_const, by simpa using by exact_mod_cast h⟩

end TauCeti.GeneralLinear
