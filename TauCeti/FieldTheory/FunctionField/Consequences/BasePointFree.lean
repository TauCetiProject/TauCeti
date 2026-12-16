/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Base-point-free divisors

A divisor `D` of a function field `F / k` is *base-point-free* when no place is a base point of
its complete linear system: removing any place `P` lowers the dimension, `ℓ(D - P) < ℓ(D)`.
Equivalently, at every place `P` some function `f ∈ L(D)` has the exact pole order `D(P)`, that
is `ord_P f = -D(P)`. The places of every degree are tested, not only the rational ones.
Geometrically, these are the complete linear systems that define a morphism from the curve of `F`
to projective space; base-point-freeness is the condition preceding very ampleness, and the input
needed for the canonical map.

This file proves the two standard sufficient conditions:

* a divisor of degree at least `2g` is base-point-free (Hartshorne, Corollary IV.3.2(a));
* in genus `g ≥ 1` a canonical divisor is base-point-free (Hartshorne, Lemma IV.5.1, states it
  for `g ≥ 2` over an algebraically closed field; in genus one the canonical class is `0`).

The second rests on the bound `ℓ(A) ≤ deg A` for a divisor of positive degree on a function field
of positive genus, which follows from Clifford's theorem below degree `2g - 1` and from
Riemann–Roch in high degree above it.

## Main definitions

* `TauCeti.Divisor.IsBasePointFree`: removing any place lowers `ℓ`.

## Main results

* `TauCeti.Divisor.isBasePointFree_iff_forall_exists_ord_eq`: base-point-freeness means that at
  every place some section has the exact pole order prescribed by `D`.
* `TauCeti.Divisor.isBasePointFree_iff_of_linearlyEquivalent`: base-point-freeness depends only
  on the divisor class.
* `TauCeti.Divisor.isBasePointFree_of_two_mul_genus_le`: a divisor of degree at least `2g` is
  base-point-free.
* `TauCeti.Divisor.dim_le_degree_of_genus_pos`: in positive genus, `ℓ(A) ≤ deg A` for every
  divisor of positive degree.
* `TauCeti.Divisor.isBasePointFree_of_isRiemannRochDivisor`: in positive genus, a canonical
  divisor is base-point-free.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary IV.3.2 and
  Lemma IV.5.1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.5.17 and Theorem 1.6.13.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- A divisor `D` is **base-point-free** when its complete linear system has no base point:
removing any place `P`, of any degree, strictly lowers the dimension of the Riemann–Roch space,
`ℓ(D - P) < ℓ(D)`. A divisor with `L(D) = 0` is not base-point-free. -/
def IsBasePointFree (D : Divisor k F) : Prop :=
  ∀ P : Place k F, dim (D - WeilDivisor.ofPoint P) < dim D

variable {D E : Divisor k F}

/-- The defining property of a base-point-free divisor, as an `Iff` for rewriting. -/
theorem isBasePointFree_iff :
    IsBasePointFree D ↔ ∀ P : Place k F, dim (D - WeilDivisor.ofPoint P) < dim D :=
  Iff.rfl

/-- Removing a place `P` lowers `ℓ(D)` exactly when some function of `L(D)` has the exact pole
order `D(P)` at `P`, that is, when `P` is not a base point of `|D|`. -/
theorem dim_sub_ofPoint_lt_iff (hF : IsFunctionField k F) (P : Place k F) :
    dim (D - WeilDivisor.ofPoint P) < dim D ↔
      ∃ f ∈ riemannRochSpace D, f ≠ 0 ∧ P.ord f = -D.coeff P := by
  have := finiteDimensional_riemannRochSpace hF D
  have hle : riemannRochSpace (D - WeilDivisor.ofPoint P) ≤ riemannRochSpace D :=
    riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg P))
  have hlt : dim (D - WeilDivisor.ofPoint P) < dim D ↔
      riemannRochSpace (D - WeilDivisor.ofPoint P) < riemannRochSpace D :=
    ⟨fun h ↦ hle.lt_of_ne fun heq ↦ h.ne (by rw [dim_def, dim_def, heq]),
      fun h ↦ by rw [dim_def, dim_def]; exact Submodule.finrank_lt_finrank_of_lt h⟩
  rw [hlt, lt_iff_le_and_exists_mem_notMem, and_iff_right hle]
  refine exists_congr fun f ↦ ⟨fun ⟨hfD, hfP⟩ ↦ ?_, fun ⟨hfD, hf, hord⟩ ↦ ⟨hfD, ?_⟩⟩
  · have hf : f ≠ 0 := by
      rintro rfl
      exact hfP (Submodule.zero_mem _)
    refine ⟨hfD, hf, le_antisymm ?_ ((mem_riemannRochSpace_iff_neg_le_ord hf).mp hfD P)⟩
    -- Away from `P` the divisors `D` and `D - P` agree, so `f ∉ L(D - P)` is decided at `P`.
    by_contra! hlt
    refine hfP ((mem_riemannRochSpace_iff_neg_le_ord hf).mpr fun Q ↦ ?_)
    rcases eq_or_ne Q P with rfl | hQP
    · simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]
      omega
    · simpa [hQP] using (mem_riemannRochSpace_iff_neg_le_ord hf).mp hfD Q
  · rw [mem_riemannRochSpace_iff_neg_le_ord hf, not_forall]
    exact ⟨P, by simp [hord]⟩

/-- **Base-point-freeness through sections**: `D` is base-point-free exactly when at every place
`P` some function of `L(D)` has the exact pole order `D(P)`, so that `P` is not a common zero of
the sections of `|D|`. -/
theorem isBasePointFree_iff_forall_exists_ord_eq (hF : IsFunctionField k F) :
    IsBasePointFree D ↔
      ∀ P : Place k F, ∃ f ∈ riemannRochSpace D, f ≠ 0 ∧ P.ord f = -D.coeff P :=
  forall_congr' fun P ↦ dim_sub_ofPoint_lt_iff hF P

/-- A base-point-free divisor has a nonzero Riemann–Roch space. -/
theorem IsBasePointFree.dim_pos (hF : IsFunctionField k F) (hD : IsBasePointFree D) :
    0 < dim D := by
  obtain ⟨P⟩ := Place.nonempty hF
  exact (Nat.zero_le _).trans_lt (hD P)

/-- **The zero divisor is base-point-free**, over any constant field: its complete linear system
is the single divisor `0`. -/
theorem isBasePointFree_zero (hF : IsFunctionField k F) : IsBasePointFree (0 : Divisor k F) := by
  -- The constants lie in `L(0)`, while `L(-P) = 0` since `-P` has negative degree.
  intro P
  have hP := P.one_le_degree_of_isFunctionField hF
  rw [dim_eq_zero_of_degree_neg hF (by simp only [zero_sub, degree_neg, degree_ofPoint]; omega)]
  exact (one_le_dim_iff_riemannRochSpace_ne_bot hF 0).mpr <|
    (Submodule.ne_bot_iff _).mpr ⟨1, one_mem_riemannRochSpace_iff.mpr le_rfl, one_ne_zero⟩

/-- **Base-point-freeness is a property of the divisor class**: it passes to linearly equivalent
divisors. -/
theorem IsBasePointFree.of_linearlyEquivalent (hF : IsFunctionField k F)
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) (hD : IsBasePointFree D) :
    IsBasePointFree E := by
  intro P
  -- `D - P` and `E - P` are linearly equivalent too.
  have hP : (Place.orderSystem hF).LinearlyEquivalent (D - WeilDivisor.ofPoint P)
      (E - WeilDivisor.ofPoint P) := by
    obtain ⟨z, hz⟩ := (linearlyEquivalent_iff hF).mp h
    exact (linearlyEquivalent_iff hF).mpr ⟨z, by rw [hz]; abel⟩
  rw [← dim_eq_of_linearlyEquivalent hF h, ← dim_eq_of_linearlyEquivalent hF hP]
  exact hD P

/-- Linearly equivalent divisors are base-point-free together. -/
theorem isBasePointFree_iff_of_linearlyEquivalent (hF : IsFunctionField k F)
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) :
    IsBasePointFree D ↔ IsBasePointFree E :=
  ⟨IsBasePointFree.of_linearlyEquivalent hF h, IsBasePointFree.of_linearlyEquivalent hF h.symm⟩

/-- **A divisor of degree at least `2g` is base-point-free** (Hartshorne, Corollary IV.3.2(a)),
over an exact constant field. The bound is sharp: in genus one a rational place `P` has degree
`1 < 2g` and `ℓ(P) = ℓ(0) = 1`. -/
theorem isBasePointFree_of_two_mul_genus_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hD : 2 * (genus k F : ℤ) ≤ degree D) :
    IsBasePointFree D := by
  -- `ℓ(D) = deg D + 1 - g`, while for a place `P` the divisor `W - D + P` has degree at most
  -- `deg P - 2`, so Riemann–Roch gives `ℓ(D - P) ≤ deg D - g`.
  intro P
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hdegW := hW.degree_eq hF hex
  have hdimD := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := D) (by omega)
  have hRR := isRiemannRochDivisor_iff.mp hW (D - WeilDivisor.ofPoint P)
  have hP := P.one_le_degree_of_isFunctionField hF
  -- `ℓ(W - (D - P)) < deg P`: it vanishes, or it is at most `deg (W - D + P) + 1 ≤ deg P - 1`.
  have hspec : (dim (W - (D - WeilDivisor.ofPoint P)) : ℤ) < P.degree := by
    by_cases hbot : riemannRochSpace (W - (D - WeilDivisor.ofPoint P)) = ⊥
    · rw [(dim_eq_zero_iff_riemannRochSpace_eq_bot hF _).mpr hbot]
      exact_mod_cast hP
    · have h := dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF hbot
      rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex] at h
      simp only [degree_sub, degree_ofPoint, hdegW] at h
      omega
  simp only [degree_sub, degree_ofPoint] at hRR
  omega

/-- **In positive genus, `ℓ(A) ≤ deg A` for every divisor of positive degree**, over an exact
constant field. In genus zero the bound fails: there `ℓ(A) = deg A + 1`. -/
theorem dim_le_degree_of_genus_pos (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 0 < genus k F) {A : Divisor k F} (hA : 0 < degree A) : (dim A : ℤ) ≤ degree A := by
  -- From degree `2g - 1` on, Riemann–Roch gives `ℓ(A) = deg A + 1 - g`; below it, Clifford's
  -- bound `2 ℓ(A) ≤ deg A + 2` applies.
  rcases le_or_gt (2 * (genus k F : ℤ) - 1) (degree A) with hhigh | hlow
  · have h := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hhigh
    omega
  · have h := two_mul_dim_le_degree_add_two hF hex hA.le (by omega)
    omega

/-- **The canonical linear system has no base points in positive genus** (Hartshorne,
Lemma IV.5.1, for `g ≥ 2`), at places of every degree, over an exact constant field. In genus
zero no canonical divisor is base-point-free, since a canonical divisor has degree `-2`. -/
theorem isBasePointFree_of_isRiemannRochDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 0 < genus k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) : IsBasePointFree W := by
  -- Riemann–Roch gives `ℓ(W - P) = g - 1 - deg P + ℓ(P)`, and `ℓ(P) ≤ deg P` in positive genus.
  intro P
  have hRR := isRiemannRochDivisor_iff.mp hW (WeilDivisor.ofPoint P)
  have hP := P.one_le_degree_of_isFunctionField hF
  have hle := dim_le_degree_of_genus_pos hF hex hg (A := WeilDivisor.ofPoint P)
    (by rw [degree_ofPoint]; exact_mod_cast hP)
  rw [degree_ofPoint] at hRR hle
  rw [← Nat.cast_lt (α := ℤ), hW.dim_eq hF hex]
  omega

end Divisor

end TauCeti
