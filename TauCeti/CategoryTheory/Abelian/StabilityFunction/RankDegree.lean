/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNProperty
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The stability function of a rank and a degree

Let `C` be an abelian category with two additive invariants of its objects, an integral *rank*
`r` and a real *degree* `d`, that is, homomorphisms `r : K₀(C) →+ ℤ` and `d : K₀(C) →+ ℝ`. Suppose
that the rank is nonnegative on objects and that nonzero objects of rank zero have positive
degree. Then `Z = -d + i r` is a stability function on `C`
(`CategoryTheory.StabilityFunction.ofRankDegree`), whose phases order nonzero objects by their
slopes `d / r`, with value `+∞` in rank zero: `φ(X) ≤ φ(Y)` exactly when `d(X) r(Y) ≤ r(X) d(Y)`.
For the rank and the degree of coherent sheaves on a curve this is slope stability.

When the objects of `C` are Noetherian, `Z` has the Harder–Narasimhan property
(`CategoryTheory.StabilityFunction.hasHNProperty_ofRankDegree`), even though the objects of `C`
need not be Artinian. Of the two chain conditions of Bridgeland's Proposition 2.4, the one on
quotients holds because objects are Noetherian. The one on subobjects holds because a proper
subobject of the same rank has a quotient of rank zero and so has smaller degree: a subobject of
larger phase has strictly smaller rank, and ranks are natural numbers.

## Main definitions

* `CategoryTheory.StabilityFunction.ofRankDegree`: the stability function `-d + i r`.

## Main results

* `CategoryTheory.StabilityFunction.phase_ofRankDegree_le_iff` and
  `CategoryTheory.StabilityFunction.phase_ofRankDegree_lt_iff`: comparison of phases by
  cross-multiplication of ranks and degrees.
* `CategoryTheory.StabilityFunction.hasHNProperty_ofRankDegree`: the Harder–Narasimhan property
  when all objects are Noetherian.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §2, Proposition 2.4.
-/

public section

open TauCeti (AbelianK0)

namespace CategoryTheory

open Limits

universe w v u

namespace StabilityFunction

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (r : AbelianK0.{w} C →+ ℤ) (d : AbelianK0.{w} C →+ ℝ)

/-- The stability function `-d + i r` of an integral rank `r` and a real degree `d` on an abelian
category, when the rank is nonnegative on objects and nonzero objects of rank zero have positive
degree. -/
noncomputable def ofRankDegree (hr : ∀ X : C, 0 ≤ r (AbelianK0.of X))
    (hd : ∀ X : C, ¬ IsZero X → r (AbelianK0.of X) = 0 → 0 < d (AbelianK0.of X)) :
    StabilityFunction C where
  centralCharge :=
    Complex.equivRealProdAddHom.symm.toAddMonoidHom.comp
      ((-d).prod ((Int.castAddHom ℝ).comp r))
  arg_pos X hX := by
    rw [Complex.arg_pos_iff]
    rcases (hr X).lt_or_eq with h | h
    · exact .inl (by simpa using h)
    · exact .inr ⟨by simp [← h], by simpa using hd X hX h.symm⟩

variable (hr : ∀ X : C, 0 ≤ r (AbelianK0.of X))
  (hd : ∀ X : C, ¬ IsZero X → r (AbelianK0.of X) = 0 → 0 < d (AbelianK0.of X))

/-- The central charge of `ofRankDegree r d` is `-d + i r`. -/
@[simp]
lemma ofRankDegree_centralCharge_apply (x : AbelianK0.{w} C) :
    (ofRankDegree r d hr hd).centralCharge x = ⟨-d x, r x⟩ :=
  (rfl)

variable {X Y : C}

/-- For the stability function of a rank and a degree, the phases of nonzero objects compare by
cross-multiplication: `φ(X) ≤ φ(Y)` exactly when `d(X) r(Y) ≤ r(X) d(Y)`. -/
theorem phase_ofRankDegree_le_iff (hX : ¬ IsZero X) (hY : ¬ IsZero Y) :
    (ofRankDegree r d hr hd).phase X ≤ (ofRankDegree r d hr hd).phase Y ↔
      d (AbelianK0.of X) * r (AbelianK0.of Y) ≤ r (AbelianK0.of X) * d (AbelianK0.of Y) := by
  rw [phase_le_iff_determinant _ hX hY, ofRankDegree_centralCharge_apply,
    ofRankDegree_centralCharge_apply, ← sub_nonneg (b := d (AbelianK0.of X) * _)]
  ring_nf

/-- For the stability function of a rank and a degree, the phases of nonzero objects compare
strictly by cross-multiplication: `φ(X) < φ(Y)` exactly when `d(X) r(Y) < r(X) d(Y)`. -/
theorem phase_ofRankDegree_lt_iff (hX : ¬ IsZero X) (hY : ¬ IsZero Y) :
    (ofRankDegree r d hr hd).phase X < (ofRankDegree r d hr hd).phase Y ↔
      d (AbelianK0.of X) * r (AbelianK0.of Y) < r (AbelianK0.of X) * d (AbelianK0.of Y) := by
  rw [← not_le, phase_ofRankDegree_le_iff r d hr hd hY hX, not_le, mul_comm (d _),
    mul_comm (d _)]

/-- A proper subobject of larger phase has strictly smaller rank. -/
private lemma rank_lt_of_lt_of_phase_lt {E : C} {A B : Subobject E} (hAB : A < B)
    (h : (ofRankDegree r d hr hd).phase (B : C) < (ofRankDegree r d hr hd).phase (A : C)) :
    r (AbelianK0.of (A : C)) < r (AbelianK0.of (B : C)) := by
  let i := Subobject.ofLE A B hAB.le
  have hcoker : ¬ IsZero (cokernel i) := fun h0 ↦
    hAB.ne ((TauCeti.SubquotientPresentation.quotient A B hAB.le).isZero_iff_B_eq_Z.1 h0)
  have hB : ¬ IsZero (B : C) := fun h0 ↦ hcoker (h0.of_epi (cokernel.π i))
  have hA : ¬ IsZero (A : C) := fun h0 ↦ by
    rw [phase_eq_zero_of_isZero _ h0] at h
    exact h.not_gt ((ofRankDegree r d hr hd).phase_mem_Ioc hB).1
  have hsum : (AbelianK0.of (B : C) : AbelianK0.{w} C) =
    AbelianK0.of (A : C) + AbelianK0.of (cokernel i) := AbelianK0.of_eq_add_of_cokernel i
  rw [phase_ofRankDegree_lt_iff r d hr hd hB hA, hsum, map_add, map_add] at h
  rw [hsum, map_add]
  refine lt_add_of_pos_right _ ((hr _).lt_of_ne fun h0 ↦ ?_)
  -- a quotient of rank zero would make the degree of `B` larger than that of `A`
  have hpos := hd _ hcoker h0.symm
  have hrA : (0 : ℝ) ≤ r (AbelianK0.of (A : C)) := by exact_mod_cast hr _
  rw [← h0, add_zero] at h
  nlinarith

/-- **Harder–Narasimhan filtrations for a rank and a degree.** If every object of `C` is
Noetherian, then every object has a Harder–Narasimhan filtration for the stability function
`-d + i r`. -/
theorem hasHNProperty_ofRankDegree [∀ X : C, IsNoetherianObject X] :
    (ofRankDegree r d hr hd).HasHNProperty := by
  refine hasHNProperty_of_wellFounded (fun E ↦ ?_) fun E ↦ ?_
  · refine Subrelation.wf (fun {A B} h ↦ ?_)
      (InvImage.wf (fun A : Subobject E ↦ (r (AbelianK0.of (A : C))).toNat) wellFounded_lt)
    have hlt := rank_lt_of_lt_of_phase_lt r d hr hd h.1 h.2
    exact (Int.toNat_lt_toNat ((hr _).trans_lt hlt)).2 hlt
  · exact Subrelation.wf (fun h ↦ h.1) (wellFounded_gt (α := Subobject E))

end StabilityFunction

end CategoryTheory
