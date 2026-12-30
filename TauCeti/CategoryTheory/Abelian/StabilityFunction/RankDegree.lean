/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNProperty
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.Noetherian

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
need not be Artinian. This is a case of the criterion for weak stability functions
(`CategoryTheory.WeakStabilityFunction.hasHNProperty_of_isNoetherianObject_of_isWF`): the imaginary
parts of the central charges of objects are their ranks, which are natural numbers, so they form a
well-founded set.

## Main definitions

* `CategoryTheory.StabilityFunction.ofRankDegree`: the stability function `-d + i r`.

## Main results

* `CategoryTheory.StabilityFunction.phase_ofRankDegree_le_iff` and
  `CategoryTheory.StabilityFunction.phase_ofRankDegree_lt_iff`: comparison of phases by
  cross-multiplication of ranks and degrees.
* `CategoryTheory.StabilityFunction.hasHNProperty_ofRankDegree`: the Harder–Narasimhan property
  when all objects are Noetherian.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007), §2.
* Emanuele Macrì and Benjamin Schmidt, *Lectures on Bridgeland stability*, in *Moduli of curves*,
  Lect. Notes Unione Mat. Ital. 21 (2017), Proposition 4.10.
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

/-- **Harder–Narasimhan filtrations for a rank and a degree.** If every object of `C` is
Noetherian, then every object has a Harder–Narasimhan filtration for the stability function
`-d + i r`. -/
theorem hasHNProperty_ofRankDegree [∀ X : C, IsNoetherianObject X] :
    (ofRankDegree r d hr hd).HasHNProperty := by
  rw [← hasHNProperty_toWeakStabilityFunction_iff]
  refine WeakStabilityFunction.hasHNProperty_of_isNoetherianObject_of_isWF _ fun E ↦ ?_
  -- The imaginary parts are ranks, so they lie in the image of `ℕ` in `ℝ`, which is well-founded.
  refine ((Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone Nat.mono_cast).isWF.mono
    (Set.range_subset_iff.2 fun A ↦ ⟨(r (AbelianK0.of (A : C))).toNat, Set.mem_univ _, ?_⟩)
  rw [toWeakStabilityFunction_centralCharge, ofRankDegree_centralCharge_apply]
  dsimp only
  exact_mod_cast Int.toNat_of_nonneg (hr _)

end StabilityFunction

end CategoryTheory
