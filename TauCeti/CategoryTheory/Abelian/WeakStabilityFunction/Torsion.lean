/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.HNFiltration.Torsion
public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.HNFiltration

/-!
# Torsion pairs at a slope

Cutting a Harder–Narasimhan filtration at a real slope `b` gives the torsion sequence used to
tilt a heart. The initial factors have slope strictly above `b`, the remaining factors have
slope at most `b`. In particular, objects of charge zero belong to the torsion class at every
real slope.

For a weak stability function `W` the two classes are defined by orthogonality to semistable
objects on the opposite side of the cut. On an object with a filtration, membership is
equivalent to the corresponding bound on the extreme slope, with zero included on both sides.
The construction of the torsion sequence needs a filtration only of that object.

For `hW : W.HasHNProperty`, the general filtration results `hW.torsionTheory (b : WithTop ℝ)`
and `hW.exists_torsion_subobject (b : WithTop ℝ)` give mutual orthogonality and the torsion
sequence. The extension closure descriptions follow from `hW.torsion_le_iff` and
`hW.torsionFree_le_iff` at the same cut.

## References

* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry and Paolo Stellari,
  *Stability conditions in families*, §14.2, display (14.1).
* Tom Bridgeland, *Stability conditions on K3 surfaces*, Lemma 6.1.
-/

public section

namespace CategoryTheory.WeakStabilityFunction

open Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (W : WeakStabilityFunction C) (b : ℝ) {X : C}

/-- The torsion class at `b`: objects with no nonzero maps to semistable objects of slope
at most `b`. -/
abbrev torsion : ObjectProperty C :=
  ObjectProperty.torsion W.IsSemistable W.slope b

/-- The torsion-free class at `b`: objects receiving no nonzero maps from semistable objects
of slope strictly above `b`. -/
abbrev torsionFree : ObjectProperty C :=
  ObjectProperty.torsionFree W.IsSemistable W.slope b

/-- For a filtered object, the torsion condition is a strict lower bound on the least
slope. This includes the zero object, whose lower extreme slope is `⊤`. -/
theorem torsion_iff (F : W.HNFiltration X) :
    W.torsion b X ↔ (b : WithTop ℝ) < W.muMinus X := by
  by_cases hX : IsZero X
  · exact iff_of_true ((W.torsion b).prop_of_isZero hX) (by simp [hX])
  exact (F.torsion_iff_forall_factor _).trans (W.lt_muMinus_iff F hX).symm

/-- A filtered object is torsion-free at `b` if it is zero or its greatest slope is at
most `b`. The zero case is separate since the default upper extreme slope is `0`. -/
theorem torsionFree_iff (F : W.HNFiltration X) :
    W.torsionFree b X ↔ IsZero X ∨ W.muPlus X ≤ b := by
  by_cases hX : IsZero X
  · exact iff_of_true ((W.torsionFree b).prop_of_isZero hX) (Or.inl hX)
  rw [or_iff_right hX, W.muPlus_le_iff F hX]
  exact F.torsionFree_iff_forall_factor _

/-- All zero-charge objects lie in the torsion class at every real slope. -/
theorem zeroCharge_le_torsion : W.zeroCharge ≤ W.torsion b := by
  intro X hX
  by_cases h : IsZero X
  · exact (W.torsion b).prop_of_isZero h
  apply (ObjectProperty.torsion_iff_of_prop W.IsSemistable W.slope (b : WithTop ℝ)
    (W.isSemistable_of_zeroCharge h hX)).mpr
  rw [W.slope_eq_top_of_zeroCharge hX]
  exact WithTop.coe_lt_top b

/-- Every map from a zero-charge object to an object torsion-free at a real slope is zero. -/
theorem torsionFree_le_rightOrthogonal_zeroCharge :
    W.torsionFree b ≤ W.zeroCharge.rightOrthogonal := by
  intro Y hY X f hX
  by_cases h : IsZero X
  · exact h.eq_of_src f 0
  refine hY f ⟨W.isSemistable_of_zeroCharge h hX, ?_⟩
  rw [W.slope_eq_top_of_zeroCharge hX]
  exact WithTop.coe_lt_top b

/-- A zero-charge object that is torsion-free at a real slope is zero. -/
theorem isZero_of_zeroCharge_of_torsionFree (hX : W.zeroCharge X) (h : W.torsionFree b X) :
    IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (W.torsionFree_le_rightOrthogonal_zeroCharge b X h (𝟙 X) hX)

end CategoryTheory.WeakStabilityFunction
