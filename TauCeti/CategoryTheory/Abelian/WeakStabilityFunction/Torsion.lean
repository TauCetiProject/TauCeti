/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic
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

Under the Harder–Narasimhan property, `CategoryTheory.WeakStabilityFunction.torsionTheory`
identifies the classes as mutual orthogonals. The extension closure descriptions are given
by their universal properties in `CategoryTheory.WeakStabilityFunction.torsion_le_iff` and
`CategoryTheory.WeakStabilityFunction.torsionFree_le_iff`.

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
  ObjectProperty.leftOrthogonal (fun Y ↦ W.IsSemistable Y ∧ W.slope Y ≤ b)

/-- The torsion-free class at `b`: objects receiving no nonzero maps from semistable objects
of slope strictly above `b`. -/
abbrev torsionFree : ObjectProperty C :=
  ObjectProperty.rightOrthogonal (fun Y ↦ W.IsSemistable Y ∧ b < W.slope Y)

/-- The defining vanishing condition for the torsion class. -/
lemma torsion_def : W.torsion b X ↔
    ∀ ⦃Y : C⦄ (f : X ⟶ Y), W.IsSemistable Y → W.slope Y ≤ b → f = 0 :=
  ⟨fun h _ f hY hy ↦ h f ⟨hY, hy⟩, fun h _ f hy ↦ h f hy.1 hy.2⟩

/-- The defining vanishing condition for the torsion-free class. -/
lemma torsionFree_def : W.torsionFree b X ↔
    ∀ ⦃Y : C⦄ (f : Y ⟶ X), W.IsSemistable Y → b < W.slope Y → f = 0 :=
  ⟨fun h _ f hY hy ↦ h f ⟨hY, hy⟩, fun h _ f hy ↦ h f hy.1 hy.2⟩

/-- For a filtered object, the torsion condition is a strict lower bound on the least
slope. This includes the zero object, whose lower extreme slope is `⊤`. -/
theorem torsion_iff (F : W.HNFiltration X) :
    W.torsion b X ↔ (b : WithTop ℝ) < W.muMinus X := by
  rw [W.torsion_def]
  refine ⟨fun h ↦ ?_, fun h _ f hY hy ↦ W.hom_eq_zero_of_lt_muMinus F hY (hy.trans_lt h) f⟩
  by_cases hX : IsZero X
  · simp [hX]
  have hn := Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX)
  rw [W.muMinus_eq_slope_factor_last F]
  obtain ⟨Y, f, hY, hf, he⟩ := (F.isLeast_phase_factor_last hn).1
  rw [← he]
  exact lt_of_not_ge fun hy ↦ hf (h f hY hy)

/-- A filtered object is torsion-free at `b` if it is zero or its greatest slope is at
most `b`. The zero case is separate since the default upper extreme slope is `0`. -/
theorem torsionFree_iff (F : W.HNFiltration X) :
    W.torsionFree b X ↔ IsZero X ∨ W.muPlus X ≤ b := by
  rw [W.torsionFree_def]
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hX ↦ ?_, fun h _ f hY hy ↦ ?_⟩
  · have hn := Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX)
    rw [W.muPlus_eq_slope_factor_zero F hn]
    obtain ⟨Y, f, hY, hf, he⟩ := (F.isGreatest_phase_factor_zero hn).1
    rw [← he]
    exact le_of_not_gt fun hy ↦ hf (h f hY hy)
  · exact h.elim (fun hX ↦ hX.eq_of_tgt _ _) fun hle ↦
      W.hom_eq_zero_of_muPlus_lt hY (hle.trans_lt hy) f

variable {W b} in
/-- A semistable object is torsion exactly when its slope is above the cut. -/
@[simp]
theorem IsSemistable.torsion_iff (hX : W.IsSemistable X) :
    W.torsion b X ↔ (b : WithTop ℝ) < W.slope X := by
  rw [W.torsion_iff b (Abelian.HNFiltration.single hX), hX.muMinus_eq]

variable {W b} in
/-- A semistable object is torsion-free exactly when its slope is at most the cut. -/
@[simp]
theorem IsSemistable.torsionFree_iff (hX : W.IsSemistable X) :
    W.torsionFree b X ↔ W.slope X ≤ b := by
  rw [W.torsionFree_iff b (Abelian.HNFiltration.single hX), hX.muPlus_eq,
    or_iff_right hX.not_isZero]

/-- All zero-charge objects lie in the torsion class at every real slope. -/
theorem zeroCharge_le_torsion : W.zeroCharge ≤ W.torsion b := by
  intro X hX
  by_cases h : IsZero X
  · exact (W.torsion b).prop_of_isZero h
  rw [(W.isSemistable_of_zeroCharge h hX).torsion_iff, W.slope_eq_top_of_zeroCharge hX]
  exact WithTop.coe_lt_top b

/-- A Harder–Narasimhan filtration contains a step giving a torsion sequence at `b`.
The subobject is the torsion part and its quotient is torsion-free. -/
theorem exists_torsion_chain (F : W.HNFiltration X) :
    ∃ k ≤ F.n, W.torsion b (F.chain k : C) ∧ W.torsionFree b (cokernel (F.chain k).arrow) := by
  obtain ⟨k, hk, h⟩ := F.exists_lt_iff_lt_phase_factor (b : WithTop ℝ)
  refine ⟨k, hk, F.prop_chain_of_forall_factor _ ?_,
    F.prop_cokernel_arrow_of_forall_factor _ ?_⟩
  · intro i hi
    have hin := hi.trans_le hk
    exact (F.isSemistable_factor i hin).torsion_iff.mpr ((h i hin).mp hi)
  · intro i hi hin
    exact (F.isSemistable_factor i hin).torsionFree_iff.mpr
      (le_of_not_gt fun hlt ↦ hi.not_gt ((h i hin).mpr hlt))

/-- Under the Harder–Narasimhan property every object has a torsion sequence at `b`,
presented by its torsion subobject. -/
theorem exists_torsion_subobject (hW : W.HasHNProperty) (X : C) :
    ∃ A : Subobject X, W.torsion b (A : C) ∧ W.torsionFree b (cokernel A.arrow) := by
  obtain ⟨F⟩ := hW.nonempty_hnFiltration X
  obtain ⟨k, _, h⟩ := W.exists_torsion_chain b F
  exact ⟨F.chain k, h⟩

variable (hW : W.HasHNProperty) (Q : ObjectProperty C) [Q.ContainsZero]
  [Q.IsClosedUnderExtensions]

include hW

/-- The torsion class is the extension closure, including zero, of the semistable objects
of slope strictly greater than `b`. -/
theorem torsion_le_iff :
    W.torsion b ≤ Q ↔ ∀ X, W.IsSemistable X → (b : WithTop ℝ) < W.slope X → Q X := by
  refine ⟨fun h X hX hx ↦ h X (hX.torsion_iff.mpr hx), fun h X hX ↦ ?_⟩
  obtain ⟨F⟩ := hW.nonempty_hnFiltration X
  refine F.prop_of_forall_factor Q fun i hi ↦ h _ (F.isSemistable_factor i hi) ?_
  exact ((W.torsion_iff b F).mp hX).trans_le (W.slope_factor_mem_Icc F hi).1

/-- The torsion-free class is the extension closure, including zero, of the semistable
objects of slope at most `b`. -/
theorem torsionFree_le_iff :
    W.torsionFree b ≤ Q ↔ ∀ X, W.IsSemistable X → W.slope X ≤ b → Q X := by
  refine ⟨fun h X hX hx ↦ h X (hX.torsionFree_iff.mpr hx), fun h X hX ↦ ?_⟩
  obtain ⟨F⟩ := hW.nonempty_hnFiltration X
  refine F.prop_of_forall_factor Q fun i hi ↦ h _ (F.isSemistable_factor i hi) ?_
  have hn : ¬ IsZero X := F.n_eq_zero_iff.not.mp (by omega)
  exact (W.slope_factor_mem_Icc F hi).2.trans (((W.torsionFree_iff b F).mp hX).resolve_left hn)

/-- Under the Harder–Narasimhan property the two slope classes are mutual orthogonals.
Together with `exists_torsion_subobject` this gives the torsion pair at `b`. -/
theorem torsionTheory : Abelian.TorsionTheory (W.torsion b) (W.torsionFree b) := by
  have h : W.torsion b ≤ (W.torsionFree b).leftOrthogonal := by
    rw [W.torsion_le_iff b hW]
    exact fun X hX hx _ f hY ↦ hY f ⟨hX, hx⟩
  constructor
  · exact le_antisymm (fun _ hx Y f hy ↦ hx f (hy.1.torsionFree_iff.mpr hy.2)) h
  · exact le_antisymm (fun _ hy X f hx ↦ hy f (hx.1.torsion_iff.mpr hx.2))
      ((ObjectProperty.le_leftOrthogonal_iff_le_rightOrthogonal _ _).mp h)

end CategoryTheory.WeakStabilityFunction
