/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Addition
public import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Ordered covers of relative effective Cartier divisors

For a family of representing schemes for finite degree divisors of a proper smooth
relative curve, the successive addition maps give a finite flat cover from each
ordered power. The cover of degree `d` has rank `d!`. It descends universal
closedness from the ordered power to the representing scheme.

## References

* The Stacks Project, Tag 0B9I, moduli of divisors on smooth curves.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The ordered powers of a scheme over a base, formed by repeated fibre products. -/
@[expose]
def orderedDivisorPower : ℕ → Over S
  | 0 => Over.mk (𝟙 S)
  | n + 1 => orderedDivisorPower n ⊗ Over.mk f

/-- The zeroth ordered power is the base. -/
@[simp]
theorem orderedDivisorPower_zero : orderedDivisorPower f 0 = Over.mk (𝟙 S) :=
  rfl

/-- The next ordered power is obtained by adjoining one copy of the curve. -/
theorem orderedDivisorPower_succ (n : ℕ) :
    orderedDivisorPower f (n + 1) = orderedDivisorPower f n ⊗ Over.mk f :=
  rfl

instance [IsProper f] (n : ℕ) : IsProper (orderedDivisorPower f n).hom := by
  induction n with
  | zero =>
    rw [orderedDivisorPower_zero]
    exact inferInstanceAs (IsProper (𝟙 S))
  | succ n ih =>
    rw [orderedDivisorPower_succ, Over.tensorObj_hom]
    exact inferInstanceAs (IsProper ((pullback.fst (orderedDivisorPower f n).hom f) ≫
      (orderedDivisorPower f n).hom))

variable [IsProper f] [SmoothOfRelativeDimension 1 f]
  {H : ℕ → Over S}
  (e : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (H n))

/-- The map from the ordered power to the space of divisors, obtained by adding the
graphs of the points in order. -/
@[expose]
def orderedDivisorCover : (n : ℕ) → orderedDivisorPower f n ⟶ H n
  | 0 => (e 0).homEquiv.symm default
  | n + 1 => (orderedDivisorCover n ▷ Over.mk f) ≫ (e n).effectiveCartierAddition (e (n + 1))

/-- The cover on the next ordered power adjoins the last point by divisor addition. -/
theorem orderedDivisorCover_succ (n : ℕ) :
    orderedDivisorCover f e (n + 1) =
      (orderedDivisorCover f e n ▷ Over.mk f) ≫ (e n).effectiveCartierAddition (e (n + 1)) :=
  rfl

private theorem isIso_orderedDivisorCover_zero : IsIso (orderedDivisorCover f e 0) := by
  let g := Over.mkIdTerminal.from (H 0)
  refine ⟨g, Over.mkIdTerminal.hom_ext _ _, (e 0).homEquiv.injective (Subsingleton.elim _ _)⟩

private theorem isPullback_orderedDivisorCover_whiskerRight (n : ℕ) :
    IsPullback (pullback.fst (orderedDivisorPower f n).hom (Over.mk f).hom)
      (orderedDivisorCover f e n ▷ Over.mk f).left (orderedDivisorCover f e n).left
      (pullback.fst (H n).hom (Over.mk f).hom) := by
  refine IsPullback.of_bot ?_ (Over.whiskerRight_left_fst (orderedDivisorCover f e n)).symm
    (.of_hasPullback _ _)
  simpa only [Over.whiskerRight_left_snd, Over.w] using
    IsPullback.of_hasPullback (orderedDivisorPower f n).hom (Over.mk f).hom

/-- The ordered cover is finite, flat and locally of finite presentation. Its rank at
every point of the representing scheme is the factorial of the degree. -/
theorem orderedDivisorCover_properties (n : ℕ) :
    IsFinite (orderedDivisorCover f e n).left ∧ Flat (orderedDivisorCover f e n).left ∧
      LocallyOfFinitePresentation (orderedDivisorCover f e n).left ∧
      ∀ t : (H n).left, (orderedDivisorCover f e n).left.finrank t = n.factorial := by
  induction n with
  | zero =>
    have := isIso_orderedDivisorCover_zero f e
    have : IsIso (orderedDivisorCover f e 0).left :=
      inferInstanceAs (IsIso ((Over.forget S).map (orderedDivisorCover f e 0)))
    exact ⟨inferInstance, inferInstance, inferInstance, fun t ↦ by
      simpa only [Pi.one_apply, Nat.factorial_zero] using
        congrFun (Scheme.Hom.finrank_eq_one_of_isIso (orderedDivisorCover f e 0).left) t⟩
  | succ n ih =>
    obtain ⟨hfinite, hflat, hlfp, hrank⟩ := ih
    let a := (orderedDivisorCover f e n ▷ Over.mk f).left
    let b := ((e n).effectiveCartierAddition (e (n + 1))).left
    have hpb := isPullback_orderedDivisorCover_whiskerRight f e n
    have : IsFinite a := MorphismProperty.of_isPullback hpb inferInstance
    have : Flat a := MorphismProperty.of_isPullback hpb inferInstance
    have : LocallyOfFinitePresentation a := MorphismProperty.of_isPullback hpb inferInstance
    have ha (y : (H n ⊗ Over.mk f).left) : a.finrank y = n.factorial :=
      (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb y).trans (hrank _)
    have hb (t : (H (n + 1)).left) : b.finrank t = n + 1 :=
      (e n).finrank_effectiveCartierAddition_left (e (n + 1)) t
    have h : IsFinite (a ≫ b) ∧ Flat (a ≫ b) ∧ LocallyOfFinitePresentation (a ≫ b) ∧
        ∀ t, (a ≫ b).finrank t = (n + 1).factorial := by
      refine ⟨inferInstance, inferInstance, inferInstance, fun t ↦ ?_⟩
      rw [Scheme.Hom.finrank_comp a b ha, hb, Nat.factorial_succ, Nat.mul_comm]
    exact h

/-- The underlying map of the ordered cover is surjective. -/
theorem surjective_orderedDivisorCover (n : ℕ) :
    Surjective (orderedDivisorCover f e n).left := by
  obtain ⟨hfinite, hflat, _, hrank⟩ := orderedDivisorCover_properties f e n
  exact (Scheme.Hom.one_le_finrank_iff_surjective _).mp fun t ↦ by
    rw [hrank]
    exact Nat.factorial_pos n

include e in
/-- A scheme representing fixed degree divisors of a proper smooth relative curve is
universally closed over the base. -/
theorem universallyClosed_of_relativeEffectiveCartierDegreeRepresentable (n : ℕ) :
    UniversallyClosed (H n).hom := by
  have := surjective_orderedDivisorCover f e n
  have : UniversallyClosed ((orderedDivisorCover f e n).left ≫ (H n).hom) := by
    rw [Over.w]
    infer_instance
  exact UniversallyClosed.of_comp_surjective (orderedDivisorCover f e n).left (H n).hom

include e in
/-- A separated, locally finite type representative of fixed degree divisors is proper. -/
theorem isProper_of_relativeEffectiveCartierDegreeRepresentable (n : ℕ)
    [IsSeparated (H n).hom] [LocallyOfFiniteType (H n).hom] : IsProper (H n).hom := by
  have := universallyClosed_of_relativeEffectiveCartierDegreeRepresentable f e n
  exact ⟨⟩

end

end TauCeti.AlgebraicGeometry
