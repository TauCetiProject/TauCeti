/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.DualNumber
import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective.RationalPoint

/-!
# Closed immersions detected by rational points and tangent vectors

For a proper morphism of locally finite-type schemes over an algebraically closed
field, injectivity on points with values in the dual numbers implies that the morphism
is a closed immersion. Injectivity on rational points detects universal injectivity, and
injectivity on their tangent vectors detects formal unramifiedness.

## Reference

* J. S. Milne, *Abelian Varieties*, Chapter III, Lemma 2.4.
-/

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry (tangentTest tangentTestReduction)

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (f : X ⟶ Y)
  (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType (f ≫ π)]

/-- A proper morphism whose source is locally of finite type over an algebraically closed
field is a closed immersion if it is injective on dual-number points. -/
theorem IsClosedImmersion.of_isProper_of_injective_dualNumberPoints [IsProper f]
    (h : ∀ x y : (tangentTest k k).left ⟶ X,
      x ≫ f ≫ π = (tangentTest k k).hom → y ≫ f ≫ π = (tangentTest k k).hom →
      x ≫ f = y ≫ f → x = y) : IsClosedImmersion f := by
  have : FormallyUnramified f :=
    .of_injective_tangent f π fun x y hx hy _ heq ↦ h x y hx hy heq
  have hinj : UniversallyInjective f := .of_injective_rationalPoints f π fun x y hx hy heq ↦ by
    let p := (tangentTest k k).hom
    have hred : (tangentTestReduction k k).left ≫ p = 𝟙 _ := Over.w (tangentTestReduction k k)
    have eq := h (p ≫ x) (p ≫ y) (by rw [Category.assoc, hx, Category.comp_id])
      (by rw [Category.assoc, hy, Category.comp_id]) (by simp only [Category.assoc, heq])
    simpa only [← Category.assoc, hred, Category.id_comp] using
      congrArg ((tangentTestReduction k k).left ≫ ·) eq
  exact (IsClosedImmersion.iff_isProper_and_mono f).2
    ⟨inferInstance, (FormallyUnramified.mono_iff_universallyInjective f).2 hinj⟩

/-- A proper morphism whose source is locally of finite type over an algebraically closed
field `k` is a closed immersion if and only if it is injective on `k`-rational points and on the
tangent vectors over each such point. The vectors are lifts along the reduction of the
dual-number spectrum over `k`. -/
theorem isClosedImmersion_iff_injective_rationalPoints_and_tangent [IsProper f] :
    IsClosedImmersion f ↔
      (∀ x y : Spec (.of k) ⟶ X, x ≫ f ≫ π = 𝟙 _ → y ≫ f ≫ π = 𝟙 _ →
        x ≫ f = y ≫ f → x = y) ∧
      ∀ x y : (tangentTest k k).left ⟶ X,
        x ≫ f ≫ π = (tangentTest k k).hom → y ≫ f ≫ π = (tangentTest k k).hom →
        (tangentTestReduction k k).left ≫ x = (tangentTestReduction k k).left ≫ y →
        x ≫ f = y ≫ f → x = y := by
  refine ⟨fun _ ↦ ⟨fun _ _ _ _ h ↦ (cancel_mono f).mp h,
    fun _ _ _ _ _ h ↦ (cancel_mono f).mp h⟩, ?_⟩
  rintro ⟨hpoints, htangent⟩
  apply IsClosedImmersion.of_isProper_of_injective_dualNumberPoints f π
  intro x y hx hy heq
  refine htangent x y hx hy (hpoints _ _ ?_ ?_ ?_) heq
  · rw [Category.assoc, hx]
    exact Over.w (tangentTestReduction k k)
  · rw [Category.assoc, hy]
    exact Over.w (tangentTestReduction k k)
  · simp only [Category.assoc, heq]

end AlgebraicGeometry
