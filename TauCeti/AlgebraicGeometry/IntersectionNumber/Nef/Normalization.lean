/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Testing nefness and numerical triviality on regular curves

Let `Y` be a scheme over a field `k`. Nefness and numerical triviality of a line-bundle class `a`
on `Y` are defined by the degrees `(a · C) = deg_k (a|_C)` on the integral closed curves `C ⊆ Y`,
which may be singular. This file shows that it suffices to test regular curves, at the price of
testing morphisms rather than closed immersions: a class is nef exactly when
`deg_k (g^* a) ≥ 0` for every morphism `g : C' ⟶ Y` over `k` from a regular proper integral curve
`C'` over `k`, and, when `Y` is proper over `k`, numerically trivial exactly when all these degrees
vanish. Constant morphisms `g` are included; they contribute degree zero.

The reason is that the normalization `ν : C^ν ⟶ C` of an integral proper curve in its function
field is a finite modification from a regular curve
(`AlgebraicGeometry.Scheme.exists_isRegular_isModification_of_isCurveOver`), and pulling back along
a finite modification does not change degrees
(`TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_comp_of_isModification`), so
`(a · C) = deg_k (ν^* (a|_C))`. Over an imperfect field a regular curve need not be smooth, so
regular curves are the general test objects. Over a perfect field a regular curve is smooth,
and the test curves may be taken smooth.

Applied to the fibres `X_s` of a morphism `f : X ⟶ S`, with degrees over the residue fields
`κ(s)`, this tests relative nefness and relative numerical triviality on morphisms from regular
proper integral `κ(s)`-curves to the fibres.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.isNef_iff_forall_isRegular`: on a separated scheme
  locally of finite type over `k`, nefness is nonnegativity of the degree along every morphism over
  `k` from a regular curve;
* `TauCeti.AlgebraicGeometry.LineBundleClass.numericallyTrivial_iff_forall_isRegular`: on a proper
  `k`-scheme, numerical triviality is vanishing of these degrees;
* `TauCeti.AlgebraicGeometry.LineBundleClass.isNef_iff_forall_smooth` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.numericallyTrivial_iff_forall_smooth`: over a perfect
  field the test curves may be taken smooth;
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelNef_iff_forall_isRegular` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.relNumericallyTrivial_iff_forall_isRegular`: the
  relative versions, tested on regular curves in the fibres.

## References

* [The Stacks Project, Section 33.44 (Tag 0AYQ)](https://stacks.math.columbia.edu/tag/0AYQ):
  degrees of invertible modules on proper curves.
* [The Stacks Project, Lemma 33.25.8 (Tag 0B8X)](https://stacks.math.columbia.edu/tag/0B8X):
  over a perfect field, a scheme locally of finite type is smooth at its regular points.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

section Absolute

variable {k : Type u} [Field k] {Y : Scheme.{u}} {y : Y ⟶ Spec (.of k)} {a : LineBundleClass Y}

/-- A morphism over `k` from a proper integral curve has the same degrees as the morphism from the
normalization of the curve, which is a regular curve over `k`. -/
private theorem exists_isRegular_intersectionNumber_eq (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [C.IsCurveOver k] (i : C ⟶ Y) (hi : C ↘ Spec (.of k) = i ≫ y) :
    ∃ (C' : Scheme.{u}) (_ : C'.Over (Spec (.of k))) (_ : C'.IsCurveOver k) (_ : IsRegular C')
      (i' : C' ⟶ Y), C' ↘ Spec (.of k) = i' ≫ y ∧
        ∀ b : LineBundleClass Y, intersectionNumber k i' b = intersectionNumber k i b := by
  obtain ⟨C', _, _, _, ν, _, _, _, _⟩ :=
    Scheme.exists_isRegular_isModification_of_isCurveOver k (X := C)
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  exact ⟨C', inferInstance, inferInstance, inferInstance, ν ≫ i,
    by rw [← comp_over ν (Spec (.of k)), hi, Category.assoc],
    intersectionNumber_comp_of_isModification k ν i⟩

/-- **Nefness tested on regular curves.** On a separated scheme locally of finite type over `k`,
a class is nef exactly when its degree is nonnegative along every morphism over `k` from a
regular proper integral curve over `k`. -/
theorem isNef_iff_forall_isRegular [IsSeparated y] [LocallyOfFiniteType y] :
    IsNef k y a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsRegular C] (i : C ⟶ Y),
        C ↘ Spec (.of k) = i ≫ y → 0 ≤ intersectionNumber k i a := by
  refine ⟨fun h C _ _ _ i hi ↦ h.intersectionNumber_nonneg_of_isCurveOver i hi, fun h ↦
    isNef_iff_intersectionNumber_nonneg.mpr fun C _ _ i hi ↦ ?_⟩
  obtain ⟨C', _, _, _, i', hi', hdeg⟩ := exists_isRegular_intersectionNumber_eq C i hi
  rw [← hdeg a]
  exact h C' i' hi'

/-- **Nefness tested on smooth curves.** On a separated scheme locally of finite type over a
perfect field `k`, a class is nef exactly when its degree is nonnegative along every morphism over
`k` from a smooth proper integral curve over `k`. -/
theorem isNef_iff_forall_smooth [PerfectField k] [IsSeparated y] [LocallyOfFiniteType y] :
    IsNef k y a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [Smooth (C ↘ Spec (.of k))]
        (i : C ⟶ Y), C ↘ Spec (.of k) = i ≫ y → 0 ≤ intersectionNumber k i a := by
  refine ⟨fun h C _ _ _ i hi ↦ h.intersectionNumber_nonneg_of_isCurveOver i hi, fun h ↦
    isNef_iff_forall_isRegular.mpr fun C _ _ _ i hi ↦ ?_⟩
  have : Smooth (C ↘ Spec (.of k)) := (C ↘ Spec (.of k)).smooth_of_isRegularLocalRing_stalk
  exact h C i hi

section Proper

variable [IsProper y]

/-- **Numerical triviality tested on morphisms from curves.** On a proper scheme over `k`, a class
is numerically trivial exactly when its degree vanishes along every morphism over `k` from a
proper integral curve over `k`, constant morphisms included. -/
theorem numericallyTrivial_iff_intersectionNumber_eq_zero :
    NumericallyTrivial k y a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ Y),
        C ↘ Spec (.of k) = i ≫ y → intersectionNumber k i a = 0 := by
  rw [numericallyTrivial_iff_isNef_and_isNef_inv, isNef_iff_intersectionNumber_nonneg,
    isNef_iff_intersectionNumber_nonneg]
  refine ⟨fun ⟨h, h'⟩ C _ _ i hi ↦ ?_, fun h ↦
    ⟨fun C _ _ i hi ↦ (h C i hi).ge, fun C _ _ i hi ↦ ?_⟩⟩
  -- in both directions, `(a⁻¹ · C) = -(a · C)` on the proper integral curve `C`
  all_goals have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  · have h'' := h' C i hi
    rw [intersectionNumber_inv_of_isIntegral] at h''
    exact le_antisymm (neg_nonneg.mp h'') (h C i hi)
  · rw [intersectionNumber_inv_of_isIntegral, h C i hi, neg_zero]

/-- **Numerical triviality tested on regular curves.** On a proper scheme over `k`, a class is
numerically trivial exactly when its degree vanishes along every morphism over `k` from a regular
proper integral curve over `k`. -/
theorem numericallyTrivial_iff_forall_isRegular :
    NumericallyTrivial k y a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsRegular C] (i : C ⟶ Y),
        C ↘ Spec (.of k) = i ≫ y → intersectionNumber k i a = 0 := by
  rw [numericallyTrivial_iff_intersectionNumber_eq_zero]
  refine ⟨fun h C _ _ _ i hi ↦ h C i hi, fun h C _ _ i hi ↦ ?_⟩
  obtain ⟨C', _, _, _, i', hi', hdeg⟩ := exists_isRegular_intersectionNumber_eq C i hi
  rw [← hdeg a]
  exact h C' i' hi'

/-- **Numerical triviality tested on smooth curves.** On a proper scheme over a perfect field `k`,
a class is numerically trivial exactly when its degree vanishes along every morphism over `k` from
a smooth proper integral curve over `k`. -/
theorem numericallyTrivial_iff_forall_smooth [PerfectField k] :
    NumericallyTrivial k y a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [Smooth (C ↘ Spec (.of k))]
        (i : C ⟶ Y), C ↘ Spec (.of k) = i ≫ y → intersectionNumber k i a = 0 := by
  refine ⟨fun h C _ _ _ i hi ↦ numericallyTrivial_iff_intersectionNumber_eq_zero.mp h C i hi,
    fun h ↦ numericallyTrivial_iff_forall_isRegular.mpr fun C _ _ _ i hi ↦ ?_⟩
  have : Smooth (C ↘ Spec (.of k)) := (C ↘ Spec (.of k)).smooth_of_isRegularLocalRing_stalk
  exact h C i hi

end Proper

end Absolute

section Relative

variable {X S : Scheme.{u}} {f : X ⟶ S} {a : LineBundleClass X}

/-- **Relative nefness tested on regular curves in the fibres.** For a separated morphism `f`
locally of finite type, a class is relatively nef exactly when, for every point `s` of the base,
its pullback to the fibre `X_s` has nonnegative degree over `κ(s)` along every morphism over `κ(s)`
from a regular proper integral `κ(s)`-curve to `X_s`. -/
theorem isRelNef_iff_forall_isRegular [IsSeparated f] [LocallyOfFiniteType f] :
    IsRelNef f a ↔
      ∀ (s : S) (C : Scheme.{u}) [C.Over (Spec (.of (S.residueField s)))]
        [C.IsCurveOver (S.residueField s)] [IsRegular C] (i : C ⟶ f.fiber s),
        C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s →
          0 ≤ intersectionNumber (S.residueField s) i (pullback (f.fiberι s) a) := by
  refine (isRelNef_iff f a).trans (forall_congr' fun s ↦ ?_)
  have : IsSeparated (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹_›
  have : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹_›
  exact isNef_iff_forall_isRegular

/-- **Relative numerical triviality tested on regular curves in the fibres.** For a proper
morphism `f`, a class `a` satisfies `a ≡_f 0` exactly when, for every point `s` of the base, its
pullback to the fibre `X_s` has degree zero over `κ(s)` along every morphism over `κ(s)` from a
regular proper integral `κ(s)`-curve to `X_s`. -/
theorem relNumericallyTrivial_iff_forall_isRegular [IsProper f] :
    RelNumericallyTrivial f a ↔
      ∀ (s : S) (C : Scheme.{u}) [C.Over (Spec (.of (S.residueField s)))]
        [C.IsCurveOver (S.residueField s)] [IsRegular C] (i : C ⟶ f.fiber s),
        C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s →
          intersectionNumber (S.residueField s) i (pullback (f.fiberι s) a) = 0 := by
  refine (relNumericallyTrivial_iff f a).trans (forall_congr' fun s ↦ ?_)
  have : IsProper (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹_›
  exact numericallyTrivial_iff_forall_isRegular

end Relative

end TauCeti.AlgebraicGeometry.LineBundleClass
