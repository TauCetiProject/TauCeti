/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.AmpleLocus

/-!
# Degrees of pullbacks of relatively ample classes on curves in fibres

Let `f : X ⟶ Z` be a morphism, `φ : X ⟶ P` a morphism over `Z` to a scheme `q : P ⟶ Z`, and `b`
a class on `P` relatively ample for `q`. Since `b` is ample on the fibres of `q`, the degree of
`φ^* b` on a proper integral curve `C` mapping to a fibre of `f` detects whether `φ` contracts `C`
(for instance, `C` a closed integral curve in a fibre of a proper `f`, or its normalization): it is
positive when `φ` does not map `C` to a single point
(`LineBundleClass.intersectionNumber_pullback_pos_of_not_subsingleton_range`),
and zero exactly when it does
(`LineBundleClass.intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple`).

## References

* S. Schröer, *There is no Enriques surface over the integers*, Annals of Mathematics 197 (2023),
  proof of Theorem 1.3, for the curves contracted by the morphism defined by a semiample sheaf.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X Z : Scheme.{u}}

/-- **Pullbacks of relatively ample classes are positive on the curves they do not contract.**
Let `f : X ⟶ Z` and `φ : X ⟶ P` be morphisms with `φ` over `Z`, and let `b` be a relatively
ample class on `P`. Let `C` be a proper integral curve over `κ(z)`, of dimension one, with a
morphism `i : C ⟶ X_z` over `κ(z)` to the fibre of `f` over `z`. If `φ` does not map `C` to a
single point of `P`, then `φ^* b` has positive degree on `C` over `κ(z)`. -/
theorem intersectionNumber_pullback_pos_of_not_subsingleton_range {P : Scheme.{u}} {f : X ⟶ Z}
    {q : P ⟶ Z} {φ : X ⟶ P} (hφ : φ ≫ q = f) {b : LineBundleClass P}
    (hb : b.IsRelativelyAmple q) {z : Z} {C : Scheme.{u}} [IsIntegral C]
    [C.Over (Spec (.of (Z.residueField z)))] [IsProper (C ↘ Spec (.of (Z.residueField z)))]
    (i : C ⟶ f.fiber z)
    (hi : C ↘ Spec (.of (Z.residueField z)) = i ≫ f.fiberToSpecResidueField z)
    (hC : topologicalKrullDim C = 1) (hφC : ¬ (Set.range (i ≫ f.fiberι z ≫ φ)).Subsingleton) :
    0 < intersectionNumber (Z.residueField z) i (pullback (f.fiberι z) (pullback φ b)) := by
  subst hφ
  let κ := Z.residueField z
  have : C.IsCurveOver κ := ⟨hC⟩
  -- The curve maps into the fibre of `q` over `z` through the induced map of fibres.
  let : (q.fiber z).Over (Spec (.of κ)) := ⟨q.fiberToSpecResidueField z⟩
  let j := i ≫ φ.fiberCompMap q z
  have : j.IsOver (Spec (.of κ)) :=
    ⟨by
      rw [Category.assoc]
      exact (congrArg (i ≫ ·) (φ.fiberCompMap_fiberToSpecResidueField q z)).trans hi.symm⟩
  have hj : j ≫ q.fiberι z = i ≫ (φ ≫ q).fiberι z ≫ φ := by
    simp only [j, Category.assoc, Scheme.Hom.fiberCompMap_fiberι]
  have hj' : ¬ Subsingleton j.image := fun _ ↦ hφC <| by
    rw [← hj, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ← j.toImage_imageι,
      Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact (Set.subsingleton_of_subsingleton.image _).image _
  -- The class `b` is ample on the fibre of `q`, so its degree along `j` is positive.
  have hpos := (hb.isAmple_pullback_fiberι z).intersectionNumber_pos_of_not_subsingleton_image
    (k := κ) j hj'
  rwa [intersectionNumber_pullback, hj, ← Category.assoc, ← intersectionNumber_pullback,
    ← intersectionNumber_pullback] at hpos

/-- **Pullbacks of relatively ample classes vanish exactly on the curves they contract.** Let
`f : X ⟶ Z` and `φ : X ⟶ P` be morphisms with `φ` over `Z`, and let `b` be a relatively ample
class on `P`. Let `C` be a proper integral curve over `κ(z)`, of dimension one, with a morphism
`i : C ⟶ X_z` over `κ(z)` to the fibre of `f` over `z`. Then `φ^* b` has degree zero on `C` over
`κ(z)` exactly when `φ` maps `C` to a single point of `P`; otherwise its degree is positive
(`LineBundleClass.intersectionNumber_pullback_pos_of_not_subsingleton_range`). -/
theorem intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple {P : Scheme.{u}}
    {f : X ⟶ Z} {q : P ⟶ Z} {φ : X ⟶ P} (hφ : φ ≫ q = f) {b : LineBundleClass P}
    (hb : b.IsRelativelyAmple q) {z : Z} {C : Scheme.{u}} [IsIntegral C]
    [C.Over (Spec (.of (Z.residueField z)))] [IsProper (C ↘ Spec (.of (Z.residueField z)))]
    (i : C ⟶ f.fiber z)
    (hi : C ↘ Spec (.of (Z.residueField z)) = i ≫ f.fiberToSpecResidueField z)
    (hC : topologicalKrullDim C = 1) :
    intersectionNumber (Z.residueField z) i (pullback (f.fiberι z) (pullback φ b)) = 0 ↔
      (Set.range (i ≫ f.fiberι z ≫ φ)).Subsingleton := by
  refine ⟨fun h ↦ by_contra fun hφC ↦
    (intersectionNumber_pullback_pos_of_not_subsingleton_range hφ hb i hi hC hφC).ne' h, fun h ↦ ?_⟩
  -- A morphism with a single point in its image pulls every class back to the trivial class.
  obtain ⟨x⟩ : Nonempty C := inferInstance
  rw [intersectionNumber_pullback, intersectionNumber_pullback, Category.assoc,
    intersectionNumber_def, pullback_eq_one_of_constant _ _
      (fun y ↦ h (Set.mem_range_self y) (Set.mem_range_self x)), eulerDegree_one]

end TauCeti.AlgebraicGeometry.LineBundleClass
