/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Curves.Normalization

/-!
# The projection formula for intersection numbers

Let `k` be a field, `C` an integral proper curve over `k` with finite-dimensional `H⁰(C, 𝒪_C)` and
`H¹(C, 𝒪_C)`, possibly singular, and `g : C' ⟶ C` a finite flat morphism over `k` of constant
rank `n`, where `H⁰(C', 𝒪_{C'})` and `H¹(C', 𝒪_{C'})` are finite-dimensional. Pulling back along
`g` multiplies degrees by `n` (`LineBundleClass.eulerDegree_pullback_of_finrank_eq`), and by
`[K(C') : K(C)]` for a finite dominant `g` from an integral scheme
(`LineBundleClass.eulerDegree_pullback_of_isDominant`).

For intersection numbers this is the **projection formula**. Let `ι : C ⟶ X` be a curve on a
scheme `X`, for instance a component of the special fibre of a regular model, and let
`ι' : C' ⟶ X'` be a curve on a scheme `X'` with a morphism `f : X' ⟶ X` carrying `C'` onto `C`
by `g`, that is `ι' ≫ f = g ≫ ι`. Then for every line-bundle class `a` on `X`,

`(f^* a · C') = n · (a · C)`,

the intersection number of `a` with the cycle `f_* C' = n C`
(`LineBundleClass.intersectionNumber_pullback_of_finrank_eq` and
`LineBundleClass.intersectionNumber_pullback_of_isDominant`). A dominant morphism of proper integral
curves is finite of positive degree, so there the factor is a positive integer
(`LineBundleClass.exists_intersectionNumber_pullback_eq_mul_of_isDominant`). Curves contracted by
`f` are treated by `LineBundleClass.intersectionNumber_eq_zero_of_eq_comp`. For a finite
modification `g`, such as the normalization of a singular curve, the factor is one: intersection
numbers with `C` may be computed on `C'`
(`LineBundleClass.intersectionNumber_comp_of_isModification`).

## Main results

* `LineBundleClass.intersectionNumber_comp_of_finrank_eq`: `(a · (g ≫ ι)) = n · (a · ι)`.
* `LineBundleClass.intersectionNumber_comp_of_isModification`: `(a · (g ≫ ι)) = (a · ι)` for a
  finite modification `g`.
* `LineBundleClass.intersectionNumber_pullback_of_finrank_eq` and
  `LineBundleClass.intersectionNumber_pullback_of_isDominant`: the projection formula
  `(f^* a · C') = n · (a · C)`.
* `LineBundleClass.exists_intersectionNumber_pullback_eq_mul_of_isDominant`: for a dominant morphism
  of proper integral curves, the projection formula holds with a factor `n > 0`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.2 (the projection formula on
  arithmetic surfaces).
* The proof of `LineBundleClass.exists_intersectionNumber_pullback_eq_mul_of_isDominant` is adapted
  from `exists_pos_eulerDegree_pullback` in QPainleve (Apache-2.0),
  [Curves/Degree/Pullback](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Curves/Degree/Pullback.lean).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

section Finite

variable (k : Type u) [Field k] {C C' : Scheme.{u}} [C.Over (Spec (.of k))]
  [C'.Over (Spec (.of k))] (g : C' ⟶ C) [g.IsOver (Spec (.of k))] [IsFinite g]
  [IsIntegral C] [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 1)]

variable {X X' : Scheme.{u}} (ι : C ⟶ X)

/-- **Intersection numbers with a finite flat cover of a curve.** If `g : C' ⟶ C` is finite flat
of constant rank `n` onto a curve `ι : C ⟶ X` as in
`LineBundleClass.eulerDegree_pullback_of_finrank_eq`, then the intersection number of a class `a`
on `X` with `C'`, mapping to `X` by `g ≫ ι`, is `n` times its intersection number with `C`. -/
theorem intersectionNumber_comp_of_finrank_eq [Flat g] {n : ℕ} (hg : ∀ x, g.finrank x = n)
    (a : LineBundleClass X) :
    intersectionNumber k (g ≫ ι) a = n * intersectionNumber k ι a := by
  rw [intersectionNumber_def, intersectionNumber_def, ← pullback_comp,
    eulerDegree_pullback_of_finrank_eq k g hg]

/-- **Intersection numbers with a finite modification of a curve.** If `g : C' ⟶ C` is a finite
modification over `k` from an integral scheme onto a curve `ι : C ⟶ X`, as in
`LineBundleClass.eulerDegree_pullback_of_isModification`, for instance the normalization of `C`,
then every class `a` on `X` has the same intersection number with `C'`, mapping to `X` by
`g ≫ ι`, as with `C`. -/
theorem intersectionNumber_comp_of_isModification [IsIntegral C'] [IsModification g]
    (a : LineBundleClass X) : intersectionNumber k (g ≫ ι) a = intersectionNumber k ι a := by
  rw [intersectionNumber_def, intersectionNumber_def, ← pullback_comp,
    eulerDegree_pullback_of_isModification k g]

/-- **The projection formula.** Let `ι : C ⟶ X` and `ι' : C' ⟶ X'` be curves, `f : X' ⟶ X` a
morphism and `g : C' ⟶ C` a finite flat morphism of constant rank `n` with `ι' ≫ f = g ≫ ι`, where
`C` and `C'` are as in `LineBundleClass.eulerDegree_pullback_of_finrank_eq`. Then
`(f^* a · C') = n · (a · C)` for every line-bundle class `a` on `X`: the pullback of `a` meets `C'`
as `a` meets the pushforward `f_* C' = n C`. -/
theorem intersectionNumber_pullback_of_finrank_eq [Flat g] {n : ℕ} (hg : ∀ x, g.finrank x = n)
    (f : X' ⟶ X) {ι' : C' ⟶ X'} (w : ι' ≫ f = g ≫ ι) (a : LineBundleClass X) :
    intersectionNumber k ι' (pullback f a) = n * intersectionNumber k ι a := by
  rw [intersectionNumber_pullback, w, intersectionNumber_comp_of_finrank_eq k g ι hg]

/-- **The projection formula for a finite dominant morphism.** Let `ι : C ⟶ X` and `ι' : C' ⟶ X'`
be curves, `f : X' ⟶ X` a morphism and `g : C' ⟶ C` a finite dominant morphism with
`ι' ≫ f = g ≫ ι`, where `C` and `C'` are as in
`LineBundleClass.eulerDegree_pullback_of_isDominant`. Then
`(f^* a · C') = [K(C') : K(C)] · (a · C)` for every line-bundle class `a` on `X`. The curve `C`
may be singular and `g` need not be flat. -/
theorem intersectionNumber_pullback_of_isDominant [IsIntegral C'] [IsDominant g] (f : X' ⟶ X)
    {ι' : C' ⟶ X'} (w : ι' ≫ f = g ≫ ι) (a : LineBundleClass X) :
    intersectionNumber k ι' (pullback f a) =
      Module.finrank g.functionFieldMap.hom.fieldRange C'.functionField *
        intersectionNumber k ι a := by
  rw [intersectionNumber_pullback, w, intersectionNumber_def, intersectionNumber_def,
    ← pullback_comp, eulerDegree_pullback_of_isDominant k g]

end Finite

/-- **The projection formula for proper integral curves.** Let `g : C' ⟶ C` be a dominant morphism
over `k` of proper integral curves, and let `ι : C ⟶ X`, `ι' : C' ⟶ X'` and `f : X' ⟶ X` satisfy
`ι' ≫ f = g ≫ ι`. Then there is an integer `n > 0`, the degree `[K(C') : K(C)]`, with
`(f^* a · C') = n · (a · C)` for every line-bundle class `a` on `X`. -/
theorem exists_intersectionNumber_pullback_eq_mul_of_isDominant (k : Type u) [Field k]
    {C C' X X' : Scheme.{u}} [C.Over (Spec (.of k))] [C'.Over (Spec (.of k))] [C.IsCurveOver k]
    [C'.IsCurveOver k] (g : C' ⟶ C) [g.IsOver (Spec (.of k))] [IsDominant g] (ι : C ⟶ X)
    (f : X' ⟶ X) {ι' : C' ⟶ X'} (w : ι' ≫ f = g ≫ ι) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : LineBundleClass X,
      intersectionNumber k ι' (pullback f a) = n * intersectionNumber k ι a := by
  have hdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k
  have : IsFinite g := g.isFinite_of_isDominant_of_isCurveOver (k := k)
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  have hdeg : 0 < g.toRationalMap.topologicalDegree :=
    (Scheme.RationalMap.topologicalDegree_pos_iff k g.toRationalMap).2
      ((Scheme.IsCurveOver.topologicalKrullDim_eq_one k).trans hdim.symm)
  rw [Scheme.Hom.topologicalDegree_toRationalMap] at hdeg
  exact ⟨_, hdeg, intersectionNumber_pullback_of_isDominant k g ι f w⟩

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
