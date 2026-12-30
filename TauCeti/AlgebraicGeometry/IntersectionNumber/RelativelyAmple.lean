/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.AmpleLocus
import TauCeti.AlgebraicGeometry.Rigidity.Contraction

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

Combined with rigidity of contractions (`AlgebraicGeometry.Scheme.Hom.exists_iso_of_isContraction`),
this compares contractions through degrees: two contractions `c₁ : X ⟶ Q₁` and `c₂ : X ⟶ Q₂` of a
quasi-compact `X`, over `S`, with `Q₁` and `Q₂` locally of finite type over `S` and carrying
relatively ample classes `b₁` and `b₂`, are isomorphic under `X` as soon as `c₁^* b₁` and `c₂^* b₂`
have degree zero on the same proper curves in the fibres of `X ⟶ S`
(`LineBundleClass.exists_iso_of_isContraction_of_isRelativelyAmple`). A curve in the fibre of `c₁`
over a closed point `y` of `Q₁` is a proper curve in the fibre of `X ⟶ S` over the image of `y` in
`S` contracted by `c₁`, so `c₁^* b₁` has degree zero on it. Hence so does `c₂^* b₂`, and since `b₂`
is ample on the fibres of `Q₂`, the curve is contracted by `c₂`.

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

/-- **Contractions carrying relatively ample classes with the same curves of degree zero are
isomorphic.** Let `X` be quasi-compact, `f : X ⟶ S` a morphism, and, for `k = 1, 2`, let
`c_k : X ⟶ Q_k` be a contraction and `q_k : Q_k ⟶ S` a morphism locally of finite type with
`c_k ≫ q_k = f`, and `b_k` a class on `Q_k` relatively ample for `q_k`. If, for every `s` and every
integral curve `C` in the fibre of `f` over `s`, proper over `κ(s)`, the class `c₁^* b₁` has degree
zero on `C` exactly when `c₂^* b₂` does, then the two contractions are isomorphic under `X` and over
`S`. When `f` is proper, all closed integral curves in its fibres are proper. -/
theorem exists_iso_of_isContraction_of_isRelativelyAmple [CompactSpace X] {S : Scheme.{u}}
    {f : X ⟶ S}
    {Q₁ Q₂ : Scheme.{u}} {c₁ : X ⟶ Q₁} {c₂ : X ⟶ Q₂} [IsContraction c₁] [IsContraction c₂]
    {q₁ : Q₁ ⟶ S} {q₂ : Q₂ ⟶ S} [LocallyOfFiniteType q₁] [LocallyOfFiniteType q₂]
    (h₁ : c₁ ≫ q₁ = f) (h₂ : c₂ ≫ q₂ = f) {b₁ : LineBundleClass Q₁} {b₂ : LineBundleClass Q₂}
    (hb₁ : b₁.IsRelativelyAmple q₁) (hb₂ : b₂.IsRelativelyAmple q₂)
    (H : ∀ (s : S) (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of (S.residueField s)))]
      [IsProper (C ↘ Spec (.of (S.residueField s)))] (i : C ⟶ f.fiber s) [IsClosedImmersion i],
        C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s →
          topologicalKrullDim C = 1 →
            (intersectionNumber (S.residueField s) i (pullback (f.fiberι s) (pullback c₁ b₁)) = 0 ↔
              intersectionNumber (S.residueField s) i
                (pullback (f.fiberι s) (pullback c₂ b₂)) = 0)) :
    ∃ e : Q₁ ≅ Q₂, c₁ ≫ e.hom = c₂ ∧ e.hom ≫ q₂ = q₁ := by
  have := hb₁.isSeparated
  have := hb₂.isSeparated
  -- The targets are quasi-compact, as images of `X` under surjective morphisms.
  have : CompactSpace Q₁ := c₁.surjective.compactSpace c₁.continuous
  have : CompactSpace Q₂ := c₂.surjective.compactSpace c₂.continuous
  -- Each contraction contracts the curves in the closed fibres of the other.
  refine Scheme.Hom.exists_iso_of_isContraction c₁ c₂ q₁ q₂ (h₁.trans h₂.symm)
    (fun y hy C i _ _ hC ↦ Scheme.Hom.subsingleton_range_comp_of_forall_fiber_comp c₁ q₁ c₂ h₁
      (fun s C _ _ _ i _ hi hC hc ↦ ?_) hy C i hC)
    (fun y hy C i _ _ hC ↦ Scheme.Hom.subsingleton_range_comp_of_forall_fiber_comp c₂ q₂ c₁ h₂
      (fun s C _ _ _ i _ hi hC hc ↦ ?_) hy C i hC)
  · exact (intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple h₂ hb₂ i hi hC).mp
      ((H s C i hi hC).mp
        ((intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple h₁ hb₁ i hi hC).mpr hc))
  · exact (intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple h₁ hb₁ i hi hC).mp
      ((H s C i hi hC).mpr
        ((intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple h₂ hb₂ i hi hC).mpr hc))

end TauCeti.AlgebraicGeometry.LineBundleClass
