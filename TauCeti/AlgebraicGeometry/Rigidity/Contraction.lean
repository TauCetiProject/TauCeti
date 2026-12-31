/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.Curves.Lift
import TauCeti.AlgebraicGeometry.Descent.Contraction.Basic
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ContractedCurve
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Rigidity of contractions

Let `f : X ⟶ Y` be a contraction, a proper morphism with `𝒪_Y ≅ f_* 𝒪_X`, of schemes over a
base `S`, and let `g : X ⟶ Z` be a morphism over `S` to a scheme separated and locally of finite
type over `S`. If `g` maps every integral curve contained in a fibre of `f` over a closed point of
`Y` to a single point of `Z`, then `g` factors uniquely through `f`
(`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isContraction`). The test is on curves, not
on whole fibres, and only the fibres over closed points of `Y` are tested. Consequently two
contractions of `X` that contract each other's curves are isomorphic under `X`
(`AlgebraicGeometry.Scheme.Hom.exists_iso_of_isContraction`).

The descended morphism is constructed from the scheme-theoretic image `Γ` of
`(f, g) : X ⟶ Y ×_S Z`. Its projection `π : Γ ⟶ Y` is proper. If `π` had an infinite fibre over a
closed point `y`, that fibre would contain an integral curve (by
`AlgebraicGeometry.Scheme.Hom.exists_curve_in_fiber_of_not_isFinite`), and a curve in the fibre
`X_y` maps onto it (`AlgebraicGeometry.Scheme.Hom.exists_isCurveOver_subscheme_of_surjective`).
That curve is contracted by `g`, but the fibre of `Y ×_S Z` over `y` is locally quasi-finite
over `Z` (`AlgebraicGeometry.Scheme.Hom.locallyQuasiFinite_fiberι_comp_pullbackSnd`), because the
residue field `κ(y)` of a closed point is finite over that of its image in `S`. So the curve
would map to finitely many points, which is impossible
(`AlgebraicGeometry.Scheme.Hom.not_subsingleton_range_comp_of_locallyQuasiFinite`). Hence `π`
is finite, in particular affine, so `X ⟶ Γ` descends along `f` to a morphism `Y ⟶ Γ`
(`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isAffineHom`), and the
factorization is its composite with the projection to `Z`. Uniqueness holds because a contraction is
an epimorphism.

No Noetherian hypothesis on `S` and no connectedness of the fibres of `f` is used; `Y` is assumed
quasi-compact, so that finiteness of `π` can be tested over closed points.

## Main results

* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isContraction`: a morphism contracting
  the curves in the closed fibres of a contraction factors uniquely through it.
* `AlgebraicGeometry.Scheme.Hom.exists_iso_of_isContraction`: two contractions of `X`, separated
  and locally of finite type over `S`, each contracting the curves in the closed fibres of the
  other, are isomorphic under `X` and over `S`.
* `AlgebraicGeometry.Scheme.Hom.subsingleton_range_comp_of_forall_fiber_comp`: a morphism
  contracting the proper curves in the fibres of `f ≫ p` that `f` contracts also contracts the
  curves in the closed fibres of a proper `f`, so the hypothesis of rigidity can be tested on the
  fibres over `S`.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Annals of Mathematics 197 (2023),
  proof of Theorem 1.3, for this rigidity property of contractions and its proof through the
  graph of the morphism.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y Z S : Scheme.{u}}

variable (f : X ⟶ Y) (p : Y ⟶ S) (q : Z ⟶ S) (g : X ⟶ Z)

/-- The projection to `Y` of the scheme-theoretic image of `(f, g) : X ⟶ Y ×_S Z` is finite when
`g` contracts the curves in the fibres of `f` over closed points. -/
private theorem isFinite_imageι_lift_comp_fst [IsProper f] [LocallyOfFiniteType p]
    [IsSeparated q] [LocallyOfFiniteType q] [CompactSpace Y] (hg : f ≫ p = g ≫ q)
    (H : ∀ y : Y, IsClosed ({y} : Set Y) → ∀ (C : Scheme.{u}) (i : C ⟶ f.fiber y),
      IsClosedImmersion i → IsIntegral C → topologicalKrullDim C = 1 →
        (Set.range (i ≫ f.fiberι y ≫ g)).Subsingleton) :
    IsFinite ((pullback.lift f g hg).imageι ≫ pullback.fst p q) := by
  set φ := pullback.lift f g hg
  set π := φ.imageι ≫ pullback.fst p q
  have hφ : φ.toImage ≫ π = f := by simp [π, φ]
  rw [← hφ] at H
  have := IsProper.pullback_lift hg
  have : IsProper φ.toImage := by
    have : IsProper (φ.toImage ≫ φ.imageι) := by simpa
    exact .of_comp φ.toImage φ.imageι
  -- `π` is proper, since `φ.toImage` is surjective and `φ.toImage ≫ π = f` is proper.
  have : Surjective φ.toImage :=
    ⟨φ.toImage_surjective_of_isClosed_range φ.isClosedMap.isClosed_range⟩
  have : UniversallyClosed (φ.toImage ≫ π) := by rw [hφ]; infer_instance
  have : IsProper π := .of_comp_surjective φ.toImage π
  by_contra hfin
  -- An infinite fibre of `π` over a closed point `y` contains a curve `C`.
  obtain ⟨y, hy, C, c, hc, hC, hdim⟩ := π.exists_curve_in_fiber_of_not_isFinite hfin
  let := π.fiberOverSpecResidueField y
  have : IsProper (c ≫ π.fiber y ↘ Spec (.of (Y.residueField y))) :=
    inferInstanceAs (IsProper (c ≫ π.fiberToSpecResidueField y))
  -- Some curve `C'` of the fibre `X_y` maps onto `C`; by hypothesis `g` contracts it.
  let a := φ.toImage.fiberCompMap π y
  have : IsProper a := MorphismProperty.of_isPullback
    (φ.toImage.isPullback_fiberCompMap π y).flip inferInstance
  have : Surjective a := MorphismProperty.of_isPullback
    (φ.toImage.isPullback_fiberCompMap π y).flip inferInstance
  obtain ⟨C', i, w, hi, hC', hdim', hw, hiw⟩ :=
    a.exists_curve_lift_of_surjective (k := Y.residueField y) c hdim
  have hsub := H y hy C' i hi hC' hdim'
  -- So `C` maps to a single point of `Z`, although it lies in a fibre of `Y ×_S Z ⟶ Y`.
  have : IsClosedImmersion (φ.imageι.fiberCompMap (pullback.fst p q) y) :=
    MorphismProperty.of_isPullback (φ.imageι.isPullback_fiberCompMap _ y).flip inferInstance
  let : C.Over (Spec (.of (Y.residueField y))) := ⟨c ≫ π.fiber y ↘ Spec (.of (Y.residueField y))⟩
  have : C.IsCurveOver (Y.residueField y) := Scheme.isCurveOver_iff.mpr ⟨hC, ‹_›, hdim⟩
  have : Nontrivial C := Scheme.IsCurveOver.nontrivial (k := Y.residueField y) C
  have := Scheme.Hom.locallyQuasiFinite_fiberι_comp_pullbackSnd p q hy
  refine Scheme.Hom.not_subsingleton_range_comp_of_locallyQuasiFinite
    ((pullback.fst p q).fiberι y ≫ pullback.snd p q)
    (c ≫ φ.imageι.fiberCompMap (pullback.fst p q) y)
    (c ≫ _).isClosedEmbedding.injective ?_
  have hg' : φ.toImage ≫ φ.imageι ≫ pullback.snd p q = g := by simp [φ]
  have hcomp : w ≫ (c ≫ φ.imageι.fiberCompMap (pullback.fst p q) y) ≫
      (pullback.fst p q).fiberι y ≫ pullback.snd p q = i ≫ (φ.toImage ≫ π).fiberι y ≫ g := by
    simp only [π, a, Category.assoc, Scheme.Hom.fiberCompMap_fiberι_assoc] at hiw ⊢
    rw [reassoc_of% hiw.symm, Scheme.Hom.fiberCompMap_fiberι_assoc, hg']
  rw [← hcomp] at hsub
  simpa [Set.range_comp, hw.surj.range_eq] using hsub

namespace Scheme.Hom

/-- **Rigidity of contractions.** Let `f : X ⟶ Y` be a contraction and `g : X ⟶ Z` a morphism,
both over a base `S`, with `Y` quasi-compact and locally of finite type over `S` and `Z` separated
and locally of finite type over `S`. If `g` maps every integral curve contained in a fibre of `f`
over a closed point of `Y` to a single point of `Z`, then `g` factors uniquely through `f`. -/
theorem existsUnique_comp_eq_of_isContraction [IsContraction f] [LocallyOfFiniteType p]
    [IsSeparated q] [LocallyOfFiniteType q] [CompactSpace Y] (hg : f ≫ p = g ≫ q)
    (H : ∀ y : Y, IsClosed ({y} : Set Y) → ∀ (C : Scheme.{u}) (i : C ⟶ f.fiber y),
      IsClosedImmersion i → IsIntegral C → topologicalKrullDim C = 1 →
        (Set.range (i ≫ f.fiberι y ≫ g)).Subsingleton) :
    ∃! h : Y ⟶ Z, f ≫ h = g := by
  set φ := pullback.lift f g hg
  set π := φ.imageι ≫ pullback.fst p q
  have hφ : φ.toImage ≫ π = f := by simp [π, φ]
  have : IsFinite π := isFinite_imageι_lift_comp_fst f p q g hg H
  -- `π` is affine, so `X ⟶ Γ` descends along `f` to a section of `π`.
  obtain ⟨s, ⟨-, hs⟩, -⟩ := f.existsUnique_comp_eq_of_isAffineHom (𝟙 Y)
    (fun _ ↦ IsContraction.isIso_app _) π φ.toImage (by rw [hφ, Category.comp_id])
  refine ⟨s ≫ φ.imageι ≫ pullback.snd p q, ?_, fun h hh ↦ ?_⟩
  · simp [reassoc_of% hs, φ]
  · rw [← cancel_epi f, hh, reassoc_of% hs]
    simp [φ]

/-- Two contractions `f₁ : X ⟶ Y₁` and `f₂ : X ⟶ Y₂` over `S`, with `Y₁` and `Y₂` quasi-compact,
separated and locally of finite type over `S`, are isomorphic under `X` and over `S` as soon as
each maps every integral curve in a fibre of the other over a closed point to a single point. -/
theorem exists_iso_of_isContraction {Y₁ Y₂ : Scheme.{u}} (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂)
    [IsContraction f₁] [IsContraction f₂] (p₁ : Y₁ ⟶ S) (p₂ : Y₂ ⟶ S) [IsSeparated p₁]
    [LocallyOfFiniteType p₁] [IsSeparated p₂] [LocallyOfFiniteType p₂] [CompactSpace Y₁]
    [CompactSpace Y₂] (h : f₁ ≫ p₁ = f₂ ≫ p₂)
    (H₁ : ∀ y : Y₁, IsClosed ({y} : Set Y₁) → ∀ (C : Scheme.{u}) (i : C ⟶ f₁.fiber y),
      IsClosedImmersion i → IsIntegral C → topologicalKrullDim C = 1 →
        (Set.range (i ≫ f₁.fiberι y ≫ f₂)).Subsingleton)
    (H₂ : ∀ y : Y₂, IsClosed ({y} : Set Y₂) → ∀ (C : Scheme.{u}) (i : C ⟶ f₂.fiber y),
      IsClosedImmersion i → IsIntegral C → topologicalKrullDim C = 1 →
        (Set.range (i ≫ f₂.fiberι y ≫ f₁)).Subsingleton) :
    ∃ e : Y₁ ≅ Y₂, f₁ ≫ e.hom = f₂ ∧ e.hom ≫ p₂ = p₁ := by
  obtain ⟨e₁, he₁, -⟩ := existsUnique_comp_eq_of_isContraction f₁ p₁ p₂ f₂ h H₁
  obtain ⟨e₂, he₂, -⟩ := existsUnique_comp_eq_of_isContraction f₂ p₂ p₁ f₁ h.symm H₂
  refine ⟨⟨e₁, e₂, ?_, ?_⟩, he₁, ?_⟩
  · rw [← cancel_epi f₁, reassoc_of% he₁, he₂, Category.comp_id]
  · rw [← cancel_epi f₂, reassoc_of% he₂, he₁, Category.comp_id]
  · rw [← cancel_epi f₁, reassoc_of% he₁, h]

/-- **Curves in the closed fibres of `f` are proper curves in the fibres of `f ≫ p`.** Let
`f : X ⟶ Y` be proper and `p : Y ⟶ S` locally of finite type, with `f ≫ p = π`, and let `g : X ⟶ Z`
map to a single point every integral curve in a fibre `π⁻¹(s)`, proper over `κ(s)`, that `f` maps to
a single point. Then `g` maps to a single point every integral curve in the fibre of `f` over a
closed point `y` of `Y`, which is the hypothesis of rigidity
(`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isContraction`). Indeed such a curve lies in
the fibre of `π` over `p y`, it is proper over `κ(p y)` because `κ(y)` is finite over `κ(p y)`, and
`f` maps it to a point. -/
theorem subsingleton_range_comp_of_forall_fiber_comp [IsProper f] [LocallyOfFiniteType p]
    {π : X ⟶ S} (hπ : f ≫ p = π)
    (H : ∀ (s : S) (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of (S.residueField s)))]
      [IsProper (C ↘ Spec (.of (S.residueField s)))] (i : C ⟶ π.fiber s) [IsClosedImmersion i],
        C ↘ Spec (.of (S.residueField s)) = i ≫ π.fiberToSpecResidueField s →
          topologicalKrullDim C = 1 → (Set.range (i ≫ π.fiberι s ≫ f)).Subsingleton →
            (Set.range (i ≫ π.fiberι s ≫ g)).Subsingleton)
    {y : Y} (hy : IsClosed ({y} : Set Y)) (C : Scheme.{u}) [IsIntegral C] (i : C ⟶ f.fiber y)
    [IsClosedImmersion i] (hC : topologicalKrullDim C = 1) :
    (Set.range (i ≫ f.fiberι y ≫ g)).Subsingleton := by
  subst hπ
  -- The fibre of `f` over `y` maps to the fibre of `f ≫ p` over `p y`, compatibly with `X`.
  have hsq : CommSq (𝟙 X) f (f ≫ p) p := ⟨Category.id_comp _⟩
  let ι := i ≫ hsq.fiberBaseChangeMap y
  have hι : ι ≫ (f ≫ p).fiberι (p y) = i ≫ f.fiberι y := by simp [ι]
  have : IsClosedImmersion (f.fiberι y) := f.isClosedImmersion_fiberι hy
  have : IsClosedImmersion ι :=
    have : IsClosedImmersion (ι ≫ (f ≫ p).fiberι (p y)) := by rw [hι]; infer_instance
    .of_comp ι ((f ≫ p).fiberι (p y))
  -- The curve is proper over `κ(p y)`, since it is proper over `κ(y)`, which is finite over it.
  have : IsFinite (Spec.map (p.residueFieldMap y)) :=
    (IsFinite.SpecMap_iff _).mpr (p.finite_residueFieldMap_of_isClosed hy)
  have : IsProper (ι ≫ (f ≫ p).fiberToSpecResidueField (p y)) := by
    rw [Category.assoc, hsq.fiberBaseChangeMap_comp_fiberToSpecResidueField]
    infer_instance
  let : C.Over (Spec (.of (S.residueField (p y)))) :=
    ⟨ι ≫ (f ≫ p).fiberToSpecResidueField (p y)⟩
  have : IsProper (C ↘ Spec (.of (S.residueField (p y)))) :=
    inferInstanceAs (IsProper (ι ≫ (f ≫ p).fiberToSpecResidueField (p y)))
  -- The curve is mapped by `f` to the point `y`.
  have hf : (Set.range (ι ≫ (f ≫ p).fiberι (p y) ≫ f)).Subsingleton := by
    rw [reassoc_of% hι]
    refine Set.subsingleton_of_forall_eq y ?_
    rintro _ ⟨x, rfl⟩
    exact f.apply_fiberι y (i x)
  have h := H (p y) C ι rfl hC hf
  rwa [reassoc_of% hι] at h

end Scheme.Hom

end AlgebraicGeometry
