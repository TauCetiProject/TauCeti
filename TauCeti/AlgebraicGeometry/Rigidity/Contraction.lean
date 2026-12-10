/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
import TauCeti.AlgebraicGeometry.Curves.Lift
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ContractedCurve
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

/-!
# Rigidity of contractions

Let `f : X ⟶ Y` be a contraction, a proper morphism with `𝒪_Y ≅ f_* 𝒪_X`, of schemes over a
base `S`, and let `g : X ⟶ Z` be a morphism over `S` to a scheme proper over `S`. If `g` maps every
integral curve contained in a fibre of `f` over a closed point of `Y` to a single point of `Z`, then
`g` factors uniquely through `f`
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
would map to finitely many points, which is impossible. Hence `π` is finite. Since `X ⟶ Γ` is
injective on sections and the composite `X ⟶ Γ ⟶ Y` is `f`, the map `𝒪_Y ⟶ π_* 𝒪_Γ` is an
isomorphism. So `π` is an affine contraction, hence an isomorphism
(`TauCeti.AlgebraicGeometry.isContraction_iff_isIso`), and the factorization is
`π⁻¹` followed by the projection to `Z`. Uniqueness holds because a contraction is an
epimorphism.

No Noetherian hypothesis on `S` and no connectedness of the fibres of `f` is used; `Y` is assumed
quasi-compact, so that finiteness of `π` can be tested over closed points.

## Main results

* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isContraction`: a morphism contracting
  the curves in the closed fibres of a contraction factors uniquely through it.
* `AlgebraicGeometry.Scheme.Hom.exists_iso_of_isContraction`: two contractions of `X`, proper
  over `S`, each contracting the curves in the closed fibres of the other, are isomorphic under
  `X` and over `S`.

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

namespace Scheme.Hom

/-- For `p : Y ⟶ S` locally of finite type, `q : Z ⟶ S` and a closed point `y` of `Y`, the
fibre over `y` of the projection `Y ×_S Z ⟶ Y` is locally quasi-finite over `Z`. It is the base
change along `q` of `Spec κ(y) ⟶ S`, which is locally quasi-finite since `κ(y)` is finite over
the residue field of `p y`. -/
theorem locallyQuasiFinite_fiberι_comp_pullbackSnd (p : Y ⟶ S) (q : Z ⟶ S)
    [LocallyOfFiniteType p] {y : Y} (hy : IsClosed ({y} : Set Y)) :
    LocallyQuasiFinite ((pullback.fst p q).fiberι y ≫ pullback.snd p q) := by
  have : IsFinite (Spec.map (p.residueFieldMap y)) :=
    (IsFinite.SpecMap_iff _).mpr (p.finite_residueFieldMap_of_isClosed hy)
  have : LocallyQuasiFinite (Y.fromSpecResidueField y ≫ p) := by
    rw [← p.SpecMap_residueFieldMap_fromSpecResidueField y]
    infer_instance
  exact MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback (pullback.fst p q) (Y.fromSpecResidueField y)).paste_horiz
      (IsPullback.of_hasPullback p q).flip).flip this

end Scheme.Hom

/-- A nontrivial irreducible scheme embedded in the fibre of `Y ×_S Z ⟶ Y` over a closed point is
not mapped to a single point of `Z`. -/
private theorem not_subsingleton_range_comp_snd {p : Y ⟶ S} {q : Z ⟶ S} [LocallyOfFiniteType p]
    {y : Y} (hy : IsClosed ({y} : Set Y)) {C : Scheme.{u}} [IrreducibleSpace C] [Nontrivial C]
    (e : C ⟶ (pullback.fst p q).fiber y) (he : Function.Injective e) :
    ¬ (Set.range (e ≫ (pullback.fst p q).fiberι y ≫ pullback.snd p q)).Subsingleton := by
  intro hsub
  let r := (pullback.fst p q).fiberι y ≫ pullback.snd p q
  have := Scheme.Hom.locallyQuasiFinite_fiberι_comp_pullbackSnd p q hy
  obtain ⟨c₀⟩ : Nonempty C := inferInstance
  have hz : Set.range e ⊆ r ⁻¹' {r (e c₀)} := by
    rintro _ ⟨x, rfl⟩
    simpa [r] using hsub ⟨x, rfl⟩ ⟨c₀, rfl⟩
  have hirr : IsPreirreducible (Set.range e) := Set.image_univ (f := e) ▸
    ((IrreducibleSpace.isIrreducible_univ C).image e e.continuous.continuousOn).isPreirreducible
  have hrange : (Set.range e).Subsingleton :=
    ((r.isDiscrete_preimage_singleton _).mono hz).subsingleton_of_isPreirreducible hirr
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  exact hab (he (hrange ⟨a, rfl⟩ ⟨b, rfl⟩))

/-- Over a field `k`, a proper surjection `a` onto a scheme containing a proper integral curve
`C` lifts `C`: some integral curve in the source of `a` maps onto `C`. -/
private theorem exists_curve_lift {k : Type u} [Field k] {F F' C : Scheme.{u}}
    [F.Over (Spec (.of k))] (a : F' ⟶ F) [IsProper a] [Surjective a] (c : C ⟶ F)
    [IsClosedImmersion c] [IsIntegral C] [IsProper (c ≫ F ↘ Spec (.of k))]
    (hdim : topologicalKrullDim C = 1) :
    ∃ (C' : Scheme.{u}) (i : C' ⟶ F') (w : C' ⟶ C), IsClosedImmersion i ∧ IsIntegral C' ∧
      topologicalKrullDim C' = 1 ∧ Surjective w ∧ i ≫ a = w ≫ c := by
  let : C.Over (Spec (.of k)) := ⟨c ≫ F ↘ Spec (.of k)⟩
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, ‹_›, hdim⟩
  let : (pullback a c).Over (Spec (.of k)) := ⟨pullback.snd a c ≫ C ↘ Spec (.of k)⟩
  have : (pullback.snd a c).IsOver (Spec (.of k)) := ⟨rfl⟩
  obtain ⟨I, hI, hIdom⟩ := Scheme.Hom.exists_isCurveOver_subscheme_of_surjective (k := k)
    (pullback.snd a c)
  have : IsDominant (I.subschemeι ≫ pullback.snd a c) := hIdom
  exact ⟨I.subscheme, I.subschemeι ≫ pullback.fst a c, I.subschemeι ≫ pullback.snd a c,
    inferInstance, inferInstance, hI.topologicalKrullDim_eq_one, inferInstance,
    by simp [pullback.condition]⟩

variable (f : X ⟶ Y) (p : Y ⟶ S) (q : Z ⟶ S) (g : X ⟶ Z)

/-- The graph morphism `(f, g) : X ⟶ Y ×_S Z` is proper when `f` is proper and `Z` is separated
over `S`. -/
private theorem isProper_pullbackLift [IsProper f] [IsSeparated q] (hg : f ≫ p = g ≫ q) :
    IsProper (pullback.lift f g hg) := by
  have : IsProper (pullback.lift f g hg ≫ pullback.fst p q) := by simpa
  exact .of_comp _ (pullback.fst p q)

/-- The projection to `Y` of the scheme-theoretic image of `(f, g) : X ⟶ Y ×_S Z` is finite when
`g` contracts the curves in the fibres of `f` over closed points. -/
private theorem isFinite_imageι_lift_comp_fst [IsProper f] [LocallyOfFiniteType p] [IsProper q]
    [CompactSpace Y] (hg : f ≫ p = g ≫ q)
    (H : ∀ y : Y, IsClosed ({y} : Set Y) → ∀ (C : Scheme.{u}) (i : C ⟶ f.fiber y),
      IsClosedImmersion i → IsIntegral C → topologicalKrullDim C = 1 →
        (Set.range (i ≫ f.fiberι y ≫ g)).Subsingleton) :
    IsFinite ((pullback.lift f g hg).imageι ≫ pullback.fst p q) := by
  set φ := pullback.lift f g hg
  set π := φ.imageι ≫ pullback.fst p q
  have hφ : φ.toImage ≫ π = f := by simp [π, φ]
  rw [← hφ] at H
  have := isProper_pullbackLift f p q g hg
  have : IsProper φ.toImage := by
    have : IsProper (φ.toImage ≫ φ.imageι) := by simpa
    exact .of_comp φ.toImage φ.imageι
  by_contra hfin
  -- An infinite fibre of `π` over a closed point `y` contains a curve `C`.
  obtain ⟨y, hy, C, c, hc, hC, hdim⟩ := π.exists_curve_in_fiber_of_not_isFinite hfin
  let := π.fiberOverSpecResidueField y
  have : IsProper (π.fiberToSpecResidueField y) := inferInstanceAs (IsProper (pullback.snd _ _))
  have : IsProper (c ≫ π.fiber y ↘ Spec (.of (Y.residueField y))) :=
    inferInstanceAs (IsProper (c ≫ π.fiberToSpecResidueField y))
  -- Some curve `C'` of the fibre `X_y` maps onto `C`; by hypothesis `g` contracts it.
  let a := φ.toImage.fiberCompMap π y
  have : IsProper a := MorphismProperty.of_isPullback
    (φ.toImage.isPullback_fiberCompMap π y).flip inferInstance
  have : Surjective a := MorphismProperty.of_isPullback
    (φ.toImage.isPullback_fiberCompMap π y).flip inferInstance
  obtain ⟨C', i, w, hi, hC', hdim', hw, hiw⟩ := exists_curve_lift (k := Y.residueField y) a c hdim
  have hsub := H y hy C' i hi hC' hdim'
  -- So `C` maps to a single point of `Z`, although it lies in a fibre of `Y ×_S Z ⟶ Y`.
  have : IsClosedImmersion (φ.imageι.fiberCompMap (pullback.fst p q) y) :=
    MorphismProperty.of_isPullback (φ.imageι.isPullback_fiberCompMap _ y).flip inferInstance
  let : C.Over (Spec (.of (Y.residueField y))) := ⟨c ≫ π.fiber y ↘ Spec (.of (Y.residueField y))⟩
  have : C.IsCurveOver (Y.residueField y) := Scheme.isCurveOver_iff.mpr ⟨hC, ‹_›, hdim⟩
  have : Nontrivial C := Scheme.IsCurveOver.nontrivial (k := Y.residueField y) C
  refine not_subsingleton_range_comp_snd hy (c ≫ φ.imageι.fiberCompMap (pullback.fst p q) y)
    (c ≫ _).isClosedEmbedding.injective ?_
  have hg' : φ.toImage ≫ φ.imageι ≫ pullback.snd p q = g := by simp [φ]
  have hcomp : w ≫ (c ≫ φ.imageι.fiberCompMap (pullback.fst p q) y) ≫
      (pullback.fst p q).fiberι y ≫ pullback.snd p q = i ≫ (φ.toImage ≫ π).fiberι y ≫ g := by
    simp only [π, a, Category.assoc, Scheme.Hom.fiberCompMap_fiberι_assoc] at hiw ⊢
    rw [reassoc_of% hiw.symm, Scheme.Hom.fiberCompMap_fiberι_assoc, hg']
  rwa [← hcomp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    hw.surj.range_eq, Set.image_univ] at hsub

namespace Scheme.Hom

/-- **Rigidity of contractions.** Let `f : X ⟶ Y` be a contraction and `g : X ⟶ Z` a morphism,
both over a base `S`, with `Y` quasi-compact and locally of finite type over `S` and `Z` proper
over `S`. If `g` maps every integral curve contained in a fibre of `f` over a closed point of `Y`
to a single point of `Z`, then `g` factors uniquely through `f`. The factorization lies over `S`,
since `f` is an epimorphism. -/
theorem existsUnique_comp_eq_of_isContraction [IsContraction f] [LocallyOfFiniteType p]
    [IsProper q] [CompactSpace Y] (hg : f ≫ p = g ≫ q)
    (H : ∀ y : Y, IsClosed ({y} : Set Y) → ∀ (C : Scheme.{u}) (i : C ⟶ f.fiber y),
      IsClosedImmersion i → IsIntegral C → topologicalKrullDim C = 1 →
        (Set.range (i ≫ f.fiberι y ≫ g)).Subsingleton) :
    ∃! h : Y ⟶ Z, f ≫ h = g := by
  set φ := pullback.lift f g hg
  set π := φ.imageι ≫ pullback.fst p q
  have hφ : φ.toImage ≫ π = f := by simp [π, φ]
  have : IsFinite π := isFinite_imageι_lift_comp_fst f p q g hg H
  have := isProper_pullbackLift f p q g hg
  -- `X ⟶ Γ` is injective on sections, and `X ⟶ Γ ⟶ Y` is the contraction `f`, so `π` is a
  -- contraction.
  have hinj (V : φ.image.Opens) : Function.Injective (φ.toImage.app V) :=
    TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective (F := φ.image.sheaf)
      φ.toImage.c V fun x _ ↦ φ.stalkFunctor_toImage_injective x
  have : IsContraction π := by
    refine { toIsProper := inferInstance, isIso_app := fun U ↦ ?_ }
    have key : IsIso (π.app U ≫ φ.toImage.app (π ⁻¹ᵁ U)) := by
      have h : IsIso ((φ.toImage ≫ π).app U) := by rw [hφ]; infer_instance
      rwa [Scheme.Hom.comp_app] at h
    have : Mono (φ.toImage.app (π ⁻¹ᵁ U)) := ConcreteCategory.mono_of_injective _ (hinj _)
    have : IsSplitEpi (φ.toImage.app (π ⁻¹ᵁ U)) :=
      .mk' ⟨inv (π.app U ≫ φ.toImage.app (π ⁻¹ᵁ U)) ≫ π.app U, by simp⟩
    have : IsIso (φ.toImage.app (π ⁻¹ᵁ U)) := isIso_of_mono_of_isSplitEpi _
    exact IsIso.of_isIso_comp_right (π.app U) (φ.toImage.app (π ⁻¹ᵁ U))
  -- A finite contraction is an isomorphism.
  have : IsIso π := (isContraction_iff_isIso π).mp this
  refine ⟨inv π ≫ φ.imageι ≫ pullback.snd p q, ?_, fun h hh ↦ ?_⟩
  · rw [← hφ]
    simp [φ]
  · rw [← cancel_epi f, hh, ← hφ]
    simp [φ]

/-- Two contractions `f₁ : X ⟶ Y₁` and `f₂ : X ⟶ Y₂` over `S`, with `Y₁` and `Y₂` proper over `S`
and quasi-compact, are isomorphic under `X` and over `S` as soon as each maps every integral curve
in a fibre of the other over a closed point to a single point. -/
theorem exists_iso_of_isContraction {Y₁ Y₂ : Scheme.{u}} (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂)
    [IsContraction f₁] [IsContraction f₂] (p₁ : Y₁ ⟶ S) (p₂ : Y₂ ⟶ S) [IsProper p₁]
    [IsProper p₂] [CompactSpace Y₁] [CompactSpace Y₂] (h : f₁ ≫ p₁ = f₂ ≫ p₂)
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

end Scheme.Hom

end AlgebraicGeometry
