/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Slices
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Algebra.Field.Equiv

/-!
# The ideal of the two slices of a product has no first cohomology

Let `X` and `B` be proper and geometrically integral over a field `K`, with rational points `x₀`
and `b₀`, and let `I` be the ideal sheaf on `P = X ×_K B` of the union of the two slices
`X × {b₀}` and `{x₀} × B`. Then `H¹(P, I) = 0`
(`CategoryTheory.IsPullback.subsingleton_cohomology_one_ker_inf_ker`).

By the exact sequence `Γ(P, 𝒪) → Γ(V(I), 𝒪) → H¹(P, I) → H¹(P, 𝒪)` there are two points. All
functions on the connected union `V(I)` are constants, so the first map is surjective. A class in
the image of `H¹(P, I)` restricts to zero on both slices, and a class in `H¹(P, 𝒪)` with this
property is zero
(`CategoryTheory.IsPullback.eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyIntegral`).

This vanishing lets a trivialization on the two faces of a family of products extend to the whole
family, which is the local step in the theorem of the cube.

## References

* D. Mumford, *Abelian Varieties*, §5, the Künneth formula for `H¹(X × Y, 𝒪)`, and §10, the
  theorem of the cube.
* [The Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- If every global function on `V(I)` is the restriction of a function on `X`, then
`H¹(X, I) → H¹(X, 𝒪)` is injective. -/
theorem eq_zero_of_cohomologyMap_sheafι_eq_zero (hI : Function.Surjective I.subschemeι.appTop)
    {c : Cohomology I.sheaf 1} (hc : cohomologyMap I.sheafι 1 c = 0) : c = 0 := by
  have hS := I.shortExact_toPushforwardSubscheme
  obtain ⟨z, rfl⟩ := (exact_cohomologyδ_cohomologyMap hS 0 1 rfl c).1 hc
  have hsurj : Function.Surjective (Scheme.Modules.Hom.app I.toPushforwardSubscheme ⊤) := fun z ↦ by
    obtain ⟨a, ha⟩ := hI z
    exact ⟨a, (I.toPushforwardSubscheme_app a).trans ha⟩
  obtain ⟨a, ha⟩ := hsurj (cohomologyZeroEquiv _ z)
  refine (exact_cohomologyMap_cohomologyδ hS 0 1 rfl z).2 ⟨(cohomologyZeroEquiv _).symm a, ?_⟩
  apply (cohomologyZeroEquiv _).injective
  rw [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply]
  exact ha

/-- The image in `Hⁿ(X, 𝒪)` of a class in `Hⁿ(X, I)` pulls back to zero along every morphism that
factors through `V(I)`. -/
theorem cohomologyPullback_cohomologyMap_sheafι_eq_zero {Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : I ≤ f.ker) (n : ℕ) (c : Cohomology I.sheaf n) :
    f.cohomologyPullback _ n (cohomologyMap I.sheafι n c) = 0 := by
  have hz : Limits.IsZero (I.comap f).sheaf := (le_ker_iff_comap_eq_bot I f).1 hf ▸ isZero_sheaf_bot
  have := subsingleton_cohomology_of_isZero hz n
  have h : (Scheme.Modules.pullback f).map I.sheafι =
      I.pullbackSheafHom f ≫ (I.comap f).sheafι ≫ (Scheme.Modules.pullbackObjUnitIso f).inv := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Iso.eq_comp_inv _).2 (I.pullbackSheafHom_sheafι f).symm
  refine (f.cohomologyPullback_cohomologyMap I.sheafι n c).trans ?_
  rw [h, cohomologyMap_eq, Functor.map_comp]
  refine (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).trans ?_
  refine (congrArg _ ((cohomologyMap_eq (I.pullbackSheafHom f) n ▸
    Subsingleton.elim (cohomologyMap (I.pullbackSheafHom f) n _) 0 :))).trans ?_
  exact map_zero _

end AlgebraicGeometry.Scheme.IdealSheafData

namespace CategoryTheory.IsPullback

open AlgebraicGeometry

variable {K : Type u} [Field K] {X B P : Scheme.{u}} {pX : P ⟶ X} {π : P ⟶ B}
  {f : X ⟶ Spec (.of K)} {b : B ⟶ Spec (.of K)}

/-- A section `s` of a scheme over `K` along `X` with constant functions restricts global functions
surjectively. -/
private theorem surjective_appTop_of_comp_eq [IsIso f.appTop]
    {p : P ⟶ Spec (.of K)} {s : X ⟶ P} (hs : s ≫ p = f) : Function.Surjective s.appTop := by
  have : Function.Surjective (p.appTop ≫ s.appTop) := by
    rw [← Scheme.Hom.comp_appTop, hs]
    exact (ConcreteCategory.bijective_of_isIso f.appTop).2
  exact .of_comp (g := p.appTop) (by simpa using this)

/-- Surjectivity of restriction to a closed immersion, read on the closed subscheme it defines. -/
private theorem surjective_appTop_subschemeι_ker (s : X ⟶ P) [IsClosedImmersion s]
    (hs : Function.Surjective s.appTop) : Function.Surjective s.ker.subschemeι.appTop := by
  have h : Function.Surjective (s.imageι.appTop ≫ s.toImage.appTop) := by
    rwa [← Scheme.Hom.comp_appTop, s.toImage_imageι]
  have hs : IsIso s.toImage := inferInstance
  intro z
  have : IsIso s.toImage.appTop := inferInstanceAs (IsIso (s.toImage.app ⊤))
  obtain ⟨a, ha⟩ := h (s.toImage.appTop z)
  exact ⟨a, (ConcreteCategory.bijective_of_isIso s.toImage.appTop).1 (by simpa using ha)⟩

/-- A closed subscheme through which a morphism from a nonempty scheme factors is nonempty. -/
private theorem nonempty_subscheme_of_le_ker {T : Scheme.{u}} [Nonempty T] (t : T ⟶ P)
    {I : P.IdealSheafData} (h : I ≤ t.ker) : Nonempty I.subscheme :=
  ⟨(t.toImage ≫ Scheme.IdealSheafData.inclusion h) (Classical.arbitrary T)⟩

/-- **The ideal of the union of the two slices of a product has no first cohomology.** Let `X` and
`B` be proper and geometrically integral over a field `K`, with rational points `x₀` and `b₀`, and
`P = X ×_K B`. If `sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)` are the slices, then
`H¹(P, I) = 0` for the ideal `I` of their union. -/
theorem subsingleton_cohomology_one_ker_inf_ker
    (H : IsPullback pX π f b) [IsSeparated f] [UniversallyClosed f] [GeometricallyIntegral f]
    [IsSeparated b] [UniversallyClosed b] [GeometricallyIntegral b]
    {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B)
    {x₀ : Spec (.of K) ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _) (hb₀ : b₀ ≫ b = 𝟙 _) :
    Subsingleton (Cohomology (sX.ker ⊓ sB.ker).sheaf 1) := by
  have : Flat pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsSeparated pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : UniversallyClosed pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : GeometricallyIntegral pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsSeparated π := MorphismProperty.of_isPullback H inferInstance
  have : IsClosedImmersion sX := sX.isClosedImmersion_of_comp_eq_id hsX
  have : IsClosedImmersion sB := sB.isClosedImmersion_of_comp_eq_id hsB
  have : IsIso f.appTop := f.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  have : IsIso b.appTop := b.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  have : IsIso pX.appTop :=
    TauCeti.AlgebraicGeometry.isIso_app_of_isPullback_of_isIso_appTop H.flip ⊤
  have : IsIso (pX ≫ f).appTop := by
    rw [Scheme.Hom.comp_appTop]
    infer_instance
  have hP : IsField Γ(P, ⊤) := (asIso (pX ≫ f).appTop).commRingCatIsoToRingEquiv.symm.isField
    ((Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.isField (Field.toIsField K))
  have hc : x₀ ≫ sX = b₀ ≫ sB := H.hom_ext
    (by rw [Category.assoc, Category.assoc, hsX, hsBx, reassoc_of% hb₀, Category.comp_id])
    (by rw [Category.assoc, Category.assoc, hsXb, hsB, reassoc_of% hx₀, Category.comp_id])
  have : Nonempty (sX.ker ⊔ sB.ker).subscheme := nonempty_subscheme_of_le_ker (x₀ ≫ sX)
    (sup_le (Scheme.Hom.le_ker_comp _ _) (hc ▸ Scheme.Hom.le_ker_comp _ _))
  have hs := Scheme.IdealSheafData.surjective_appTop_subschemeι_inf sX.ker sB.ker hP
    (surjective_appTop_subschemeι_ker sX (surjective_appTop_of_comp_eq (f := f) (p := pX ≫ f)
      (by rw [reassoc_of% hsX])))
    (surjective_appTop_subschemeι_ker sB (surjective_appTop_of_comp_eq (f := b) (p := π ≫ b)
      (by rw [reassoc_of% hsB])))
  refine subsingleton_of_forall_eq 0 fun c ↦
    Scheme.IdealSheafData.eq_zero_of_cohomologyMap_sheafι_eq_zero _ hs ?_
  exact H.eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyIntegral hsX hsXb hsB
    (Scheme.IdealSheafData.cohomologyPullback_cohomologyMap_sheafι_eq_zero _ sX inf_le_left 1 c)
    (Scheme.IdealSheafData.cohomologyPullback_cohomologyMap_sheafι_eq_zero _ sB inf_le_right 1 c)

end CategoryTheory.IsPullback
