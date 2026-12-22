/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FunctorOfPoints
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.LocallyConstant
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Curve
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# The Picard scheme is locally of finite presentation

Let `f : X ⟶ S` be a flat, surjective, quasi-compact and quasi-separated morphism locally of
finite presentation, such that `Γ(T, 𝒪) ⟶ Γ(T ×_S X, 𝒪)` is surjective for every scheme `T` over
`S`. If the relative Picard fppf sheaf of `f` is representable, then the representing scheme is
locally of finite presentation over `S`
(`locallyOfFinitePresentation_of_relativePicardFppfSheaf_representableBy`). For a smooth proper
family of curves over a locally Noetherian base, the same holds for each degree component
`Picᵈ_{X/S}`, whether or not the whole Picard scheme exists
(`locallyOfFinitePresentation_of_relativePicardDegreeFppfSubfunctor_representableBy`).

Over a field `k` the condition on global functions holds for every proper, geometrically reduced
and geometrically connected scheme. So the Picard scheme of such a scheme, and the components
`Picᵈ` of a smooth proper geometrically connected curve, are locally of finite presentation as
soon as they exist, with no rational point. It follows that each `Picᵈ` of the curve is proper
(`isProper_picardComponent_of_field`).

The proof uses the functor of points. By
`AlgebraicGeometry.locallyOfFinitePresentation_of_representableBy` it is enough to show that a
section of the Picard sheaf over a cofiltered limit `T = lim Tᵢ` of affine schemes comes from some
`Tᵢ`. If `T ×_S X ⟶ T` has a section, then a section of the sheaf is the class of a line bundle on
`T ×_S X = lim Tᵢ ×_S X`, which descends to some `Tᵢ ×_S X`. In general, `X ×_S X ⟶ X` has the
diagonal as a section, so the base change of the Picard scheme to `X` is locally of finite
presentation, and local finite presentation descends along the fppf covering `f`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Theorem 9.4.8.
* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe w u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

section Limit

variable {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Over S} {c : Cone D}

/-- If every section of the relative Picard fppf sheaf over a cofiltered limit of affine schemes
is the class of a line bundle, then every such section comes from a member of the diagram. -/
theorem exists_relativePicardFppfSheaf_map_π_app_eq [QuasiCompact f] [QuasiSeparated f]
    (hc : IsLimit c) (hD : ∀ i, IsAffine (D.obj i).left)
    (hsurj : Function.Surjective ((relativePicardToFppfSheaf f).app (op c.pt)))
    (σ : (relativePicardFppfSheaf f).obj.obj (op c.pt)) :
    ∃ (i : I) (τ : (relativePicardFppfSheaf f).obj.obj (op (D.obj i))),
      (relativePicardFppfSheaf f).obj.map (c.π.app i).op τ = σ := by
  have : IsConnected I := IsCofiltered.isConnected I
  obtain ⟨a, rfl⟩ := hsurj σ
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ a
  obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := I)
  let F := Over.pullback f ⋙ Over.forget X
  have hE : IsLimit (F.mapCone c) := isLimitOfPreserves F hc
  obtain ⟨i, b, hb⟩ := hE.exists_lineBundleClass_pullback_eq i₀ a
  refine ⟨i, (relativePicardToFppfSheaf f).app (op (D.obj i))
    (relativePicardAddPresheafMk f (op (D.obj i)) b), ?_⟩
  rw [relativePicardFppfSheaf_map_toFppfSheaf_mk]
  exact congrArg (fun a ↦ (relativePicardToFppfSheaf f).app (op c.pt)
    (relativePicardAddPresheafMk f (op c.pt) a)) hb

/-- For a smooth proper family of curves over a locally Noetherian base, if every section of the
relative Picard fppf sheaf over a cofiltered limit of affine schemes is the class of a line bundle,
then every section of degree `d` comes from a section of degree `d` over a member of the
diagram. -/
theorem exists_relativePicardDegreeFppfSubfunctor_map_π_app_eq [IsProper f]
    [SmoothOfRelativeDimension 1 f] [IsLocallyNoetherian S] (d : ℤ)
    (hc : IsLimit c) (hD : ∀ i, IsAffine (D.obj i).left)
    (hsurj : Function.Surjective ((relativePicardToFppfSheaf f).app (op c.pt)))
    (σ : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op c.pt)) :
    ∃ (i : I) (τ : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op (D.obj i))),
      (relativePicardDegreeFppfSubfunctor f d).toFunctor.map (c.π.app i).op τ = σ := by
  have : IsConnected I := IsCofiltered.isConnected I
  obtain ⟨i, τ, hτ⟩ := exists_relativePicardFppfSheaf_map_π_app_eq f hc hD hsurj σ.val
  -- The locus where `τ` has degree `d` is open and contains the image of the limit.
  let U : (D.obj i).left.Opens := ⟨{t | relativePicardFppfSheafDegree f τ t = d},
    (isLocallyConstant_relativePicardFppfSheafDegree f τ).isOpen_fiber d⟩
  have (i : I) : IsAffine ((D ⋙ Over.forget S).obj i) := hD i
  have {i j : I} (g : i ⟶ j) : IsAffineHom ((D ⋙ Over.forget S).map g) := inferInstance
  obtain ⟨j, a, ha⟩ := exists_map_eq_top (D ⋙ Over.forget S) ((Over.forget S).mapCone c)
    (isLimitOfPreserves (Over.forget S) hc) (i := i) U (by
      ext t
      refine iff_of_true ?_ trivial
      have h := (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f σ.val).mp σ.property t
      rw [← hτ, relativePicardFppfSheafDegree_map] at h
      exact h)
  refine ⟨j, ⟨(relativePicardFppfSheaf f).obj.map (D.map a).op τ, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq]
    intro t
    rw [relativePicardFppfSheafDegree_map]
    exact ha.ge (Set.mem_univ t)
  · refine Eq.trans ?_ hτ
    rw [← c.w a, op_comp, Functor.map_comp_apply]
    rfl

end Limit

/-! ### Descent along the family -/

section Descent

variable (hΓ : ∀ T : Over S, Function.Surjective (pullback.fst T.hom f).appTop)

include hΓ in
/-- Over a test scheme `T ⟶ X ⟶ S` factoring through `X`, every section of the relative Picard
fppf sheaf is the class of a line bundle: `T ×_S X ⟶ T` has a section. -/
theorem relativePicardToFppfSheaf_app_map_surjective_of_surjective_appTop (T : Over X) :
    Function.Surjective ((relativePicardToFppfSheaf f).app (op ((Over.map f).obj T))) := by
  have hΓ' (V : Over X) : Function.Surjective (pullback.fst V.hom (pullback.fst f f)).appTop := by
    let e := (pullbackRightPullbackFstIso f f V.hom).hom
    have : IsIso e.appTop := inferInstanceAs (IsIso (e.app ⊤))
    rw [← pullbackRightPullbackFstIso_hom_fst f f V.hom, Scheme.Hom.comp_appTop]
    intro x
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.appTop).surjective x
    obtain ⟨z, rfl⟩ := hΓ ((Over.map f).obj V) y
    exact ⟨z, CategoryTheory.comp_apply _ _ _⟩
  have := isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms (pullback.fst f f)
    (pullback.diagonal f) (pullback.diagonal_fst f)
    (hasTrivialRigidifiedAutomorphisms_of_surjective_appTop _ _ _ hΓ')
  intro σ
  let e := (sheafToPresheaf _ _).mapIso (relativePicardFppfSheafBaseChangeIso f f)
  obtain ⟨τ, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app (op T))).surjective σ
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((relativePicardToFppfSheaf (pullback.fst f f)).app (op T))).surjective τ
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective _ _ a
  exact ⟨_, (relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk f f a).symm⟩

variable [Flat f] [LocallyOfFinitePresentation f] [Surjective f]

/-- A scheme representing a functor `F` over `S` is locally of finite presentation if `F` commutes
with cofiltered limits of affine test schemes which factor through a flat surjection `f : X ⟶ S`
locally of finite presentation. -/
private theorem locallyOfFinitePresentation_of_representableBy_of_map
    {F : (Over S)ᵒᵖ ⥤ Type w} {P : Over S} (r : F.RepresentableBy P)
    (h : ∀ (I : Type u) [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S) (c : Cone D),
      IsLimit c → (∀ i, IsAffine (D.obj i).left) →
        (∃ T : Over X, c.pt = (Over.map f).obj T) → ∀ x : F.obj (op c.pt),
          ∃ (i : I) (y : F.obj (op (D.obj i))), F.map (c.π.app i).op y = x) :
    LocallyOfFinitePresentation P.hom := by
  refine MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @LocallyOfFinitePresentation) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (f := P.hom) (g := f) ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ ?_
  refine locallyOfFinitePresentation_of_representableBy
    ((Over.mapPullbackAdj f).representableByComp r) fun I _ _ D c hc hD x ↦ ?_
  have : IsConnected I := IsCofiltered.isConnected I
  have hc' : IsLimit ((Over.map f).mapCone c) :=
    isLimitOfReflects (Over.forget S) (isLimitOfPreserves (Over.forget X) hc)
  exact h I (D ⋙ Over.map f) _ hc' hD ⟨c.pt, rfl⟩ x

include hΓ in
/-- **The Picard scheme is locally of finite presentation.** Let `f : X ⟶ S` be flat, surjective,
quasi-compact, quasi-separated and locally of finite presentation, with
`Γ(T, 𝒪) ⟶ Γ(T ×_S X, 𝒪)` surjective for all `T` over `S`. Then a scheme representing the relative
Picard fppf sheaf of `f` is locally of finite presentation over `S`. No section of `f` is
assumed. -/
theorem locallyOfFinitePresentation_of_relativePicardFppfSheaf_representableBy
    [QuasiCompact f] [QuasiSeparated f] {P : Over S}
    (r : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P) :
    LocallyOfFinitePresentation P.hom :=
  locallyOfFinitePresentation_of_representableBy_of_map f r fun _ _ _ _ _ hc hD ⟨T, hT⟩ x ↦
    exists_relativePicardFppfSheaf_map_π_app_eq f hc hD
      (hT ▸ relativePicardToFppfSheaf_app_map_surjective_of_surjective_appTop f hΓ T) x

end Descent

/-- For a smooth proper surjective family of curves `f : X ⟶ S` over a locally Noetherian base,
with `Γ(T, 𝒪) ⟶ Γ(T ×_S X, 𝒪)` surjective for all `T` over `S`, a scheme representing the degree
component `Picᵈ_{X/S}` is locally of finite presentation over `S`. No section of `f` is assumed,
and the whole Picard scheme need not exist. -/
theorem locallyOfFinitePresentation_of_relativePicardDegreeFppfSubfunctor_representableBy
    [IsProper f] [SmoothOfRelativeDimension 1 f] [Surjective f] [IsLocallyNoetherian S]
    (hΓ : ∀ T : Over S, Function.Surjective (pullback.fst T.hom f).appTop) (d : ℤ) {P : Over S}
    (r : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) :
    LocallyOfFinitePresentation P.hom := by
  have := SmoothOfRelativeDimension.smooth 1 f
  exact locallyOfFinitePresentation_of_representableBy_of_map f r fun _ _ _ _ _ hc hD ⟨T, hT⟩ x ↦
    exists_relativePicardDegreeFppfSubfunctor_map_π_app_eq f d hc hD
      (hT ▸ relativePicardToFppfSheaf_app_map_surjective_of_surjective_appTop f hΓ T) x

/-! ### Over a field -/

section Field

variable {k : Type u} [Field k] {C : Scheme.{u}} (p : C ⟶ Spec (.of k)) [IsProper p]

private theorem appTop_pullback_fst_surjective [GeometricallyReduced p] [GeometricallyConnected p]
    (T : Over (Spec (.of k))) : Function.Surjective (pullback.fst T.hom p).appTop := by
  have : IsIso (pullback.fst T.hom p).appTop :=
    p.isIso_app_pullback_fst_of_geometricallyReduced_of_geometricallyConnected T.hom ⊤
  exact (ConcreteCategory.bijective_of_isIso _).surjective

/-- The Picard scheme of a proper, geometrically reduced and geometrically connected scheme over a
field is locally of finite presentation, whenever it exists. -/
instance locallyOfFinitePresentation_picardScheme [GeometricallyReduced p]
    [GeometricallyConnected p] [HasPicardScheme p] :
    LocallyOfFinitePresentation (picardScheme p).hom :=
  locallyOfFinitePresentation_of_relativePicardFppfSheaf_representableBy p
    (appTop_pullback_fst_surjective p) (picardSchemeRepresentableBy p)

variable [SmoothOfRelativeDimension 1 p] [GeometricallyConnected p]

/-- The degree-`d` component of the Picard scheme of a smooth proper geometrically connected curve
over a field is locally of finite presentation, whenever it exists. -/
instance locallyOfFinitePresentation_picardComponent (d : ℤ) [HasPicardComponent p d] :
    LocallyOfFinitePresentation (picardComponent p d).hom := by
  have := SmoothOfRelativeDimension.smooth 1 p
  exact locallyOfFinitePresentation_of_relativePicardDegreeFppfSubfunctor_representableBy p
    (appTop_pullback_fst_surjective p) d (picardComponentRepresentableBy p d)

/-- **`Picᵈ` of a curve over a field is proper.** If `Pic⁰` and `Picᵈ` of a smooth proper
geometrically connected curve over a field exist, then `Picᵈ` is proper. No finiteness condition
on the representing schemes and no rational point is assumed. -/
theorem isProper_picardComponent_of_field [HasPicardComponent p 0] (d : ℤ)
    [HasPicardComponent p d] : IsProper (picardComponent p d).hom := by
  let : C.Over (Spec (.of k)) := ⟨p⟩
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper p›
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 p›
  have : GeometricallyConnected (C ↘ Spec (.of k)) := ‹GeometricallyConnected p›
  have : IsProper (picardComponent p 0).hom := isProper_picZero_of_field k
    ((picardComponentRepresentableBy p 0).ofIso (relativePicardDegreeZeroFppfSheafIso p).symm)
  exact isProper_picardComponent p d

end Field

end

end TauCeti.AlgebraicGeometry
