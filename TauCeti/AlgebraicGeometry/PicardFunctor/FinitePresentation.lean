/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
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
soon as they exist, with no rational point. If `Pic⁰` of the curve exists, it follows that each
`Picᵈ` that exists is proper (`isProper_picardComponent_of_field`).

The proof uses the functor of points. By
`AlgebraicGeometry.locallyOfFinitePresentation_of_representableBy_of_flat_of_surjective` it is
enough to show that a section of the Picard sheaf over a cofiltered limit `T = lim Tᵢ` of affine
schemes comes from some `Tᵢ`, when `T` lies over `X`. If `T ×_S X ⟶ T` has a section, then a section
of the sheaf is the class of a line bundle on `T ×_S X = lim Tᵢ ×_S X`, which descends to some
`Tᵢ ×_S X`. When `T` lies over `X`, the diagonal of `X ×_S X ⟶ X` gives such a section. That lemma
then uses that local finite presentation descends along the fppf covering `f`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Theorem 9.4.8.
* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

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
    simp only [Subfunctor.toFunctor_map, TypeCat.ofHom_apply, Functor.comp_map]

end Limit

/-! ### Descent along the family -/

section Descent

variable (hΓ : ∀ T : Over S, Function.Surjective (pullback.fst T.hom f).appTop)

include hΓ in
/-- If `Γ(T, 𝒪) ⟶ Γ(T ×_S X, 𝒪)` is surjective for every `T` over `S`, then over a test scheme
whose structure morphism factors through `f : X ⟶ S` every section of the relative Picard fppf
sheaf is the class of a line bundle. -/
theorem relativePicardToFppfSheaf_app_surjective_of_surjective_appTop {T : Over S}
    (g : T.left ⟶ X) (hg : g ≫ f = T.hom) :
    Function.Surjective ((relativePicardToFppfSheaf f).app (op T)) := by
  -- By naturality we may replace `T` by the isomorphic object `(Over.map f).obj (Over.mk g)`.
  let u : (Over.map f).obj (Over.mk g) ≅ T := Over.isoMk (Iso.refl _) (by simpa using hg.symm)
  suffices h : Function.Surjective
      ((relativePicardToFppfSheaf f).app (op ((Over.map f).obj (Over.mk g)))) by
    intro σ
    obtain ⟨a, ha⟩ := h ((relativePicardFppfSheaf f).obj.map u.hom.op σ)
    refine ⟨(relativePicardAddPresheaf f).map u.inv.op a, ?_⟩
    rw [NatTrans.naturality_apply, ha, ← Functor.map_comp_apply, ← op_comp, u.inv_hom_id, op_id,
      Functor.map_id_apply]
  have hΓ' (V : Over X) : Function.Surjective (pullback.fst V.hom (pullback.fst f f)).appTop := by
    let e := (pullbackRightPullbackFstIso f f V.hom).hom
    have : IsIso e.appTop := inferInstanceAs (IsIso (e.app ⊤))
    rw [← pullbackRightPullbackFstIso_hom_fst f f V.hom, Scheme.Hom.comp_appTop]
    intro x
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.appTop).surjective x
    obtain ⟨z, rfl⟩ := hΓ ((Over.map f).obj V) y
    exact ⟨z, CategoryTheory.comp_apply _ _ _⟩
  -- The diagonal is a section of `X ×_S X ⟶ X`, so the line bundle classes of the base change of
  -- `f` to `X` already form a sheaf.
  have := isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms (pullback.fst f f)
    (pullback.diagonal f) (pullback.diagonal_fst f)
    (hasTrivialRigidifiedAutomorphisms_of_surjective_appTop _ _ _ hΓ')
  intro σ
  let e := (sheafToPresheaf _ _).mapIso (relativePicardFppfSheafBaseChangeIso f f)
  obtain ⟨τ, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (e.hom.app (op (Over.mk g)))).surjective σ
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((relativePicardToFppfSheaf (pullback.fst f f)).app (op (Over.mk g)))).surjective τ
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective _ _ a
  exact ⟨_, (relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk f f a).symm⟩

variable [Flat f] [LocallyOfFinitePresentation f] [Surjective f]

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
  locallyOfFinitePresentation_of_representableBy_of_flat_of_surjective f r
    fun _ _ _ _ _ hc hD ⟨g, hg⟩ x ↦
      exists_relativePicardFppfSheaf_map_π_app_eq f hc hD
        (relativePicardToFppfSheaf_app_surjective_of_surjective_appTop f hΓ g hg) x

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
  exact locallyOfFinitePresentation_of_representableBy_of_flat_of_surjective f r
    fun _ _ _ _ _ hc hD ⟨g, hg⟩ x ↦
      exists_relativePicardDegreeFppfSubfunctor_map_π_app_eq f d hc hD
        (relativePicardToFppfSheaf_app_surjective_of_surjective_appTop f hΓ g hg) x

/-! ### Over a field -/

section Field

variable {k : Type u} [Field k] {C : Scheme.{u}} (p : C ⟶ Spec (.of k)) [IsProper p]

/-- The Picard scheme of a proper, geometrically reduced and geometrically connected scheme over a
field is locally of finite presentation, whenever it exists. -/
instance locallyOfFinitePresentation_picardScheme [GeometricallyReduced p]
    [GeometricallyConnected p] [HasPicardScheme p] :
    LocallyOfFinitePresentation (picardScheme p).hom :=
  locallyOfFinitePresentation_of_relativePicardFppfSheaf_representableBy p
    (fun T ↦
      p.appTop_pullback_fst_surjective_of_geometricallyReduced_of_geometricallyConnected T.hom)
    (picardSchemeRepresentableBy p)

variable [SmoothOfRelativeDimension 1 p] [GeometricallyConnected p]

/-- The degree-`d` component of the Picard scheme of a smooth proper geometrically connected curve
over a field is locally of finite presentation, whenever it exists. -/
instance locallyOfFinitePresentation_picardComponent (d : ℤ) [HasPicardComponent p d] :
    LocallyOfFinitePresentation (picardComponent p d).hom := by
  have := SmoothOfRelativeDimension.smooth 1 p
  exact locallyOfFinitePresentation_of_relativePicardDegreeFppfSubfunctor_representableBy p
    (fun T ↦
      p.appTop_pullback_fst_surjective_of_geometricallyReduced_of_geometricallyConnected T.hom)
    d (picardComponentRepresentableBy p d)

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
