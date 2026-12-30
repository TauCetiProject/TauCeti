/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Whiskering
import TauCeti.Algebra.Category.Grp.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Picard
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Relative Picard sections over limits

For a quasi-compact quasi-separated morphism of schemes, the relative Picard presheaf
sends a cofiltered limit with affine transitions and a quasi-compact quasi-separated
stage to a filtered colimit. The comparison uses the pointwise cokernel of the absolute
Picard groups of the test schemes and their base changes. Absolute continuity is supplied
by `IsLimit.isColimitLineBundleClassFunctor`, using
`IsLimit.exists_lineBundleClass_pullback_eq` and
`IsLimit.exists_lineBundleClass_pullback_eq_pullback_of_limit_eq`.
The comparison for rigidified classes uses `rigidifiedPicardFunctorIso`.

For a test scheme affine over a Noetherian base, the approximation supplied by
`CategoryTheory.Over.exists_isLimit_noetherian_of_isAffineHom` gives Noetherian stages
to which the relative comparison applies. Over a locally Noetherian base, every relative Picard
class is, near each point of its test scheme, pulled back from the spectrum of a Noetherian ring
(`TauCeti.AlgebraicGeometry.exists_isNoetherianRing_relativePicardPresheaf_map_eq`).

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, p. 15 of the preprint, for reduction to Noetherian tests.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace CategoryTheory.Limits.IsLimit

local instance : PreservesFilteredColimitsOfSize.{u, u} (forget CommGrpCat.{u + 1}) :=
  preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1}
    (forget CommGrpCat.{u + 1})

variable {S X : Scheme.{u}} (f : X ⟶ S) [hqc : QuasiCompact f] [hqs : QuasiSeparated f]
  {I : Type u} [SmallCategory I] [hI : IsCofiltered I] {D : I ⥤ Over S} {c : Cone D}
  [hD : ∀ {i j} (g : i ⟶ j), IsAffineHom (D.map g).left]

/-- For a quasi-compact quasi-separated family, the relative Picard presheaf sends a
cofiltered limit with affine transitions and a quasi-compact quasi-separated stage to a colimit. -/
def isColimitRelativePicardPresheaf (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left] :
    IsColimit ((relativePicardPresheaf f).mapCocone c.op) := by
  have : IsConnected I := IsCofiltered.isConnected I
  let hS := isLimitOfPreserves (Over.forget S) hc
  let hX := isLimitOfPreserves (Over.pullback f ⋙ Over.forget X) hc
  let β := TauCeti.CommGrpCat.trivialNatTrans (basePicardPresheaf S) (baseChangePicardPresheaf f)
  have hcofork (T : (Over S)ᵒᵖ)
      (g : (basePicardPresheaf S).obj T ⟶ (baseChangePicardPresheaf f).obj T)
      (w : (basePicardToBaseChange f).app T ≫ (baseChangePicardToRelative f).app T =
        g ≫ (baseChangePicardToRelative f).app T) (hg : g = 1) :
      IsColimit (Cofork.ofπ _ w) := by
    subst g
    exact isColimitRelativePicardCofork f T
  refine TauCeti.isColimitOfIsColimitCofork
    (α := Functor.whiskerLeft D.op (basePicardToBaseChange f))
    (β := Functor.whiskerLeft D.op β)
    (π := Functor.whiskerLeft D.op (baseChangePicardToRelative f))
    (f := (basePicardToBaseChange f).app (Opposite.op c.pt))
    (g := β.app (Opposite.op c.pt))
    (p := (baseChangePicardToRelative f).app (Opposite.op c.pt))
    (w := fun i ↦ by simp [β]) (wp := by simp [β])
    (fun i ↦ ?_)
    (hS.isColimitLineBundleClassFunctor i₀) (hX.isColimitLineBundleClassFunctor i₀)
    (fun i ↦ (basePicardToBaseChange f).naturality (c.op.ι.app i))
    (fun i ↦ β.naturality (c.op.ι.app i))
    (fun i ↦ (baseChangePicardToRelative f).naturality (c.op.ι.app i))
    ?_
  · exact hcofork (D.op.obj i) _ _ (by simp [β])
  · exact hcofork (Opposite.op c.pt) _ _ (by simp [β])

/-- When a quasi-compact quasi-separated family has a section, rigidified Picard classes
preserve the same colimit as relative Picard classes. -/
def isColimitRigidifiedPicardFunctor (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left]
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) :
    IsColimit ((rigidifiedPicardFunctor f x₀ hx₀).mapCocone c.op) :=
  IsColimit.mapCoconeEquiv (rigidifiedPicardFunctorIso f x₀ hx₀).symm
    (hc.isColimitRelativePicardPresheaf f i₀)

end CategoryTheory.Limits.IsLimit

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S) [hqc : QuasiCompact f] [hqs : QuasiSeparated f]
  {I : Type u} [SmallCategory I] [hI : IsCofiltered I] {D : I ⥤ Over S}
  [hD : ∀ {i j} (g : i ⟶ j), IsAffineHom (D.map g).left]

include hqc hqs hI hD in
/-- Relative Picard classes preserve the colimit opposite a cofiltered diagram with affine
transitions and one quasi-compact quasi-separated stage. -/
theorem preservesColimit_relativePicardPresheaf (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left] :
    PreservesColimit D.op (relativePicardPresheaf f) where
  preserves hc :=
    ⟨IsLimit.isColimitRelativePicardPresheaf f (D := D) (isLimitConeUnopOfCocone D.op hc) i₀⟩

include hqc hqs hI hD in
/-- With a section of the family, the rigidified Picard functor preserves the same colimit. -/
theorem preservesColimit_rigidifiedPicardFunctor (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left]
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) :
    PreservesColimit D.op (rigidifiedPicardFunctor f x₀ hx₀) where
  preserves hc :=
    ⟨IsLimit.isColimitRigidifiedPicardFunctor f (D := D)
      (isLimitConeUnopOfCocone D.op hc) i₀ x₀ hx₀⟩

/-- **Relative Picard classes come from Noetherian affine bases.** Let `f` be quasi-compact and
quasi-separated over a locally Noetherian scheme `S`. Near every point `t` of a scheme `T` over
`S`, on an affine open `V ∋ t`, a relative Picard class on `T` is the pullback of a relative Picard
class on the spectrum of a Noetherian ring over `S`. -/
theorem exists_isNoetherianRing_relativePicardPresheaf_map_eq [IsLocallyNoetherian S] {T : Over S}
    (x : (relativePicardPresheaf f).obj (op T)) (t : T.left) :
    ∃ (V : T.left.Opens) (hV : IsAffineOpen V) (R : Type u) (_ : CommRing R)
      (_ : IsNoetherianRing R) (r : Spec (.of R) ⟶ S)
      (c : Over.mk (hV.fromSpec ≫ T.hom) ⟶ Over.mk r)
      (y : (relativePicardPresheaf f).obj (op (Over.mk r))),
      t ∈ V ∧ (relativePicardPresheaf f).map c.op y =
        (relativePicardPresheaf f).map
          (Over.homMk hV.fromSpec : Over.mk (hV.fromSpec ≫ T.hom) ⟶ T).op x := by
  obtain ⟨U, hU, htU, -⟩ := exists_isAffineOpen_mem_and_subset (x := T.hom t) (U := ⊤) trivial
  obtain ⟨V, hV, htV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := T.hom ⁻¹ᵁ U) htU
  let TV : Over S := Over.mk (hV.fromSpec ≫ T.hom)
  let jV : TV ⟶ T := Over.homMk hV.fromSpec
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective ((relativePicardPresheaf f).map jV.op x)
  -- The class descends along `Spec Γ(T, V) ⟶ Spec Γ(S, U)` to a scheme `U₀` of finite type.
  let v : Spec Γ(T.left, V) ⟶ Spec Γ(S, U) := Spec.map (T.hom.appLE U V hVU)
  have hv : v ≫ hU.fromSpec = hV.fromSpec ≫ T.hom := IsAffineOpen.SpecMap_appLE_fromSpec _ hU hV hVU
  let q := pullback.fst hU.fromSpec f
  have H : IsPullback (pullback.lift (pullback.fst (hV.fromSpec ≫ T.hom) f ≫ v)
      (pullback.snd (hV.fromSpec ≫ T.hom) f) (by rw [Category.assoc, hv, pullback.condition]))
      (pullback.fst (hV.fromSpec ≫ T.hom) f) q v :=
    .of_right (by simpa [hv] using (IsPullback.of_hasPullback (hV.fromSpec ≫ T.hom) f).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback hU.fromSpec f).flip
  obtain ⟨U₀, _, _, u, h, b, Hh, hh, huv, hb⟩ :=
    exists_isPullback_lineBundleClass_pullback_finiteType H a
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsAffine U₀.left := isAffine_of_isAffineHom U₀.hom
  have : IsLocallyNoetherian U₀.left := LocallyOfFiniteType.isLocallyNoetherian U₀.hom
  have : IsNoetherianRing Γ(U₀.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let e := pullbackRightPullbackFstIso hU.fromSpec f U₀.hom
  let U₁ : Over S := Over.mk (U₀.hom ≫ hU.fromSpec)
  have he₁ : e.hom ≫ pullback.fst U₁.hom f = pullback.fst U₀.hom q :=
    pullbackRightPullbackFstIso_hom_fst _ _ _
  have he₂ : e.hom ≫ pullback.snd U₁.hom f = pullback.snd U₀.hom q ≫ pullback.snd _ _ :=
    pullbackRightPullbackFstIso_hom_snd _ _ _
  let y₀ : (relativePicardPresheaf f).obj (op U₁) :=
    QuotientGroup.mk (LineBundleClass.pullback e.inv b)
  let ι₀ : TV ⟶ U₁ := Over.homMk u (by simp [U₁, TV, reassoc_of% huv, hv])
  have hy₀ : (relativePicardPresheaf f).map ι₀.op y₀ = (relativePicardPresheaf f).map jV.op x := by
    rw [← ha]
    refine (relativePicardPresheaf_map_mk f ι₀.op _).trans (congrArg QuotientGroup.mk ?_)
    rw [LineBundleClass.pullback_comp, ← hb]
    congr 1
    rw [Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [Category.assoc, he₁, Hh.w]
      simp [ι₀, TV]
    · rw [Category.assoc, he₂, reassoc_of% hh]
      simp [TV]
  -- Replace the affine scheme of finite type by the spectrum of its ring of functions.
  let r₀ : Spec (.of Γ(U₀.left, ⊤)) ⟶ S := U₀.left.isoSpec.inv ≫ U₁.hom
  let e₁ : Over.mk r₀ ⟶ U₁ := Over.homMk U₀.left.isoSpec.inv
  let ι₁ : TV ⟶ Over.mk r₀ := ι₀ ≫ Over.homMk U₀.left.isoSpec.hom (by simp [r₀, U₁])
  have hι : ι₁ ≫ e₁ = ι₀ := by
    ext1
    simp [ι₁, e₁, U₁]
  refine ⟨V, hV, _, _, inferInstance, r₀, ι₁, (relativePicardPresheaf f).map e₁.op y₀, htV, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp, hι, hy₀]

end TauCeti.AlgebraicGeometry
