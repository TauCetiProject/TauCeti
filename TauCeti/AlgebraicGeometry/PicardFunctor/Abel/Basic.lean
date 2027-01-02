/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Functor.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-!
# The Abel map from divisors to the relative Picard presheaf

Let `f : X ⟶ S` be a morphism of schemes. A relative effective Cartier divisor `D` on the base
change `X_T = T ×_S X` has an invertible ideal sheaf `𝒪(-D)`, and its dual is the line bundle
`𝒪(D)`, whose class in `Pic(X_T)` is `TauCeti.AlgebraicGeometry.divisorBundleClass`. Sending `D`
to the class of `𝒪(D)` in `Pic(X_T) / Pic(T)` is natural in the scheme `T`
over `S`: pulling back `D` along `X_{T'} ⟶ X_T` gives a relative effective Cartier divisor whose
ideal sheaf is the pullback of `𝒪(-D)`
(`Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf`). This gives the
**Abel map** `D ↦ 𝒪(D)` from the functor `Div_{X/S}` of relative effective Cartier divisors to the
relative Picard presheaf `T ↦ Pic(X_T) / Pic(T)`, as a natural transformation
`TauCeti.AlgebraicGeometry.abelMap`. The empty divisor goes to the identity
(`TauCeti.AlgebraicGeometry.abelMap_app_top`).

For a smooth proper curve `X` over a field, restricting to divisors of degree `d` gives the Abel
maps `Symᵈ X ⟶ Pic^d`, and in degree one the degree-one Abel map `X ⟶ Pic¹`. A base point `x₀`
then gives the Abel–Jacobi map `x ↦ 𝒪(x - x₀)` into `Pic⁰`, by translating by `𝒪(-x₀)`.
Separately, when `f` has a section, the target of the Abel map is also the rigidified Picard
functor (`TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorIso`). Neither the degree nor the
representability of these functors is treated here.

The functor `Div_{X/S}` takes values in `Type u`, while line-bundle classes live in `Type (u + 1)`,
so the source of the Abel map is `Div_{X/S}` composed with `uliftFunctor`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.3 (the Abel map `Div_{X/S} ⟶ Pic_{X/S}`).
* The Stacks Project, *Picard Schemes of Curves* (Tag 0B95).
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The class in `Pic(X_T)` of the line bundle `𝒪(D)` of a relative effective Cartier divisor `D`
on `X_T`: the inverse of the class of the ideal sheaf of `D`. -/
def divisorBundleClass {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T) :
    LineBundleClass (pullback T.unop.hom f) :=
  (LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
    D.property).isEffectiveCartier.toInvertibleSheaf)⁻¹

/-- The class of `𝒪(D)` is the inverse of the class of the ideal sheaf of `D`. -/
theorem divisorBundleClass_def {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T) :
    divisorBundleClass f D = (LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff
      f).mp D.property).isEffectiveCartier.toInvertibleSheaf)⁻¹ :=
  (rfl)

-- Not `@[simp]`: `simp` rewrites the morphism `((Over.pullback f).map φ.unop).left` by
-- `Over.pullback_map_left`, after which this left-hand side no longer matches.
/-- Pulling back a divisor along a morphism of base changes pulls back the class of `𝒪(D)`. -/
theorem pullback_divisorBundleClass {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T) :
    LineBundleClass.pullback ((Over.pullback f).map φ.unop).left (divisorBundleClass f D) =
      divisorBundleClass f ((relativeEffectiveCartierSubfunctor f).toFunctor.map φ D) := by
  have hD := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property).isEffectiveCartier
  have hD' := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
    ((relativeEffectiveCartierSubfunctor f).toFunctor.map φ D).property).isEffectiveCartier
  rw [divisorBundleClass_def, divisorBundleClass_def, LineBundleClass.pullback_inv,
    Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf hD hD']

/-- **The Abel map** `D ↦ 𝒪(D)` of a morphism of schemes `f : X ⟶ S`: the natural transformation
from the functor of relative effective Cartier divisors on the base changes `X_T = T ×_S X` to the
relative Picard presheaf `T ↦ Pic(X_T) / Pic(T)`, sending a divisor `D` to the class of the line
bundle `𝒪(D)`, the dual of its ideal sheaf (`abelMap_app_apply`). -/
def abelMap : (relativeEffectiveCartierSubfunctor f).toFunctor ⋙ uliftFunctor.{u + 1} ⟶
    relativePicardPresheaf f ⋙ forget CommGrpCat where
  app T := TypeCat.ofHom fun D ↦ QuotientGroup.mk (divisorBundleClass f D.down)
  naturality T T' φ := by
    ext ⟨D⟩
    exact ((relativePicardPresheaf_map_mk f φ _).trans
      (congrArg _ (pullback_divisorBundleClass f φ D))).symm

-- The source and target of `(abelMap f).app T` are spelled out in their simp-normal form (without
-- `Functor.comp_obj`), so that the left-hand side passes the `simpNF` linter.
/-- The Abel map sends a relative effective Cartier divisor `D` on `X_T` to the image in
`Pic(X_T) / Pic(T)` of the class of `𝒪(D)`. -/
@[simp]
lemma abelMap_app_apply {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
      (X := ULift.{u + 1} ((relativeEffectiveCartierSubfunctor f).obj T))
      (Y := ToType ((relativePicardPresheaf f).obj T)) ((abelMap f).app T) (ULift.up D) =
      (QuotientGroup.mk (divisorBundleClass f D) : (relativePicardPresheaf f).obj T) :=
  (rfl)

/-- The Abel class of the pullback of a divisor is the pullback of its Abel class. -/
theorem relativePicardPresheaf_map_abelMap_app {T T' : Over S} (φ : T' ⟶ T)
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T)) :
    (relativePicardPresheaf f).map φ.op ((abelMap f).app (op T) (ULift.up D)) =
      (abelMap f).app (op T')
        (ULift.up ((relativeEffectiveCartierSubfunctor f).toFunctor.map φ.op D)) :=
  (NatTrans.naturality_apply (abelMap f) φ.op
    (ULift.up D : ((relativeEffectiveCartierSubfunctor f).toFunctor ⋙
      uliftFunctor.{u + 1}).obj (op T))).symm

/-- The line-bundle class of the ideal of the graph of a point. -/
def graphDivisorIdealClass [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {T : Over S} (x : T ⟶ Over.mk f) : LineBundleClass (pullback T.hom f) :=
  LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
    (graphSection_fst x)).isEffectiveCartier.toInvertibleSheaf

/-- The graph ideal class is represented by the invertible sheaf of its Cartier ideal. -/
theorem graphDivisorIdealClass_def [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {T : Over S} (x : T ⟶ Over.mk f) :
    graphDivisorIdealClass f x = LineBundleClass.mk
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
        (graphSection_fst x)).isEffectiveCartier.toInvertibleSheaf :=
  (rfl)

/-- Pulling the graph ideal class over the base back along the canonical identification
of the original scheme with its fibre product recovers the ideal class of the section. -/
@[simp]
theorem pullback_graphDivisorIdealClass_of_base [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (x : Over.mk (𝟙 S) ⟶ Over.mk f) :
    LineBundleClass.pullback (CategoryTheory.inv (pullback.snd (𝟙 S) f))
        (graphDivisorIdealClass f x) =
      LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        (f := f) x.left (by simpa using Over.w x)).isEffectiveCartier.toInvertibleSheaf := by
  have hcomp : graphSection x ≫ pullback.snd (𝟙 S) f = x.left := graphSection_snd x
  have hk : x.left.ker.comap (pullback.snd (𝟙 S) f) = (graphSection x).ker := by
    rw [← hcomp]
    exact (graphSection x).comap_ker_comp_of_isClosedImmersion _
  have hI := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (f := f) x.left (by simpa using Over.w x)).isEffectiveCartier
  have hG := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    _ (graphSection_fst x)).isEffectiveCartier
  have heq := (hI.pullback_mk_toInvertibleSheaf (hk ▸ hG)).trans
    (LineBundleClass.mk_toInvertibleSheaf_congr _ hG hk)
  rw [graphDivisorIdealClass_def, ← heq]
  exact LineBundleClass.pullback_pullback_of_comp_eq_id (IsIso.inv_hom_id _) _

/-- Precomposing a point with a map of test schemes pulls back its graph ideal class. -/
theorem graphDivisorIdealClass_comp [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {T U : Over S} (p : T ⟶ U) (y : U ⟶ Over.mk f) :
    graphDivisorIdealClass f (p ≫ y) =
      LineBundleClass.pullback ((Over.pullback f).map p).left (graphDivisorIdealClass f y) := by
  let j := ((Over.pullback f).map p).left
  let h := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
    (graphSection_fst y)
  let h' := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
    (graphSection_fst (p ≫ y))
  have hk : (graphSection (p ≫ y)).ker = (graphSection y).ker.comap j := ker_graphSection_comp p y
  have hcomap : ((graphSection y).ker.comap j).IsEffectiveCartier := hk ▸ h'.isEffectiveCartier
  rw [graphDivisorIdealClass_def, graphDivisorIdealClass_def]
  exact (LineBundleClass.mk_toInvertibleSheaf_congr h'.isEffectiveCartier hcomap hk).trans
    (h.isEffectiveCartier.pullback_mk_toInvertibleSheaf hcomap).symm

/-- The iterated pullback comparison identifies the ideal classes of the two graphs. -/
theorem pullback_graphDivisorIdealClass [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {S' : Scheme.{u}} (g : S' ⟶ S) {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    LineBundleClass.pullback (pullbackRightPullbackFstIso g f T.hom).inv
        (graphDivisorIdealClass (pullback.fst g f) x) =
      graphDivisorIdealClass f (Over.homEquivPullbackLeft g f T x) := by
  have h := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
    (graphSection_fst x)
  have h' := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
    (graphSection_fst (Over.homEquivPullbackLeft g f T x))
  have hk := ker_graphSection_homEquivPullbackLeft g x
  have hPull : Scheme.IdealSheafData.IsEffectiveCartier
      ((graphSection x).ker.comap (pullbackRightPullbackFstIso g f T.hom).inv) :=
    hk ▸ h'.isEffectiveCartier
  exact (Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf
    h.isEffectiveCartier hPull).trans
      (LineBundleClass.mk_toInvertibleSheaf_congr hPull h'.isEffectiveCartier hk.symm)

/-- The class of `𝒪(Γₓ)` for the graph `Γₓ` of a point `x` is the inverse of its graph ideal
class. -/
theorem divisorBundleClass_graphDivisor [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {T : Over S} (x : T ⟶ Over.mk f) :
    divisorBundleClass f ((graphDivisor f).app (op T) x) = (graphDivisorIdealClass f x)⁻¹ := by
  rw [divisorBundleClass_def, graphDivisorIdealClass_def,
    LineBundleClass.mk_toInvertibleSheaf_congr _ _ (graphDivisor_app_apply_val x)]

/-- The Abel map sends the graph divisor of a point to the inverse of its graph ideal class
modulo base classes. -/
lemma abelMap_app_graphDivisor [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {T : Over S} (x : T ⟶ Over.mk f) :
    (abelMap f).app (op T) (ULift.up ((graphDivisor f).app (op T) x)) =
      (QuotientGroup.mk (graphDivisorIdealClass f x)⁻¹ :
        (relativePicardPresheaf f).obj (op T)) := by
  rw [abelMap_app_apply, divisorBundleClass_graphDivisor]

/-- The class of `𝒪(∅)` for the empty divisor is trivial. -/
theorem divisorBundleClass_top (T : (Over S)ᵒᵖ) :
    divisorBundleClass f ⟨(⊤ : (pullback T.unop.hom f).IdealSheafData),
      top_mem_relativeEffectiveCartierSubfunctor_obj f T⟩ = 1 := by
  rw [divisorBundleClass_def, inv_eq_one]
  exact LineBundleClass.mk_toInvertibleSheaf_top

/-- The Abel map sends the empty divisor to the identity: `𝒪(∅) = 𝒪`. -/
lemma abelMap_app_top (T : (Over S)ᵒᵖ) :
    (abelMap f).app T (ULift.up ⟨(⊤ : (pullback T.unop.hom f).IdealSheafData),
      top_mem_relativeEffectiveCartierSubfunctor_obj f T⟩) =
      (1 : (relativePicardPresheaf f).obj T) := by
  rw [abelMap_app_apply, divisorBundleClass_top]
  exact QuotientGroup.mk_one _

end

end AlgebraicGeometry

end TauCeti
