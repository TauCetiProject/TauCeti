/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Manifold
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction

/-!
# Holomorphic families of complex points

Let `X` be a scheme over `ℂ` and `M` a complex manifold. A family `F : M → X(ℂ)` of complex points
is *holomorphic* if every section of `𝒪_X` has holomorphic values along it
(`TauCeti.ComplexAnalyticSpace.IsHolomorphicFamily`). Such a family is a morphism of locally ringed
spaces `M ⟶ X` over `ℂ` (`IsHolomorphicFamily.toScheme`): a section `s` is pulled back to
`m ↦ s (F m)`. If `X` is locally of finite type over `ℂ`, the universal property of the
analytification lifts it to a morphism `M ⟶ X^an` (`IsHolomorphicFamily.toAnalytification`), which
on points is `F` itself (`IsHolomorphicFamily.complexPointHomeomorph_toAnalytification`).

The definition is the analogue, for families parametrised by a complex manifold, of
`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`, which is for families parametrised by a normed
space. The proof that the parameters whose point lies in an open subset form an open set
(`IsHolomorphicFamily.isOpen_preimage`) is that of
`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.eventually_mem`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, §1.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, §2.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry IsLocalRing Filter Topology
open AlgebraicGeometry.LocallyRingedSpace.Hom (constantGerm)
open TauCeti.SchemePointTopology TauCeti.holomorphicStructureSheaf
open scoped Manifold ContDiff

universe u

namespace TauCeti.ComplexAnalyticSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of (ULift.{u} ℂ))}

variable (I) in
/-- A family `F` of complex points of `X`, parametrised by a complex manifold `M`, is holomorphic if
every section `s` of `𝒪_X` has holomorphic values `m ↦ s (F m)` near each parameter `m` with `F m`
in the domain of `s`. -/
def IsHolomorphicFamily (F : M → Points (R := ULift.{u} ℂ) f) : Prop :=
  ∀ ⦃U : X.Opens⦄ (s : Γ(X, U)) ⦃m : M⦄, (F m).val (closedPoint (ULift.{u} ℂ)) ∈ U →
    ContMDiffAt I 𝓘(ℂ) ω (fun m' ↦ ((F m').val.sectionValue s).down) m

variable {F : M → Points (R := ULift.{u} ℂ) f}

/-- A family of complex points is holomorphic exactly when every section of `𝒪_X` has holomorphic
values along it. -/
theorem isHolomorphicFamily_iff : IsHolomorphicFamily I F ↔
    ∀ ⦃U : X.Opens⦄ (s : Γ(X, U)) ⦃m : M⦄, (F m).val (closedPoint (ULift.{u} ℂ)) ∈ U →
      ContMDiffAt I 𝓘(ℂ) ω (fun m' ↦ ((F m').val.sectionValue s).down) m :=
  Iff.rfl

/-- The parameters whose point lies in an open subset of `X` form an open set: the value of the
section `1` is `1` there and, by convention, `0` elsewhere. -/
theorem IsHolomorphicFamily.isOpen_preimage (hF : IsHolomorphicFamily I F) (U : X.Opens) :
    IsOpen {m | (F m).val (closedPoint (ULift.{u} ℂ)) ∈ U} := by
  refine isOpen_iff_mem_nhds.mpr fun m hm ↦ ?_
  have h := (hF (1 : Γ(X, U)) hm).continuousAt
  have h1 : ((F m).val.sectionValue (1 : Γ(X, U))).down ≠ 0 := by
    rw [Scheme.Hom.sectionValue_one _ (Scheme.preimage_eq_top_of_closedPoint_mem _ hm)]
    exact one_ne_zero
  filter_upwards [h.eventually_ne h1] with m' hm'
  exact Scheme.Hom.apply_closedPoint_mem_of_sectionValue_ne_zero _
    (s := (1 : Γ(X, U))) fun h0 ↦ hm' (by rw [h0]; rfl)

namespace IsHolomorphicFamily

variable (hF : IsHolomorphicFamily I F)

/-- The continuous map underlying a holomorphic family: it sends `m` to the underlying point of
`F m`. -/
private def base : (toOver.{u} I M).left.carrier ⟶ X.carrier :=
  TopCat.ofHom ⟨fun m ↦ (F m.down).val (closedPoint (ULift.{u} ℂ)),
    ⟨fun U hU ↦ (hF.isOpen_preimage ⟨U, hU⟩).preimage continuous_uliftDown⟩⟩

/-- The open set of parameters whose point lies in `U`. -/
private def preimage (U : X.Opens) : Opens M := ⟨_, hF.isOpen_preimage U⟩

/-- The holomorphic function `m ↦ s (F m)` attached to a section `s` of `𝒪_X`. -/
private def pullbackSection (U : X.Opens) (s : Γ(X, U)) :
    (holomorphicStructureSheaf I M).presheaf.obj (op (hF.preimage U)) :=
  ofContMDiff (fun m ↦ ((F m.val).val.sectionValue s).down)
    fun m ↦ (hF s m.property).comp m contMDiff_subtypeVal.contMDiffAt

/-- The value of `hF.pullbackSection U s` at `m` is the value of `s` at `F m`. -/
private theorem pullbackSection_apply (U : X.Opens) (s : Γ(X, U)) (m : hF.preimage U) :
    toFun I M (op (hF.preimage U)) (hF.pullbackSection U s) m =
      ((F m.val).val.sectionValue s).down := ofContMDiff_apply _ _ m

/-- Pulling sections of `𝒪_X` over `U` back to holomorphic functions, as a ring homomorphism. -/
private def sectionsHom (U : X.Opens) : Γ(X, U) →+*
    (holomorphicStructureSheaf I M).presheaf.obj (op (hF.preimage U)) where
  toFun := hF.pullbackSection U
  map_zero' := holomorphicStructureSheaf.ext fun m ↦ by
    rw [pullbackSection_apply, Scheme.Hom.sectionValue_zero, holomorphicStructureSheaf.zero_apply]
    rfl
  map_one' := holomorphicStructureSheaf.ext fun m ↦ by
    rw [pullbackSection_apply, Scheme.Hom.sectionValue_one _
      (Scheme.preimage_eq_top_of_closedPoint_mem _ m.property),
      holomorphicStructureSheaf.one_apply]
    rfl
  map_add' s t := holomorphicStructureSheaf.ext fun m ↦ by
    rw [holomorphicStructureSheaf.add_apply, pullbackSection_apply, pullbackSection_apply,
      pullbackSection_apply, Scheme.Hom.sectionValue_add]
    rfl
  map_mul' s t := holomorphicStructureSheaf.ext fun m ↦ by
    rw [holomorphicStructureSheaf.mul_apply, pullbackSection_apply, pullbackSection_apply,
      pullbackSection_apply, Scheme.Hom.sectionValue_mul]
    rfl

/-- The value of `hF.sectionsHom U s` at `m` is the value of `s` at `F m`. -/
private theorem sectionsHom_apply (U : X.Opens) (s : Γ(X, U)) (m : hF.preimage U) :
    toFun I M (op (hF.preimage U)) (hF.sectionsHom U s) m =
      ((F m.val).val.sectionValue s).down :=
  hF.pullbackSection_apply U s m

/-- The morphism of presheafed spaces attached to a holomorphic family. -/
private def toPresheafedSpaceHom :
    (toOver.{u} I M).left.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := hF.base
  c :=
    { app U := CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp (hF.sectionsHom U.unop))
      naturality U V i := by
        ext s
        refine ULift.ext (holomorphicStructureSheaf.ext fun m ↦ ?_)
        refine (hF.sectionsHom_apply V.unop (X.presheaf.map i s) m).trans ?_
        refine (congrArg ULift.down (Scheme.Hom.sectionValue_res _ i.unop
          (Scheme.preimage_eq_top_of_closedPoint_mem _ m.property) s)).trans ?_
        refine (hF.sectionsHom_apply U.unop s ⟨m.val, leOfHom i.unop m.property⟩).symm.trans ?_
        exact (map_apply ((locallyRingedSpace I M).uliftOpensEquiv.{u}.functor.op.map
          ((Opens.map hF.base).op.map i)) (hF.sectionsHom U.unop s) m).symm }

/-- The stalk maps of `hF.toPresheafedSpaceHom` are local: a section whose pullback is a unit near
`m` does not vanish at `F m`, so it is a unit near `F m`. -/
private theorem isUnit_germ_of_isUnit_stalkMap (m : M) {U : X.Opens}
    (hm : (F m).val (closedPoint _) ∈ U) (s : Γ(X, U))
    (h : IsUnit ((hF.toPresheafedSpaceHom.stalkMap (ULift.up m)).hom (X.presheaf.germ U _ hm s))) :
    IsUnit (X.presheaf.germ U _ hm s) := by
  have h1 := PresheafedSpace.stalkMap_germ_apply hF.toPresheafedSpaceHom U (ULift.up m) hm s
  have h2 : IsUnit ((toOver.{u} I M).left.presheaf.germ ((Opens.map hF.base).obj U) (ULift.up m) hm
      (ULift.up (hF.sectionsHom U s)) - constantGerm (toOver.{u} I M).hom (ULift.up m) 0) := by
    rw [map_zero, sub_zero]
    exact h1.subst (motive := IsUnit) h
  have h3 := (isUnit_germ_sub_constantGerm_iff (W := (Opens.map hF.base).obj U) hm
    (ULift.up (hF.sectionsHom U s)) 0).mp h2
  have h5 := Points.isUnit_germ_sub_germ_app_iff (F m) rfl hm s 0
  simp only [map_zero, sub_zero] at h5
  exact h5.mpr (isUnit_iff_ne_zero.mpr fun h6 ↦
    h3 ((hF.sectionsHom_apply U s ⟨m, hm⟩).trans (congrArg ULift.down h6)))

/-- The morphism of locally ringed spaces attached to a holomorphic family. -/
private def toLocallyRingedSpaceHom : (toOver.{u} I M).left ⟶ X.toLocallyRingedSpace where
  __ := hF.toPresheafedSpaceHom
  prop := by
    rintro ⟨m⟩
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨U, hm, s, rfl⟩ := X.presheaf.exists_germ_eq a
    exact hF.isUnit_germ_of_isUnit_stalkMap m hm s ha

/-- **Holomorphic families are morphisms.** The morphism over `Spec (ULift ℂ)` from the complex
manifold `M` to the scheme `X` attached to a holomorphic family of points. -/
def toScheme : toOver.{u} I M ⟶ Over.mk f.toLRSHom :=
  Over.homMk hF.toLocallyRingedSpaceHom (by
    refine LocallyRingedSpace.hom_ext_of_toSpecΓ_comp_Γ_map_eq ?_
    ext c
    refine Eq.trans ?_ (Γ_map_toOver_hom_toSpecΓ c).symm
    refine ULift.ext (holomorphicStructureSheaf.ext fun m ↦ ?_)
    refine (hF.sectionsHom_apply _
      (f.app ⊤ ((Scheme.ΓSpecIso (.of (ULift.{u} ℂ))).inv c)) m).trans ?_
    refine (congrArg ULift.down (Points.sectionValue_app_top_ΓSpecIso_inv (F m.val) c)).trans ?_
    exact (algebraMap_apply _ _ _).symm)

/-- On points, `hF.toScheme` sends `m` to the underlying point of `F m`. This is not a `simp` lemma:
`simp` rewrites the target `(Over.mk f.toLRSHom).left` inside its left-hand side. -/
theorem toScheme_base (m : M) :
    hF.toScheme.left.base (ULift.up m) = (F m).val (closedPoint (ULift.{u} ℂ)) :=
  (rfl)

/-- On sections, `hF.toScheme` pulls `s` back to the holomorphic function `m ↦ s (F m)`. -/
theorem toScheme_c_app_apply {U : X.Opens} (s : Γ(X, U)) {m : M}
    (hm : hF.toScheme.left.base (ULift.up m) ∈ U) :
    toFun I M (op ((locallyRingedSpace I M).uliftOpensEquiv.{u}.functor.obj
        ((Opens.map hF.toScheme.left.base).obj U)))
      (hF.toScheme.left.c.app (op U) s).down ⟨m, hm⟩ = ((F m).val.sectionValue s).down :=
  hF.sectionsHom_apply U s ⟨m, hm⟩

section Analytification

variable [I.Boundaryless] [FiniteDimensional ℂ E] [IsManifold I ω M]
  {X : LocallyOfFiniteTypeComplexScheme.{u}} {F : M → Points (R := ULift.{u} ℂ) X.obj.hom}
  (hF : IsHolomorphicFamily I F)

/-- The morphism of complex analytic spaces `M ⟶ X^an` attached to a holomorphic family of
points. -/
def toAnalytification :
    ofManifold.{u} I M ⟶ complexSchemeAnalytification.obj X :=
  (complexSchemeAnalytification.homEquiv X (ofManifold.{u} I M)).symm hF.toScheme

/-- The morphism `hF.toAnalytification` lifts `hF.toScheme` along the comparison `X^an ⟶ X`. -/
@[reassoc (attr := simp)]
theorem toAnalytification_comp_comparison :
    hF.toAnalytification.hom ≫ complexSchemeAnalytification.comparison X = hF.toScheme :=
  complexSchemeAnalytification.homEquiv_symm_hom_comp_comparison _

/-- The point `hF.toAnalytification m` of `X^an` lies over the underlying point of `F m`. -/
@[simp]
theorem comparison_toAnalytification_base (m : M) :
    (complexSchemeAnalytification.comparison X).left.base
      (hF.toAnalytification.hom.left.base (ULift.up m)) = (F m).val (closedPoint (ULift.{u} ℂ)) :=
  (LocallyRingedSpace.base_base_apply_of_comp_eq
    (congrArg (fun k ↦ k.left) hF.toAnalytification_comp_comparison) _).trans (hF.toScheme_base m)

/-- Under the identification of the points of `X^an` with the complex points of `X`, the morphism
`hF.toAnalytification` is `F`. -/
theorem complexPointHomeomorph_toAnalytification (m : M) :
    complexSchemeAnalytification.complexPointHomeomorph X
      (hF.toAnalytification.hom.left.base (ULift.up m)) = F m := by
  refine Points.ext_of_apply_closedPoint_eq ?_
  rw [complexSchemeAnalytification.complexPointHomeomorph_apply]
  exact (complexPoint_val_closedPoint (f := X.obj.hom) _ _).trans
    (hF.comparison_toAnalytification_base m)

end Analytification

end IsHolomorphicFamily

end TauCeti.ComplexAnalyticSpace
