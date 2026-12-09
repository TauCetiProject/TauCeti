/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.AlgebraicGeometry.Modules.Pullback.ToSheaf
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.Pullback

/-!
# Detecting degree-one classes by a cover and a pullback

Let `g : Y ⟶ X` be a morphism of schemes, `M` a sheaf of modules on `X` and `W` a family of opens
of `X` covering an open `U`. Suppose that pulling back sections of `M` along `g`
(`AlgebraicGeometry.Scheme.Hom.pullbackSections`) is surjective over each `W i` and injective over
each `W i ⊓ W j`. Then a class `x ∈ H¹(U, M)` vanishes as soon as it vanishes on every `W i` and its
pullback `g^* x ∈ H¹(g⁻¹ U, g^* M)` vanishes
(`AlgebraicGeometry.Scheme.Hom.eq_zero_of_cohomologyOnRes_eq_zero_of_cohomologyOnPullback_eq_zero`).

The main application is to a morphism `π : P ⟶ B` with a section `s : B ⟶ P` and the cover of
`π⁻¹ U` by the preimages `π⁻¹ V i` of a cover of an open `U` of `B`. Pulling back functions along
`s` is then automatically surjective, so if every function on `π⁻¹ (V i ⊓ V j)` is pulled back from
`V i ⊓ V j`, a class in `H¹(π⁻¹ U, 𝒪_P)` which vanishes over every `V i` and along `s` is zero
(`AlgebraicGeometry.Scheme.Hom.eq_zero_of_cohomologyOnRes_eq_zero_of_section`, and
`AlgebraicGeometry.Scheme.Hom.eq_zero_of_cohomologyOnRes_eq_zero_of_cohomologyPullback_eq_zero` for
`H¹(P, 𝒪_P)`). For a product `P = X ×_k B` over a field, with `X` having only constant global
functions and a rational point giving the section, this is the part of the Künneth decomposition
of `H¹(X ×_k B, 𝒪)` that comes from `B`. The remaining step, that a class whose restriction to the
slices of `X ×_k B` vanishes also vanishes over the affine opens of `B`, is not part of this file.

The proof works with an injective resolution `0 ⟶ F ⟶ I⁰ ⟶ I¹ ⟶ ⋯` of the underlying abelian
sheaf `F` of `M`. Write `x` as the class of a cocycle `t` of `I¹`. On each `W i` it has a primitive
`aᵢ ∈ I⁰(W i)`. Pulled back along `g` and mapped to an injective resolution `J` of `g^* M`, the
cocycle has a global primitive `e`, because `g^* x = 0`. On `g⁻¹ W i` the images of `aᵢ` and `e`
differ by a section of `g^* M`; by surjectivity it is the pullback of a section `fᵢ` of `M`, and
correcting `aᵢ` by `fᵢ` makes its image agree with `e`. On `W i ⊓ W j` the corrected primitives
then differ by a section of `M` whose pullback vanishes, which is zero by injectivity. So they glue
to a primitive of `t` on `U`, and `x = 0`. For the projection `π` this is the part of the
low-degree exact sequence of the Leray spectral sequence that is needed, in a form that uses no
higher direct images.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, §III.1–III.2.
* D. Mumford, *Abelian Varieties*, §5, for the use of the Künneth decomposition of `H¹(X × Y, 𝒪)`
  in the theorem of the cube.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules)

section Resolution

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  {Z : Sheaf J AddCommGrpCat.{u}}

/-- A section of the degree-zero term of an injective resolution killed by the differential comes
from the resolved sheaf. -/
private lemma exists_ι₀_eq_of_d_eq_zero (R : InjectiveResolution Z) (V : C)
    (y : (R.cocomplex.X 0).obj.obj (op V)) (hy : (R.cocomplex.d 0 1).hom.app (op V) y = 0) :
    ∃ f : Z.obj.obj (op V), R.ι₀.hom.app (op V) f = y := by
  let E := sheafToPresheaf J AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op V)
  have hS := R.exact_ι₀.map_of_mono_of_preservesKernel E inferInstance inferInstance
  exact (ShortComplex.ab_exact_iff_function_exact _).mp hS y |>.mp hy

/-- The augmentation of an injective resolution is injective on sections. -/
private lemma ι₀_injective (R : InjectiveResolution Z) (V : C) :
    Function.Injective (R.ι₀.hom.app (op V)) := by
  let E := sheafToPresheaf J AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op V)
  exact (AddCommGrpCat.mono_iff_injective (E.map R.ι₀)).mp (E.map_mono _)

/-- The differential of an injective resolution kills the image of the augmentation. -/
private lemma d_ι₀_apply (R : InjectiveResolution Z) (V : C) (f : Z.obj.obj (op V)) :
    (R.cocomplex.d 0 1).hom.app (op V) (R.ι₀.hom.app (op V) f) = 0 := by
  have h := ConcreteCategory.congr_hom (congrArg (fun β ↦ β.hom.app (op V)) R.ι₀_comp_d) f
  exact h

end Resolution

/-- The inverse image of abelian sheaves along `g`. -/
private abbrev sheafPb :=
  (Opens.map g.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

/-- The adjunction between the inverse image and the direct image of abelian sheaves along `g`. -/
private abbrev sheafAdj :=
  (Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

section Lift

variable {A A' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}

/-- The unit of `g⁻¹ ⊣ g_*` commutes with restriction of sections. -/
private lemma sheafAdj_unit_map_apply {V V' : X.Opens} (h : V ≤ V') (s : A.obj.obj (op V')) :
    ((sheafAdj g).unit.app A).hom.app (op V) (A.obj.map (homOfLE h).op s) =
      ((sheafPb g).obj A).obj.map (homOfLE (g.preimage_mono h)).op
        (((sheafAdj g).unit.app A).hom.app (op V') s) :=
  NatTrans.naturality_apply ((sheafAdj g).unit.app A).hom (homOfLE h).op s

/-- The unit of `g⁻¹ ⊣ g_*` is natural in the sheaf, on sections. -/
private lemma sheafAdj_unit_naturality_apply (α : A ⟶ A') (V : X.Opens) (s : A.obj.obj (op V)) :
    ((sheafAdj g).unit.app A').hom.app (op V) (α.hom.app (op V) s) =
      ((sheafPb g).map α).hom.app (op (g ⁻¹ᵁ V)) (((sheafAdj g).unit.app A).hom.app (op V) s) :=
  ConcreteCategory.congr_hom
    (congrArg (fun β ↦ β.hom.app (op V)) ((sheafAdj g).unit.naturality α)) s

variable {g}

/-- A map `g⁻¹ F ⟶ G` lifts to a map from the inverse image of an injective resolution of `F` to
an injective resolution of `G`. -/
private lemma exists_lift {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}} (φ : (sheafPb g).obj F ⟶ G)
    (R : InjectiveResolution F) (RG : InjectiveResolution G) :
    ∃ ψ : ((sheafPb g).mapHomologicalComplex _).obj R.cocomplex ⟶ RG.cocomplex,
      (sheafPb g).map (R.ι.f 0) ≫ ψ.f 0 = φ ≫ RG.ι.f 0 := by
  have : (sheafPb g).PreservesHomology := inferInstance
  let ι' : (CochainComplex.single₀ _).obj ((sheafPb g).obj F) ⟶
      ((sheafPb g).mapHomologicalComplex _).obj R.cocomplex :=
    (HomologicalComplex.singleMapHomologicalComplex (sheafPb g) _ 0).inv.app F ≫
      ((sheafPb g).mapHomologicalComplex _).map R.ι
  have : QuasiIso (((sheafPb g).mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  have : QuasiIso ι' := by dsimp only [ι']; infer_instance
  refine ⟨InjectiveResolution.descOfQuasiIso φ RG ι', ?_⟩
  simpa [ι'] using congrArg (fun f ↦ f.f 0) (InjectiveResolution.ι_comp_descOfQuasiIso φ RG ι')

/-- On the image of `F`, the lift `ψ` agrees with `φ` followed by the augmentation of `J`. -/
private lemma lift_unit_ι₀ {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}} {φ : (sheafPb g).obj F ⟶ G}
    {R : InjectiveResolution F} {RG : InjectiveResolution G}
    (ψ : ((sheafPb g).mapHomologicalComplex _).obj R.cocomplex ⟶ RG.cocomplex)
    (hψ : (sheafPb g).map (R.ι.f 0) ≫ ψ.f 0 = φ ≫ RG.ι.f 0) (V : X.Opens)
    (f : F.obj.obj (op V)) :
    (ψ.f 0).hom.app (op (g ⁻¹ᵁ V))
        (((sheafAdj g).unit.app (R.cocomplex.X 0)).hom.app (op V) (R.ι₀.hom.app (op V) f)) =
      RG.ι₀.hom.app (op (g ⁻¹ᵁ V))
        (φ.hom.app (op (g ⁻¹ᵁ V)) (((sheafAdj g).unit.app F).hom.app (op V) f)) := by
  have hψ₀ : (sheafPb g).map R.ι₀ ≫ ψ.f 0 = φ ≫ RG.ι₀ := by
    rw [← R.ι_f_zero, ← RG.ι_f_zero]
    exact hψ
  have h := congrArg (fun β : (sheafPb g).obj F ⟶ RG.cocomplex.X 0 ↦ β.hom.app (op (g ⁻¹ᵁ V))) hψ₀
  rw [sheafAdj_unit_naturality_apply]
  exact ConcreteCategory.congr_hom h _

/-- The lift `ψ` commutes with the differentials on sections. -/
private lemma d_lift_unit {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    {R : InjectiveResolution F} {RG : InjectiveResolution G}
    (ψ : ((sheafPb g).mapHomologicalComplex _).obj R.cocomplex ⟶ RG.cocomplex) (V : X.Opens)
    (b : (R.cocomplex.X 0).obj.obj (op V)) :
    (RG.cocomplex.d 0 1).hom.app (op (g ⁻¹ᵁ V)) ((ψ.f 0).hom.app (op (g ⁻¹ᵁ V))
        (((sheafAdj g).unit.app (R.cocomplex.X 0)).hom.app (op V) b)) =
      (ψ.f 1).hom.app (op (g ⁻¹ᵁ V)) (((sheafAdj g).unit.app (R.cocomplex.X 1)).hom.app (op V)
        ((R.cocomplex.d 0 1).hom.app (op V) b)) := by
  refine (ConcreteCategory.congr_hom (congrArg
    (fun β : (sheafPb g).obj (R.cocomplex.X 0) ⟶ RG.cocomplex.X 1 ↦ β.hom.app (op (g ⁻¹ᵁ V)))
    (ψ.comm 0 1)) _).trans ?_
  exact congrArg ((ψ.f 1).hom.app (op (g ⁻¹ᵁ V)))
    (sheafAdj_unit_naturality_apply g (R.cocomplex.d 0 1) V b).symm

/-- If `φ` is surjective on sections over `V`, a section `b` of `I⁰` over `V` can be corrected by a
section of `F`, without changing its differential, so that its image in `J⁰(g⁻¹ V)` is any
prescribed section `e` with the same differential. -/
private lemma exists_sub_ι₀_eq {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}} {φ : (sheafPb g).obj F ⟶ G}
    {R : InjectiveResolution F} {RG : InjectiveResolution G}
    (ψ : ((sheafPb g).mapHomologicalComplex _).obj R.cocomplex ⟶ RG.cocomplex)
    (hψ : (sheafPb g).map (R.ι.f 0) ≫ ψ.f 0 = φ ≫ RG.ι.f 0)
    (V : X.Opens) (hsurj : Function.Surjective fun f : F.obj.obj (op V) ↦
      φ.hom.app (op (g ⁻¹ᵁ V)) (((sheafAdj g).unit.app F).hom.app (op V) f))
    (b : (R.cocomplex.X 0).obj.obj (op V)) (e : (RG.cocomplex.X 0).obj.obj (op (g ⁻¹ᵁ V)))
    (he : (RG.cocomplex.d 0 1).hom.app (op (g ⁻¹ᵁ V)) ((ψ.f 0).hom.app (op (g ⁻¹ᵁ V))
        (((sheafAdj g).unit.app (R.cocomplex.X 0)).hom.app (op V) b)) =
      (RG.cocomplex.d 0 1).hom.app (op (g ⁻¹ᵁ V)) e) :
    ∃ b' : (R.cocomplex.X 0).obj.obj (op V),
      (R.cocomplex.d 0 1).hom.app (op V) b' = (R.cocomplex.d 0 1).hom.app (op V) b ∧
      (ψ.f 0).hom.app (op (g ⁻¹ᵁ V))
        (((sheafAdj g).unit.app (R.cocomplex.X 0)).hom.app (op V) b') = e := by
  obtain ⟨γ, hγ⟩ := exists_ι₀_eq_of_d_eq_zero RG _ _
    ((map_sub _ _ _).trans (sub_eq_zero.mpr he))
  obtain ⟨f, rfl⟩ := hsurj γ
  refine ⟨b - R.ι₀.hom.app (op V) f, ?_, ?_⟩
  · rw [map_sub, d_ι₀_apply, sub_zero]
  · erw [map_sub, map_sub, lift_unit_ι₀ ψ hψ V f, hγ, sub_sub_cancel]

/-- If `φ` is injective on sections over `V`, two sections of `I⁰` over `V` with the same
differential and the same image in `J⁰(g⁻¹ V)` are equal. -/
private lemma eq_of_d_eq_of_lift_unit_eq
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}} {φ : (sheafPb g).obj F ⟶ G}
    {R : InjectiveResolution F} {RG : InjectiveResolution G}
    (ψ : ((sheafPb g).mapHomologicalComplex _).obj R.cocomplex ⟶ RG.cocomplex)
    (hψ : (sheafPb g).map (R.ι.f 0) ≫ ψ.f 0 = φ ≫ RG.ι.f 0)
    (V : X.Opens)
    (hinj : Function.Injective fun f : F.obj.obj (op V) ↦
      φ.hom.app (op (g ⁻¹ᵁ V)) (((sheafAdj g).unit.app F).hom.app (op V) f))
    {b₁ b₂ : (R.cocomplex.X 0).obj.obj (op V)}
    (hd : (R.cocomplex.d 0 1).hom.app (op V) b₁ = (R.cocomplex.d 0 1).hom.app (op V) b₂)
    (hb : (ψ.f 0).hom.app (op (g ⁻¹ᵁ V))
        (((sheafAdj g).unit.app (R.cocomplex.X 0)).hom.app (op V) b₁) =
      (ψ.f 0).hom.app (op (g ⁻¹ᵁ V))
        (((sheafAdj g).unit.app (R.cocomplex.X 0)).hom.app (op V) b₂)) : b₁ = b₂ := by
  rw [← sub_eq_zero]
  obtain ⟨h, hh⟩ := exists_ι₀_eq_of_d_eq_zero R V (b₁ - b₂) (by rw [map_sub, hd, sub_self])
  rw [← hh]
  suffices φ.hom.app (op (g ⁻¹ᵁ V)) (((sheafAdj g).unit.app F).hom.app (op V) h) = 0 by
    rw [show h = 0 from hinj (by beta_reduce; rw [this]; erw [map_zero, map_zero]), map_zero]
  refine ι₀_injective RG _ ((lift_unit_ι₀ ψ hψ V h).symm.trans ?_)
  erw [hh, map_sub, map_sub, hb, sub_self, map_zero]

/-- Primitives of a cocycle `t` of `I¹` on the members of a cover glue, as soon as their images in
`J⁰` are restrictions of a single section `e` and `φ` is injective over the pairwise
intersections. -/
private lemma exists_d_eq_of_cover {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}} {φ : (sheafPb g).obj F ⟶ G}
    {R : InjectiveResolution F} {RG : InjectiveResolution G}
    (ψ : ((sheafPb g).mapHomologicalComplex _).obj R.cocomplex ⟶ RG.cocomplex)
    (hψ : (sheafPb g).map (R.ι.f 0) ≫ ψ.f 0 = φ ≫ RG.ι.f 0)
    {ι : Type*} {U : X.Opens} (W : ι → X.Opens)
    (hWU : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i)
    (hinj : ∀ i j, Function.Injective fun f : F.obj.obj (op (W i ⊓ W j)) ↦
      φ.hom.app (op (g ⁻¹ᵁ (W i ⊓ W j))) (((sheafAdj g).unit.app F).hom.app (op (W i ⊓ W j)) f))
    (t : (R.cocomplex.X 1).obj.obj (op U)) (a : ∀ i, (R.cocomplex.X 0).obj.obj (op (W i)))
    (ha : ∀ i, (R.cocomplex.d 0 1).hom.app (op (W i)) (a i) =
      (R.cocomplex.X 1).obj.map (homOfLE (hWU i)).op t)
    (e : (RG.cocomplex.X 0).obj.obj (op (g ⁻¹ᵁ U)))
    (he : ∀ i, (ψ.f 0).hom.app (op (g ⁻¹ᵁ W i))
        (((sheafAdj g).unit.app (R.cocomplex.X 0)).hom.app (op (W i)) (a i)) =
      (RG.cocomplex.X 0).obj.map (homOfLE (g.preimage_mono (hWU i))).op e) :
    ∃ b : (R.cocomplex.X 0).obj.obj (op U), (R.cocomplex.d 0 1).hom.app (op U) b = t := by
  have hres {T : TopCat.{u}} (A : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
      {V₁ V₂ V₃ : TopologicalSpace.Opens T} (h₁ : V₁ ≤ V₂) (h₂ : V₂ ≤ V₃) (s : A.obj.obj (op V₃)) :
      A.obj.map (homOfLE h₁).op (A.obj.map (homOfLE h₂).op s) =
        A.obj.map (homOfLE (h₁.trans h₂)).op s :=
    TopCat.Presheaf.restrict_restrict h₁ h₂ s
  have hcompat : TopCat.Presheaf.IsCompatible (R.cocomplex.X 0).obj W a := by
    refine fun i j ↦ eq_of_d_eq_of_lift_unit_eq ψ hψ _ (hinj i j) ?_ ?_
    · erw [NatTrans.naturality_apply (R.cocomplex.d 0 1).hom,
        NatTrans.naturality_apply (R.cocomplex.d 0 1).hom, ha, ha, hres, hres]
    · erw [sheafAdj_unit_map_apply, sheafAdj_unit_map_apply,
        NatTrans.naturality_apply (ψ.f 0).hom, NatTrans.naturality_apply (ψ.f 0).hom,
        he, he, hres, hres]
  obtain ⟨b, hb, -⟩ := TopCat.Sheaf.existsUnique_gluing' (R.cocomplex.X 0) W U
    (fun i ↦ homOfLE (hWU i)) hU a hcompat
  refine ⟨b, TopCat.Sheaf.eq_of_locally_eq' (R.cocomplex.X 1) W U (fun i ↦ homOfLE (hWU i)) hU
    _ _ fun i ↦ ?_⟩
  rw [← ha, ← hb i]
  exact (NatTrans.naturality_apply (R.cocomplex.d 0 1).hom _ b).symm

end Lift

/-- On sections, the comparison `g⁻¹ F ⟶ G` after the unit of `g⁻¹ ⊣ g_*` is pullback of sections
of `M`. -/
private lemma toSheafPullbackComparison_app_sheafAdj_unit_apply (V : X.Opens)
    (f : ((toSheaf X).obj M).obj.obj (op V)) :
    ((toSheafPullbackComparison g).app M).hom.app (op (g ⁻¹ᵁ V))
        (((sheafAdj g).unit.app ((toSheaf X).obj M)).hom.app (op V) f) =
      g.pullbackSections M V f :=
  (ConcreteCategory.congr_hom (congrArg (fun β ↦ β.hom.app (op V))
    (g.toSheafPullbackComparison_unit M)) f).symm.trans (g.pullbackSections_apply M V f).symm

/-- If the pullback of the class of a cocycle `t` vanishes, its image in an injective resolution
`J` of `g^* M` has a primitive over `g⁻¹ U`. -/
private lemma exists_d_eq_of_cohomologyOnPullback_eq_zero
    {R : InjectiveResolution ((toSheaf X).obj M)}
    {RG : InjectiveResolution ((toSheaf Y).obj ((Scheme.Modules.pullback g).obj M))}
    {ψ : ((sheafPb g).mapHomologicalComplex _).obj R.cocomplex ⟶ RG.cocomplex}
    (hψ : (sheafPb g).map (R.ι.f 0) ≫ ψ.f 0 = (toSheafPullbackComparison g).app M ≫ RG.ι.f 0)
    {U : X.Opens} (t : (R.cocomplex.X 1).obj.obj (op U))
    (ht : (R.cocomplex.d 1 (1 + 1)).hom.app (op U) t = 0)
    (hg : g.cohomologyOnPullback M 1 U (Sheaf.H'.resolutionClass (R.ι.f 0)
      R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ U t ht) = 0) :
    ∃ e : (RG.cocomplex.X 0).obj.obj (op (g ⁻¹ᵁ U)),
      (RG.cocomplex.d 0 1).hom.app (op (g ⁻¹ᵁ U)) e =
        (ψ.f 1).hom.app (op (g ⁻¹ᵁ U))
          (((sheafAdj g).unit.app (R.cocomplex.X 1)).hom.app (op U) t) := by
  have : (sheafPb g).PreservesHomology := inferInstance
  have hAG (V : Y.Opens) (j k : ℕ) : Subsingleton ((RG.cocomplex.X j).H' (k + 1) V) :=
    Abelian.Ext.subsingleton_of_injective _ (RG.cocomplex.X j) k
  erw [cohomologyOnPullback_apply] at hg
  erw [Sheaf.H'.pullback_sheafPullback_resolutionClass (Opens.map g.base) (R := R.cocomplex)
    (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ
    (CochainComplex.map_augmentation_comp_d (sheafPb g) R.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact (sheafPb g) R.exact₀)
    (CochainComplex.map_exactAt_succ (sheafPb g) R.cocomplex_exactAt_succ) (𝟙 _) t ht,
    Sheaf.H'.cohomologyPresheafFunctor_map_app_resolutionClass ((sheafPb g).map (R.ι.f 0))
      (CochainComplex.map_augmentation_comp_d (sheafPb g) R.ι_f_zero_comp_complex_d)
      (CochainComplex.map_augmentation_exact (sheafPb g) R.exact₀)
      (CochainComplex.map_exactAt_succ (sheafPb g) R.cocomplex_exactAt_succ) (g ⁻¹ᵁ U) (RG.ι.f 0)
      RG.ι_f_zero_comp_complex_d RG.exact₀ RG.cocomplex_exactAt_succ hψ] at hg
  obtain ⟨e, he⟩ := (Sheaf.H'.resolutionClass_succ_eq_zero_iff (RG.ι.f 0)
    RG.ι_f_zero_comp_complex_d RG.exact₀ RG.cocomplex_exactAt_succ _ (hAG _) _ _).mp hg
  refine ⟨e, he.trans ?_⟩
  simp only [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **Degree-one classes are detected by a cover and a pullback.** Let `W` be a family of opens of
`X` covering an open `U`, such that pulling back sections of `M` along `g` is surjective over each
`W i` and injective over each `W i ⊓ W j`. A class in `H¹(U, M)` which vanishes on every `W i` and
whose pullback to `H¹(g⁻¹ U, g^* M)` vanishes is zero. -/
theorem eq_zero_of_cohomologyOnRes_eq_zero_of_cohomologyOnPullback_eq_zero
    {ι : Type*} {U : X.Opens} (W : ι → X.Opens) (hWU : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i)
    (hsurj : ∀ i, Function.Surjective (g.pullbackSections M (W i)))
    (hinj : ∀ i j, Function.Injective (g.pullbackSections M (W i ⊓ W j)))
    (x : cohomologyOn M 1 U) (hx : ∀ i, cohomologyOnRes M 1 (hWU i) x = 0)
    (hg : g.cohomologyOnPullback M 1 U x = 0) : x = 0 := by
  let R := injectiveResolution ((toSheaf X).obj M)
  let RG := injectiveResolution ((toSheaf Y).obj ((Scheme.Modules.pullback g).obj M))
  have hφ := toSheafPullbackComparison_app_sheafAdj_unit_apply g M
  obtain ⟨ψ, hψ⟩ := exists_lift ((toSheafPullbackComparison g).app M) R RG
  have hA (V : X.Opens) (j k : ℕ) : Subsingleton ((R.cocomplex.X j).H' (k + 1) V) :=
    Abelian.Ext.subsingleton_of_injective _ (R.cocomplex.X j) k
  -- `x` is the class of a cocycle `t` of `I¹` over `U`, with a primitive `a i` on each `W i`.
  obtain ⟨t, ht, rfl⟩ := Sheaf.H'.resolutionClass_surjective (R.ι.f 0) R.ι_f_zero_comp_complex_d
    R.exact₀ R.cocomplex_exactAt_succ U (hA U) x
  have hloc (i : ι) : ∃ a : (R.cocomplex.X 0).obj.obj (op (W i)),
      (R.cocomplex.d 0 1).hom.app (op (W i)) a =
        (R.cocomplex.X 1).obj.map (homOfLE (hWU i)).op t := by
    have h := hx i
    erw [Sheaf.H'.cohomologyPresheaf_map_resolutionClass] at h
    exact (Sheaf.H'.resolutionClass_succ_eq_zero_iff (R.ι.f 0) R.ι_f_zero_comp_complex_d
      R.exact₀ R.cocomplex_exactAt_succ _ (hA _) _ _).mp h
  choose a ha using hloc
  -- Pulled back and mapped to `J`, the cocycle `t` has a global primitive `e`; correct each `a i`
  -- so that its image is the restriction of `e`, and glue.
  obtain ⟨e, he⟩ := exists_d_eq_of_cohomologyOnPullback_eq_zero g M hψ t ht hg
  have hcorr (i : ι) := exists_sub_ι₀_eq ψ hψ (W i)
    (fun y ↦ (hsurj i y).imp fun f hf ↦ (hφ _ f).trans hf) (a i)
    ((RG.cocomplex.X 0).obj.map (homOfLE (g.preimage_mono (hWU i))).op e) (by
      erw [d_lift_unit, ha i, sheafAdj_unit_map_apply, NatTrans.naturality_apply (ψ.f 1).hom, ← he]
      exact (NatTrans.naturality_apply (RG.cocomplex.d 0 1).hom _ _).symm)
  choose a' hda' hψa' using hcorr
  obtain ⟨b, hb⟩ := exists_d_eq_of_cover ψ hψ W hWU hU
    (fun i j _ _ h ↦ hinj i j (((hφ _ _).symm.trans h).trans (hφ _ _))) t a'
    (fun i ↦ (hda' i).trans (ha i)) e hψa'
  exact (Sheaf.H'.resolutionClass_succ_eq_zero_iff (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀
    R.cocomplex_exactAt_succ U (hA U) t ht).mpr ⟨b, hb⟩

section Section

open MonoidalCategory

variable {P B : Scheme.{u}}

/-- Under `s^* 𝒪_P ≅ 𝒪_B`, pulling back a function along `s` is `s^♯`. -/
private lemma pullbackObjUnitIso_hom_app_pullbackSections (s : B ⟶ P) (W : P.Opens)
    (r : Γ(P, W)) :
    (Scheme.Modules.pullbackObjUnitIso s).hom.app (s ⁻¹ᵁ W)
      (s.pullbackSections (𝟙_ P.Modules) W r) = s.app W r := by
  have h := s.pullbackObjUnitIso_hom_app_pullbackSections_ε W r
  simp only [Scheme.Modules.sectionsFunctor_ε] at h
  exact h

/-- If `s` is a section of `π`, then `s^♯ ∘ π^♯` is bijective on functions over any open. -/
private lemma bijective_app_app_of_comp_eq_id {π : P ⟶ B} {s : B ⟶ P} (hs : s ≫ π = 𝟙 B)
    (V : B.Opens) : Function.Bijective fun r : Γ(B, V) ↦ s.app (π ⁻¹ᵁ V) (π.app V r) := by
  have h : (fun r : Γ(B, V) ↦ s.app (π ⁻¹ᵁ V) (π.app V r)) = (s ≫ π).app V := rfl
  rw [h, Scheme.Hom.congr_app hs V]
  exact ConcreteCategory.bijective_of_isIso _

/-- **Degree-one classes are detected over a cover of the base and along a section.** Let
`π : P ⟶ B` have a section `s`, and let `V` be a family of opens of `B` covering an open `U`, such
that every function on `π⁻¹ (V i ⊓ V j)` is pulled back from `V i ⊓ V j`. A class in
`H¹(π⁻¹ U, 𝒪_P)` which vanishes on every `π⁻¹ V i` and whose pullback along `s` vanishes is zero. -/
theorem eq_zero_of_cohomologyOnRes_eq_zero_of_section {π : P ⟶ B} {s : B ⟶ P}
    (hs : s ≫ π = 𝟙 B) {ι : Type*} {U : B.Opens} (V : ι → B.Opens) (hVU : ∀ i, V i ≤ U)
    (hU : U ≤ ⨆ i, V i) (hπ : ∀ i j, Function.Surjective (π.app (V i ⊓ V j)))
    (x : cohomologyOn (𝟙_ P.Modules) 1 (π ⁻¹ᵁ U))
    (hx : ∀ i, cohomologyOnRes (𝟙_ P.Modules) 1 (π.preimage_mono (hVU i)) x = 0)
    (hsx : s.cohomologyOnPullback (𝟙_ P.Modules) 1 (π ⁻¹ᵁ U) x = 0) : x = 0 := by
  have he (W : P.Opens) := ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.pullbackObjUnitIso s).hom.app (s ⁻¹ᵁ W))
  have hb := bijective_app_app_of_comp_eq_id hs
  refine eq_zero_of_cohomologyOnRes_eq_zero_of_cohomologyOnPullback_eq_zero s _ (fun i ↦ π ⁻¹ᵁ V i)
    (fun i ↦ π.preimage_mono (hVU i)) ((π.preimage_mono hU).trans (π.preimage_iSup V).le)
    (fun i y ↦ ?_) (fun i j r₁ r₂ h ↦ ?_) x hx hsx
  · obtain ⟨r, hr⟩ := (hb (V i)).2 ((Scheme.Modules.pullbackObjUnitIso s).hom.app _ y)
    exact ⟨π.app (V i) r, (he _).1 ((pullbackObjUnitIso_hom_app_pullbackSections s _ _).trans hr)⟩
  · obtain ⟨a₁, rfl⟩ := hπ i j r₁
    obtain ⟨a₂, rfl⟩ := hπ i j r₂
    exact congrArg _ ((hb _).1 ((pullbackObjUnitIso_hom_app_pullbackSections s _ _).symm.trans
      ((congrArg ((Scheme.Modules.pullbackObjUnitIso s).hom.app _) h).trans
        (pullbackObjUnitIso_hom_app_pullbackSections s _ _))))

/-- **Degree-one classes are detected over a cover of the base and along a section**, for the
cohomology of the whole scheme: if `π : P ⟶ B` has a section `s`, `V` covers `B` and every function
on `π⁻¹ (V i ⊓ V j)` is pulled back from `V i ⊓ V j`, a class in `H¹(P, 𝒪_P)` which vanishes on
every `π⁻¹ V i` and whose pullback along `s` vanishes is zero. -/
theorem eq_zero_of_cohomologyOnRes_eq_zero_of_cohomologyPullback_eq_zero {π : P ⟶ B} {s : B ⟶ P}
    (hs : s ≫ π = 𝟙 B) {ι : Type*} (V : ι → B.Opens) (hV : ⨆ i, V i = ⊤)
    (hπ : ∀ i j, Function.Surjective (π.app (V i ⊓ V j))) (x : Cohomology (𝟙_ P.Modules) 1)
    (hx : ∀ i, cohomologyOnRes (𝟙_ P.Modules) 1 (le_top : π ⁻¹ᵁ V i ≤ ⊤)
      ((cohomologyOnTopIso (𝟙_ P.Modules) 1).inv x) = 0)
    (hsx : s.cohomologyPullback (𝟙_ P.Modules) 1 x = 0) : x = 0 := by
  suffices (cohomologyOnTopIso (𝟙_ P.Modules) 1).inv x = 0 by
    have h := congrArg (cohomologyOnTopIso (𝟙_ P.Modules) 1).hom this
    rwa [Iso.inv_hom_id_apply, map_zero] at h
  refine eq_zero_of_cohomologyOnRes_eq_zero_of_section hs (U := ⊤) V (fun _ ↦ le_top) hV.ge hπ _ hx
    ((ConcreteCategory.bijective_of_isIso
      (cohomologyOnTopIso ((Scheme.Modules.pullback s).obj (𝟙_ P.Modules)) 1).hom).1 ?_)
  erw [cohomologyOnTopIso_hom_cohomologyOnPullback, Iso.inv_hom_id_apply, hsx, map_zero]

end Section

end AlgebraicGeometry.Scheme.Hom
