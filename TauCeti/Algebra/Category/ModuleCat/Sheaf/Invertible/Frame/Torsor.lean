/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Frame.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
public import TauCeti.CategoryTheory.Sites.Units.GrpSheaf

/-!
# The torsor of frames of an invertible sheaf of modules

Let `R` be a sheaf of commutative rings on a site and `M` an invertible sheaf of `R`-modules. The
frames of `M` (`SheafOfModules.IsFrame`) form a sheaf of sets, and the sheaf of units `Rˣ` acts on
it by `(u, s) ↦ u • s`. Two frames differ by a unique unit and `M` has frames locally, so the frames
of `M` form a torsor under `Rˣ`. If `s_i` are frames of `M` over a cover, the differences
`g_ij = s_j / s_i` of this torsor are the transition functions, `s_j = g_ij • s_i`.

The torsor of frames has a global section, that is, it is trivial, if and only if `M` is isomorphic
to the structure sheaf.

## Main declarations

* `SheafOfModules.frameSheaf M`: the sheaf of frames of `M`.
* `SheafOfModules.frameTorsor M`: the frames of an invertible `M`, as a torsor under `Rˣ`.
* `SheafOfModules.frameTorsor_sdiv_smul`: the transition function `g = t / s` of two frames is the
  unit with `t = g • s`.
* `SheafOfModules.frameTorsorLift`: the morphism from an `Rˣ`-torsor to the torsor of frames of `M`
  defined by an equivariant family of frames.
* `SheafOfModules.frameTorsorMap`: an isomorphism `M ≅ N` induces a morphism of torsors of frames.
* `SheafOfModules.nonempty_sections_frameSheaf_iff`: a sheaf of modules has a global frame if and
  only if it is isomorphic to the structure sheaf.

## References

* [The Stacks Project, Tag 03P8](https://stacks.math.columbia.edu/tag/03P8).
* The construction follows that of the torsor of frames of a line bundle on the big sites of a
  scheme in `TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor`. There a unit `g` acts on a frame by
  multiplication by `g⁻¹`, here by multiplication by `g`.
* [The Stacks Project, Tag 040E](https://stacks.math.columbia.edu/tag/040E).
-/

public section

open CategoryTheory Opposite TauCeti.SheafOfModules

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {U V : Cᵒᵖ}

section FrameSheaf

variable {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{u} R}

variable (M) in
/-- The sheaf of frames of a sheaf of modules `M`, a subsheaf of the sheaf of sets underlying
`M`. -/
def frameSheaf : Sheaf J (Type u) where
  obj := Subfunctor.toFunctor (F := M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
    { obj U := {s : M.val.obj U | IsFrame s}
      map f _ hs := IsFrame.map hs f }
  property := (isSheaf_iff_isSheaf_of_type _ _).2 <| (Subfunctor.isSheaf_iff _
    ((isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose J
      (CategoryTheory.forget AddCommGrpCat.{u})).obj ((toSheaf _).obj M)).property)).2
        fun _ s h ↦ isFrame_of_mem_sieve h fun _ g hg ↦
          -- the sections and restriction maps of the sheaf of sets underlying `M` are those of `M`,
          -- by definition
          (Subfunctor.sieveOfSection_apply _ s _ g).mp hg

/-- The sections of `frameSheaf M` over `U` are the frames of `M` over `U`. -/
def frameSheafObjEquiv (U : Cᵒᵖ) : (frameSheaf M).obj.obj U ≃ {s : M.val.obj U // IsFrame s} :=
  Equiv.refl _

/-- The restriction maps of `frameSheaf M` are those of `M`. -/
@[simp]
lemma frameSheafObjEquiv_map (f : U ⟶ V) (s : (frameSheaf M).obj.obj U) :
    (frameSheafObjEquiv V ((frameSheaf M).obj.map f s)).val =
      M.val.map f (frameSheafObjEquiv U s).val :=
  (rfl)

/-- A sheaf of modules has a global frame if and only if it is isomorphic to the structure
sheaf. -/
theorem nonempty_sections_frameSheaf_iff :
    (frameSheaf M).obj.sections.Nonempty ↔ Nonempty (unit R ≅ M) := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨fun U ↦ (frameSheafObjEquiv U).symm
    ⟨e.hom.val.app U (1 : R.obj.obj U), (isFrame_one U).map_iso e⟩, fun {U V} f ↦
      (frameSheafObjEquiv V).injective <| Subtype.ext ?_⟩⟩
  · let t : M.sections := ⟨fun U ↦ (frameSheafObjEquiv U (s U)).val, fun f ↦
      (frameSheafObjEquiv_map f _).symm.trans
        (congrArg (fun x ↦ (frameSheafObjEquiv _ x).val) (hs f))⟩
    have := isIso_unitHomEquiv_symm t fun U ↦ (frameSheafObjEquiv U (s U)).property.bijective
    exact ⟨asIso (M.unitHomEquiv.symm t)⟩
  · rw [frameSheafObjEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (PresheafOfModules.naturality_apply e.hom.val f _).symm.trans
      (congrArg (e.hom.val.app V) (PresheafOfModules.unit_map_one R.obj f))

end FrameSheaf

open CategoryTheory.Sheaf

variable {R : Sheaf J CommRingCat.{u}} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {M N L : SheafOfModules.{u} (ringCatSheaf R)}

/-- The units of `R(U)` act on the frames of `M` over `U` by multiplication. -/
instance (U : Cᵒᵖ) : SMul ((unitsGrpSheaf R).obj.obj U) ((frameSheaf M).obj.obj U) where
  smul g s := (frameSheafObjEquiv U).symm ⟨(((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) :
    R.obj.obj U) • (frameSheafObjEquiv U s).val, (frameSheafObjEquiv U s).property.units_smul _⟩

/-- The action of a unit on a frame is the multiplication of `M`. -/
@[simp]
lemma frameSheafObjEquiv_smul (g : (unitsGrpSheaf R).obj.obj U) (s : (frameSheaf M).obj.obj U) :
    (frameSheafObjEquiv U (g • s)).val =
      (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) •
        (frameSheafObjEquiv U s).val :=
  (rfl)

instance (U : Cᵒᵖ) : MulAction ((unitsGrpSheaf R).obj.obj U) ((frameSheaf M).obj.obj U) where
  one_smul s := (frameSheafObjEquiv U).injective <| Subtype.ext <| by
    simp only [frameSheafObjEquiv_smul, map_one, Units.val_one, one_smul]
  mul_smul g h s := (frameSheafObjEquiv U).injective <| Subtype.ext <| by
    simp only [frameSheafObjEquiv_smul, map_mul, Units.val_mul, mul_smul]

/-- Two frames of `M` over `U` differ by a unique section of the sheaf of units. -/
private lemma existsUnique_smul_eq (s t : (frameSheaf M).obj.obj U) :
    ∃! g : (unitsGrpSheaf R).obj.obj U, g • s = t := by
  refine ((unitsGrpSheafObjEquiv R U).symm.bijective.existsUnique_iff.1 <|
    (frameSheafObjEquiv U s).property.existsUnique_units_smul_eq
      (frameSheafObjEquiv U t).property).imp fun g ↦ ?_
  simp only [← (frameSheafObjEquiv U).injective.eq_iff, Subtype.ext_iff, frameSheafObjEquiv_smul,
    imp_self]

section Invertible

variable [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (M) in
/-- **The torsor of frames** of an invertible sheaf of `R`-modules `M`, under the sheaf of units
`Rˣ` acting by `(u, s) ↦ u • s`.

It is exposed and implicitly reducible so that `rw` and `simp` can identify its action of `Rˣ` with
that on the sections of `frameSheaf M`, which `frameSheafObjEquiv_smul` computes. -/
@[expose, implicit_reducible]
def frameTorsor [IsInvertible M] : Torsor (unitsGrpSheaf R) where
  sheaf := frameSheaf M
  map_smul U V f g s := (frameSheafObjEquiv V).injective <| Subtype.ext <| by
    simp only [frameSheafObjEquiv_map, frameSheafObjEquiv_smul, val_unitsGrpSheafObjEquiv_symm_map]
    exact PresheafOfModules.map_smul M.val f _ _
  coversTop W := by
    obtain ⟨ι, X, hX, h⟩ := isInvertible_iff_exists_isFrame.1 ‹IsInvertible M›
    refine J.superset_covering ?_ (hX W)
    rintro V a ⟨i, ⟨b⟩⟩
    obtain ⟨s, hs⟩ := h i
    exact ⟨⟨X i, ⟨(frameSheafObjEquiv _).symm ⟨s, hs⟩⟩⟩, ⟨b⟩⟩
  -- `Equiv.prodCongrLeft` sends `(g, s)` to `(g • s, s)`, by definition
  bijective U := by
    exact (Equiv.prodCongrLeft fun s ↦ Equiv.ofBijective (fun g ↦ g • s) <|
      (Function.bijective_iff_existsUnique _).2 (existsUnique_smul_eq s)).bijective

/-- The sheaf of sets underlying the torsor of frames is the sheaf of frames. -/
lemma frameTorsor_sheaf [IsInvertible M] : (frameTorsor M).sheaf = frameSheaf M :=
  rfl

/-- The difference of two frames `t` and `s` in the torsor of frames is the unit `g` with
`t = g • s`. For local frames `s_i` of `M`, the differences of `s_j` and `s_i` are thus the
transition functions `g_ij` with `s_j = g_ij • s_i`. -/
@[simp]
lemma frameTorsor_sdiv_smul [IsInvertible M] (t s : (frameTorsor M).sheaf.obj.obj U) :
    (((unitsGrpSheafObjEquiv R U).symm ((frameTorsor M).sdiv t s) : (R.obj.obj U)ˣ) :
      R.obj.obj U) • (frameSheafObjEquiv U s).val = (frameSheafObjEquiv U t).val :=
  (frameSheafObjEquiv_smul _ s).symm.trans
    (congrArg (fun x ↦ (frameSheafObjEquiv U x).val) ((frameTorsor M).sdiv_smul t s))

section Lift

variable [IsInvertible M] {P : Torsor (unitsGrpSheaf R)} (s : ∀ U, P.sheaf.obj.obj U → M.val.obj U)
  (hs : ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U), IsFrame (s U p))
  (hmap : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (p : P.sheaf.obj.obj U),
    M.val.map f (s U p) = s V (P.sheaf.obj.map f p))
  (hsmul : ∀ (U : Cᵒᵖ) (g : (unitsGrpSheaf R).obj.obj U) (p : P.sheaf.obj.obj U),
    s U (g • p) = (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) • s U p)

/-- A family of frames `s p` of `M`, for the sections `p` of an `Rˣ`-torsor `P`, which commutes
with restriction and with the action of units is a morphism from `P` to the torsor of frames of
`M`. As every morphism of torsors, it is an isomorphism. -/
def frameTorsorLift : P ⟶ frameTorsor M where
  hom := ObjectProperty.homMk
    { app U := ↾fun p ↦ (frameSheafObjEquiv U).symm ⟨s U p, hs U p⟩
      naturality U V f := by
        ext p
        -- the two sides apply `s` before and after restriction, by definition of composition
        refine (frameSheafObjEquiv V).injective (Subtype.ext (Eq.trans ?_
          (frameSheafObjEquiv_map f ((frameSheafObjEquiv U).symm ⟨s U p, hs U p⟩)).symm))
        rw [Equiv.apply_symm_apply, hmap]
        exact congrArg Subtype.val ((frameSheafObjEquiv V).apply_symm_apply ⟨s V _, hs V _⟩) }
  map_smul U g p := (frameSheafObjEquiv U).injective <| Subtype.ext <| by
    -- the map on sections over `U` is `p ↦ s U p`, by definition
    refine Eq.trans ?_
      (frameSheafObjEquiv_smul g ((frameSheafObjEquiv U).symm ⟨s U p, hs U p⟩)).symm
    rw [Equiv.apply_symm_apply, ← hsmul]
    exact congrArg Subtype.val ((frameSheafObjEquiv U).apply_symm_apply ⟨s U _, hs U _⟩)

/-- The morphism of torsors defined by a family of frames `s` sends `p` to the frame `s p`. -/
@[simp]
lemma frameTorsorLift_hom_app (p : P.sheaf.obj.obj U) :
    (frameTorsorLift s hs hmap hsmul).hom.hom.app U p =
      (frameSheafObjEquiv U).symm ⟨s U p, hs U p⟩ :=
  (rfl)

end Lift

/-- An isomorphism of invertible sheaves of modules induces a morphism between their torsors of
frames, `s ↦ e s`. -/
def frameTorsorMap [IsInvertible M] (e : M ≅ N) :
    haveI : IsInvertible N := .of_iso e
    frameTorsor M ⟶ frameTorsor N :=
  haveI : IsInvertible N := .of_iso e
  frameTorsorLift (P := frameTorsor M) (fun U s ↦ e.hom.val.app U (frameSheafObjEquiv U s).val)
    (fun U s ↦ (frameSheafObjEquiv U s).property.map_iso e)
    (fun _ V f s ↦ (PresheafOfModules.naturality_apply e.hom.val f _).symm.trans
      (congrArg (e.hom.val.app V) (frameSheafObjEquiv_map f s).symm))
    (fun U g s ↦ (congrArg (e.hom.val.app U) (frameSheafObjEquiv_smul g s)).trans
      (val_app_smul e.hom _ _))

/-- The morphism of torsors of frames induced by an isomorphism `e` applies `e` to frames. -/
@[simp]
lemma frameTorsorMap_hom_app [IsInvertible M] (e : M ≅ N)
    (s : (frameSheaf M).obj.obj U) :
    (frameTorsorMap e).hom.hom.app U s = (frameSheafObjEquiv U).symm
      ⟨e.hom.val.app U (frameSheafObjEquiv U s).val, (frameSheafObjEquiv U s).property.map_iso e⟩ :=
  (rfl)

/-- The identity of `M` induces the identity on the torsor of frames. -/
@[simp]
lemma frameTorsorMap_refl [IsInvertible M] : frameTorsorMap (Iso.refl M) = 𝟙 (frameTorsor M) :=
  Torsor.hom_ext <| Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ by
    ext s
    rw [Torsor.id_hom, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
    -- on sections, the identities of `M` and of the sheaf of frames are the identity, by definition
    exact (frameTorsorMap_hom_app _ s).trans ((frameSheafObjEquiv U).symm_apply_apply s)

/-- A composition of isomorphisms induces the composition on the torsors of frames. -/
@[simp]
lemma frameTorsorMap_trans [IsInvertible M] (e : M ≅ N) (e' : N ≅ L) :
    haveI : IsInvertible N := .of_iso e
    frameTorsorMap (e ≪≫ e') = frameTorsorMap e ≫ frameTorsorMap e' := by
  have : IsInvertible N := .of_iso e
  refine Torsor.hom_ext <| Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ?_
  ext s
  rw [Torsor.comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  refine (frameTorsorMap_hom_app (e ≪≫ e') s).trans (Eq.trans ?_ ((congrArg _
    (frameTorsorMap_hom_app e s)).trans (frameTorsorMap_hom_app e' _)).symm)
  -- on sections, `e ≪≫ e'` is the composite of `e` and `e'`, by definition of composition
  exact congrArg _ <| Subtype.ext <| (congrArg (fun x ↦ e'.hom.val.app U x.val)
    ((frameSheafObjEquiv U).apply_symm_apply
      ⟨e.hom.val.app U _, (frameSheafObjEquiv U s).property.map_iso e⟩)).symm

end Invertible

end SheafOfModules
