/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Frame.Torsor
import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# The invertible sheaf of modules of a torsor under units

Let `R` be a sheaf of commutative rings on a small site and `P` a torsor under its sheaf of units
`Rˣ`. This file constructs the invertible sheaf of `R`-modules `P.toSheafOfModules` whose frames are
the sections of `P`, and so shows that every `Rˣ`-torsor is the torsor of frames of an invertible
sheaf of modules.

The module of `P` is the contracted product of `P` with `R`. It is realized here without
sheafification: if `p` is a section of `P` over `V`, then a section `m` of the module over `U`
has a coordinate `c p ∈ R(V)` with `m = c p • p` over every `V` over `U`, and `m` is determined by
the function `c`. The functions which occur are those which commute with restriction and satisfy
`u * c (u • p) = c p` for units `u`, that is, the equivariant morphisms from `P` to `R` over `U`.
They form a sheaf, because `R` is one.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.toSheafOfModules`: the sheaf of modules of an `Rˣ`-torsor `P`.
* `CategoryTheory.Sheaf.Torsor.coordEquiv`: a section `p` of `P` over `U` identifies the sections of
  the module over `U` with `R(U)`.
* `CategoryTheory.Sheaf.Torsor.existsUnique_coordEquiv_map_eq`: a section of the module is given by
  its coordinates with respect to the sections of `P`.
* `CategoryTheory.Sheaf.Torsor.frame`: the frame of the module given by a section of `P`.
* `CategoryTheory.Sheaf.Torsor.toFrameTorsor`: the comparison of `P` with the torsor of frames of
  its module.

## References

* [The Stacks Project, Tag 040E](https://stacks.math.columbia.edu/tag/040E).
* J. Giraud, *Cohomologie non abélienne*, Chapitre III, §1.3, for contracted products.
-/

public section

open CategoryTheory Opposite

universe u v₁ u₁

noncomputable section

namespace CategoryTheory.Sheaf.Torsor

open TauCeti.SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J CommRingCat.{u}}
  (P : Torsor (unitsGrpSheaf R)) {U V W : Cᵒᵖ}

/-- Families of functions `c f : P(V) → R(V)`, for `f : U ⟶ V`. -/
private abbrev CoordFamily (U : Cᵒᵖ) : Type u :=
  ∀ V : Cᵒᵖ, (U ⟶ V) → P.sheaf.obj.obj V → R.obj.obj V

/-- A scalar in `R(U)` acts on the values over `V` of a family through its restriction to `V`. -/
private instance : Module (R.obj.obj U) (CoordFamily P U) :=
  @Pi.module _ _ _ _ _ fun _ ↦ @Pi.module _ _ _ _ _ fun f ↦ @Pi.module _ _ _ _ _ fun _ ↦
    Module.compHom _ (R.obj.map f).hom

private lemma coordFamily_smul_apply (r : R.obj.obj U) (c : CoordFamily P U) (f : U ⟶ V)
    (p : P.sheaf.obj.obj V) : (r • c) V f p = R.obj.map f r * c V f p :=
  rfl

variable (U) in
/-- The coordinate functions of `P` over `U`: families of maps `c f : P(V) → R(V)`, for `f : U ⟶ V`,
which commute with restriction and satisfy `u * c f (u • p) = c f p` for every unit `u`. Such a
family is the family of coordinates of a section `m` of the module attached to `P`, with
`m = c f p • p` over `V`. -/
private def coordSubmodule : Submodule (R.obj.obj U) (CoordFamily P U) where
  carrier := {c |
    (∀ ⦃V W : Cᵒᵖ⦄ (f : U ⟶ V) (g : V ⟶ W) (p : P.sheaf.obj.obj V),
      R.obj.map g (c V f p) = c W (f ≫ g) (P.sheaf.obj.map g p)) ∧
    ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (g : (unitsGrpSheaf R).obj.obj V) (p : P.sheaf.obj.obj V),
      (((unitsGrpSheafObjEquiv R V).symm g : (R.obj.obj V)ˣ) : R.obj.obj V) * c V f (g • p) =
        c V f p}
  zero_mem' := ⟨fun _ _ _ g _ ↦ map_zero (R.obj.map g).hom, fun _ _ _ _ ↦ mul_zero _⟩
  add_mem' hc hd := ⟨fun _ _ f g p ↦ by simp [hc.1 f g p, hd.1 f g p],
    fun _ f g p ↦ by simp [mul_add, hc.2 f g p, hd.2 f g p]⟩
  smul_mem' r c hc := ⟨fun _ _ f g p ↦ by simp [coordFamily_smul_apply, hc.1 f g p],
    fun _ f g p ↦ by simp only [coordFamily_smul_apply, mul_left_comm, hc.2 f g p]⟩

variable {P} in
private lemma coord_ext {c d : P.coordSubmodule U} (h : ∀ V f p, c.val V f p = d.val V f p) :
    c = d :=
  Subtype.ext <| funext fun V ↦ funext fun f ↦ funext fun p ↦ h V f p

/-- The coordinate functions form a presheaf of abelian groups, by restriction of the domain. -/
private def coordPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (P.coordSubmodule U)
  map h := AddCommGrpCat.ofHom
    { toFun c := ⟨fun V f p ↦ c.val V (h ≫ f) p,
        fun V W f g p ↦ by rw [c.property.1, Category.assoc], fun V f g p ↦ c.property.2 _ g p⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id U := by
    ext c V f p
    exact congrArg (fun k ↦ c.val V k p) (Category.id_comp f)
  map_comp h k := by
    ext c V f p
    exact congrArg (fun k ↦ c.val V k p) (Category.assoc h k f)

variable {P} in
/-- The value of a morphism from `P` to `R` over `U`, as an element of a ring. -/
private abbrev homApp (φ : (presheafHom P.sheaf.obj (R.obj ⋙ forget CommRingCat)).obj U)
    (V : Over U.unop) (p : P.sheaf.obj.obj (op V.left)) : R.obj.obj (op V.left) :=
  φ.app (op V) p

/-- The morphisms of sheaves of sets `φ : P ⟶ R`, over varying objects, with `u * φ (u • p) = φ p`
for every unit `u`. -/
private def equivariantHom : Subfunctor (presheafHom P.sheaf.obj (R.obj ⋙ forget CommRingCat)) where
  obj U := {φ | ∀ (V : Over U.unop) (g : (unitsGrpSheaf R).obj.obj (op V.left))
    (p : P.sheaf.obj.obj (op V.left)),
    (((unitsGrpSheafObjEquiv R _).symm g : (R.obj.obj (op V.left))ˣ) : R.obj.obj (op V.left)) *
      homApp φ V (g • p) = homApp φ V p}
  map f _ hφ V := hφ ((Over.map f.unop).obj V)

/-- Morphisms from `P` to `R` form a sheaf, and being equivariant is a local condition. -/
private lemma isSheaf_equivariantHom : Presieve.IsSheaf J P.equivariantHom.toFunctor := by
  have hR := ((sheafCompose J (forget CommRingCat.{u})).obj R).property
  refine (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1 (hR.hom _ _))).2
    fun U φ hφ V g p ↦ ?_
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 hR).isSeparated _
    (J.pullback_stable V.hom hφ)).ext fun Y k hk ↦ ?_
  let ψ := (presheafHom P.sheaf.obj (R.obj ⋙ forget CommRingCat)).map (k ≫ V.hom).op φ
  -- the restriction of `φ` along `k` is `ψ` over `Y`, here with values in the ring `R(Y)`
  let c (q : P.sheaf.obj.obj (op Y)) : R.obj.obj (op Y) := homApp ψ (Over.mk (𝟙 Y)) q
  have hc (q : P.sheaf.obj.obj (op V.left)) :
      R.obj.map k.op (homApp φ V q) = c (P.sheaf.obj.map k.op q) :=
    (NatTrans.naturality_apply φ (Over.homMk k : Over.mk (k ≫ V.hom) ⟶ V).op q).symm.trans
      (ConcreteCategory.congr_hom (presheafHom_map_app_op_mk_id (k ≫ V.hom) φ) _).symm
  calc R.obj.map k.op (((unitsGrpSheafObjEquiv R _).symm g).val * homApp φ V (g • p))
      = R.obj.map k.op ((unitsGrpSheafObjEquiv R _).symm g).val *
          R.obj.map k.op (homApp φ V (g • p)) := map_mul (R.obj.map k.op).hom _ _
    _ = ((unitsGrpSheafObjEquiv R _).symm ((unitsGrpSheaf R).obj.map k.op g)).val *
          c ((unitsGrpSheaf R).obj.map k.op g • P.sheaf.obj.map k.op p) := by
        rw [hc, P.map_smul, unitsGrpSheafObjEquiv_symm_map, Units.coe_map, MonoidHom.coe_ofClass]
    _ = c (P.sheaf.obj.map k.op p) := hk (Over.mk (𝟙 Y)) _ _
    _ = R.obj.map k.op (homApp φ V p) := (hc p).symm

/-- A coordinate function over `U` is an equivariant morphism from `P` to `R` over `U`: both are
families indexed by the arrows into `U`, written as arrows of `Cᵒᵖ` or as objects of `Over U`. -/
private def coordPresheafIso :
    P.equivariantHom.toFunctor ≅ P.coordPresheaf ⋙ forget AddCommGrpCat :=
  NatIso.ofComponents fun U ↦ Equiv.toIso
    { toFun φ := ⟨fun V f p ↦ φ.val.app (op (Over.mk f.unop)) p, fun V W f g p ↦
        (NatTrans.naturality_apply φ.val
          (Over.homMk g.unop : Over.mk (f ≫ g).unop ⟶ Over.mk f.unop).op p).symm,
        fun V f ↦ φ.property (Over.mk f.unop)⟩
      invFun c := ⟨{ app V := ↾fun p ↦ c.val (op V.unop.left) V.unop.hom.op p
                     naturality V W f := by
                       ext p
                       refine Eq.trans ?_ (c.property.1 V.unop.hom.op f.unop.left.op p).symm
                       exact congrArg (c.val _ · _) (congrArg Quiver.Hom.op (Over.w f.unop).symm) },
        fun V ↦ c.property.2 V.hom.op⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The coordinate functions form a sheaf, as the equivariant morphisms do. -/
private lemma isSheaf_coordPresheaf : Presheaf.IsSheaf J P.coordPresheaf := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{u}),
    ← Presheaf.isSheaf_of_iso_iff P.coordPresheafIso, isSheaf_iff_isSheaf_of_type]
  exact P.isSheaf_equivariantHom

/-- **The sheaf of modules of a torsor `P` under the sheaf of units** of `R`: the invertible sheaf
of `R`-modules whose frames are the sections of `P`. Its sections over `U` are the functions `c`
which assign a coordinate `c p` to every section `p` of `P` over an object over `U`, compatibly
with restriction and with `u * c (u • p) = c p` for every unit `u`, see
`existsUnique_coordEquiv_map_eq`. A section `p` of `P` over `U` identifies the sections over `U`
with `R(U)`, see `coordEquiv`. -/
def toSheafOfModules : SheafOfModules.{u} (ringCatSheaf R) where
  val :=
    letI (U : Cᵒᵖ) : Module ((ringCatSheaf R).obj.obj U) (P.coordPresheaf.obj U) :=
      inferInstanceAs (Module (R.obj.obj U) (P.coordSubmodule U))
    PresheafOfModules.ofPresheaf P.coordPresheaf fun U V f r c ↦ by
      refine coord_ext fun W g p ↦ ?_
      exact congrArg (· * c.val W (f ≫ g) p) (Functor.map_comp_apply R.obj f g r)
  isSheaf := P.isSheaf_coordPresheaf

variable {P}

/-- The sections over `U` of the module of `P` are the coordinate functions over `U`, by definition
of `toSheafOfModules`. This equivalence and `coordFun_map` are the only places where that definition
is unfolded. -/
private def coordFun : P.toSheafOfModules.val.obj U ≃ₗ[R.obj.obj U] P.coordSubmodule U :=
  LinearEquiv.refl _ _

/-- The coordinate functions of a restriction are obtained by restriction of the domain. -/
private lemma coordFun_map (h : U ⟶ V) (m : P.toSheafOfModules.val.obj U) (f : V ⟶ W)
    (p : P.sheaf.obj.obj W) :
    (coordFun (P.toSheafOfModules.val.map h m)).val W f p = (coordFun m).val W (h ≫ f) p :=
  rfl

/-- The unit `p / q`, for two sections `p` and `q` of `P`, as an element of `R(U)`. -/
private def ratio (p q : P.sheaf.obj.obj U) : R.obj.obj U :=
  ((unitsGrpSheafObjEquiv R U).symm (P.sdiv p q) : (R.obj.obj U)ˣ)

private lemma ratio_self (p : P.sheaf.obj.obj U) : ratio p p = 1 := by
  rw [ratio, P.sdiv_self, map_one, Units.val_one]

private lemma ratio_mul_coord (c : P.coordSubmodule U) (f : U ⟶ V) (p q : P.sheaf.obj.obj V) :
    ratio p q * c.val V f p = c.val V f q := by
  have h := c.property.2 f (P.sdiv p q) q
  rwa [P.sdiv_smul] at h

private lemma mul_ratio_smul (g : (unitsGrpSheaf R).obj.obj U) (p q : P.sheaf.obj.obj U) :
    (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) * ratio p (g • q) =
      ratio p q := by
  rw [ratio, ratio, P.sdiv_smul_eq_sdiv_div, map_div, ← Units.val_mul, mul_div_cancel]

private lemma map_ratio (f : U ⟶ V) (p q : P.sheaf.obj.obj U) :
    R.obj.map f (ratio p q) = ratio (P.sheaf.obj.map f p) (P.sheaf.obj.map f q) := by
  rw [ratio, ratio, ← P.map_sdiv, unitsGrpSheafObjEquiv_symm_map, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- The coordinate function of `r • p`: its value at `q` is `r * (p / q)`. -/
private def ofCoord (p : P.sheaf.obj.obj U) (r : R.obj.obj U) : P.coordSubmodule U :=
  ⟨fun V f q ↦ R.obj.map f r * ratio (P.sheaf.obj.map f p) q,
    fun V W f g q ↦ by
      dsimp only
      rw [Functor.map_comp_apply, Functor.map_comp_apply, ← map_ratio]
      exact map_mul (R.obj.map g).hom _ _,
    fun V f g q ↦ by rw [mul_left_comm, mul_ratio_smul]⟩

/-- A section `p` of the torsor `P` over `U` identifies the sections over `U` of the module of `P`
with `R(U)`: a section is sent to its coordinate with respect to `p`. -/
def coordEquiv (p : P.sheaf.obj.obj U) :
    P.toSheafOfModules.val.obj U ≃ₗ[R.obj.obj U] R.obj.obj U :=
  coordFun.trans
    { toFun c := c.val U (𝟙 U) p
      map_add' _ _ := rfl
      map_smul' r c := by
        rw [Submodule.coe_smul, coordFamily_smul_apply, Functor.map_id_apply, smul_eq_mul,
          RingHom.id_apply]
      invFun := ofCoord p
      left_inv c := coord_ext fun V f q ↦ by
        have h := c.property.1 (𝟙 U) f p
        rw [Category.id_comp] at h
        exact (congrArg (· * _) h).trans ((mul_comm _ _).trans (ratio_mul_coord c f _ q))
      right_inv r := by
        refine (congrArg (_ * ·) ?_).trans ((mul_one _).trans (Functor.map_id_apply R.obj U r))
        rw [Functor.map_id_apply, ratio_self] }

private lemma coordEquiv_eq (p : P.sheaf.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    coordEquiv p m = (coordFun m).val U (𝟙 U) p :=
  rfl

/-- The value at `f : U ⟶ V` and `p` of the coordinate function of `m` is the coordinate of the
restriction of `m` with respect to `p`. -/
private lemma coordEquiv_map_eq (f : U ⟶ V) (p : P.sheaf.obj.obj V)
    (m : P.toSheafOfModules.val.obj U) :
    coordEquiv p (P.toSheafOfModules.val.map f m) = (coordFun m).val V f p := by
  refine (coordFun_map f m (𝟙 V) p).trans ?_
  rw [Category.comp_id]

-- `dsimp%` here and in `map_frame` writes the ring maps inside the type of `val.map f` as `simp`
-- does, so that the left-hand side is in simp normal form.
/-- Coordinates commute with restriction. -/
@[simp]
lemma coordEquiv_map (f : U ⟶ V) (p : P.sheaf.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      Functor.comp_map, CommRingCat.forgetToRingCat_map_hom]
      (coordEquiv (P.sheaf.obj.map f p) (P.toSheafOfModules.val.map f m)) =
        R.obj.map f (coordEquiv p m) := by
  rw [coordEquiv_eq p m, (coordFun m).property.1, Category.id_comp]
  exact coordEquiv_map_eq f _ m

/-- The coordinate with respect to `g • p` is the coordinate with respect to `p` divided by `g`. -/
lemma mul_coordEquiv_smul (g : (unitsGrpSheaf R).obj.obj U) (p : P.sheaf.obj.obj U)
    (m : P.toSheafOfModules.val.obj U) :
    (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) *
      coordEquiv (g • p) m = coordEquiv p m := by
  rw [coordEquiv_eq, coordEquiv_eq, (coordFun m).property.2]

/-- The coordinate with respect to `g • p` is `g⁻¹` times the coordinate with respect to `p`. -/
@[simp]
lemma coordEquiv_smul (g : (unitsGrpSheaf R).obj.obj U) (p : P.sheaf.obj.obj U)
    (m : P.toSheafOfModules.val.obj U) :
    coordEquiv (g • p) m =
      (((unitsGrpSheafObjEquiv R U).symm g)⁻¹ : (R.obj.obj U)ˣ) * coordEquiv p m := by
  rw [← mul_coordEquiv_smul g p m, Units.inv_mul_cancel_left]

/-- **Sections of the module of a torsor from coordinates.** Let `c f p ∈ R(V)` be given for every
`f : U ⟶ V` and every section `p` of `P` over `V`. If `c` commutes with restriction and satisfies
`g * c f (g • p) = c f p` for every unit `g`, then there is a unique section over `U` whose
restriction along `f` has coordinate `c f p` with respect to `p`. This holds also if `P` has no
section over `U`. -/
theorem existsUnique_coordEquiv_map_eq
    (c : ∀ ⦃V : Cᵒᵖ⦄, (U ⟶ V) → P.sheaf.obj.obj V → R.obj.obj V)
    (hmap : ∀ ⦃V W : Cᵒᵖ⦄ (f : U ⟶ V) (g : V ⟶ W) (p : P.sheaf.obj.obj V),
      R.obj.map g (c f p) = c (f ≫ g) (P.sheaf.obj.map g p))
    (hsmul : ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (g : (unitsGrpSheaf R).obj.obj V) (p : P.sheaf.obj.obj V),
      (((unitsGrpSheafObjEquiv R V).symm g : (R.obj.obj V)ˣ) : R.obj.obj V) * c f (g • p) =
        c f p) :
    ∃! m : P.toSheafOfModules.val.obj U, ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (p : P.sheaf.obj.obj V),
      coordEquiv p (P.toSheafOfModules.val.map f m) = c f p := by
  refine ⟨coordFun.symm ⟨c, hmap, hsmul⟩, fun V f p ↦ ?_, fun m hm ↦ ?_⟩
  · refine (coordEquiv_map_eq f p _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
  · refine (LinearEquiv.eq_symm_apply _).2 (coord_ext fun V f p ↦ ?_)
    exact (coordEquiv_map_eq f p m).symm.trans (hm f p)

/-- The section of the module of `P` given by a section `p` of `P`: the section with coordinate `1`
with respect to `p`. It is a frame, by `isFrame_frame`. -/
def frame (p : P.sheaf.obj.obj U) : P.toSheafOfModules.val.obj U :=
  (coordEquiv p).symm 1

/-- The coordinate of `frame p` with respect to `p` is `1`. -/
@[simp]
lemma coordEquiv_frame (p : P.sheaf.obj.obj U) : coordEquiv p (frame p) = 1 :=
  (coordEquiv p).apply_symm_apply 1

/-- A section is its coordinate with respect to `p` times `frame p`. -/
@[simp]
lemma coordEquiv_smul_frame (p : P.sheaf.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    coordEquiv p m • frame p = m :=
  (coordEquiv p).injective <| by
    rw [LinearEquiv.map_smul, coordEquiv_frame, smul_eq_mul, mul_one]

/-- The section with coordinate `r` with respect to `p` is `r • frame p`. -/
@[simp]
lemma coordEquiv_symm_apply (p : P.sheaf.obj.obj U) (r : R.obj.obj U) :
    (coordEquiv p).symm r = r • frame p := by
  rw [← coordEquiv_smul_frame p ((coordEquiv p).symm r), LinearEquiv.apply_symm_apply]

/-- The restriction of `frame p` is the frame of the restriction of `p`. -/
@[simp]
lemma map_frame (f : U ⟶ V) (p : P.sheaf.obj.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      Functor.comp_map, CommRingCat.forgetToRingCat_map_hom]
      (P.toSheafOfModules.val.map f (frame p)) = frame (P.sheaf.obj.map f p) :=
  (coordEquiv (P.sheaf.obj.map f p)).injective <| by
    rw [coordEquiv_map, coordEquiv_frame, coordEquiv_frame]
    exact map_one (R.obj.map f).hom

/-- The map `p ↦ frame p` is equivariant for the action of units. -/
@[simp]
lemma frame_smul (g : (unitsGrpSheaf R).obj.obj U) (p : P.sheaf.obj.obj U) :
    frame (g • p) = (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) •
      frame p := by
  refine (coordEquiv (g • p)).injective ?_
  rw [LinearEquiv.map_smul, coordEquiv_frame, smul_eq_mul, mul_coordEquiv_smul, coordEquiv_frame]

/-- The section `frame p` is a frame of the module of `P`. -/
lemma isFrame_frame (p : P.sheaf.obj.obj U) :
    SheafOfModules.IsFrame.{u, u, u} (R := ringCatSheaf R) (M := P.toSheafOfModules) (frame p) := by
  have h {V : Cᵒᵖ} (q : P.sheaf.obj.obj V) :
      Function.Bijective fun r : R.obj.obj V ↦ r • frame q := by
    refine ⟨fun r s hrs ↦ ?_, fun m ↦ ⟨_, coordEquiv_smul_frame q m⟩⟩
    have h' := congrArg (coordEquiv q) hrs
    simpa only [LinearEquiv.map_smul, coordEquiv_frame, smul_eq_mul, mul_one] using h'
  refine SheafOfModules.isFrame_iff.{u, u, u}.2 fun V f ↦ ?_
  rw [map_frame]
  exact h _

variable (P) in
/-- The sheaf of modules of a torsor under units is invertible. -/
instance isInvertible_toSheafOfModules : IsInvertible.{u, u, u} P.toSheafOfModules :=
  SheafOfModules.isInvertible_iff_exists_isFrame.{u, u, u}.2
    ⟨_, _, P.coversTop, fun i ↦ ⟨_, isFrame_frame i.property.some⟩⟩

variable (P) in
/-- A torsor `P` under units is isomorphic to the torsor of frames of its module, by `p ↦ frame p`.
This is the morphism; as every morphism of torsors, it is an isomorphism. -/
def toFrameTorsor : P ⟶ SheafOfModules.frameTorsor.{u, u, u} P.toSheafOfModules :=
  SheafOfModules.frameTorsorLift.{u, u, u} (fun _ ↦ frame) (fun _ ↦ isFrame_frame)
    (fun _ _ ↦ map_frame) fun _ ↦ frame_smul

/-- The morphism `P.toFrameTorsor` sends `p` to `frame p`. -/
@[simp]
lemma toFrameTorsor_hom_app (p : P.sheaf.obj.obj U) :
    P.toFrameTorsor.hom.hom.app U p =
      (SheafOfModules.frameSheafObjEquiv.{u, u, u} U).symm ⟨frame p, isFrame_frame p⟩ :=
  SheafOfModules.frameTorsorLift_hom_app.{u, u, u} _ _ _ _ p

end CategoryTheory.Sheaf.Torsor
