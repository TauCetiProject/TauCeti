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
import TauCeti.Algebra.Module.Equiv.SpanSingleton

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
They form a sheaf, because `R` is one. The contracted product with a sheaf of modules in
`CategoryTheory.Sheaf.Torsor.linearContractedProduct` is over a constant ring, so it does not give
the action of `R`.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.toSheafOfModules`: the sheaf of modules of an `Rˣ`-torsor `P`.
* `CategoryTheory.Sheaf.Torsor.coordEquiv`: a section `p` of `P` over `U` identifies the sections of
  the module over `U` with `R(U)`.
* `CategoryTheory.Sheaf.Torsor.existsUnique_coordEquiv_map_eq`: a section of the module is given by
  its coordinates with respect to the sections of `P`.
* `CategoryTheory.Sheaf.Torsor.frame`: the frame of the module given by a section of `P`.
* `CategoryTheory.Sheaf.Torsor.coordEquiv_frame`: the transition functions of the module, given by
  the units by which the sections of `P` differ.
* `CategoryTheory.Sheaf.Torsor.toFrameTorsor`: the comparison of `P` with the torsor of frames of
  its module.
* `CategoryTheory.Sheaf.Torsor.isFrame_iff_exists_frame_eq`: the frames of the module of `P` are the
  sections `frame p`.
* `CategoryTheory.Sheaf.Torsor.toSheafOfModulesDesc`: the universal property, by which an
  equivariant family of sections of `M` defines a morphism from the module of `P` to `M`.
* `CategoryTheory.Sheaf.Torsor.toSheafOfModulesIso`: a morphism from `P` to the torsor of frames of
  an invertible module `M` defines an isomorphism from the module of `P` to `M`.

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
  have hψ : ψ ∈ P.equivariantHom.obj (op Y) := by
    rwa [Sieve.pullback_apply, Subfunctor.sieveOfSection_apply] at hk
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
        rw [hc, P.map_smul, val_unitsGrpSheafObjEquiv_symm_map]
    -- the condition on `ψ` in the definition of `equivariantHom`, at the identity of `Y`
    _ = c (P.sheaf.obj.map k.op p) := hψ (Over.mk (𝟙 Y)) _ _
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
      -- both composites only repackage the same family of maps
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
      -- by definition, a restriction is evaluated at `g` by evaluation at `f ≫ g`, and a scalar
      -- acts on a value by multiplication, as in `coordFamily_smul_apply`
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
  rw [ratio, ratio, ← P.map_sdiv, val_unitsGrpSheafObjEquiv_symm_map]

/-- The coordinate function of `r • p`: its value at `q` is `r * (p / q)`. -/
private def ofCoord (p : P.sheaf.obj.obj U) (r : R.obj.obj U) : P.coordSubmodule U :=
  ⟨fun V f q ↦ R.obj.map f r * ratio (P.sheaf.obj.map f p) q,
    fun V W f g q ↦ by
      dsimp only
      rw [Functor.map_comp_apply, Functor.map_comp_apply, ← map_ratio]
      exact map_mul (R.obj.map g).hom _ _,
    fun V f g q ↦ by rw [mul_left_comm, mul_ratio_smul]⟩

private lemma ofCoord_val_apply (p : P.sheaf.obj.obj U) (r : R.obj.obj U) (f : U ⟶ V)
    (q : P.sheaf.obj.obj V) :
    (ofCoord p r).val V f q = R.obj.map f r * ratio (P.sheaf.obj.map f p) q :=
  rfl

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
        rw [ofCoord_val_apply, h, mul_comm, ratio_mul_coord]
      right_inv r := by
        dsimp only
        rw [ofCoord_val_apply, Functor.map_id_apply, Functor.map_id_apply, ratio_self, mul_one] }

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

-- `dsimp%` here and below writes the rings and ring maps inside the types of `val.map f` and
-- `val.app U` as `simp` does, so that the left-hand side is in simp normal form.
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

/-- Coordinates with respect to two sections `p` and `q` of `P` differ by the unit `g` with
`p = g • q`. -/
@[simp]
lemma sdiv_mul_coordEquiv (p q : P.sheaf.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    (((unitsGrpSheafObjEquiv R U).symm (P.sdiv p q) : (R.obj.obj U)ˣ) : R.obj.obj U) *
      coordEquiv p m = coordEquiv q m := by
  rw [coordEquiv_eq, coordEquiv_eq, ← ratio, ratio_mul_coord]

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
lemma coordEquiv_frame_self (p : P.sheaf.obj.obj U) : coordEquiv p (frame p) = 1 :=
  (coordEquiv p).apply_symm_apply 1

/-- **The transition functions of the module of a torsor**: the coordinate of `frame q` with respect
to `p` is the unit `g` with `q = g • p`. -/
@[simp]
lemma coordEquiv_frame (p q : P.sheaf.obj.obj U) :
    coordEquiv p (frame q) =
      (((unitsGrpSheafObjEquiv R U).symm (P.sdiv q p) : (R.obj.obj U)ˣ) : R.obj.obj U) := by
  rw [← sdiv_mul_coordEquiv q p, coordEquiv_frame_self, mul_one]

/-- A section is its coordinate with respect to `p` times `frame p`. -/
@[simp]
lemma coordEquiv_smul_frame (p : P.sheaf.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    coordEquiv p m • frame p = m :=
  (coordEquiv p).injective <| by
    rw [LinearEquiv.map_smul, coordEquiv_frame_self, smul_eq_mul, mul_one]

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
    rw [coordEquiv_map, coordEquiv_frame_self, coordEquiv_frame_self]
    exact map_one (R.obj.map f).hom

/-- The map `p ↦ frame p` is equivariant for the action of units. -/
@[simp]
lemma frame_smul (g : (unitsGrpSheaf R).obj.obj U) (p : P.sheaf.obj.obj U) :
    frame (g • p) = (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) •
      frame p := by
  refine (coordEquiv (g • p)).injective ?_
  rw [LinearEquiv.map_smul, coordEquiv_frame_self, smul_eq_mul, mul_coordEquiv_smul,
    coordEquiv_frame_self]

/-- The section `frame p` is a frame of the module of `P`. -/
lemma isFrame_frame (p : P.sheaf.obj.obj U) :
    SheafOfModules.IsFrame.{u, u, u} (R := ringCatSheaf R) (M := P.toSheafOfModules) (frame p) := by
  have h {V : Cᵒᵖ} (q : P.sheaf.obj.obj V) :
      Function.Bijective fun r : R.obj.obj V ↦ r • frame q :=
    (coordEquiv q).bijective_smul_of_isUnit_apply (coordEquiv_frame_self q ▸ isUnit_one)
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

/-- As an isomorphism of sheaves, `P.toFrameTorsor` is bijective on sections. -/
private lemma bijective_toFrameTorsor_app (U : Cᵒᵖ) :
    Function.Bijective (P.toFrameTorsor.hom.hom.app U) :=
  (isIso_iff_bijective _).1 inferInstance

/-- A section `p` of `P` is determined by the frame `frame p`. -/
lemma frame_injective : Function.Injective (frame (P := P) (U := U)) := fun p q h ↦ by
  refine (bijective_toFrameTorsor_app U).1 ?_
  simp only [toFrameTorsor_hom_app, h]

/-- **The frames of the module of a torsor `P` are the sections of `P`**: a section of the module is
a frame exactly when it is `frame p` for a section `p` of `P`, which is unique by
`frame_injective`. -/
lemma isFrame_iff_exists_frame_eq {m : P.toSheafOfModules.val.obj U} :
    SheafOfModules.IsFrame.{u, u, u} (R := ringCatSheaf R) (M := P.toSheafOfModules) m ↔
      ∃ p : P.sheaf.obj.obj U, frame p = m := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ isFrame_frame p⟩
  obtain ⟨p, hp⟩ := (bijective_toFrameTorsor_app U).2
    ((SheafOfModules.frameSheafObjEquiv.{u, u, u} U).symm ⟨m, h⟩)
  rw [toFrameTorsor_hom_app] at hp
  exact ⟨p, congrArg Subtype.val
    ((SheafOfModules.frameSheafObjEquiv.{u, u, u} U).symm.injective hp)⟩

section Desc

variable {M : SheafOfModules.{u} (ringCatSheaf R)}

/-- A morphism from the module of `P` sends `m = r • frame p` to `r` times its value at
`frame p`. -/
private lemma val_app_eq_coordEquiv_smul (φ : P.toSheafOfModules ⟶ M) (p : P.sheaf.obj.obj U)
    (m : P.toSheafOfModules.val.obj U) :
    φ.val.app U m = coordEquiv p m • φ.val.app U (frame p) :=
  (congrArg (φ.val.app U) (coordEquiv_smul_frame p m).symm).trans
    (SheafOfModules.val_app_smul φ _ _)

/-- The sheaf of sets underlying a sheaf of modules. By definition, its restriction maps are those
of the sheaf of modules. -/
private abbrev setSheaf (M : SheafOfModules.{u} (ringCatSheaf R)) : Sheaf J (Type u) :=
  (sheafCompose J (forget AddCommGrpCat.{u})).obj ((SheafOfModules.toSheaf _).obj M)

variable (P) in
/-- Sections of a sheaf of modules are equal if their restrictions to the objects over which `P` has
a section are. -/
private lemma eq_of_forall_val_map_eq {y z : M.val.obj U}
    (h : ∀ (V : Cᵒᵖ) (f : U ⟶ V), P.sheaf.obj.obj V → M.val.map f y = M.val.map f z) : y = z :=
  -- the restriction maps of `setSheaf M` are those of `M`, by definition
  P.eq_of_forall_map_eq (F := setSheaf M) h

/-- Two morphisms from the module of `P` are equal if they agree on the frames `frame p`. -/
@[ext]
lemma toSheafOfModules_hom_ext {φ ψ : P.toSheafOfModules ⟶ M}
    (h : ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U),
      φ.val.app U (frame p) = ψ.val.app U (frame p)) : φ = ψ := by
  refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun m ↦ eq_of_forall_val_map_eq P fun V f p ↦ ?_
  refine (PresheafOfModules.naturality_apply φ.val f m).symm.trans
    (Eq.trans ?_ (PresheafOfModules.naturality_apply ψ.val f m))
  exact (val_app_eq_coordEquiv_smul φ p _).trans
    ((congrArg (_ • ·) (h V p)).trans (val_app_eq_coordEquiv_smul ψ p _).symm)

variable (s : ∀ U, P.sheaf.obj.obj U → M.val.obj U)
  (hmap : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (p : P.sheaf.obj.obj U),
    M.val.map f (s U p) = s V (P.sheaf.obj.map f p))
  (hsmul : ∀ (U : Cᵒᵖ) (g : (unitsGrpSheaf R).obj.obj U) (p : P.sheaf.obj.obj U),
    s U (g • p) = (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) • s U p)

open MonoidalCategory in
/-- The map `(p, m) ↦ r • s p`, where `r` is the coordinate of `m` with respect to `p`. -/
private def descPairing : P.sheaf ⊗ setSheaf P.toSheafOfModules ⟶ setSheaf M :=
  ObjectProperty.homMk
    { app U := ↾fun x : P.sheaf.obj.obj U × P.toSheafOfModules.val.obj U ↦
        (coordEquiv x.1 x.2 • s U x.1 : M.val.obj U)
      naturality U V f := by
        ext x
        -- the sections of a product of sheaves of sets are pairs, restricted componentwise, and the
        -- restriction maps of `setSheaf` are those of the sheaves of modules, by definition
        refine Eq.trans ?_ (PresheafOfModules.map_smul M.val f (coordEquiv x.1 x.2) (s U x.1)).symm
        exact congrArg₂ (fun (a : R.obj.obj V) (b : M.val.obj V) ↦ a • b)
          (coordEquiv_map f x.1 x.2) (hmap f x.1).symm }

private lemma descPairing_hom_app (p : P.sheaf.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    (descPairing s hmap).hom.app U (p, m) = (coordEquiv p m • s U p : M.val.obj U) :=
  -- by definition, a section of a product of sheaves of sets is a pair, and `descPairing` is given
  -- by this formula on sections
  rfl

include hsmul in
private lemma descPairing_smul (U : Cᵒᵖ) (g : (unitsGrpSheaf R).obj.obj U) (p : P.sheaf.obj.obj U)
    (m : P.toSheafOfModules.val.obj U) :
    (descPairing s hmap).hom.app U (g • p, m) = (descPairing s hmap).hom.app U (p, m) := by
  rw [descPairing_hom_app, descPairing_hom_app, hsmul, smul_smul, mul_comm, mul_coordEquiv_smul]

/-- The map on sections underlying `toSheafOfModulesDesc`: the value at `m` is glued from the
sections `r • s p`, where `p` is a local section of `P` and `r` the coordinate of `m` with respect
to `p`. -/
private def descApp (U : Cᵒᵖ) (m : P.toSheafOfModules.val.obj U) : M.val.obj U :=
  (P.descOfSMulInvariant (descPairing s hmap) (descPairing_smul s hmap hsmul)).hom.app U m

private lemma descApp_eq (p : P.sheaf.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    descApp s hmap hsmul U m = coordEquiv p m • s U p :=
  (P.descOfSMulInvariant_hom_app (descPairing s hmap) (descPairing_smul s hmap hsmul) p m).trans
    (descPairing_hom_app s hmap p m)

private lemma map_descApp (f : U ⟶ V) (m : P.toSheafOfModules.val.obj U) :
    M.val.map f (descApp s hmap hsmul U m) =
      descApp s hmap hsmul V (P.toSheafOfModules.val.map f m) :=
  -- the restriction maps of `setSheaf` are those of the sheaves of modules, by definition
  (NatTrans.naturality_apply (P.descOfSMulInvariant (descPairing s hmap)
    (descPairing_smul s hmap hsmul)).hom f m).symm

/-- The value of a restriction of `descApp` where `P` has a section. -/
private lemma map_descApp_eq (f : U ⟶ V) (p : P.sheaf.obj.obj V)
    (m : P.toSheafOfModules.val.obj U) :
    M.val.map f (descApp s hmap hsmul U m) =
      (coordEquiv p (P.toSheafOfModules.val.map f m) • s V p : M.val.obj V) :=
  (map_descApp s hmap hsmul f m).trans (descApp_eq s hmap hsmul p _)

private lemma descApp_add (m n : P.toSheafOfModules.val.obj U) :
    descApp s hmap hsmul U (m + n) = descApp s hmap hsmul U m + descApp s hmap hsmul U n := by
  refine eq_of_forall_val_map_eq P fun V f p ↦ ?_
  have h : coordEquiv p (P.toSheafOfModules.val.map f (m + n)) =
      coordEquiv p (P.toSheafOfModules.val.map f m) +
        coordEquiv p (P.toSheafOfModules.val.map f n) :=
    (congrArg (coordEquiv p) (map_add (P.toSheafOfModules.val.map f).hom m n)).trans
      (map_add (coordEquiv p) _ _)
  refine (map_descApp_eq s hmap hsmul f p _).trans (Eq.trans ?_
    (map_add (M.val.map f).hom _ _).symm)
  rw [h, add_smul]
  exact congrArg₂ (· + ·) (map_descApp_eq s hmap hsmul f p m).symm
    (map_descApp_eq s hmap hsmul f p n).symm

private lemma descApp_smul (r : R.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    descApp s hmap hsmul U (r • m) = r • descApp s hmap hsmul U m := by
  refine eq_of_forall_val_map_eq P fun V f p ↦ ?_
  have h : coordEquiv p (P.toSheafOfModules.val.map f (r • m)) =
      R.obj.map f r * coordEquiv p (P.toSheafOfModules.val.map f m) :=
    (congrArg (coordEquiv p) (PresheafOfModules.map_smul P.toSheafOfModules.val f r m)).trans
      ((coordEquiv p).map_smul _ _)
  refine (map_descApp_eq s hmap hsmul f p _).trans (Eq.trans ?_
    (PresheafOfModules.map_smul M.val f r _).symm)
  rw [h, mul_smul]
  exact congrArg (R.obj.map f r • ·) (map_descApp_eq s hmap hsmul f p m).symm

/-- **The universal property of the module of a torsor.** A family of sections `s p` of a sheaf of
modules `M`, for the sections `p` of `P`, which commutes with restriction and with the action of
units defines a morphism from the module of `P` to `M`. It sends `frame p` to `s p`
(`toSheafOfModulesDesc_val_app_frame`) and is the only one which does
(`toSheafOfModules_hom_ext`). -/
def toSheafOfModulesDesc : P.toSheafOfModules ⟶ M where
  val :=
    { app U := ModuleCat.ofHom (X := P.toSheafOfModules.val.obj U)
        { toFun := descApp s hmap hsmul U
          map_add' := descApp_add s hmap hsmul
          map_smul' := descApp_smul s hmap hsmul }
      naturality f := by
        ext m
        exact (map_descApp s hmap hsmul f m).symm }

/-- The morphism defined by `s` sends the multiple `r • frame p` to `r • s p`. -/
private lemma toSheafOfModulesDesc_val_app (p : P.sheaf.obj.obj U)
    (m : P.toSheafOfModules.val.obj U) :
    (toSheafOfModulesDesc s hmap hsmul).val.app U m = coordEquiv p m • s U p :=
  -- the map on sections of `toSheafOfModulesDesc` is `descApp`, by definition
  descApp_eq s hmap hsmul p m

/-- The morphism defined by the family `s` sends `frame p` to `s p`. -/
@[simp]
lemma toSheafOfModulesDesc_val_app_frame (p : P.sheaf.obj.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
      ((toSheafOfModulesDesc s hmap hsmul).val.app U (frame p)) = s U p := by
  refine (toSheafOfModulesDesc_val_app s hmap hsmul p _).trans ?_
  rw [coordEquiv_frame_self, one_smul]

/-- The morphism defined by a family `s` of frames is an isomorphism. -/
lemma isIso_toSheafOfModulesDesc
    (hs : ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U),
      SheafOfModules.IsFrame.{u, u, u} (R := ringCatSheaf R) (M := M) (s U p)) :
    IsIso (toSheafOfModulesDesc s hmap hsmul) := by
  have : IsIso ((SheafOfModules.toSheaf _ ⋙ sheafCompose J (forget AddCommGrpCat.{u})).map
      (toSheafOfModulesDesc s hmap hsmul)) :=
    P.isIso_of_bijective_app _ fun U ⟨p⟩ ↦ by
      -- over `U`, the morphism is `m ↦ coordEquiv p m • s p`
      refine (congrArg Function.Bijective (funext fun m ↦ ?_)).mpr
        ((hs (op U) p).bijective.comp (coordEquiv p).bijective)
      exact toSheafOfModulesDesc_val_app s hmap hsmul p m
  exact isIso_of_reflects_iso _
    (SheafOfModules.toSheaf _ ⋙ sheafCompose J (forget AddCommGrpCat.{u}))

variable [IsInvertible.{u, u, u} M] (φ : P ⟶ SheafOfModules.frameTorsor.{u, u, u} M)

/-- The morphism defined by the frames `φ p` of `M`. -/
private def descFrames : P.toSheafOfModules ⟶ M :=
  toSheafOfModulesDesc
    (fun U p ↦ (SheafOfModules.frameSheafObjEquiv.{u, u, u} U (φ.hom.hom.app U p)).val)
    (fun U V f p ↦ (SheafOfModules.frameSheafObjEquiv_map.{u, u, u} f _).symm.trans
      (congrArg (fun x ↦ (SheafOfModules.frameSheafObjEquiv.{u, u, u} V x).val)
        (NatTrans.naturality_apply φ.hom.hom f p).symm))
    fun U g p ↦ by rw [φ.map_smul, SheafOfModules.frameSheafObjEquiv_smul.{u, u, u}]

private instance : IsIso (descFrames φ) :=
  isIso_toSheafOfModulesDesc _ _ _ fun U p ↦
    (SheafOfModules.frameSheafObjEquiv.{u, u, u} U (φ.hom.hom.app U p)).property

/-- **The module of the torsor of frames of `M` is `M`.** A morphism `φ` from `P` to the torsor of
frames of an invertible module `M` defines an isomorphism from the module of `P` to `M`, which sends
`frame p` to the frame `φ p`. For `φ` the identity of the torsor of frames, this recovers `M` from
its torsor of frames. For `φ` the composition of a morphism `P ⟶ Q` with `Q.toFrameTorsor`, it is
the isomorphism between the modules of `P` and `Q`. -/
def toSheafOfModulesIso : P.toSheafOfModules ≅ M :=
  asIso (descFrames φ)

/-- The isomorphism defined by `φ` sends `frame p` to the frame `φ p`. -/
@[simp]
lemma toSheafOfModulesIso_hom_val_app_frame (p : P.sheaf.obj.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
      ((toSheafOfModulesIso φ).hom.val.app U (frame p)) =
      (SheafOfModules.frameSheafObjEquiv.{u, u, u} U (φ.hom.hom.app U p)).val := by
  rw [toSheafOfModulesIso, asIso_hom]
  exact toSheafOfModulesDesc_val_app_frame _ _ _ p

/-- The inverse of the isomorphism defined by `φ` sends the frame `φ p` to `frame p`. -/
@[simp]
lemma toSheafOfModulesIso_inv_val_app_frameSheafObjEquiv (p : P.sheaf.obj.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
      ((toSheafOfModulesIso φ).inv.val.app U
        (SheafOfModules.frameSheafObjEquiv.{u, u, u} U (φ.hom.hom.app U p)).val) = frame p := by
  rw [← toSheafOfModulesIso_hom_val_app_frame]
  -- on sections, a composition and the identity of sheaves of modules are those of maps, by
  -- definition
  exact congrArg (fun χ : P.toSheafOfModules ⟶ P.toSheafOfModules ↦ χ.val.app U (frame p))
    (toSheafOfModulesIso φ).hom_inv_id

end Desc

end CategoryTheory.Sheaf.Torsor
