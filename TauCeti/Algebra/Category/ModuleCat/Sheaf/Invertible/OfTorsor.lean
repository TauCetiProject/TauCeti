/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Frame.Torsor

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
`u * c (u • p) = c p` for units `u`. They form a sheaf, because `R` is one.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.toSheafOfModules`: the sheaf of modules of an `Rˣ`-torsor `P`.
* `CategoryTheory.Sheaf.Torsor.coordEquiv`: a section `p` of `P` over `U` identifies the sections of
  the module over `U` with `R(U)`.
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

variable (U) in
/-- The coordinate functions of `P` over `U`: families of maps `c f : P(V) → R(V)`, for `f : U ⟶ V`,
which commute with restriction and satisfy `u * c f (u • p) = c f p` for every unit `u`. Such a
family is the family of coordinates of a section `m` of the module attached to `P`, with
`m = c f p • p` over `V`. -/
private def coordAddSubgroup :
    AddSubgroup (∀ V : Cᵒᵖ, (U ⟶ V) → P.sheaf.obj.obj V → R.obj.obj V) where
  carrier := {c |
    (∀ ⦃V W : Cᵒᵖ⦄ (f : U ⟶ V) (g : V ⟶ W) (p : P.sheaf.obj.obj V),
      R.obj.map g (c V f p) = c W (f ≫ g) (P.sheaf.obj.map g p)) ∧
    ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (g : (unitsGrpSheaf R).obj.obj V) (p : P.sheaf.obj.obj V),
      (((unitsGrpSheafObjEquiv R V).symm g : (R.obj.obj V)ˣ) : R.obj.obj V) * c V f (g • p) =
        c V f p}
  zero_mem' := ⟨fun _ _ _ g _ ↦ map_zero (R.obj.map g).hom, fun _ _ _ _ ↦ mul_zero _⟩
  add_mem' hc hd := ⟨fun _ _ f g p ↦ by simp [hc.1 f g p, hd.1 f g p],
    fun _ f g p ↦ by simp [mul_add, hc.2 f g p, hd.2 f g p]⟩
  neg_mem' hc := ⟨fun _ _ f g p ↦ by simp [hc.1 f g p],
    fun _ f g p ↦ by simp [mul_neg, hc.2 f g p]⟩

variable {P} in
private lemma coord_ext {c d : P.coordAddSubgroup U} (h : ∀ V f p, c.val V f p = d.val V f p) :
    c = d :=
  Subtype.ext <| funext fun V ↦ funext fun f ↦ funext fun p ↦ h V f p

/-- The module structure over `R(U)` on the coordinate functions over `U`: a scalar acts on the
values over `V` through its restriction to `V`. -/
private instance : Module (R.obj.obj U) (P.coordAddSubgroup U) where
  smul r c := ⟨fun V f p ↦ R.obj.map f r * c.val V f p,
    fun V W f g p ↦ by simp [c.property.1 f g p],
    fun V f g p ↦ by rw [mul_left_comm, c.property.2 f g p]⟩
  one_smul c := coord_ext fun V f p ↦
    (congrArg (· * c.val V f p) (map_one (R.obj.map f).hom)).trans (one_mul _)
  mul_smul r s c := coord_ext fun V f p ↦
    (congrArg (· * c.val V f p) (map_mul (R.obj.map f).hom r s)).trans (mul_assoc _ _ _)
  smul_zero r := coord_ext fun _ _ _ ↦ mul_zero _
  smul_add r c d := coord_ext fun _ _ _ ↦ mul_add _ _ _
  add_smul r s c := coord_ext fun V f p ↦
    (congrArg (· * c.val V f p) (map_add (R.obj.map f).hom r s)).trans (add_mul _ _ _)
  zero_smul c := coord_ext fun V f p ↦
    (congrArg (· * c.val V f p) (map_zero (R.obj.map f).hom)).trans (zero_mul _)

/-- The coordinate functions form a presheaf of abelian groups, by restriction of the domain. -/
private def coordPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (P.coordAddSubgroup U)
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

/-- Two sections of `R` over `V` are equal if they agree on the pullback to `V` of a covering
sieve. -/
private lemma eq_of_map_eq {X : C} {S : Sieve X} (hS : S ∈ J X) (f : op X ⟶ V) {a b : R.obj.obj V}
    (h : ∀ ⦃Y : C⦄ (k : Y ⟶ V.unop), S (k ≫ f.unop) → R.obj.map k.op a = R.obj.map k.op b) :
    a = b :=
  (((isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose J (forget CommRingCat.{u})).obj R).property
    ).isSeparated _ (J.pullback_stable f.unop hS)).ext fun _ k hk ↦ h k hk

/-- Coordinate functions glue: over a covering sieve `S` of `X`, the value at `f : X ⟶ V` and `p` of
the glued function is the section of `R` over `V` which on each member of the pullback of `S` is the
value of the corresponding local coordinate function. -/
private lemma isSheaf_coordPresheaf : Presheaf.IsSheaf J P.coordPresheaf := by
  have hR := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (forget CommRingCat.{u})).obj R).property
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{u}),
    isSheaf_iff_isSheaf_of_type]
  intro X S hS (x : ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g → P.coordAddSubgroup (op Y)) hx
  -- the value of `x g` along `k` is the value of `x (k ≫ g)` along the identity
  have hval ⦃Y : C⦄ (g : Y ⟶ X) (hg : S g) ⦃V : Cᵒᵖ⦄ (k : op Y ⟶ V) (q : P.sheaf.obj.obj V)
      (g' : V.unop ⟶ X) (hg' : S g') (h : k.unop ≫ g = g') :
      (x g hg).val V k q = (x g' hg').val V (𝟙 V) q := by
    subst h
    have := congrArg (fun c : P.coordAddSubgroup V ↦ c.val V (𝟙 V) q)
      (hx.to_sieveCompatible g k.unop hg)
    exact (congrArg (fun l ↦ (x g hg).val V l q) (Category.comp_id k).symm).trans this.symm
  have glue ⦃V : Cᵒᵖ⦄ (f : op X ⟶ V) (p : P.sheaf.obj.obj V) : ∃ e : R.obj.obj V,
      ∀ ⦃Y : C⦄ (k : Y ⟶ V.unop) (hk : S (k ≫ f.unop)),
        R.obj.map k.op e = (x (k ≫ f.unop) hk).val (op Y) (𝟙 _) (P.sheaf.obj.map k.op p) := by
    obtain ⟨e, he, -⟩ := hR _ (J.pullback_stable f.unop hS)
      (fun Y k hk ↦ (x (k ≫ f.unop) hk).val (op Y) (𝟙 _) (P.sheaf.obj.map k.op p))
      ((Presieve.compatible_iff_sieveCompatible _).2 fun Y Z k l hk ↦ by
        refine Eq.trans ?_ ((x (k ≫ f.unop) hk).property.1 (𝟙 _) l.op _).symm
        rw [← Functor.map_comp_apply, ← op_comp]
        exact (hval _ hk _ _ _ _ (by simp)).symm)
    exact ⟨e, he⟩
  choose e he using glue
  refine ⟨(⟨e, fun V W f g p ↦ eq_of_map_eq hS (f ≫ g) fun Y k hk ↦ ?_,
    fun V f g p ↦ eq_of_map_eq hS f fun Y k hk ↦ ?_⟩ : P.coordAddSubgroup (op X)), fun Y g hg ↦ ?_,
    fun d hd ↦ ?_⟩
  · have hk' : S ((k ≫ g.unop) ≫ f.unop) := by simpa using hk
    have hx' : x ((k ≫ g.unop) ≫ f.unop) hk' = x (k ≫ (f ≫ g).unop) hk := by congr 1; simp
    have h := he f p (k ≫ g.unop) hk'
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, Quiver.Hom.op_unop, hx'] at h
    exact h.trans (he (f ≫ g) _ k hk).symm
  · refine (map_mul (R.obj.map k.op).hom _ _).trans ?_
    have h := he f (g • p) k hk
    rw [P.map_smul] at h
    refine (congrArg _ h).trans (Eq.trans ?_ (he f p k hk).symm)
    have h' := (x _ hk).property.2 (𝟙 _) ((unitsGrpSheaf R).obj.map k.op g)
      (P.sheaf.obj.map k.op p)
    rwa [unitsGrpSheafObjEquiv_symm_map] at h'
  · refine coord_ext fun V f p ↦ ?_
    have hg' : S (𝟙 V.unop ≫ (g.op ≫ f).unop) := by simpa using S.downward_closed hg f.unop
    have h := he (g.op ≫ f) p (𝟙 _) hg'
    rw [op_id, Functor.map_id_apply, Functor.map_id_apply] at h
    exact h.trans (hval g hg f p _ hg' (by simp)).symm
  · refine coord_ext fun V f p ↦ eq_of_map_eq hS f fun Y k hk ↦ ?_
    refine Eq.trans ?_ (he f p k hk).symm
    rw [← hd _ hk]
    refine (d.property.1 f k.op p).trans ?_
    exact congrArg (fun l ↦ d.val _ l _) (by simp)

/-- **The sheaf of modules of a torsor `P` under the sheaf of units** of `R`: the invertible sheaf
of `R`-modules whose frames are the sections of `P`. Its sections over `U` are the functions `c`
which assign a coordinate `c p` to every section `p` of `P` over an object over `U`, compatibly
with restriction and with `u * c (u • p) = c p` for every unit `u`. A section `p` of `P` over `U`
identifies the sections over `U` with `R(U)`, see `coordEquiv`. -/
def toSheafOfModules : SheafOfModules.{u} (ringCatSheaf R) where
  val :=
    letI (U : Cᵒᵖ) : Module ((ringCatSheaf R).obj.obj U) (P.coordPresheaf.obj U) :=
      inferInstanceAs (Module (R.obj.obj U) (P.coordAddSubgroup U))
    PresheafOfModules.ofPresheaf P.coordPresheaf fun U V f r c ↦ by
      refine coord_ext fun W g p ↦ ?_
      exact congrArg (· * c.val W (f ≫ g) p) (Functor.map_comp_apply R.obj f g r)
  isSheaf := P.isSheaf_coordPresheaf

variable {P}

/-- The unit `p / q`, for two sections `p` and `q` of `P`, as an element of `R(U)`. -/
private def ratio (p q : P.sheaf.obj.obj U) : R.obj.obj U :=
  ((unitsGrpSheafObjEquiv R U).symm (P.sdiv p q) : (R.obj.obj U)ˣ)

private lemma ratio_self (p : P.sheaf.obj.obj U) : ratio p p = 1 := by
  rw [ratio, P.sdiv_self, map_one, Units.val_one]

private lemma ratio_mul_coord (c : P.coordAddSubgroup U) (f : U ⟶ V) (p q : P.sheaf.obj.obj V) :
    ratio p q * c.val V f p = c.val V f q := by
  have h := c.property.2 f (P.sdiv p q) q
  rwa [P.sdiv_smul] at h

private lemma mul_ratio_smul (g : (unitsGrpSheaf R).obj.obj U) (p q : P.sheaf.obj.obj U) :
    (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) * ratio p (g • q) =
      ratio p q := by
  rw [ratio, ratio, P.sdiv_smul_eq_sdiv_div, map_div, ← Units.val_mul, mul_div_cancel]

private lemma map_ratio (f : U ⟶ V) (p q : P.sheaf.obj.obj U) :
    R.obj.map f (ratio p q) = ratio (P.sheaf.obj.map f p) (P.sheaf.obj.map f q) := by
  rw [ratio, ratio, ← P.map_sdiv, unitsGrpSheafObjEquiv_symm_map]
  rfl

/-- The coordinate function of `r • p`: its value at `q` is `r * (p / q)`. -/
private def ofCoord (p : P.sheaf.obj.obj U) (r : R.obj.obj U) : P.coordAddSubgroup U :=
  ⟨fun V f q ↦ R.obj.map f r * ratio (P.sheaf.obj.map f p) q,
    fun V W f g q ↦ by
      dsimp only
      rw [Functor.map_comp_apply, Functor.map_comp_apply, ← map_ratio]
      exact map_mul (R.obj.map g).hom _ _,
    fun V f g q ↦ by rw [mul_left_comm, mul_ratio_smul]⟩

/-- A section `p` of the torsor `P` over `U` identifies the sections over `U` of the module of `P`
with `R(U)`: a section is sent to its coordinate with respect to `p`. -/
def coordEquiv (p : P.sheaf.obj.obj U) :
    P.toSheafOfModules.val.obj U ≃ₗ[R.obj.obj U] R.obj.obj U where
  toFun c := (show P.coordAddSubgroup U from c).val U (𝟙 U) p
  map_add' _ _ := rfl
  map_smul' r c := congrArg (· * (show P.coordAddSubgroup U from c).val U (𝟙 U) p)
    (Functor.map_id_apply R.obj U r)
  invFun := ofCoord p
  left_inv c := coord_ext fun V f q ↦ by
    let c' : P.coordAddSubgroup U := c
    have h := c'.property.1 (𝟙 U) f p
    rw [Category.id_comp] at h
    exact (congrArg (· * _) h).trans ((mul_comm _ _).trans (ratio_mul_coord c' f _ q))
  right_inv r := by
    refine (congrArg (_ * ·) ?_).trans ((mul_one _).trans (Functor.map_id_apply R.obj U r))
    rw [Functor.map_id_apply, ratio_self]

/-- Coordinates commute with restriction. -/
lemma coordEquiv_map (f : U ⟶ V) (p : P.sheaf.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    coordEquiv (P.sheaf.obj.map f p) (P.toSheafOfModules.val.map f m) =
      R.obj.map f (coordEquiv p m) := by
  let c : P.coordAddSubgroup U := m
  refine Eq.trans ?_ (c.property.1 (𝟙 U) f p).symm
  exact congrArg (fun k ↦ c.val V k _) ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- The coordinate with respect to `g • p` is the coordinate with respect to `p` divided by `g`. -/
lemma coordEquiv_smul (g : (unitsGrpSheaf R).obj.obj U) (p : P.sheaf.obj.obj U)
    (m : P.toSheafOfModules.val.obj U) :
    (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) *
      coordEquiv (g • p) m = coordEquiv p m :=
  (show P.coordAddSubgroup U from m).property.2 (𝟙 U) g p

/-- The section of the module of `P` given by a section `p` of `P`: the section with coordinate `1`
with respect to `p`. It is a frame, by `isFrame_frame`. -/
def frame (p : P.sheaf.obj.obj U) : P.toSheafOfModules.val.obj U :=
  (coordEquiv p).symm 1

/-- The coordinate of `frame p` with respect to `p` is `1`. -/
@[simp]
lemma coordEquiv_frame (p : P.sheaf.obj.obj U) : coordEquiv p (frame p) = 1 :=
  (coordEquiv p).apply_symm_apply 1

/-- A section is its coordinate with respect to `p` times `frame p`. -/
lemma coordEquiv_smul_frame (p : P.sheaf.obj.obj U) (m : P.toSheafOfModules.val.obj U) :
    coordEquiv p m • frame p = m :=
  (coordEquiv p).injective <| by
    rw [LinearEquiv.map_smul, coordEquiv_frame, smul_eq_mul, mul_one]

/-- The restriction of `frame p` is the frame of the restriction of `p`. -/
lemma map_frame (f : U ⟶ V) (p : P.sheaf.obj.obj U) :
    P.toSheafOfModules.val.map f (frame p) = frame (P.sheaf.obj.map f p) :=
  (coordEquiv (P.sheaf.obj.map f p)).injective <| by
    rw [coordEquiv_map, coordEquiv_frame, coordEquiv_frame]
    exact map_one (R.obj.map f).hom

/-- The map `p ↦ frame p` is equivariant for the action of units. -/
lemma frame_smul (g : (unitsGrpSheaf R).obj.obj U) (p : P.sheaf.obj.obj U) :
    frame (g • p) = (((unitsGrpSheafObjEquiv R U).symm g : (R.obj.obj U)ˣ) : R.obj.obj U) •
      frame p := by
  refine (coordEquiv (g • p)).injective ?_
  rw [LinearEquiv.map_smul, coordEquiv_frame, smul_eq_mul, coordEquiv_smul, coordEquiv_frame]

/-- The section `frame p` is a frame of the module of `P`. -/
lemma isFrame_frame (p : P.sheaf.obj.obj U) :
    SheafOfModules.IsFrame.{u, u, u} (R := R) (M := P.toSheafOfModules) (frame p) := by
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
