/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Constructions

import Mathlib.Algebra.Group.MinimalAxioms
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The stabilizer of a groupoid object

Let `G = (X, R, s, t, e, i, c)` be a groupoid object in presheaves of sets. Its *stabilizer* is the
presheaf of arrows `r` with `s r = t r`, with the morphism to `X` which sends `r` to `s r = t r`. It
is the fibre product of `(t, s) : R ⟶ X × X` and the diagonal of `X` (Stacks, Definition 78.16.2
(0448)), and it is a group object of the category of presheaves over `X` under composition.

The product of `r` and `r'` is the composite of `r'` followed by `r`, that is `c r' r`, since the
composition of a groupoid object takes the arrow which is applied first as its first argument. With
this convention the stabilizer of an action groupoid multiplies as the group does.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.e_unique`, `TauCeti.CategoryTheory.GroupoidObject.i_i`: the
  identities are determined by the other data, and the inverse is an involution.
* `TauCeti.CategoryTheory.GroupoidObject.stabilizer G`: the stabilizer, as an object over `G.X`,
  with its inclusion `stabilizerι G` in `G.R`.
* `TauCeti.CategoryTheory.GroupoidObject.isPullback_stabilizer`,
  `TauCeti.CategoryTheory.GroupoidObject.exists_comp_stabilizerι_iff`: it is the fibre product, and
  a morphism to `R` factors through it if and only if its composites with `s` and `t` agree.
  `TauCeti.CategoryTheory.GroupoidObject.stabilizerHomEquiv` describes its points over `X`.
* `TauCeti.CategoryTheory.GroupoidObject.grpObjStabilizer`: the group law, computed on sections by
  `coe_stabilizer_mul_app`, `coe_stabilizer_one_app` and `coe_stabilizer_inv_app`.
* `TauCeti.CategoryTheory.GroupoidObject.isIso_stabilizer_hom_iff`,
  `TauCeti.CategoryTheory.GroupoidObject.mono_lift_iff_isIso_stabilizer_hom`: the stabilizer is
  trivial if and only if the only arrows with equal source and target are the identities, or
  equivalently if `(s, t) : R ⟶ X × X` is a monomorphism.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.IsRestriction.isPullback_stabilizerMap`: the
  stabilizer of a restriction is the base change of the stabilizer. See also
  `TauCeti.CategoryTheory.GroupoidObject.isPullback_stabilizerMap_baseChangeHom`.

## References

* [Stacks Project, Definition 78.16.2](https://stacks.math.columbia.edu/tag/0448)
* [Stacks Project, Definition 78.11.1](https://stacks.math.columbia.edu/tag/043W)
-/

public section

universe w' w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C]

section

variable (G : GroupoidObject.{w} C)

/-- The composite of arrows depends only on the arrows. -/
lemma c_congr {U : Cᵒᵖ} {f f' g g' : G.R.obj U} (hf : f = f') (hg : g = g')
    (h : G.t.app U f = G.s.app U g) : G.c f g h = G.c f' g' (by rw [← hf, ← hg, h]) := by
  subst hf hg
  rfl

variable {G} in
/-- **Identities are unique**: a morphism `e' : X ⟶ R` which sends `x` to an arrow with target `x`
that is a left unit for composition is `e`. -/
lemma e_unique {e' : G.X ⟶ G.R}
    (ht : ∀ ⦃U⦄ (x : G.X.obj U), G.t.app U (e'.app U x) = x)
    (h : ∀ ⦃U⦄ (f : G.R.obj U), G.c (e'.app U (G.s.app U f)) f (ht _) = f) : e' = G.e := by
  ext U x
  have h₁ := h (G.e.app U x)
  rw [c_e'] at h₁
  rwa [G.s_e] at h₁

/-- **The inverse is an involution.** -/
@[simp]
lemma i_i {U : Cᵒᵖ} (f : G.R.obj U) : G.i.app U (G.i.app U f) = f := by
  let φ : (⟨G.s.app U f⟩ : Fiber.{w} G U) ⟶ ⟨G.t.app U f⟩ := ⟨f, rfl, rfl⟩
  have h := congrArg Fiber.Hom.arr (IsIso.inv_inv (f := φ))
  rwa [Fiber.inv_arr, Fiber.inv_arr] at h

/-- The presheaf of arrows of `G` whose source and target agree. -/
@[expose, simps]
def stabilizerPresheaf : Cᵒᵖ ⥤ Type w where
  obj U := {r : G.R.obj U // G.s.app U r = G.t.app U r}
  map φ := ↾fun r ↦ ⟨G.R.map φ r.val, by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, r.property]⟩
  map_id U := by ext r; simp
  map_comp φ ψ := by ext r; simp

/-- The inclusion of the stabilizer in the presheaf of arrows. -/
@[expose, simps]
def stabilizerι : G.stabilizerPresheaf ⟶ G.R where
  app U := ↾Subtype.val

instance mono_stabilizerι : Mono G.stabilizerι :=
  have (U : Cᵒᵖ) : Mono (G.stabilizerι.app U) :=
    (mono_iff_injective _).2 Subtype.val_injective
  NatTrans.mono_of_mono_app _

/-- The source and the target agree on the stabilizer. -/
@[reassoc]
lemma stabilizerι_s_eq_t : G.stabilizerι ≫ G.s = G.stabilizerι ≫ G.t := by
  ext U r
  exact r.property

/-- The **stabilizer** of a groupoid object `G = (X, R)`: the presheaf of arrows `r` with
`s r = t r`, over `X` (Stacks, Definition 78.16.2 (0448)). -/
@[expose, simps!]
def stabilizer : Over G.X :=
  Over.mk (G.stabilizerι ≫ G.s)

/-- The factorization through the stabilizer of a morphism `r` to the presheaf of arrows whose
composites with the source and the target agree. -/
@[expose, simps]
def stabilizerLift {T : Cᵒᵖ ⥤ Type w} (r : T ⟶ G.R) (h : r ≫ G.s = r ≫ G.t) :
    T ⟶ G.stabilizerPresheaf where
  app U := ↾fun x ↦ ⟨r.app U x, congr($(h).app U x)⟩
  naturality U V φ := by
    ext x
    have h' := NatTrans.naturality_apply r φ x
    exact Subtype.ext h'

/-- The morphism `stabilizerLift r` factors `r`. -/
@[reassoc (attr := simp)]
lemma stabilizerLift_comp_stabilizerι {T : Cᵒᵖ ⥤ Type w} (r : T ⟶ G.R)
    (h : r ≫ G.s = r ≫ G.t) : G.stabilizerLift r h ≫ G.stabilizerι = r :=
  (rfl)

/-- **Points of the stabilizer**: a morphism `r` to the presheaf of arrows factors through the
stabilizer if and only if its composites with the source and the target agree. -/
lemma exists_comp_stabilizerι_iff {T : Cᵒᵖ ⥤ Type w} (r : T ⟶ G.R) :
    (∃ r' : T ⟶ G.stabilizerPresheaf, r' ≫ G.stabilizerι = r) ↔ r ≫ G.s = r ≫ G.t := by
  refine ⟨?_, fun h ↦ ⟨G.stabilizerLift r h, rfl⟩⟩
  rintro ⟨r', rfl⟩
  simp [stabilizerι_s_eq_t]

/-- The morphisms over `X` from `a : T ⟶ X` to the stabilizer are the morphisms `r` from `T` to the
presheaf of arrows whose composites with the source and the target are both `a`. -/
@[expose, simps apply_coe]
def stabilizerHomEquiv {T : Cᵒᵖ ⥤ Type w} (a : T ⟶ G.X) :
    (Over.mk a ⟶ G.stabilizer) ≃ {r : T ⟶ G.R // r ≫ G.s = a ∧ r ≫ G.t = a} where
  toFun φ := ⟨φ.left ≫ G.stabilizerι, (Category.assoc _ _ _).trans (Over.w φ),
    (Category.assoc _ _ _).trans
      ((congrArg (φ.left ≫ ·) G.stabilizerι_s_eq_t.symm).trans (Over.w φ))⟩
  invFun r := Over.homMk (G.stabilizerLift r.val (r.property.1.trans r.property.2.symm))
    r.property.1
  left_inv _ := Over.OverMorphism.ext ((cancel_mono G.stabilizerι).1 rfl)
  right_inv _ := Subtype.ext rfl

/-- The stabilizer is the equalizer of the source and the target. -/
noncomputable def isLimitForkStabilizerι : IsLimit (Fork.ofι G.stabilizerι G.stabilizerι_s_eq_t) :=
  Fork.IsLimit.ofExistsUnique fun s ↦ by
    obtain ⟨l, hl⟩ := (G.exists_comp_stabilizerι_iff s.ι).2 s.condition
    exact ⟨l, hl, fun m hm ↦ (cancel_mono G.stabilizerι).1 (Eq.trans hm hl.symm)⟩

/-- **The stabilizer is the fibre product of `(t, s) : R ⟶ X × X` and the diagonal** (Stacks,
Definition 78.16.2 (0448)). -/
theorem isPullback_stabilizer :
    IsPullback G.stabilizerι G.stabilizer.hom (lift G.t G.s) (lift (𝟙 G.X) (𝟙 G.X)) := by
  have hs : G.stabilizer.hom = G.stabilizerι ≫ G.s := rfl
  have key (k : PullbackCone (lift G.t G.s) (lift (𝟙 G.X) (𝟙 G.X))) :
      k.fst ≫ G.t = k.snd ∧ k.fst ≫ G.s = k.snd := by
    have h₁ := congr($(k.condition) ≫ fst _ _)
    have h₂ := congr($(k.condition) ≫ snd _ _)
    simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id] at h₁ h₂
    exact ⟨h₁, h₂⟩
  choose l hl using fun k : PullbackCone (lift G.t G.s) (lift (𝟙 G.X) (𝟙 G.X)) ↦
    (G.exists_comp_stabilizerι_iff k.fst).2 ((key k).2.trans (key k).1.symm)
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ l hl (fun k ↦ ?_) fun k m h₁ _ ↦ ?_⟩⟩
  · rw [hs, comp_lift, comp_lift, Category.comp_id, G.stabilizerι_s_eq_t]
  · rw [hs, ← Category.assoc, hl k]
    exact (key k).2
  · exact (cancel_mono G.stabilizerι).1 (h₁.trans (hl k).symm)

/-- The sections of the stabilizer over a section `x` of `X` are the endomorphisms of `x` in the
groupoid of sections. -/
@[expose, simps apply_coe]
def stabilizerFiberEquiv {U : Cᵒᵖ} (x : Fiber.{w'} G U) :
    (x ⟶ x) ≃ {r : G.stabilizer.left.obj U // G.stabilizer.hom.app U r = x.as} where
  toFun φ := ⟨⟨φ.arr, φ.s_arr.trans φ.t_arr.symm⟩, φ.s_arr⟩
  invFun r := ⟨r.val.val, r.property, r.val.property.symm.trans r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end

/-! ### The group law -/

section GrpObj

variable {G : GroupoidObject.{w} C} {U V : Cᵒᵖ}

/-- The product of two sections of the stabilizer over the same section of `X`. -/
private def stabMul (a b : G.stabilizerPresheaf.obj U) (h : G.s.app U a.val = G.s.app U b.val) :
    G.stabilizerPresheaf.obj U :=
  ⟨G.c b.val a.val (b.property.symm.trans h.symm), by rw [G.s_c, G.t_c, ← h, a.property]⟩

/-- The unit section of the stabilizer over a section of `X`. -/
private def stabOne (x : G.X.obj U) : G.stabilizerPresheaf.obj U :=
  ⟨G.e.app U x, by rw [G.s_e, G.t_e]⟩

/-- The inverse of a section of the stabilizer. -/
private def stabInv (a : G.stabilizerPresheaf.obj U) : G.stabilizerPresheaf.obj U :=
  ⟨G.i.app U a.val, by rw [G.s_i, G.t_i, a.property]⟩

private lemma s_stabMul (a b : G.stabilizerPresheaf.obj U) (h : G.s.app U a.val = G.s.app U b.val) :
    G.s.app U (stabMul a b h).val = G.s.app U a.val :=
  (G.s_c _ _ _).trans h.symm

private lemma map_stabMul (φ : U ⟶ V) (a b : G.stabilizerPresheaf.obj U)
    (h : G.s.app U a.val = G.s.app U b.val) (a' b' : G.stabilizerPresheaf.obj V)
    (ha : a' = G.stabilizerPresheaf.map φ a) (hb : b' = G.stabilizerPresheaf.map φ b)
    (h' : G.s.app V a'.val = G.s.app V b'.val) :
    stabMul a' b' h' = G.stabilizerPresheaf.map φ (stabMul a b h) := by
  subst ha hb
  exact Subtype.ext (G.map_c φ b.val a.val _).symm

variable {A : Over G.X}

private lemma s_left_app (a : A ⟶ G.stabilizer) (y : A.left.obj U) :
    G.s.app U (Subtype.val (a.left.app U y)) = A.hom.app U y :=
  congr($(Over.w a).app U y)

private lemma hom_ext_app {a b : A ⟶ G.stabilizer}
    (h : ∀ (U : Cᵒᵖ) (y : A.left.obj U), a.left.app U y = b.left.app U y) : a = b := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun U ↦ ?_))
  ext y
  exact h U y

variable (G A) in
/-- The unit of the group of morphisms over `X` to the stabilizer. -/
private def homOne : A ⟶ G.stabilizer :=
  Over.homMk
    { app U := ↾fun y ↦ stabOne (A.hom.app U y)
      naturality U V φ := by
        ext y
        have h := (congrArg (G.e.app V) (NatTrans.naturality_apply A.hom φ y)).trans
          (NatTrans.naturality_apply G.e φ (A.hom.app U y))
        exact Subtype.ext h }
    (by ext U y; exact G.s_e _)

/-- The product of two morphisms over `X` to the stabilizer. -/
private def homMul (a b : A ⟶ G.stabilizer) : A ⟶ G.stabilizer :=
  Over.homMk
    { app U := ↾fun y ↦ stabMul (a.left.app U y) (b.left.app U y)
        ((s_left_app a y).trans (s_left_app b y).symm)
      naturality U V φ := by
        ext y
        have ha := NatTrans.naturality_apply a.left φ y
        have hb := NatTrans.naturality_apply b.left φ y
        exact map_stabMul φ (a.left.app U y) (b.left.app U y)
          ((s_left_app a y).trans (s_left_app b y).symm) _ _ ha hb
          ((s_left_app a _).trans (s_left_app b _).symm) }
    (by
      ext U y
      exact (s_stabMul (a.left.app U y) (b.left.app U y)
        ((s_left_app a y).trans (s_left_app b y).symm)).trans (s_left_app a y))

/-- The inverse of a morphism over `X` to the stabilizer. -/
private def homInv (a : A ⟶ G.stabilizer) : A ⟶ G.stabilizer :=
  Over.homMk
    { app U := ↾fun y ↦ stabInv (a.left.app U y)
      naturality U V φ := by
        ext y
        have h := (congrArg (fun r : G.stabilizerPresheaf.obj V ↦ G.i.app V r.val)
          (NatTrans.naturality_apply a.left φ y)).trans
            (NatTrans.naturality_apply G.i φ (a.left.app U y).val)
        exact Subtype.ext h }
    (by ext U y; exact ((G.s_i _).trans (a.left.app U y).property.symm).trans (s_left_app a y))

private lemma homOne_homMul (a : A ⟶ G.stabilizer) : homMul (homOne G A) a = a :=
  hom_ext_app fun _ _ ↦ Subtype.ext (G.c_e' _ _ _)

private lemma homInv_homMul (a : A ⟶ G.stabilizer) : homMul (homInv a) a = homOne G A :=
  hom_ext_app fun U y ↦ Subtype.ext ((G.c_i _).trans (congrArg (G.e.app U) (s_left_app a y)))

variable (G A) in
/-- The group of morphisms over `X` to the stabilizer, used only to construct `grpObjStabilizer`. -/
@[instance_reducible]
private def homGroup : Group (A ⟶ G.stabilizer) :=
  letI : Mul (A ⟶ G.stabilizer) := ⟨homMul⟩
  letI : One (A ⟶ G.stabilizer) := ⟨homOne G A⟩
  letI : Inv (A ⟶ G.stabilizer) := ⟨homInv⟩
  Group.ofLeftAxioms
    (fun _ _ _ ↦ hom_ext_app fun _ _ ↦ Subtype.ext (G.c_assoc _ _ _ _ _).symm)
    homOne_homMul homInv_homMul

variable (G) in
/-- The presheaf of groups on `Over X` represented by the stabilizer. -/
private def homGrp : (Over G.X)ᵒᵖ ⥤ GrpCat.{max u w} where
  obj A := @GrpCat.of _ (homGroup G A.unop)
  map {A B} f :=
    letI := homGroup G A.unop
    letI := homGroup G B.unop
    GrpCat.ofHom
      { toFun a := f.unop ≫ a
        map_one' := hom_ext_app fun U y ↦ congrArg stabOne congr($(Over.w f.unop).app U y)
        map_mul' _ _ := rfl }

variable (G) in
private def homGrpRepresentableBy :
    (homGrp G ⋙ CategoryTheory.forget GrpCat).RepresentableBy G.stabilizer where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

attribute [local instance] Over.cartesianMonoidalCategory

open scoped MonObj

variable (G) in
/-- **The stabilizer is a group object over `X`** under composition: the product of two arrows `r`
and `r'` with the same source and target is `r'` followed by `r` (`coe_stabilizer_mul_app`). -/
@[no_expose]
noncomputable instance grpObjStabilizer : GrpObj G.stabilizer :=
  .ofRepresentableBy _ (homGrp G) (homGrpRepresentableBy G)

private lemma mul_eq_homMul (a b : A ⟶ G.stabilizer) : a * b = homMul a b :=
  (homGrpRepresentableBy G).homEquiv'_mul (F := homGrp G ⋙ forget₂ GrpCat MonCat) a b

private lemma homOne_eq_one : homOne G A = 1 :=
  mul_eq_left.1 ((mul_eq_homMul _ _).trans (homOne_homMul _))

/-- The product of two points of the stabilizer is computed by composition. -/
lemma coe_stabilizer_mul_app (a b : A ⟶ G.stabilizer) (y : A.left.obj U) :
    Subtype.val ((a * b).left.app U y) = G.c (Subtype.val (b.left.app U y))
      (Subtype.val (a.left.app U y)) ((Subtype.prop (b.left.app U y)).symm.trans
        (congr($(Over.w b).app U y).trans congr($(Over.w a).app U y).symm)) :=
  congrArg Subtype.val congr($(mul_eq_homMul a b).left.app U y)

/-- The unit point of the stabilizer is given by the identities. -/
lemma coe_stabilizer_one_app (y : A.left.obj U) :
    Subtype.val ((1 : A ⟶ G.stabilizer).left.app U y) = G.e.app U (A.hom.app U y) :=
  congrArg Subtype.val congr($((homOne_eq_one (G := G) (A := A)).symm).left.app U y)

/-- The inverse of a point of the stabilizer is given by the inverses of arrows. -/
lemma coe_stabilizer_inv_app (a : A ⟶ G.stabilizer) (y : A.left.obj U) :
    Subtype.val (a⁻¹.left.app U y) = G.i.app U (Subtype.val (a.left.app U y)) := by
  have h : homInv a = a⁻¹ := eq_inv_of_mul_eq_one_left
    ((mul_eq_homMul _ _).trans ((homInv_homMul a).trans homOne_eq_one))
  exact congrArg Subtype.val congr($(h.symm).left.app U y)

end GrpObj

/-! ### Trivial stabilizers -/

section Trivial

variable (G : GroupoidObject.{w} C)

/-- The stabilizer is trivial, that is, equal to `X`, if and only if the only arrows whose source
and target agree are the identities. -/
theorem isIso_stabilizer_hom_iff : IsIso G.stabilizer.hom ↔
    ∀ ⦃U : Cᵒᵖ⦄ (r : G.R.obj U), G.s.app U r = G.t.app U r → r = G.e.app U (G.s.app U r) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine forall_congr' fun U ↦ (isIso_iff_bijective _).trans ⟨fun h r hr ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · exact congrArg Subtype.val (@h.1 (⟨r, hr⟩ : G.stabilizerPresheaf.obj U)
      ⟨G.e.app U (G.s.app U r), by rw [G.s_e, G.t_e]⟩ (G.s_e _).symm)
  · intro a b (hab : G.s.app U a.val = G.s.app U b.val)
    exact Subtype.ext
      ((h a.val a.property).trans ((congrArg _ hab).trans (h b.val b.property).symm))
  · exact fun x ↦ ⟨⟨G.e.app U x, by rw [G.s_e, G.t_e]⟩, G.s_e x⟩

/-- The stabilizer is trivial if and only if `(s, t) : R ⟶ X × X` is a monomorphism, that is, if `R`
is an equivalence relation on `X`. -/
theorem mono_lift_iff_isIso_stabilizer_hom :
    Mono (lift G.s G.t) ↔ IsIso G.stabilizer.hom := by
  rw [isIso_stabilizer_hom_iff, NatTrans.mono_iff_mono_app]
  refine forall_congr' fun U ↦ (mono_iff_injective _).trans ⟨fun h r hr ↦ h ?_, fun h f g hfg ↦ ?_⟩
  · exact Prod.ext (G.s_e _).symm (hr.symm.trans (G.t_e _).symm)
  · have hs : G.s.app U f = G.s.app U g := congrArg Prod.fst hfg
    have ht : G.t.app U f = G.t.app U g := congrArg Prod.snd hfg
    -- `f` followed by the inverse of `g` is an arrow from the source of `f` to itself
    let φ : (⟨G.s.app U f⟩ : Fiber.{w} G U) ⟶ ⟨G.t.app U f⟩ := ⟨f, rfl, rfl⟩
    let ψ : (⟨G.s.app U f⟩ : Fiber.{w} G U) ⟶ ⟨G.t.app U f⟩ := ⟨g, hs.symm, ht.symm⟩
    have h' : φ ≫ inv ψ = 𝟙 _ := Fiber.hom_ext ((h _ ((φ ≫ inv ψ).s_arr.trans
      (φ ≫ inv ψ).t_arr.symm)).trans (congrArg _ (φ ≫ inv ψ).s_arr))
    exact congrArg Fiber.Hom.arr ((IsIso.comp_inv_eq (α := ψ)).1 h' |>.trans (Category.id_comp ψ))

/-- The stabilizer is all of `R` if and only if the source and the target agree. -/
theorem isIso_stabilizerι_iff : IsIso G.stabilizerι ↔ G.s = G.t := by
  refine ⟨fun _ ↦ (cancel_epi G.stabilizerι).1 G.stabilizerι_s_eq_t, fun h ↦ ?_⟩
  obtain ⟨l, hl⟩ := (G.exists_comp_stabilizerι_iff (𝟙 _)).2 (by rw [h])
  exact ⟨l, (cancel_mono G.stabilizerι).1 (by simp [hl]), hl⟩

end Trivial

/-! ### Functoriality -/

namespace Hom

variable {G G' : GroupoidObject.{w} C} (F : Hom G G')

/-- The morphism of stabilizers induced by a morphism of groupoid objects. -/
@[expose]
def stabilizerMap : G.stabilizerPresheaf ⟶ G'.stabilizerPresheaf where
  app U := ↾fun r ↦ ⟨F.homR.app U r.val, by rw [F.s_homR, F.t_homR, r.property]⟩
  naturality U V φ := by
    ext r
    have h := NatTrans.naturality_apply F.homR φ r.val
    exact Subtype.ext h

/-- The morphism of stabilizers is the restriction of the morphism on arrows. -/
@[reassoc (attr := simp)]
lemma stabilizerMap_comp_stabilizerι :
    F.stabilizerMap ≫ G'.stabilizerι = G.stabilizerι ≫ F.homR :=
  (rfl)

/-- The morphism of stabilizers is compatible with the morphism on objects. -/
@[reassoc]
lemma stabilizerMap_comp_stabilizer_hom :
    F.stabilizerMap ≫ G'.stabilizer.hom = G.stabilizer.hom ≫ F.homX := by
  ext U r
  exact F.s_homR r.val

variable {F}

/-- **Base change of stabilizers**: the stabilizer of the restriction of `G'` along `X ⟶ X'` is the
base change of the stabilizer of `G'`. The group laws correspond, because `F` is compatible with
composition. -/
theorem IsRestriction.isPullback_stabilizerMap (hF : F.IsRestriction) :
    IsPullback F.stabilizerMap G.stabilizer.hom G'.stabilizer.hom F.homX := by
  refine IsPullback.iff_app.2 fun U ↦ (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun r r' ⟨h₁, h₂⟩ ↦ ?_, fun r x h ↦ ?_⟩
  · exact congr($(F.stabilizerMap_comp_stabilizer_hom).app U)
  · have h₂ : G.s.app U r.val = G.s.app U r'.val := h₂
    exact Subtype.ext ((isRestriction_iff F).1 hF (G.s.app U r'.val) (G.s.app U r'.val)
      (F.homR.app U r'.val) (F.s_homR _) ((F.t_homR _).trans
        (congrArg _ r'.property.symm)) |>.unique
        ⟨congrArg Subtype.val h₁, h₂, r.property.symm.trans h₂⟩ ⟨rfl, rfl, r'.property.symm⟩)
  · have h : G'.s.app U r.val = F.homX.app U x := h
    obtain ⟨q, ⟨hq, hs, ht⟩, -⟩ := (isRestriction_iff F).1 hF x x r.val h (r.property.symm.trans h)
    exact ⟨⟨q, hs.trans ht.symm⟩, Subtype.ext hq, hs⟩

end Hom

/-- **Base change of stabilizers**: the stabilizer of the base change of a groupoid object `G` over
`B` along `B' ⟶ B` is the base change along `X ×_B B' ⟶ X` of the stabilizer of `G`. -/
theorem isPullback_stabilizerMap_baseChangeHom (G : GroupoidObject.{w} C) {B B' : Cᵒᵖ ⥤ Type w}
    (π : G.X ⟶ B) (hπ : G.s ≫ π = G.t ≫ π) (f : B' ⟶ B) :
    IsPullback (G.baseChangeHom π hπ f).stabilizerMap (G.baseChange π hπ f).stabilizer.hom
      G.stabilizer.hom (G.baseChangeHom π hπ f).homX := by
  refine IsPullback.iff_app.2 fun U ↦ (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun r r' ⟨h₁, h₂⟩ ↦ ?_, fun r x h ↦ ?_⟩
  · exact congr($((G.baseChangeHom π hπ f).stabilizerMap_comp_stabilizer_hom).app U)
  · have hs (q : (G.baseChange π hπ f).R.obj U) :
        (pullback.snd π f).app U ((G.baseChange π hπ f).s.app U q) =
          (pullback.snd (G.s ≫ π) f).app U q :=
      FunctorToTypes.snd_app_lift_app _ _ _ q
    exact Subtype.ext (FunctorToTypes.pullback_app_ext (congrArg Subtype.val h₁)
      ((hs _).symm.trans ((congrArg ((pullback.snd π f).app U) h₂).trans (hs _))))
  · have h : G.s.app U r.val = (pullback.fst π f).app U x := h
    let q : (G.baseChange π hπ f).R.obj U := FunctorToTypes.pullbackMk r.val
      ((pullback.snd π f).app U x)
      ((congrArg (π.app U) h).trans congr($(pullback.condition (f := π) (g := f)).app U x))
    have hq : (pullback.fst (G.s ≫ π) f).app U q = r.val := FunctorToTypes.fst_app_pullbackMk _ _ _
    have hq' : (pullback.snd (G.s ≫ π) f).app U q = (pullback.snd π f).app U x :=
      FunctorToTypes.snd_app_pullbackMk _ _ _
    have hs : (G.baseChange π hπ f).s.app U q = x := FunctorToTypes.pullback_app_ext
      ((FunctorToTypes.fst_app_lift_app _ _ _ q).trans ((congrArg (G.s.app U) hq).trans h))
      ((FunctorToTypes.snd_app_lift_app _ _ _ q).trans hq')
    have ht : (G.baseChange π hπ f).t.app U q = x := FunctorToTypes.pullback_app_ext
      ((FunctorToTypes.fst_app_lift_app _ _ _ q).trans
        ((congrArg (G.t.app U) hq).trans (r.property.symm.trans h)))
      ((FunctorToTypes.snd_app_lift_app _ _ _ q).trans hq')
    exact ⟨⟨q, hs.trans ht.symm⟩, Subtype.ext hq, hs⟩

end TauCeti.CategoryTheory.GroupoidObject
