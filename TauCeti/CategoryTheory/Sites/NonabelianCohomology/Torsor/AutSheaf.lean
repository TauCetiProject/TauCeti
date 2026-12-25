/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.IsomSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict

/-!
# The sheaf of automorphisms of a torsor

Let `G` be a sheaf of groups on a site `(C, J)` and `P` a `G`-torsor. The `G`-equivariant
automorphisms of `P` form a sheaf of groups `Aut(P)`, whose underlying sheaf of sets is the sheaf
`Isom(P, P)` of `TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.IsomSheaf` and whose
product is composition. This is the pure inner form of `G` defined by `P`. The action of `Aut(P)` on
`P` is simply transitive, so `P` is also a torsor under `Aut(P)`.

A global section `s` of `P` identifies `G` with `Aut(P)`: a section `g` of `G` goes to the
automorphism that sends `g • s` to `s`, that is `x • s ↦ x • g⁻¹ • s`. The inverse makes this a
homomorphism, since `G` acts on `P` on the left.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.autSheaf P`: the sheaf of groups `Aut(P)`.
* `CategoryTheory.Sheaf.Torsor.autSheafEquivAut`: its sections over `U` are the automorphisms of the
  restriction of `P` to the slice site of `U`.
* `CategoryTheory.Sheaf.Torsor.autTorsor P`: the sheaf `P` as a torsor under `Aut(P)`.
* `CategoryTheory.Sheaf.Torsor.isoAutSheafOfSection`: the isomorphism from `G` to `Aut(P)` given by
  a global section of `P`.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], Chapitre III, for the sheaf of
  automorphisms of a torsor and inner forms.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

universe w v v' u u'

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  (P : Torsor G)

section Group

variable {P} {U V : Cᵒᵖ}

/-- The product of two automorphisms of `P` over `U` is their composite. -/
instance : Mul ((isomSheaf P P).obj.obj U) where
  mul x y := isomComp x y

omit [J.WEqualsLocallyBijective (Type w)] in
/-- The unit of the group of automorphisms of `P` over `U` is the identity of `P`. -/
instance : One ((isomSheaf P P).obj.obj U) where
  one := isomOfHom (𝟙 P) U

omit [J.WEqualsLocallyBijective (Type w)] in
/-- The inverse in the group of automorphisms of `P` over `U` is the inverse isomorphism. -/
instance : Inv ((isomSheaf P P).obj.obj U) where
  inv x := (isomSheafSymm P P).hom.app U x

/-- The product of automorphisms is their composite `isomComp`. -/
lemma isom_mul_def (x y : (isomSheaf P P).obj.obj U) : x * y = isomComp x y :=
  (rfl)

omit [J.WEqualsLocallyBijective (Type w)] in
/-- The unit automorphism is the section given by the identity of `P`. -/
lemma isom_one_def : (1 : (isomSheaf P P).obj.obj U) = isomOfHom (𝟙 P) U :=
  (rfl)

omit [J.WEqualsLocallyBijective (Type w)] in
/-- The inverse automorphism is given by `isomSheafSymm`. -/
lemma isom_inv_def (x : (isomSheaf P P).obj.obj U) :
    x⁻¹ = (isomSheafSymm P P).hom.app U x :=
  (rfl)

/-- The value of a product of automorphisms is the composite of the values. -/
@[simp]
lemma isomApply_mul (x y : (isomSheaf P P).obj.obj U) (p : P.sheaf.obj.obj U) :
    isomApply (x * y) p = isomApply x (isomApply y p) :=
  isomApply_isomComp x y p

/-- The unit automorphism has value `p` at `p`. -/
@[simp]
lemma isomApply_one (p : P.sheaf.obj.obj U) :
    isomApply (1 : (isomSheaf P P).obj.obj U) p = p :=
  isomApply_isomOfHom (𝟙 P) p

/-- The product of the automorphisms `q ↦ r` and `p ↦ q` is the automorphism `p ↦ r`. -/
@[simp]
lemma isomMk_mul_isomMk (p q r : P.sheaf.obj.obj U) :
    (isomMk q r * isomMk p q : (isomSheaf P P).obj.obj U) = isomMk p r :=
  isomComp_isomMk_isomMk p q r

/-- The inverse of an automorphism `x` sends `x p` to `p`. -/
@[simp]
lemma isomApply_inv_isomApply (x : (isomSheaf P P).obj.obj U) (p : P.sheaf.obj.obj U) :
    isomApply x⁻¹ (isomApply x p) = p :=
  isomApply_isomSheafSymm x p

/-- An automorphism `x` sends the value of `x⁻¹` at `p` to `p`. -/
@[simp]
lemma isomApply_isomApply_inv (x : (isomSheaf P P).obj.obj U) (p : P.sheaf.obj.obj U) :
    isomApply x (isomApply x⁻¹ p) = p :=
  isomApply_isomApply_isomSheafSymm x p

/-- The product of automorphisms commutes with restriction. -/
@[simp]
lemma map_isom_mul (f : U ⟶ V) (x y : (isomSheaf P P).obj.obj U) :
    (isomSheaf P P).obj.map f (x * y) =
      (isomSheaf P P).obj.map f x * (isomSheaf P P).obj.map f y :=
  map_isomComp f x y

omit [J.WEqualsLocallyBijective (Type w)] in
/-- The unit automorphism commutes with restriction. -/
@[simp]
lemma map_isom_one (f : U ⟶ V) : (isomSheaf P P).obj.map f 1 = 1 :=
  map_isomOfHom (𝟙 P) f

omit [J.WEqualsLocallyBijective (Type w)] in
/-- The inverse of the automorphism `p ↦ q` is the automorphism `q ↦ p`. -/
@[simp]
lemma inv_isomMk (p q : P.sheaf.obj.obj U) :
    (isomMk p q : (isomSheaf P P).obj.obj U)⁻¹ = isomMk q p :=
  isomSheafSymm_hom_app_isomMk p q

omit [J.WEqualsLocallyBijective (Type w)] in
/-- The inverse of automorphisms commutes with restriction. -/
@[simp]
lemma map_isom_inv (f : U ⟶ V) (x : (isomSheaf P P).obj.obj U) :
    (isomSheaf P P).obj.map f x⁻¹ = ((isomSheaf P P).obj.map f x)⁻¹ :=
  (NatTrans.naturality_apply (isomSheafSymm P P).hom f x).symm

/-- The automorphisms of `P` over `U` form a group under composition. -/
instance : Group ((isomSheaf P P).obj.obj U) where
  mul_assoc x y z := isom_ext fun V f p ↦ by simp
  one_mul x := isom_ext fun V f p ↦ by simp
  mul_one x := isom_ext fun V f p ↦ by simp
  inv_mul_cancel x := isom_ext fun V f p ↦ by simp

end Group

/-- The sheaf of groups `Aut(P)` of `G`-equivariant automorphisms of the `G`-torsor `P`, with
composition as product. The body is exposed because its sections are those of `isomSheaf P P` by
definition, and are evaluated by `isomApply`. -/
@[expose, implicit_reducible] def autSheaf : Sheaf J GrpCat.{w} where
  obj :=
    { obj U := GrpCat.of ((isomSheaf P P).obj.obj U)
      map f := GrpCat.ofHom
        { toFun := (isomSheaf P P).obj.map f
          map_one' := map_isom_one f
          map_mul' := map_isom_mul f }
      map_id U := by
        ext x
        exact congrArg (fun k ↦ k x) ((isomSheaf P P).obj.map_id U)
      map_comp f g := by
        ext x
        exact congrArg (fun k ↦ k x) ((isomSheaf P P).obj.map_comp f g) }
  property := Presheaf.isSheaf_of_isSheaf_comp J _ (forget GrpCat.{w}) (isomSheaf P P).property

/-- Sections of `Aut(P)` restrict like those of `Isom(P, P)`. -/
@[simp]
lemma autSheaf_map_apply {U V : Cᵒᵖ} (f : U ⟶ V) (x : P.autSheaf.obj.obj U) :
    P.autSheaf.obj.map f x = (isomSheaf P P).obj.map f x :=
  rfl

/-- The sheaf underlying the `G`-torsor `P`, as a torsor under the sheaf of groups `Aut(P)`, which
acts on it by evaluation. The body is exposed because its sheaf is that of `P` by definition. -/
@[expose, implicit_reducible] def autTorsor : Torsor P.autSheaf where
  sheaf := P.sheaf
  mulAction U :=
    { smul (x : (isomSheaf P P).obj.obj U) p := isomApply x p
      one_smul := isomApply_one
      mul_smul := isomApply_mul }
  map_smul _ _ f x p := map_isomApply f x p
  coversTop := P.coversTop
  bijective U := by
    -- The action is only being defined, so its values are restated in terms of `isomApply`.
    refine ⟨fun ⟨x, p⟩ ⟨y, q⟩ h ↦ ?_, fun ⟨q, p⟩ ↦ ⟨(isomMk p q, p), ?_⟩⟩
    · obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
      change isomApply x p = isomApply y p at h₁
      rw [isomApply_eq_iff, isomMk_isomApply] at h₁
      rw [h₁]
    · change (isomApply (isomMk p q) p, p) = (q, p)
      rw [isomApply_isomMk]

/-- The torsor under `Aut(P)` given by `P` has the same underlying sheaf as `P`. It is not a `simp`
lemma, because it would rewrite the types of the sections in the lemmas about `P.autTorsor`. -/
lemma autTorsor_sheaf : P.autTorsor.sheaf = P.sheaf :=
  rfl

/-- A section `x` of `Aut(P)` sends `p` to its value at `p`. -/
@[simp]
lemma autTorsor_smul {U : Cᵒᵖ} (x : P.autSheaf.obj.obj U) (p : P.autTorsor.sheaf.obj.obj U) :
    x • p = isomApply (P := P) (Q := P) x p :=
  (rfl)

/-- **The sheaf `Aut(P)` represents the automorphisms of `P`.** Its group of sections over `U` is
the group of automorphisms of the restriction of `P` to the slice site of `U`. -/
def autSheafEquivAut (U : C) :
    P.autSheaf.obj.obj (op U) ≃* Aut (P.restrict (J.over U) (Over.forget U)) where
  toFun x := .of (asIso (isomSheafEquivHom U x))
  invFun e := (isomSheafEquivHom U).symm e.asIso.hom
  left_inv x := (isomSheafEquivHom U).symm_apply_apply x
  right_inv e := by
    ext1
    exact Iso.ext ((isomSheafEquivHom U).apply_symm_apply _)
  map_mul' x y := by
    ext1
    exact Iso.ext ((congrArg _ (isom_mul_def x y)).trans (isomSheafEquivHom_isomComp x y))

/-- The morphism underlying the automorphism `P.autSheafEquivAut U x` is `isomSheafEquivHom U x`. -/
@[simp]
lemma autSheafEquivAut_asIso_hom (U : C) (x : P.autSheaf.obj.obj (op U)) :
    (P.autSheafEquivAut U x).asIso.hom = isomSheafEquivHom (P := P) (Q := P) U x :=
  (rfl)

/-- The section of `Aut(P)` given by an automorphism `e` over the slice site is the section of
`Isom(P, P)` given by the morphism underlying `e`. -/
@[simp]
lemma autSheafEquivAut_symm_apply (U : C) (e : Aut (P.restrict (J.over U) (Over.forget U))) :
    (P.autSheafEquivAut U).symm e = (isomSheafEquivHom (P := P) (Q := P) U).symm e.asIso.hom :=
  (rfl)

/-- If the groups of sections of `G` are trivial, so are those of `Aut(P)`. -/
instance [∀ U, Subsingleton (G.obj.obj U)] (U : Cᵒᵖ) : Subsingleton (P.autSheaf.obj.obj U) where
  allEq x y := isom_ext (P := P) (Q := P) fun V f p ↦ by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (G.obj.obj V)
      (isomApply (P := P) (Q := P) ((isomSheaf P P).obj.map f x) p)
      (isomApply (P := P) (Q := P) ((isomSheaf P P).obj.map f y) p)
    rw [← hg, Subsingleton.elim g 1, one_smul]

section OfSection

variable (s : P.sheaf.obj.sections)

/-- A section `p` of `P` over `U` identifies `G(U)` with the automorphisms of `P` over `U`: a
section `g` goes to the automorphism that sends `g • p` to `p`. -/
private def mulEquivOfSection (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) :
    G.obj.obj U ≃* (isomSheaf P P).obj.obj U :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun g ↦ isomMk (g • p) p) fun g h ↦ by
      rw [← isomMk_smul_smul g (h • p) p, isomMk_mul_isomMk, mul_smul])
    ⟨fun g h (e : isomMk (g • p) p = isomMk (h • p) p) ↦
        P.smul_left_injective (isomApply (isomMk (g • p) p) p) (by
          -- `smul_left_injective` is about the function `g ↦ g • q`; state its values.
          change g • _ = h • _
          rw [← isomApply_smul, ← isomApply_smul, isomApply_isomMk, e, isomApply_isomMk]),
      fun x ↦ ⟨P.sdiv p (isomApply x p),
        (isomApply_eq_iff.1 (by rw [isomApply_smul, sdiv_smul])).symm⟩⟩

private lemma mulEquivOfSection_apply (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) (g : G.obj.obj U) :
    P.mulEquivOfSection U p g = isomMk (g • p) p :=
  rfl

/-- A global section `s` of the `G`-torsor `P` identifies `G` with the sheaf of automorphisms of
`P`: a section `g` of `G` goes to the automorphism that sends `g • s` to `s`. For the trivial torsor
and its unit section, this identifies `G` with the automorphisms of the trivial torsor. -/
def isoAutSheafOfSection : G ≅ P.autSheaf :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso <| NatIso.ofComponents
    (fun U ↦ (P.mulEquivOfSection U (s.val U)).toGrpIso) fun {U V} f ↦ by
      ext (g : G.obj.obj U)
      -- Both sides are values of composites, by definition.
      change P.mulEquivOfSection V (s.val V) (G.obj.map f g) =
        P.autSheaf.obj.map f (P.mulEquivOfSection U (s.val U) g)
      rw [autSheaf_map_apply, mulEquivOfSection_apply, mulEquivOfSection_apply, map_isomMk,
        P.map_smul, s.property f]

/-- The automorphism of `P` given by a section `g` of `G` sends `g • s` to `s`. -/
@[simp]
lemma isoAutSheafOfSection_hom_hom_app {U : Cᵒᵖ} (g : G.obj.obj U) :
    (P.isoAutSheafOfSection s).hom.hom.app U g = isomMk (P := P) (Q := P) (g • s.val U) (s.val U) :=
  (rfl)

/-- The section of `G` given by an automorphism `x` of `P` takes the value of `x` at `s` to `s`. -/
@[simp]
lemma isoAutSheafOfSection_inv_hom_app {U : Cᵒᵖ} (x : P.autSheaf.obj.obj U) :
    (P.isoAutSheafOfSection s).inv.hom.app U x =
      P.sdiv (s.val U) (isomApply (P := P) (Q := P) x (s.val U)) :=
  -- On sections, the inverse of `isoAutSheafOfSection` is that of `mulEquivOfSection`, by
  -- definition.
  (P.mulEquivOfSection U (s.val U)).symm_apply_eq.2 <| isomApply_eq_iff.1 <| by
    rw [isomApply_smul, sdiv_smul]

end OfSection

section Restrict

variable {D : Type u'} [Category.{v'} D] (K : GrothendieckTopology D) (F : D ⥤ C)
  [F.IsContinuous K J] [F.IsCocontinuous K J] [HasWeakSheafify K (Type w)]
  [K.WEqualsLocallyBijective (Type w)]

/-- The restriction of the sheaf of groups `Aut(P)` along a continuous and cocontinuous functor `F`
is the sheaf of automorphisms of the restriction of `P`. -/
def autSheafRestrictIso :
    (F.sheafPushforwardContinuous GrpCat.{w} K J).obj P.autSheaf ≅ (P.restrict K F).autSheaf :=
  -- The product of `Aut(P)` is `isomComp` by definition, so the compatibility of
  -- `isomSheafRestrictIso` with composition is its multiplicativity.
  (fullyFaithfulSheafToPresheaf K _).preimageIso <| NatIso.ofComponents
    (fun U ↦ (MulEquiv.mk' (M := (isomSheaf P P).obj.obj (F.op.obj U))
      (N := (isomSheaf (P.restrict K F) (P.restrict K F)).obj.obj U)
      (((sheafToPresheaf K _).mapIso (isomSheafRestrictIso P P K F)).app U).toEquiv
      (isomSheafRestrictIso_hom_hom_app_isomComp K F)).toGrpIso)
    fun f ↦ by
      ext x
      -- The underlying maps of sets are those of `isomSheafRestrictIso`, by definition.
      exact NatTrans.naturality_apply (isomSheafRestrictIso P P K F).hom.hom f x

/-- The comparison `autSheafRestrictIso` keeps the values of automorphisms. -/
@[simp]
lemma isomApply_autSheafRestrictIso_hom {U : Dᵒᵖ}
    (x : P.autSheaf.obj.obj (F.op.obj U)) (p : P.sheaf.obj.obj (F.op.obj U)) :
    isomApply (P := P.restrict K F) (Q := P.restrict K F)
      ((autSheafRestrictIso P K F).hom.hom.app U x) p = isomApply (P := P) (Q := P) x p :=
  isomApply_isomSheafRestrictIso_hom K F x p

end Restrict

end CategoryTheory.Sheaf.Torsor
