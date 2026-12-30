/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Limits.Forget
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Linear
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms

/-!
# Twisting a sheaf of modules by a torsor

Let `G` be a sheaf of groups on a site `(C, J)`, `P` a `G`-torsor and `M` a sheaf of `Λ`-modules on
which `G` acts `Λ`-linearly (`CategoryTheory.Sheaf.LinearMulActionSheaf Λ G`). The contracted
product `P ×^G M` of `P` with the sheaf of sets underlying `M` carries a unique structure of sheaf
of `Λ`-modules for which `m ↦ [p, m]` is linear for every section `p` of `P`. This file constructs
it. It is the sheaf-theoretic form of the vector bundle associated to a principal bundle and a
linear representation of its structure group, and the source of the locally constant sheaves
attached to a torsor under a finite group and a character of that group.

The addition is the morphism `([p, m], [p, n]) ↦ [p, m + n]`, which does not depend on `p` because
`G` acts additively. The axioms of a module are identities between sections of a sheaf, so they are
checked over the objects over which `P` has a section `p`, where they are those of `M`.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.linearContractedProduct`: the sheaf of `Λ`-modules `P ×^G M`. Its
  underlying sheaf of sets is `P.contractedProduct M.toMulActionSheaf`, by
  `linearContractedProductForgetIso`.
* `CategoryTheory.Sheaf.Torsor.contractedProductLinearEquiv`: for a section `p` of `P` over `U`, the
  linear equivalence `M(U) ≃ (P ×^G M)(U)`, `m ↦ [p, m]`.
* `CategoryTheory.Sheaf.Torsor.linearContractedProductDesc`: the universal property of `P ×^G M`.
* `CategoryTheory.Sheaf.Torsor.linearContractedProductCompIsoOfSection`: compatible sections of `P`
  along a functor `u` identify the restrictions of `M` and `P ×^G M` along `u`. In particular, so
  does a section of `P` over `Y` for the slice over `Y` (`linearContractedProductOverIso`), and a
  global section for the whole site (`linearContractedProductIsoOfSection`).
* `CategoryTheory.Sheaf.Torsor.isLocallyConstantIn_linearContractedProduct`: the twist of a locally
  constant sheaf is locally constant, with the same values.
* `CategoryTheory.Sheaf.Torsor.linearContractedProductTrivialIso`,
  `CategoryTheory.Sheaf.Torsor.linearContractedProductIsoOfSMulEqSelf`: the twist is `M` if the
  torsor or the action is trivial.
* `CategoryTheory.Sheaf.Torsor.linearContractedProductMap`: functoriality in the torsor and the
  sheaf of modules, along a morphism of sheaves of groups. In particular twisting is compatible
  with extension of the structure group (`linearContractedProductMapIso`), and the isomorphism class
  of the twist depends only on the class of the torsor in `NonabelianH1 G`
  (`nonempty_linearContractedProduct_iso_of_mk_eq`).
* `CategoryTheory.Sheaf.Torsor.linearContractedProductSectionsEquiv`: the global sections of
  `P ×^G M` are the `G`-equivariant morphisms `P ⟶ M`.

## References

* J. Giraud, *Cohomologie non abélienne*, Chapitre III, §1.3, for contracted products.
* P. Deligne, *SGA 4½*, Applications de la formule des traces aux sommes trigonométriques, §1, for
  the sheaves attached to a torsor and a character.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

universe w v u t

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {Λ : Type t} [Ring Λ] [J.HasSheafCompose (forget (ModuleCat.{w} Λ))]

section Module

variable (P : Torsor G) (M : LinearMulActionSheaf Λ G)

/-- The contracted product of `P` with the sheaf of sets underlying `M`. -/
private abbrev twist : Sheaf J (Type w) := P.contractedProduct M.toMulActionSheaf

variable {P M} {U V : Cᵒᵖ}

/-- The class `[p, m]`, for a section `m` of the sheaf of modules `M`, as a bijection in `m`. -/
private def cls (p : P.sheaf.obj.obj U) : M.sheaf.obj.obj U ≃ (twist P M).obj.obj U :=
  contractedProductObjEquiv (X := M.toMulActionSheaf) p

private lemma cls_apply (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    cls p m = contractedProductMk (X := M.toMulActionSheaf) p m :=
  contractedProductObjEquiv_apply (X := M.toMulActionSheaf) p m

private lemma cls_smul (g : G.obj.obj U) (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    cls (g • p) (g • m) = cls p m := by
  rw [cls_apply, cls_apply]
  exact contractedProductMk_smul (X := M.toMulActionSheaf) g p m

private lemma map_cls (f : U ⟶ V) (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    (twist P M).obj.map f (cls p m) = cls (P.sheaf.obj.map f p) (M.sheaf.obj.map f m) := by
  rw [cls_apply, cls_apply]
  exact contractedProduct_map_contractedProductMk (X := M.toMulActionSheaf) f p m

/-- The sum of `y = [p, m]` and `z = [p, n]` computed with the section `p`, that is `[p, m + n]`. -/
private def addAt (p : P.sheaf.obj.obj U) (y z : (twist P M).obj.obj U) : (twist P M).obj.obj U :=
  cls p ((cls p).symm y + (cls p).symm z)

private lemma addAt_cls (p : P.sheaf.obj.obj U) (m n : M.sheaf.obj.obj U) :
    addAt p (cls p m) (cls p n) = cls p (m + n) := by
  simp only [addAt, Equiv.symm_apply_apply]

private lemma map_addAt (f : U ⟶ V) (p : P.sheaf.obj.obj U) (y z : (twist P M).obj.obj U) :
    (twist P M).obj.map f (addAt p y z) =
      addAt (P.sheaf.obj.map f p) ((twist P M).obj.map f y) ((twist P M).obj.map f z) := by
  obtain ⟨m, rfl⟩ := (cls p).surjective y
  obtain ⟨n, rfl⟩ := (cls p).surjective z
  simp only [addAt_cls, map_cls, map_add]

variable (P M) in
/-- The morphism `(p, [p, m], [p, n]) ↦ [p, m + n]`. -/
private def addPairing : P.sheaf ⊗ (twist P M ⊗ twist P M) ⟶ twist P M :=
  ObjectProperty.homMk
    { app U := ↾fun x : P.sheaf.obj.obj U × ((twist P M).obj.obj U × (twist P M).obj.obj U) ↦
        addAt x.1 x.2.1 x.2.2
      naturality U V f := by
        ext ⟨p, y, z⟩
        -- Sections of a product of sheaves of sets are pairs, restricted componentwise, by
        -- definition.
        exact (map_addAt f p y z).symm }

private lemma addPairing_app (p : P.sheaf.obj.obj U) (m n : M.sheaf.obj.obj U) :
    (addPairing P M).hom.app U (p, cls p m, cls p n) = cls p (m + n) :=
  addAt_cls p m n

private lemma addPairing_smul (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U)
    (x : (twist P M ⊗ twist P M).obj.obj U) :
    (addPairing P M).hom.app U (g • p, x) = (addPairing P M).hom.app U (p, x) := by
  obtain ⟨y, z⟩ := x
  obtain ⟨m, rfl⟩ := (cls p).surjective y
  obtain ⟨n, rfl⟩ := (cls p).surjective z
  rw [addPairing_app, ← cls_smul g p m, ← cls_smul g p n, addPairing_app, ← smul_add, cls_smul]

variable (P M) in
/-- The addition of the twisted sheaf as a morphism, `([p, m], [p, n]) ↦ [p, m + n]`. -/
private def addHom : twist P M ⊗ twist P M ⟶ twist P M :=
  P.descOfSMulInvariant (addPairing P M) addPairing_smul

private instance : Add ((twist P M).obj.obj U) where
  add y z := (addHom P M).hom.app U (y, z)

private lemma cls_add (p : P.sheaf.obj.obj U) (m n : M.sheaf.obj.obj U) :
    cls p (m + n) = cls p m + cls p n :=
  ((P.descOfSMulInvariant_hom_app _ addPairing_smul p _).trans (addPairing_app p m n)).symm

private lemma map_add_twist (f : U ⟶ V) (y z : (twist P M).obj.obj U) :
    (twist P M).obj.map f (y + z) = (twist P M).obj.map f y + (twist P M).obj.map f z :=
  congr($((addHom P M).hom.naturality f) (y, z)).symm

private lemma map_cls_zero (f : U ⟶ V) (p : P.sheaf.obj.obj U) :
    (twist P M).obj.map f (cls p 0) = cls (P.sheaf.obj.map f p) 0 := by
  rw [map_cls, map_zero]

private lemma cls_smul_zero (g : G.obj.obj U) (p : P.sheaf.obj.obj U) :
    (cls (g • p) 0 : (twist P M).obj.obj U) = cls p 0 := by
  rw [← cls_smul g p, smul_zero]

variable (P M) in
/-- The zero section `[p, 0]` of the twisted sheaf. -/
private lemma exists_zero : ∃ s : (twist P M).obj.sections,
    ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U), cls p 0 = s.val U :=
  P.exists_sections_eq_of_smul_invariant
    (ObjectProperty.homMk
      { app U := ↾fun p : P.sheaf.obj.obj U ↦ cls p (0 : M.sheaf.obj.obj U)
        naturality U V f := by
          ext p
          exact (map_cls_zero f p).symm })
    fun _ g p ↦ cls_smul_zero g p

private instance : Zero ((twist P M).obj.obj U) where
  zero := (exists_zero P M).choose.val U

private lemma cls_zero (p : P.sheaf.obj.obj U) : cls p (0 : M.sheaf.obj.obj U) = 0 :=
  (exists_zero P M).choose_spec U p

private lemma map_zero_twist (f : U ⟶ V) : (twist P M).obj.map f 0 = 0 :=
  (exists_zero P M).choose.property f

variable (M) in
/-- Multiplication by `r` on `M`, which is `G`-equivariant. -/
private def smulEnd (r : Λ) : M.toMulActionSheaf ⟶ M.toMulActionSheaf where
  hom := ObjectProperty.homMk
    { app U := ↾fun m : M.sheaf.obj.obj U ↦ r • m
      naturality U V f := by
        ext m
        exact ((M.sheaf.obj.map f).hom.map_smul r m).symm }
  -- The sections of `M.toMulActionSheaf` are by definition those of `M`. The ascription presents
  -- `m` as a section of the sheaf of modules, where instance search finds the action of `Λ`.
  map_smul U g m := (smul_comm g r (show M.sheaf.obj.obj U from m)).symm

private instance : SMul Λ ((twist P M).obj.obj U) where
  smul r y := (contractedProductMap (P := P) (smulEnd M r)).hom.app U y

private lemma cls_smul_scalar (r : Λ) (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    cls p (r • m) = r • cls p m := by
  rw [cls_apply, cls_apply]
  exact (contractedProductMap_hom_app_contractedProductMk (smulEnd M r) p m).symm

omit [J.WEqualsLocallyBijective (Type w)] in
private lemma map_smul_twist (f : U ⟶ V) (r : Λ) (y : (twist P M).obj.obj U) :
    (twist P M).obj.map f (r • y) = r • (twist P M).obj.map f y :=
  (NatTrans.naturality_apply (contractedProductMap (P := P) (smulEnd M r)).hom f y).symm

private instance : Neg ((twist P M).obj.obj U) where
  neg y := (-1 : Λ) • y

/-- The additive group structure on the sections of the twisted sheaf for which `m ↦ [p, m]` is
additive for every section `p` of `P`. The axioms are checked locally, on classes `[p, m]`. -/
private instance : AddCommGroup ((twist P M).obj.obj U) where
  __ := AddGroup.ofLeftAxioms
      (fun x y z ↦ P.eq_of_forall_map_eq fun V f p ↦ by
        obtain ⟨l, hl⟩ := (cls p).surjective ((twist P M).obj.map f x)
        obtain ⟨m, hm⟩ := (cls p).surjective ((twist P M).obj.map f y)
        obtain ⟨n, hn⟩ := (cls p).surjective ((twist P M).obj.map f z)
        simp only [map_add_twist, ← hl, ← hm, ← hn, ← cls_add, add_assoc])
      (fun x ↦ P.eq_of_forall_map_eq fun V f p ↦ by
        obtain ⟨l, hl⟩ := (cls p).surjective ((twist P M).obj.map f x)
        simp only [map_add_twist, map_zero_twist, ← hl, ← cls_zero p, ← cls_add, zero_add])
      (fun x ↦ P.eq_of_forall_map_eq fun V f p ↦ by
        obtain ⟨l, hl⟩ := (cls p).surjective ((twist P M).obj.map f x)
        -- By definition, `-x` is `(-1 : Λ) • x`.
        change (twist P M).obj.map f ((-1 : Λ) • x + x) = _
        simp only [map_add_twist, map_smul_twist, map_zero_twist, ← hl, ← cls_zero p,
          ← cls_smul_scalar, ← cls_add, neg_smul, one_smul, neg_add_cancel])
  add_comm x y := P.eq_of_forall_map_eq fun V f p ↦ by
    obtain ⟨l, hl⟩ := (cls p).surjective ((twist P M).obj.map f x)
    obtain ⟨m, hm⟩ := (cls p).surjective ((twist P M).obj.map f y)
    simp only [map_add_twist, ← hl, ← hm, ← cls_add, add_comm]

/-- The module structure on the sections of the twisted sheaf for which `m ↦ [p, m]` is linear for
every section `p` of `P`. -/
private instance : Module Λ ((twist P M).obj.obj U) :=
  Module.ofMinimalAxioms
    (fun r x y ↦ P.eq_of_forall_map_eq fun V f p ↦ by
      obtain ⟨l, hl⟩ := (cls p).surjective ((twist P M).obj.map f x)
      obtain ⟨m, hm⟩ := (cls p).surjective ((twist P M).obj.map f y)
      simp only [map_smul_twist, map_add_twist, ← hl, ← hm, ← cls_add, ← cls_smul_scalar, smul_add])
    (fun r s x ↦ P.eq_of_forall_map_eq fun V f p ↦ by
      obtain ⟨l, hl⟩ := (cls p).surjective ((twist P M).obj.map f x)
      simp only [map_smul_twist, map_add_twist, ← hl, ← cls_add, ← cls_smul_scalar, add_smul])
    (fun r s x ↦ P.eq_of_forall_map_eq fun V f p ↦ by
      obtain ⟨l, hl⟩ := (cls p).surjective ((twist P M).obj.map f x)
      simp only [map_smul_twist, ← hl, ← cls_smul_scalar, mul_smul])
    (fun x ↦ P.eq_of_forall_map_eq fun V f p ↦ by
      obtain ⟨l, hl⟩ := (cls p).surjective ((twist P M).obj.map f x)
      simp only [map_smul_twist, ← hl, ← cls_smul_scalar, one_smul])

variable (P M) in
/-- The **contracted product of a torsor with a sheaf of modules**: the sheaf of `Λ`-modules
`P ×^G M` obtained by twisting `M`, on which `G` acts `Λ`-linearly, by the `G`-torsor `P`. Its
sections over an object over which `P` has a section `p` are the classes `[p, m]`, see
`contractedProductLinearEquiv`. -/
def linearContractedProduct : Sheaf J (ModuleCat.{w} Λ) where
  obj :=
    { obj U := ModuleCat.of Λ ((twist P M).obj.obj U)
      map f := ModuleCat.ofHom
        { toFun := (twist P M).obj.map f
          map_add' := map_add_twist f
          map_smul' := map_smul_twist f } }
  property := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{w} Λ)) (twist P M).property

variable (P M) in
/-- The sheaf of sets underlying `P ×^G M` is the contracted product of `P` with the sheaf of sets
underlying `M`. -/
def linearContractedProductForgetIso :
    (sheafCompose J (forget (ModuleCat.{w} Λ))).obj (P.linearContractedProduct M) ≅
      P.contractedProduct M.toMulActionSheaf :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents fun _ ↦ Iso.refl _)

/-- A section `p` of `P` over `U` gives a linear equivalence `M(U) ≃ (P ×^G M)(U)`, `m ↦ [p, m]`. -/
def contractedProductLinearEquiv (p : P.sheaf.obj.obj U) :
    M.sheaf.obj.obj U ≃ₗ[Λ] (P.linearContractedProduct M).obj.obj U :=
  { cls p with
    map_add' := cls_add p
    map_smul' r m := cls_smul_scalar r p m }

/-- On underlying sets, `contractedProductLinearEquiv p m` is the class `[p, m]` of the contracted
product of sheaves of sets. -/
-- Apply before `simp` unfolds the sections of the composite with the forgetful functor.
@[simp↓]
lemma linearContractedProductForgetIso_hom_hom_app (p : P.sheaf.obj.obj U)
    (m : M.sheaf.obj.obj U) :
    (P.linearContractedProductForgetIso M).hom.hom.app U (contractedProductLinearEquiv p m) =
      contractedProductMk (X := M.toMulActionSheaf) p m :=
  cls_apply p m

/-- The classes of `(g • p, g • m)` and `(p, m)` agree. -/
@[simp]
lemma contractedProductLinearEquiv_smul_smul (g : G.obj.obj U) (p : P.sheaf.obj.obj U)
    (m : M.sheaf.obj.obj U) :
    contractedProductLinearEquiv (g • p) (g • m) = contractedProductLinearEquiv p m :=
  cls_smul g p m

/-- Changing the section of the torsor by `g` changes the trivialization of `P ×^G M` by the
action of `g⁻¹`. -/
lemma contractedProductLinearEquiv_smul (g : G.obj.obj U) (p : P.sheaf.obj.obj U)
    (m : M.sheaf.obj.obj U) :
    contractedProductLinearEquiv (g • p) m = contractedProductLinearEquiv p (g⁻¹ • m) := by
  rw [← contractedProductLinearEquiv_smul_smul g p, smul_inv_smul]

/-- Restriction sends the class of `(p, m)` to the class of the restrictions. -/
@[simp]
lemma linearContractedProduct_map_contractedProductLinearEquiv (f : U ⟶ V)
    (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    (P.linearContractedProduct M).obj.map f (contractedProductLinearEquiv p m) =
      contractedProductLinearEquiv (P.sheaf.obj.map f p) (M.sheaf.obj.map f m) :=
  map_cls f p m

section Desc

variable {F : Sheaf J (ModuleCat.{w} Λ)}

/-- Morphisms of sheaves of modules out of `P ×^G M` are determined by their values on the classes
`[p, m]`. -/
lemma linearContractedProduct_hom_ext {a b : P.linearContractedProduct M ⟶ F}
    (h : ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U),
      a.hom.app U (contractedProductLinearEquiv p m) =
        b.hom.app U (contractedProductLinearEquiv p m)) : a = b := by
  refine (sheafCompose J (forget (ModuleCat.{w} Λ))).map_injective
    (contractedProduct_hom_ext (X := M.toMulActionSheaf) ?_)
  ext U ⟨p, m⟩
  have hc : (P.toContractedProduct M.toMulActionSheaf).hom.app U (p, m) =
      contractedProductLinearEquiv p m :=
    (toContractedProduct_hom_app P M.toMulActionSheaf (p, m)).trans (cls_apply p m).symm
  exact (congrArg (a.hom.app U) hc).trans ((h U p m).trans (congrArg (b.hom.app U) hc).symm)

variable (u : ∀ ⦃U : Cᵒᵖ⦄, P.sheaf.obj.obj U → M.sheaf.obj.obj U →ₗ[Λ] F.obj.obj U)
  (hmap : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U),
    F.obj.map f (u p m) = u (P.sheaf.obj.map f p) (M.sheaf.obj.map f m))
  (hsmul : ∀ ⦃U : Cᵒᵖ⦄ (g : G.obj.obj U) (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U),
    u (g • p) (g • m) = u p m)

/-- The morphism of sheaves of sets underlying `linearContractedProductDesc`. -/
private def descHom : twist P M ⟶ (sheafCompose J (forget (ModuleCat.{w} Λ))).obj F :=
  contractedProductDesc (X := M.toMulActionSheaf)
    (ObjectProperty.homMk
      { app U := ↾fun x : P.sheaf.obj.obj U × M.sheaf.obj.obj U ↦ u x.1 x.2
        naturality U V f := by
          ext ⟨p, m⟩
          exact (hmap f p m).symm })
    fun _ g p m ↦ hsmul g p m

private lemma descHom_cls (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    (descHom u hmap hsmul).hom.app U (cls p m) = u p m := by
  rw [cls_apply]
  exact contractedProductDesc_hom_app_contractedProductMk (X := M.toMulActionSheaf) _ _ p m

/-- The value of `descHom` on a section `y`, restricted along `f`, for a section `p` of `P` and
`[p, m]` the restriction of `y`. -/
private lemma map_descHom (f : U ⟶ V) {y : (twist P M).obj.obj U} {p : P.sheaf.obj.obj V}
    {m : M.sheaf.obj.obj V} (h : cls p m = (twist P M).obj.map f y) :
    F.obj.map f ((descHom u hmap hsmul).hom.app U y) = u p m := by
  refine (NatTrans.naturality_apply (descHom u hmap hsmul).hom f y).symm.trans ?_
  rw [← h, descHom_cls]

/-- The **universal property of `P ×^G M`**: a family of linear maps `u p : M(U) → F(U)`, for the
sections `p` of `P` over `U`, which commutes with restriction and satisfies
`u (g • p) (g • m) = u p m`, defines a morphism of sheaves of modules `P ×^G M ⟶ F`,
`[p, m] ↦ u p m`. -/
def linearContractedProductDesc : P.linearContractedProduct M ⟶ F :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom
        { toFun := (descHom u hmap hsmul).hom.app U
          map_add' y z := P.eq_of_forall_map_eq
            (F := (sheafCompose J (forget (ModuleCat.{w} Λ))).obj F) fun V f p ↦ by
              obtain ⟨m, hm⟩ := (cls p).surjective ((twist P M).obj.map f y)
              obtain ⟨n, hn⟩ := (cls p).surjective ((twist P M).obj.map f z)
              have hmn : cls p (m + n) = (twist P M).obj.map f (y + z) := by
                rw [cls_add, hm, hn, map_add_twist]
              refine (map_descHom u hmap hsmul f hmn).trans
                (Eq.trans ?_ ((F.obj.map f).hom.map_add _ _).symm)
              rw [map_add]
              exact congr($((map_descHom u hmap hsmul f hm).symm) +
                $((map_descHom u hmap hsmul f hn).symm))
          map_smul' r y := P.eq_of_forall_map_eq
            (F := (sheafCompose J (forget (ModuleCat.{w} Λ))).obj F) fun V f p ↦ by
              obtain ⟨m, hm⟩ := (cls p).surjective ((twist P M).obj.map f y)
              have hrm : cls p (r • m) = (twist P M).obj.map f (r • y) := by
                rw [cls_smul_scalar, hm, map_smul_twist]
              refine (map_descHom u hmap hsmul f hrm).trans
                (Eq.trans ?_ ((F.obj.map f).hom.map_smul _ _).symm)
              rw [_root_.map_smul]
              exact congr(r • $((map_descHom u hmap hsmul f hm).symm)) }
      naturality U V f := by
        ext y
        exact NatTrans.naturality_apply (descHom u hmap hsmul).hom f y }

/-- The morphism `P ×^G M ⟶ F` induced by `u` sends `[p, m]` to `u p m`. -/
@[simp]
lemma linearContractedProductDesc_hom_app (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    (linearContractedProductDesc u hmap hsmul).hom.app U (contractedProductLinearEquiv p m) =
      u p m :=
  descHom_cls u hmap hsmul p m

/-- The morphism `P ×^G M ⟶ F` induced by a family of bijections `u p : M(U) → F(U)` is an
isomorphism. -/
lemma isIso_linearContractedProductDesc
    (hu : ∀ ⦃U : Cᵒᵖ⦄ (p : P.sheaf.obj.obj U), Function.Bijective (u p)) :
    IsIso (linearContractedProductDesc u hmap hsmul) := by
  have : IsIso ((sheafCompose J (forget (ModuleCat.{w} Λ))).map
      (linearContractedProductDesc u hmap hsmul)) :=
    isIso_of_bijective_app P _ fun U ⟨p⟩ ↦ by
      refine (Function.Bijective.of_comp_iff _
        (contractedProductLinearEquiv (M := M) p).bijective).1 ?_
      have h : (linearContractedProductDesc u hmap hsmul).hom.app (op U) ∘
          contractedProductLinearEquiv (M := M) p = u p :=
        funext fun m ↦ linearContractedProductDesc_hom_app u hmap hsmul p m
      exact h ▸ hu p
  exact isIso_of_reflects_iso _ (sheafCompose J (forget (ModuleCat.{w} Λ)))

end Desc

end Module

section Trivialization

variable {P : Torsor G} (M : LinearMulActionSheaf Λ G)

/-- Compatible sections `s` of `P` along a functor `u : D ⥤ C` identify the restrictions of `M` and
of `P ×^G M` along `u`, as presheaves of modules, by `m ↦ [s d, m]` over `u d`. This is the linear
form of `contractedProductCompIsoOfSection`. -/
def linearContractedProductCompIsoOfSection {D : Type*} [Category D] (u : D ⥤ C)
    (s : ∀ d : D, P.sheaf.obj.obj (op (u.obj d)))
    (hs : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), P.sheaf.obj.map (u.map f).op (s d') = s d) :
    u.op ⋙ M.sheaf.obj ≅ u.op ⋙ (P.linearContractedProduct M).obj :=
  NatIso.ofComponents (fun d ↦ (contractedProductLinearEquiv (M := M) (s d.unop)).toModuleIso)
    fun {d d'} f ↦ by
      ext m
      exact (congrArg (contractedProductLinearEquiv · _) (hs f.unop)).symm.trans
        (linearContractedProduct_map_contractedProductLinearEquiv _ _ _).symm

/-- The isomorphism `linearContractedProductCompIsoOfSection` sends `m` over `u d` to `[s d, m]`. -/
-- Apply before `Functor.comp_obj` and `Functor.op_obj` normalize the types of the component.
@[simp↓]
lemma linearContractedProductCompIsoOfSection_hom_app_apply {D : Type*} [Category D] (u : D ⥤ C)
    (s : ∀ d : D, P.sheaf.obj.obj (op (u.obj d)))
    (hs : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), P.sheaf.obj.map (u.map f).op (s d') = s d) (d : Dᵒᵖ)
    (m : M.sheaf.obj.obj (op (u.obj d.unop))) :
    (linearContractedProductCompIsoOfSection M u s hs).hom.app d m =
      contractedProductLinearEquiv (s d.unop) m :=
  (rfl)

/-- A section `p` of `P` over `Y` identifies the restrictions of `M` and of `P ×^G M` to the slice
over `Y`, by `m ↦ [p, m]`. -/
def linearContractedProductOverIso {Y : C} (p : P.sheaf.obj.obj (op Y)) :
    M.sheaf.over Y ≅ (P.linearContractedProduct M).over Y :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (linearContractedProductCompIsoOfSection M (Over.forget Y)
      (fun V ↦ P.sheaf.obj.map V.hom.op p) fun V W f ↦ by
        rw [← Functor.map_comp_apply, ← op_comp, Over.forget_map, Over.w])

/-- The isomorphism given by a section `p` of `P` over `Y` sends a section `m` over `V ⟶ Y` to the
class `[p, m]`, for the restriction of `p` to `V`. -/
-- Apply before `simp` unfolds the sections of the restrictions to the slice.
@[simp↓]
lemma linearContractedProductOverIso_hom_hom_app {Y : C} (p : P.sheaf.obj.obj (op Y))
    (V : (Over Y)ᵒᵖ) (m : M.sheaf.obj.obj (op V.unop.left)) :
    (linearContractedProductOverIso M p).hom.hom.app V m =
      contractedProductLinearEquiv (P.sheaf.obj.map V.unop.hom.op p) m :=
  (rfl)

/-- A global section `s` of `P` identifies `M` with `P ×^G M`, by `m ↦ [s, m]`. -/
def linearContractedProductIsoOfSection (s : P.sheaf.obj.sections) :
    M.sheaf ≅ P.linearContractedProduct M :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (linearContractedProductCompIsoOfSection M (𝟭 C) (fun V ↦ s.val (op V))
      fun _ _ f ↦ s.property f.op)

/-- The isomorphism given by a global section `s` of `P` sends `m` to `[s, m]`. -/
@[simp]
lemma linearContractedProductIsoOfSection_hom_hom_app (s : P.sheaf.obj.sections) {U : Cᵒᵖ}
    (m : M.sheaf.obj.obj U) :
    (linearContractedProductIsoOfSection M s).hom.hom.app U m =
      contractedProductLinearEquiv (s.val U) m :=
  (rfl)

variable (P) in
/-- If `G` acts trivially on `M`, then twisting by any `G`-torsor changes nothing:
`P ×^G M ≅ M`, `[p, m] ↦ m`. -/
def linearContractedProductIsoOfSMulEqSelf
    (hM : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (m : M.sheaf.obj.obj U), g • m = m) :
    P.linearContractedProduct M ≅ M.sheaf :=
  letI f := linearContractedProductDesc (P := P) (M := M) (F := M.sheaf)
    (fun _ _ ↦ LinearMap.id) (fun _ _ _ _ _ ↦ rfl) fun U g _ m ↦ hM U g m
  have : IsIso f := isIso_linearContractedProductDesc _ _ _ fun _ _ ↦ Function.bijective_id
  asIso f

/-- If `G` acts trivially on `M`, the isomorphism `P ×^G M ≅ M` sends `[p, m]` to `m`. -/
@[simp]
lemma linearContractedProductIsoOfSMulEqSelf_hom_hom_app
    (hM : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (m : M.sheaf.obj.obj U), g • m = m) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    (P.linearContractedProductIsoOfSMulEqSelf M hM).hom.hom.app U
      (contractedProductLinearEquiv p m) = m :=
  linearContractedProductDesc_hom_app (F := M.sheaf) (fun _ _ ↦ LinearMap.id)
    (fun _ _ _ _ _ ↦ rfl) (fun U g _ m ↦ hM U g m) p m

/-- Twisting by the trivial torsor changes nothing: `G ×^G M ≅ M`. -/
def linearContractedProductTrivialIso : (trivial G).linearContractedProduct M ≅ M.sheaf :=
  (linearContractedProductIsoOfSection (P := trivial G) M
    ⟨fun U ↦ (1 : G.obj.obj U), fun f ↦ map_one (G.obj.map f).hom⟩).symm

/-- The isomorphism `G ×^G M ≅ M` sends `[g, m]` to `g⁻¹ • m`. -/
@[simp]
lemma linearContractedProductTrivialIso_hom_hom_app {U : Cᵒᵖ} (g : G.obj.obj U)
    (m : M.sheaf.obj.obj U) :
    (linearContractedProductTrivialIso M).hom.hom.app U
      (contractedProductLinearEquiv (P := trivial G) g m) = g⁻¹ • m := by
  -- `[g, m] = [g • 1, m] = [1, g⁻¹ • m]`.
  refine (LinearEquiv.symm_apply_eq
    (contractedProductLinearEquiv (P := trivial G) (M := M) (1 : G.obj.obj U))).2 ?_
  refine Eq.trans ?_ (contractedProductLinearEquiv_smul (P := trivial G) g (1 : G.obj.obj U) m)
  exact congrArg (fun q : (trivial G).sheaf.obj.obj U ↦ contractedProductLinearEquiv q m)
    (mul_one g).symm

variable (P) in
/-- **Twisting preserves local constancy.** If the sheaf of modules `M` is locally constant with
values in `Q`, then so is `P ×^G M`: over an object over which `P` has a section and `M` is
constant, `P ×^G M` is isomorphic to `M`, hence constant. -/
theorem isLocallyConstantIn_linearContractedProduct [HasWeakSheafify J (ModuleCat.{w} Λ)]
    {Q : ObjectProperty (ModuleCat.{w} Λ)} (hM : M.sheaf.IsLocallyConstantIn J Q) :
    (P.linearContractedProduct M).IsLocallyConstantIn J Q := by
  rw [isLocallyConstantIn_iff] at hM ⊢
  intro X
  refine J.superset_covering ?_ (J.intersection_covering (P.coversTop X) (hM X))
  rintro Y f ⟨⟨i, ⟨b⟩⟩, hY⟩
  obtain ⟨N, hN, ⟨e⟩⟩ := (locallyConstantSieve_apply _ _ f).1 hY
  exact (locallyConstantSieve_apply _ _ f).2 ⟨N, hN, ⟨(linearContractedProductOverIso M
    (P.sheaf.obj.map b.op i.property.some)).symm ≪≫ e⟩⟩

end Trivialization

section Map

variable {G' : Sheaf J GrpCat.{w}} (φ : G ⟶ G') {P : Torsor G} {P' : Torsor G'}
  {M : LinearMulActionSheaf Λ G} {M' : LinearMulActionSheaf Λ G'}
  (f : P.sheaf ⟶ P'.sheaf)
  (hf : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U),
    f.hom.app U (g • p) = φ.hom.app U g • f.hom.app U p)
  (h : M.sheaf ⟶ M'.sheaf)
  (hh : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (m : M.sheaf.obj.obj U),
    h.hom.app U (g • m) = φ.hom.app U g • h.hom.app U m)

/-- **Functoriality of the twist.** For a morphism `φ : G ⟶ G'` of sheaves of groups, a morphism
`f` from a `G`-torsor `P` to a `G'`-torsor `P'` and a morphism `h : M ⟶ M'` of sheaves of modules,
both equivariant along `φ`, induce the morphism `P ×^G M ⟶ P' ×^{G'} M'`, `[p, m] ↦ [f p, h m]`. -/
def linearContractedProductMap : P.linearContractedProduct M ⟶ P'.linearContractedProduct M' :=
  linearContractedProductDesc
    (fun U p ↦ (contractedProductLinearEquiv (f.hom.app U p)).toLinearMap ∘ₗ (h.hom.app U).hom)
    (fun U V a p m ↦ by
      refine (linearContractedProduct_map_contractedProductLinearEquiv a _ _).trans ?_
      exact congr(contractedProductLinearEquiv $((NatTrans.naturality_apply f.hom a p).symm)
        $((NatTrans.naturality_apply h.hom a m).symm)))
    fun U g p m ↦ by
      refine Eq.trans ?_ (contractedProductLinearEquiv_smul_smul (φ.hom.app U g) _ _)
      exact congr(contractedProductLinearEquiv $(hf U g p) $(hh U g m))

/-- The morphism `P ×^G M ⟶ P' ×^{G'} M'` sends `[p, m]` to `[f p, h m]`. -/
@[simp]
lemma linearContractedProductMap_hom_app {U : Cᵒᵖ} (p : P.sheaf.obj.obj U)
    (m : M.sheaf.obj.obj U) :
    (linearContractedProductMap φ f hf h hh).hom.app U (contractedProductLinearEquiv p m) =
      contractedProductLinearEquiv (f.hom.app U p) (h.hom.app U m) :=
  linearContractedProductDesc_hom_app _ _ _ p m

/-- The identities of `G`, `P` and `M` induce the identity of `P ×^G M`. -/
@[simp]
lemma linearContractedProductMap_id :
    linearContractedProductMap (𝟙 G) (𝟙 P.sheaf) (fun _ _ _ ↦ rfl) (𝟙 M.sheaf) (fun _ _ _ ↦ rfl) =
      𝟙 (P.linearContractedProduct M) :=
  linearContractedProduct_hom_ext fun _ p m ↦
    linearContractedProductMap_hom_app (P' := P) (M' := M) (𝟙 G) (𝟙 P.sheaf) (fun _ _ _ ↦ rfl)
      (𝟙 M.sheaf) (fun _ _ _ ↦ rfl) p m

/-- The morphisms between twists are compatible with composition. -/
@[reassoc]
lemma linearContractedProductMap_comp {G'' : Sheaf J GrpCat.{w}} (ψ : G' ⟶ G'') {P'' : Torsor G''}
    {M'' : LinearMulActionSheaf Λ G''} (f' : P'.sheaf ⟶ P''.sheaf)
    (hf' : ∀ (U : Cᵒᵖ) (g : G'.obj.obj U) (p : P'.sheaf.obj.obj U),
      f'.hom.app U (g • p) = ψ.hom.app U g • f'.hom.app U p)
    (h' : M'.sheaf ⟶ M''.sheaf)
    (hh' : ∀ (U : Cᵒᵖ) (g : G'.obj.obj U) (m : M'.sheaf.obj.obj U),
      h'.hom.app U (g • m) = ψ.hom.app U g • h'.hom.app U m) :
    linearContractedProductMap φ f hf h hh ≫ linearContractedProductMap ψ f' hf' h' hh' =
      linearContractedProductMap (φ ≫ ψ) (f ≫ f')
        (fun U g p ↦ (congrArg (f'.hom.app U) (hf U g p)).trans (hf' U _ _)) (h ≫ h')
        (fun U g m ↦ (congrArg (h'.hom.app U) (hh U g m)).trans (hh' U _ _)) :=
  linearContractedProduct_hom_ext fun U p m ↦
    (congrArg ((linearContractedProductMap ψ f' hf' h' hh').hom.app U)
      (linearContractedProductMap_hom_app φ f hf h hh p m)).trans
      ((linearContractedProductMap_hom_app ψ f' hf' h' hh' _ _).trans
        (linearContractedProductMap_hom_app (φ ≫ ψ) (f ≫ f') _ (h ≫ h') _ p m).symm)

/-- The morphism `P ×^G M ⟶ P' ×^{G'} M'` is an isomorphism as soon as `h : M ⟶ M'` is one,
whatever `φ : G ⟶ G'` and `f : P ⟶ P'` are. -/
instance isIso_linearContractedProductMap [IsIso h] :
    IsIso (linearContractedProductMap φ f hf h hh) :=
  isIso_linearContractedProductDesc _ _ _ fun U _ ↦
    (contractedProductLinearEquiv _).bijective.comp
      (ConcreteCategory.bijective_of_isIso (h.hom.app U))

variable (P) in
/-- **Twisting by a push-out.** If `h : M ≅ M'` is equivariant along `φ : G ⟶ G'`, that is if the
action of `G` on `M` is obtained from that of `G'` on `M'` by restriction along `φ`, then the twist
of `M` by a `G`-torsor `P` is the twist of `M'` by the `G'`-torsor `P.map φ`. -/
def linearContractedProductMapIso (h : M.sheaf ≅ M'.sheaf)
    (hh : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (m : M.sheaf.obj.obj U),
      h.hom.hom.app U (g • m) = φ.hom.app U g • h.hom.hom.app U m) :
    P.linearContractedProduct M ≅ (P.map φ).linearContractedProduct M' :=
  asIso (linearContractedProductMap φ (P.toMap φ) (fun _ ↦ P.toMap_smul φ) h.hom hh)

/-- The isomorphism `P ×^G M ≅ (P.map φ) ×^{G'} M'` sends `[p, m]` to `[toMap p, h m]`. -/
@[simp]
lemma linearContractedProductMapIso_hom_hom_app (h : M.sheaf ≅ M'.sheaf)
    (hh : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (m : M.sheaf.obj.obj U),
      h.hom.hom.app U (g • m) = φ.hom.app U g • h.hom.hom.app U m) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    (P.linearContractedProductMapIso φ h hh).hom.hom.app U (contractedProductLinearEquiv p m) =
      contractedProductLinearEquiv ((P.toMap φ).hom.app U p) (h.hom.hom.app U m) :=
  linearContractedProductMap_hom_app φ (P.toMap φ) (fun _ ↦ P.toMap_smul φ) h.hom hh p m

variable (M) in
/-- Isomorphic torsors twist `M` into isomorphic sheaves: `P ×^G M ≅ Q ×^G M`, `[p, m] ↦ [f p, m]`
for a morphism, hence isomorphism, of torsors `f : P ⟶ Q`. -/
def linearContractedProductCongr {Q : Torsor G} (f : P ⟶ Q) :
    P.linearContractedProduct M ≅ Q.linearContractedProduct M :=
  asIso (linearContractedProductMap (𝟙 G) f.hom f.map_smul (𝟙 M.sheaf) fun _ _ _ ↦ rfl)

/-- The isomorphism `P ×^G M ≅ Q ×^G M` induced by `f : P ⟶ Q` sends `[p, m]` to `[f p, m]`. -/
@[simp]
lemma linearContractedProductCongr_hom_hom_app {Q : Torsor G} (f : P ⟶ Q) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (m : M.sheaf.obj.obj U) :
    (linearContractedProductCongr M f).hom.hom.app U (contractedProductLinearEquiv p m) =
      contractedProductLinearEquiv (f.hom.hom.app U p) m :=
  linearContractedProductMap_hom_app (𝟙 G) f.hom f.map_smul (𝟙 M.sheaf) (fun _ _ _ ↦ rfl) p m

variable (M) in
/-- The isomorphism class of `P ×^G M` only depends on the class of `P` in `NonabelianH1 G`. -/
theorem nonempty_linearContractedProduct_iso_of_mk_eq {Q : Torsor G}
    (hPQ : NonabelianH1.mk P = NonabelianH1.mk Q) :
    Nonempty (P.linearContractedProduct M ≅ Q.linearContractedProduct M) :=
  (NonabelianH1.mk_eq_mk_iff.1 hPQ).map fun e ↦ linearContractedProductCongr M e.hom

end Map

section Sections

variable (P : Torsor G) (M : LinearMulActionSheaf Λ G)

/-- **Global sections of the twist are equivariant morphisms**: the global section of `P ×^G M`
corresponding to a `G`-equivariant morphism `f : P ⟶ M` of sheaves of sets has the value `[p, f p]`
over every object over which `P` has a section `p`, see
`contractedProductLinearEquiv_linearContractedProductSectionsEquiv`. -/
def linearContractedProductSectionsEquiv :
    -- The sections of the sheaf of sets underlying `M` are by definition those of `M`. The
    -- ascription presents `f p` as a section of the sheaf of modules, where instance search finds
    -- the action of `G`.
    ((P.linearContractedProduct M).obj ⋙ forget (ModuleCat.{w} Λ)).sections ≃
      {f : P.sheaf ⟶ (sheafCompose J (forget (ModuleCat.{w} Λ))).obj M.sheaf //
        ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U),
          f.hom.app U (g • p) = g • (show M.sheaf.obj.obj U from f.hom.app U p)} :=
  P.contractedProductSectionsEquiv M.toMulActionSheaf

/-- The global section `s` of `P ×^G M` has the value `[p, f p]`, for `f` the equivariant morphism
corresponding to it. -/
-- Apply before `simp` unfolds the sections of the composite with the forgetful functor.
@[simp↓]
lemma contractedProductLinearEquiv_linearContractedProductSectionsEquiv
    (s : ((P.linearContractedProduct M).obj ⋙ forget (ModuleCat.{w} Λ)).sections) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) :
    contractedProductLinearEquiv (M := M) p
      ((P.linearContractedProductSectionsEquiv M s).val.hom.app U p) = s.val U :=
  (cls_apply p _).trans
    (contractedProductMk_contractedProductSectionsEquiv (X := M.toMulActionSheaf) s p)

end Sections

end CategoryTheory.Sheaf.Torsor
