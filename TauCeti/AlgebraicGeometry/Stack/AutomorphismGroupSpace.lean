/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
public import TauCeti.AlgebraicGeometry.Stack.Inertia
public import TauCeti.AlgebraicGeometry.Stack.Monomorphism
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup.Functoriality
public import TauCeti.CategoryTheory.Sites.Descent.Discrete.StrongTrans
public import TauCeti.CategoryTheory.Sites.Over.Sigma.Restrict

/-!
# The automorphism group space of an object of a stack

Let `X` be a stack in groupoids over schemes, `T` a scheme and `x` an object of `X` over `T`, that
is, a morphism `x : h_T ⟶ X`. The automorphisms of the pullbacks of `x` form an fppf sheaf of groups
`(f : U ⟶ T) ↦ Aut (f^* x)` on schemes over `T`, namely `Pseudofunctor.automorphismGroup x`. This
file shows that it is an algebraic space over `T` when the diagonal of `X` is representable by
algebraic spaces. For `T = Spec k` this is the automorphism group algebraic space `G_x` of a
field-valued point `x` (Stacks, Section 101.19), but nothing here uses that `T` is the spectrum of a
field.

The sheaf on schemes underlying `G_x` is `automorphismGroupSpace x`, whose sections over `U` are the
pairs of a morphism `f : U ⟶ T` and an automorphism of `f^* x`. The universal automorphism over
`G_x` gives a morphism from `G_x` to the inertia of `X`, and the resulting morphism
`G_x ⟶ T ×_X I_X` is a fiberwise equivalence. So `G_x` is an algebraic space because the inertia
projection `I_X ⟶ X` is representable by algebraic spaces.

## Main definitions

* `TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismGroupSpace x`: the fppf sheaf `G_x` on
  schemes, with structure morphism `automorphismGroupSpace.toBase x : G_x ⟶ h_T`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismGroupSpace.toTwoFiberProduct x`: the
  comparison `G_x ⟶ T ×_X I_X`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.InducesIsoOnAutomorphismGroups f x`: the
  morphism `f : X ⟶ Y` induces an isomorphism `G_x ⟶ G_{f x}` of sheaves of groups over `T`.

## Main results

* `automorphismGroupSpace.isFiberwiseEquiv_toTwoFiberProduct`: `G_x` is `T ×_X I_X`.
* `automorphismGroupSpace.isAlgebraicSpace` and `isAlgebraicSpaceOver_automorphismPresheafOfSets`:
  if the diagonal of `X` is representable by algebraic spaces, then `G_x` is an algebraic space,
  and the sheaf of groups `(f : U ⟶ T) ↦ Aut (f^* x)` is an algebraic space over `T`.
* `automorphismGroupSpace.isPullback_baseChange`: for `q : T' ⟶ T`, the space `G_{q^* x}` is the
  base change `G_x ×_T T'`. The group structures correspond under this identification by
  `Pseudofunctor.overMapCompAutomorphismPresheafIso`.
* `automorphismGroupSpace.isIso_toBase_iff`: `G_x` is trivial exactly when no pullback of `x` has
  a nontrivial automorphism; this holds for every object of the stack of an fppf sheaf
  (`automorphismGroupSpace.isIso_toBase_ofSheaf`).
* `Hom.IsMonomorphism.inducesIsoOnAutomorphismGroups`: a monomorphism of stacks induces
  isomorphisms of automorphism groups.

## References

* [Stacks Project, Definition 101.5.3](https://stacks.math.columbia.edu/tag/06PP)
* [Stacks Project, Lemma 101.5.1](https://stacks.math.columbia.edu/tag/050Q)
* Stacks Project, Morphisms of Stacks, Section 101.19
-/

public noncomputable section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

variable {X : StackInGroupoids.{u}} {T : Scheme.{u}}
  (x : X.toSchPseudofunctor.obj (.mk (op T)))

/-- The presheaf of sets `(f : U ⟶ T) ↦ Aut (f^* x)` on schemes over `T` underlying the presheaf of
groups `Pseudofunctor.automorphismPresheaf x`. -/
abbrev automorphismPresheafOfSets : (Over T)ᵒᵖ ⥤ Type u :=
  X.toSchPseudofunctor.automorphismPresheaf x ⋙ forget GrpCat

/-- Automorphisms of the pullbacks of `x` form an fppf sheaf over `T`. -/
lemma isSheaf_automorphismPresheafOfSets :
    Presheaf.IsSheaf (Scheme.fppfTopology.over T) (automorphismPresheafOfSets x) :=
  ((sheafCompose (Scheme.fppfTopology.over T) (forget GrpCat.{u})).obj
    (X.toSchPseudofunctor.automorphismGroup x Scheme.fppfTopology)).property

/-- **The automorphism group space** `G_x` of an object `x` of a stack over `T`: the fppf sheaf on
schemes whose sections over `U` are the pairs `(f, a)` of a morphism `f : U ⟶ T` and an automorphism
`a` of `f^* x`. The group structure over `T` is that of the sheaf of groups
`Pseudofunctor.automorphismGroup x` on schemes over `T`. -/
@[expose, stacks 06PP]
def automorphismGroupSpace : Sheaf Scheme.fppfTopology.{u} (Type u) where
  obj := Over.sigmaPresheaf (automorphismPresheafOfSets x)
  property := (isSheaf_iff_isSheaf_of_type _ _).2
    ((Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _
      ((isSheaf_iff_isSheaf_of_type _ _).1 (Scheme.fppfTopology.yoneda.obj T).property)).1
        ((isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_automorphismPresheafOfSets x)))

/-- The morphism `h_T ⟶ X` classifying `x`. -/
abbrev yonedaPoint : (ofScheme T).Hom X := X.toSchPseudofunctor.yonedaPullbackObj.{u + 1} T x

namespace automorphismGroupSpace

/-- The structure morphism `G_x ⟶ h_T`, sending `(f, a)` to `f`. -/
-- Exposed so that statements about `G_x` over `h_T` see that `f^* x` is the pullback of `x` along
-- the image of a section, as in the type of `universalAut_app`.
@[expose]
def toBase : automorphismGroupSpace x ⟶ Scheme.fppfTopology.yoneda.obj T where
  hom := Over.sigmaPresheafFst (automorphismPresheafOfSets x)

/-- The structure morphism sends a pair `(f, a)` to `f`. -/
@[simp]
lemma toBase_hom_app_apply (U : Scheme.{u}ᵒᵖ) (r : (automorphismGroupSpace x).obj.obj U) :
    dsimp% (toBase x).hom.app U r = r.1 :=
  Over.sigmaPresheafFst_app_apply _ U r

/-- The form of `toBase_hom_app_apply` for an explicit pair, to which `simp` does not apply that
lemma because it does not unfold the sections of `G_x` to a type of pairs. -/
@[simp]
lemma toBase_hom_app_mk (U : Scheme.{u}ᵒᵖ) (f : U.unop ⟶ T)
    (a : (automorphismPresheafOfSets x).obj (op (Over.mk f))) :
    dsimp% (toBase x).hom.app U ⟨f, a⟩ = f :=
  Over.sigmaPresheafFst_app_mk _ U f a

/-- The composite `G_x ⟶ h_T ⟶ X`. -/
abbrev toStack : (ofSheaf (automorphismGroupSpace x)).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
  Pseudofunctor.ofPresheafMap.{u + 1} (toBase x).hom ≫ yonedaPoint x

/-- The universal automorphism over `G_x`: the invertible 2-cell from the composite
`G_x ⟶ h_T ⟶ X` to itself whose component at `(f, a)` is `a`. -/
def universalAut : toStack x ≅ toStack x :=
  Pseudofunctor.StrongTrans.isoOfCells (s := (toBase x).hom) (t := (toBase x).hom) (yonedaPoint x)
    (fun _ r ↦ (show Aut _ from r.2).asIso) (fun {a b} f r ↦ by
      obtain ⟨g, s⟩ := r
      have h := X.toSchPseudofunctor.automorphismPresheaf_map_hom_eq_mapComp' x
        (Over.homMk f.as.unop rfl : Over.mk (f.as.unop ≫ g) ⟶ Over.mk g).op s
      -- Restriction conjugates by the composition comparison `k`, which is also the naturality
      -- isomorphism of `yonedaPoint x`; the two identifications at equal sections are identities.
      have aux {D : Type _} [Category D] {A B : D} {p i j : A ⟶ A} {o : A ⟶ B} (k : A ≅ B)
          {m : B ⟶ B} (hp : p = k.hom ≫ m ≫ k.inv) (hi : i = 𝟙 _) (hj : j = 𝟙 _)
          (ho : o = k.hom) : p ≫ i ≫ o = j ≫ o ≫ m := by simp [hp, hi, hj, ho]
      exact aux ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp' g.op.toLoc f
          (f.as.unop ≫ g).op.toLoc)).app x) h
        (Pseudofunctor.StrongTrans.objAppMap_rfl _ _) (Pseudofunctor.StrongTrans.objAppMap_rfl _ _)
        ((Pseudofunctor.StrongTrans.objAppIso_hom (yonedaPoint x) f g).trans
          (Pseudofunctor.yonedaPullbackNaturality_hom_toNatTrans_app _ _ _ _ _)))

/-- The component of the universal automorphism at `(f, a)` is `a`. -/
@[simp]
lemma universalAut_app (U : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (r : (ofSheaf (automorphismGroupSpace x)).toSchPseudofunctor.obj U) :
    ((universalAut x).hom.as.app U).toNatTrans.app r = (show Aut _ from r.down.as.2).asIso.hom :=
  (Pseudofunctor.StrongTrans.cellApp_def (universalAut x).hom r.down.as).symm.trans
    (Pseudofunctor.StrongTrans.cellApp_isoOfCells_hom _ _ _ _)

/-- The identity and the universal automorphism, indexed by `0` and `1`. -/
private def cell (i : ULift.{u} (Fin 2)) : toStack x ≅ toStack x :=
  if i.down = 0 then Iso.refl _ else universalAut x

/-- The automorphism of the composite `G_x ⟶ X ⟶ X × X` with components the identity and the
universal automorphism. -/
def inertiaIso : toStack x ≫ diagonal X ≅ toStack x ≫ diagonal X :=
  Stack.pi.isoMk fun i ↦ α_ _ _ _ ≪≫
    whiskerLeftIso _ (Stack.pi.liftCompπ (fun _ ↦ 𝟙 X.toSchPseudofunctor) i) ≪≫ ρ_ _ ≪≫
    cell x i ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ (Stack.pi.liftCompπ (fun _ ↦ 𝟙 X.toSchPseudofunctor) i).symm ≪≫ (α_ _ _ _).symm

/-- The morphism `G_x ⟶ I_X` to the inertia given by the universal automorphism: it sends `(f, a)`
to `(f^* x, f^* x, (𝟙, a))`. -/
-- Exposed so that the statements of `toInertia_app_obj_iso_hom_zero` and
-- `toInertia_app_obj_iso_hom_one` see that both objects of the image of `(f, a)` are `f^* x`.
@[expose]
def toInertia : (ofSheaf (automorphismGroupSpace x)).Hom (inertia X) :=
  Stack.twoFiberProduct.lift.{u + 1, u} (diagonal X) (diagonal X) _ _ (inertiaIso x)

/-- The morphism `G_x ⟶ I_X` lies over the composite `G_x ⟶ h_T ⟶ X`. -/
def toInertiaCompπ : (toInertia x ≫ inertia.π X :
    (ofSheaf (automorphismGroupSpace x)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ toStack x :=
  Stack.twoFiberProduct.liftCompFst.{u + 1, u} (diagonal X) (diagonal X) _ _ (inertiaIso x)

/-- The comparison `G_x ⟶ T ×_X I_X` given by the structure morphism of `G_x` and the universal
automorphism. -/
def toTwoFiberProduct :
    (ofSheaf (automorphismGroupSpace x)).Hom (twoFiberProduct (yonedaPoint x) (inertia.π X)) :=
  Stack.twoFiberProduct.lift.{u + 1, u} (yonedaPoint x) (inertia.π X)
    (Pseudofunctor.ofPresheafMap.{u + 1} (toBase x).hom) (toInertia x) (toInertiaCompπ x).symm

/-- The first projection of the comparison `G_x ⟶ T ×_X I_X` is the structure morphism. -/
def toTwoFiberProductCompFst :
    (toTwoFiberProduct x ≫ Stack.twoFiberProduct.fst.{u + 1, u} (yonedaPoint x) (inertia.π X) :
      (ofSheaf (automorphismGroupSpace x)).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≅
      Pseudofunctor.ofPresheafMap.{u + 1} (toBase x).hom :=
  Stack.twoFiberProduct.liftCompFst.{u + 1, u} (yonedaPoint x) (inertia.π X) _ _
    (toInertiaCompπ x).symm

/-- The second projection of the comparison `G_x ⟶ T ×_X I_X` is `toInertia x`. -/
def toTwoFiberProductCompSnd :
    (toTwoFiberProduct x ≫ Stack.twoFiberProduct.snd.{u + 1, u} (yonedaPoint x) (inertia.π X) :
      (ofSheaf (automorphismGroupSpace x)).toSchPseudofunctor ⟶
        (inertia X).toSchPseudofunctor) ≅ toInertia x :=
  Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (yonedaPoint x) (inertia.π X) _ _
    (toInertiaCompπ x).symm

section
variable (U : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (r : (ofSheaf (automorphismGroupSpace x)).toSchPseudofunctor.obj U)

/-- The `i`-th isomorphism of the image of `(f, a)` in the inertia is the component of `cell x i`
at `(f, a)`. -/
private lemma toInertia_app_obj_iso_hom (i : ULift.{u} (Fin 2)) :
    (((toInertia x).app U).toFunctor.obj r).iso.hom i =
      ((cell x i).hom.as.app U).toNatTrans.app r := by
  -- The image of `(f, a)` has the components of `inertiaIso x` as its isomorphisms. The
  -- associators, unitors and components of `liftCompπ` in `inertiaIso x` are identities, which
  -- `simp` does not evaluate here (as in `inertia.fstIsoSnd_hom_as_app_toNatTrans_app`), so
  -- `change` states the goal with these components evaluated.
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ ((cell x i).hom.as.app U).toNatTrans.app r ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The first isomorphism of the image of `(f, a)` in the inertia is the identity. -/
@[simp]
lemma toInertia_app_obj_iso_hom_zero :
    (((toInertia x).app U).toFunctor.obj r).iso.hom ⟨0⟩ = 𝟙 (((toStack x).app U).toFunctor.obj r) :=
  -- `cell x ⟨0⟩` is the identity.
  toInertia_app_obj_iso_hom x U r ⟨0⟩

/-- The second isomorphism of the image of `(f, a)` in the inertia is `a`. -/
@[simp]
lemma toInertia_app_obj_iso_hom_one :
    (((toInertia x).app U).toFunctor.obj r).iso.hom ⟨1⟩ =
      (show Aut (((toStack x).app U).toFunctor.obj r) from r.down.as.2).asIso.hom :=
  -- `cell x ⟨1⟩` is the universal automorphism.
  (toInertia_app_obj_iso_hom x U r ⟨1⟩).trans (universalAut_app x U r)

instance faithful_toTwoFiberProduct_app : ((toTwoFiberProduct x).app U).toFunctor.Faithful where
  map_injective {_ _} _ _ _ := Subsingleton.elim _ _

/-- A morphism between the images of `(f, a)` and `(g, b)` forces `f = g` and `a = b`. -/
instance full_toTwoFiberProduct_app : ((toTwoFiberProduct x).app U).toFunctor.Full where
  map_surjective {k l} m := by
    obtain ⟨⟨f, a⟩⟩ := k
    obtain ⟨⟨g, b⟩⟩ := l
    obtain ⟨c, ⟨p, q, w⟩, w'⟩ := m
    obtain rfl : f = g := Discrete.eq_of_hom c
    obtain rfl : c = 𝟙 _ := Subsingleton.elim _ _
    -- The components `p`, `q` of `m` in the inertia are identities, and intertwine `a` and `b`.
    let y := (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x
    let o : (ofScheme T).toSchPseudofunctor.obj U := ⟨⟨f⟩⟩
    let a' : y ⟶ y := (show Aut y from a).asIso.hom
    let b' : y ⟶ y := (show Aut y from b).asIso.hom
    -- Since `m` lies over the identity of `f`, its components `p` and `q` are endomorphisms of
    -- `y`, definitionally; `p'` and `q'` name them with that type.
    let p' : y ⟶ y := p
    let q' : y ⟶ y := q
    have hp : p' = 𝟙 y := by
      -- The compatibility `w'` of `m` with the isomorphisms of the two objects, whose components
      -- at `(f, a)` and `(f, b)` are identities of `y`.
      have h : ((yonedaPoint x).app U).toFunctor.map (𝟙 o) ≫ 𝟙 y = 𝟙 y ≫ p' := w'
      -- `(yonedaPoint x).obj o` is `y` only definitionally, so `simp` and `rw` cannot cancel
      -- `F.map (𝟙 o) ≫ 𝟙 y`; the identities are cancelled by terms instead.
      exact ((congrArg (· ≫ 𝟙 y) (CategoryTheory.Functor.map_id _ o)).symm.trans h |>.trans
        (Category.id_comp p')).symm.trans (Category.id_comp (𝟙 y))
    have h₀ : p' ≫ 𝟙 y = 𝟙 y ≫ q' :=
      (congrArg (p' ≫ ·) (toInertia_app_obj_iso_hom_zero x U ⟨⟨⟨f, b⟩⟩⟩)).symm.trans
        ((congrFun w ⟨0⟩).trans
          (congrArg (· ≫ q') (toInertia_app_obj_iso_hom_zero x U ⟨⟨⟨f, a⟩⟩⟩)))
    have h₁ : p' ≫ b' = a' ≫ q' :=
      (congrArg (p' ≫ ·) (toInertia_app_obj_iso_hom_one x U ⟨⟨⟨f, b⟩⟩⟩)).symm.trans
        ((congrFun w ⟨1⟩).trans
          (congrArg (· ≫ q') (toInertia_app_obj_iso_hom_one x U ⟨⟨⟨f, a⟩⟩⟩)))
    have hq : q' = 𝟙 y := by simpa [hp] using h₀.symm
    have hab : a' = b' := by simpa [hp, hq] using h₁.symm
    obtain rfl : a = b := Aut.ext (Iso.ext hab)
    exact ⟨𝟙 _, CategoricalPullback.hom_ext (Subsingleton.elim _ _)
      (CategoricalPullback.hom_ext hp.symm hq.symm)⟩

/-- An object `(f, (y, y', φ), e : f^* x ≅ y)` of `T ×_X I_X` is isomorphic to the image of
`(f, a)` for the automorphism `a = e⁻¹ ∘ φ₀⁻¹ ∘ φ₁ ∘ e` of `f^* x`. -/
instance essSurj_toTwoFiberProduct_app : ((toTwoFiberProduct x).app U).toFunctor.EssSurj where
  mem_essImage z := by
    obtain ⟨⟨⟨f⟩⟩, ⟨y, y', φ⟩, e⟩ := z
    let e' : (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x ≅ y := e
    let φ' (i : ULift.{u} (Fin 2)) : y ≅ y' := Pi.isoApp φ i
    let a : Aut ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) :=
      .of (e' ≪≫ φ' ⟨1⟩ ≪≫ (φ' ⟨0⟩).symm ≪≫ e'.symm)
    let r : (ofSheaf (automorphismGroupSpace x)).toSchPseudofunctor.obj U := ⟨⟨⟨f, a⟩⟩⟩
    refine ⟨r, ⟨CategoricalPullback.mkIso (Iso.refl _)
      (CategoricalPullback.mkIso e' (e' ≪≫ φ' ⟨0⟩) ?_) ?_⟩⟩
    · funext i
      obtain ⟨i⟩ := i
      fin_cases i
      · refine Eq.trans ?_ (congrArg (· ≫ (e' ≪≫ φ' ⟨0⟩).hom)
          (toInertia_app_obj_iso_hom_zero x U r)).symm
        exact (Category.id_comp (e'.hom ≫ (φ' ⟨0⟩).hom)).symm
      · refine Eq.trans ?_ (congrArg (· ≫ (e' ≪≫ φ' ⟨0⟩).hom)
          (toInertia_app_obj_iso_hom_one x U r)).symm
        -- The `i`-th component of the composite in the product `X × X` is the composite of the
        -- `i`-th components, and the components of `CategoricalPullback.mkIso`, `Iso.trans` and
        -- `Pi.isoApp` are their defining morphisms. `simp` does not evaluate the `i`-th component
        -- of a composite in the product, so `change` states the goal with them evaluated.
        change e'.hom ≫ (φ' ⟨1⟩).hom = a.asIso.hom ≫ e'.hom ≫ (φ' ⟨0⟩).hom
        simp [a]
    · let o : (ofScheme T).toSchPseudofunctor.obj U := ⟨⟨f⟩⟩
      exact congrArg (· ≫ e'.hom)
        (CategoryTheory.Functor.map_id ((yonedaPoint x).app U).toFunctor o)

end

/-- **`G_x` is the base change of the inertia.** The comparison `G_x ⟶ T ×_X I_X` is a fiberwise
equivalence. -/
theorem isFiberwiseEquiv_toTwoFiberProduct :
    Hom.IsFiberwiseEquiv (Y := twoFiberProduct (yonedaPoint x) (inertia.π X))
      (toTwoFiberProduct x) :=
  (Hom.isFiberwiseEquiv_iff _).2 fun _ ↦ { }

/-- **`G_x` is an algebraic space** when the diagonal of `X` is representable by algebraic
spaces. -/
theorem isAlgebraicSpace (h : IsRepresentableBySpaces (diagonal X)) :
    Spaces.IsAlgebraicSpace (automorphismGroupSpace x).obj := by
  rw [← isRepresentableBySpace_ofPresheaf_iff, ← ofSheaf_toSchPseudofunctor]
  have (U : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((toTwoFiberProduct x).app U).toFunctor.IsEquivalence := { }
  exact (isRepresentableBySpace_iff_of_isEquivalence (toTwoFiberProduct x)).2
    ((isRepresentableBySpaces_iff _).1 (inertia.representable X h) (yonedaPoint x))

/-! ### Base change -/

section baseChange

variable {T' : Scheme.{u}} (q : T' ⟶ T)

/-- The morphism `G_{q^* x} ⟶ G_x` for `q : T' ⟶ T`, sending `(f, a)` to `(f ≫ q, a)`, where `a` is
regarded as an automorphism of `(f ≫ q)^* x ≅ f^* (q^* x)`. -/
def baseChange :
    automorphismGroupSpace ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) ⟶
      automorphismGroupSpace x where
  hom := Over.sigmaPresheafMap (Functor.whiskerRight
      (X.toSchPseudofunctor.overMapCompAutomorphismPresheafIso x q).inv (forget GrpCat)) ≫
    Over.sigmaPresheafRestrict q (automorphismPresheafOfSets x)

/-- The morphism of presheaves underlying `baseChange x q` changes the automorphisms by
`overMapCompAutomorphismPresheafIso x q` and then composes the first components with `q`. -/
lemma baseChange_hom : (baseChange x q).hom =
    Over.sigmaPresheafMap (Functor.whiskerRight
        (X.toSchPseudofunctor.overMapCompAutomorphismPresheafIso x q).inv (forget GrpCat)) ≫
      Over.sigmaPresheafRestrict q (automorphismPresheafOfSets x) :=
  (rfl)

@[simp]
lemma baseChange_hom_app_apply (U : Scheme.{u}ᵒᵖ) (r : (automorphismGroupSpace
    ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)).obj.obj U) :
    (baseChange x q).hom.app U r = ⟨r.1 ≫ q,
      (X.toSchPseudofunctor.overMapCompAutomorphismPresheafIso x q).inv.app
        (op (Over.mk r.1)) r.2⟩ :=
  -- `simp` cannot evaluate the composite, since the presheaf of `automorphismGroupSpace` is
  -- `Over.sigmaPresheaf` only after unfolding.
  (congrArg ((Over.sigmaPresheafRestrict q (automorphismPresheafOfSets x)).app U)
    (Over.sigmaPresheafMap_app_apply _ U r)).trans (Over.sigmaPresheafRestrict_app_apply q _ U _)

/-- **Base change of the automorphism group space.** For `q : T' ⟶ T`, the space `G_{q^* x}` is the
fibre product `G_x ×_T T'`. -/
theorem isPullback_baseChange :
    IsPullback (baseChange x q) (toBase _) (toBase x) (Scheme.fppfTopology.yoneda.map q) := by
  let e := Functor.isoWhiskerRight (X.toSchPseudofunctor.overMapCompAutomorphismPresheafIso x q)
    (forget GrpCat)
  have : IsIso (Over.sigmaPresheafMap e.inv) := by
    rw [← Over.sigmaPresheafMapIso_inv]
    infer_instance
  have h : IsPullback (Over.sigmaPresheafMap e.inv) (Over.sigmaPresheafFst _)
      (Over.sigmaPresheafFst _) (𝟙 (yoneda.obj T')) := .of_horiz_isIso ⟨by simp⟩
  have h' := h.paste_horiz (Over.isPullback_sigmaPresheafRestrict q (automorphismPresheafOfSets x))
  rw [Category.id_comp] at h'
  -- `h'` is the square of underlying presheaves: its sides define `baseChange` and `toBase`.
  exact .of_map_of_faithful (sheafToPresheaf _ _) h'

end baseChange

/-! ### Trivial automorphism groups -/

/-- The automorphism group space of `x` is trivial, that is, its structure morphism is an
isomorphism, exactly when no pullback of `x` has a nontrivial automorphism. -/
theorem isIso_toBase_iff :
    IsIso (toBase x) ↔ ∀ ⦃U : Scheme.{u}⦄ (f : U ⟶ T),
      Subsingleton (Aut ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)) := by
  rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h U f ↦ ⟨fun a b ↦ ?_⟩, fun h U ↦ ?_⟩
  · exact sigma_mk_injective (β := fun k : U ⟶ T ↦
      (automorphismPresheafOfSets x).obj (op (Over.mk k)))
        (((isIso_iff_bijective ((toBase x).hom.app (op U))).1 (h (op U))).1 (a₁ := ⟨f, a⟩)
          (a₂ := ⟨f, b⟩) rfl)
  · refine (isIso_iff_bijective _).2 ⟨?_, fun f ↦ ⟨⟨f, .of (Iso.refl _)⟩, rfl⟩⟩
    rintro ⟨f, a⟩ ⟨f', a'⟩ hf
    obtain rfl : f = f' := hf
    exact congrArg (Sigma.mk f) ((h f).elim a a')

/-- The objects of the stack of an fppf sheaf, in particular of an algebraic space, have trivial
automorphism group spaces. -/
instance isIso_toBase_ofSheaf (F : Sheaf Scheme.fppfTopology.{u} (Type u))
    (y : (ofSheaf F).toSchPseudofunctor.obj (.mk (op T))) : IsIso (toBase (X := ofSheaf F) y) :=
  (isIso_toBase_iff (X := ofSheaf F) y).2 fun _ _ ↦
    ⟨fun _ _ ↦ Aut.ext (Iso.ext (Subsingleton.elim _ _))⟩

end automorphismGroupSpace

/-- **The sheaf of automorphisms of `x` is an algebraic space over `T`** when the diagonal of `X` is
representable by algebraic spaces. -/
theorem isAlgebraicSpaceOver_automorphismPresheafOfSets
    (h : IsRepresentableBySpaces (diagonal X)) :
    Spaces.IsAlgebraicSpaceOver T (automorphismPresheafOfSets x) :=
  (Spaces.isAlgebraicSpaceOver_iff_isAlgebraicSpace_sigmaPresheaf _).2
    (automorphismGroupSpace.isAlgebraicSpace x h)

/-! ### Morphisms inducing isomorphisms of automorphism groups -/

namespace Hom

variable {Y Z : StackInGroupoids.{u}}

/-- A morphism `f : X ⟶ Y` of stacks in groupoids *induces an isomorphism of automorphism groups at
`x`* if the morphism `G_x ⟶ G_{f x}` of sheaves of groups over `T` is an isomorphism (Stacks,
Remark 101.19.5). -/
def InducesIsoOnAutomorphismGroups (f : X.Hom Y) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    Prop :=
  IsIso (Pseudofunctor.StrongTrans.automorphismPresheafMap f x)

lemma inducesIsoOnAutomorphismGroups_iff (f : X.Hom Y)
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    f.InducesIsoOnAutomorphismGroups x ↔
      IsIso (Pseudofunctor.StrongTrans.automorphismPresheafMap f x) :=
  Iff.rfl

variable {x}

/-- Inducing an isomorphism of automorphism groups at `x` depends only on the isomorphism class of
`x`. -/
lemma inducesIsoOnAutomorphismGroups_iff_of_iso (f : X.Hom Y)
    {y : X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
    f.InducesIsoOnAutomorphismGroups x ↔ f.InducesIsoOnAutomorphismGroups y :=
  Pseudofunctor.StrongTrans.isIso_automorphismPresheafMap_iff_of_iso f e

/-- If `f` induces an isomorphism of automorphism groups at `x`, it does at every pullback
`q^* x`. -/
lemma InducesIsoOnAutomorphismGroups.pullback {f : X.Hom Y}
    (h : f.InducesIsoOnAutomorphismGroups x) {T' : Scheme.{u}} (q : T' ⟶ T) :
    f.InducesIsoOnAutomorphismGroups ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) :=
  have : IsIso (Pseudofunctor.StrongTrans.automorphismPresheafMap f x) := h
  Pseudofunctor.StrongTrans.isIso_automorphismPresheafMap_pullback x q f

/-- For a morphism `g` inducing an isomorphism of automorphism groups at `f x`, the composite
`f ≫ g` does so at `x` exactly when `f` does. -/
lemma InducesIsoOnAutomorphismGroups.comp_iff {f : X.Hom Y} {g : Y.Hom Z}
    (hg : g.InducesIsoOnAutomorphismGroups ((f.app (.mk (op T))).toFunctor.obj x)) :
    Hom.InducesIsoOnAutomorphismGroups (Pseudofunctor.StrongTrans.vcomp f g) x ↔
      f.InducesIsoOnAutomorphismGroups x := by
  have : IsIso (Pseudofunctor.StrongTrans.automorphismPresheafMap g
    ((f.app (.mk (op T))).toFunctor.obj x)) := hg
  -- `vcomp f g` is the composite `f ≫ g` of strong transformations.
  have h : Pseudofunctor.StrongTrans.automorphismPresheafMap
      (Pseudofunctor.StrongTrans.vcomp f g) x = _ ≫ _ :=
    Pseudofunctor.StrongTrans.automorphismPresheafMap_comp f g x
  rw [inducesIsoOnAutomorphismGroups_iff, inducesIsoOnAutomorphismGroups_iff, h]
  -- The second factor of `h` agrees with the type of `this` only up to unfolding, so instance
  -- search needs it named explicitly.
  exact isIso_comp_right_iff _ (Pseudofunctor.StrongTrans.automorphismPresheafMap g
    ((f.app (.mk (op T))).toFunctor.obj x))

/-- A fiberwise fully faithful morphism induces isomorphisms of automorphism groups. -/
theorem IsFiberwiseFullyFaithful.inducesIsoOnAutomorphismGroups {f : X.Hom Y}
    (hf : f.IsFiberwiseFullyFaithful) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    f.InducesIsoOnAutomorphismGroups x :=
  Pseudofunctor.StrongTrans.isIso_automorphismPresheafMap f x fun U ↦
    have := ((isFiberwiseFullyFaithful_iff f).1 hf U).1
    have := ((isFiberwiseFullyFaithful_iff f).1 hf U).2
    .ofFullyFaithful _

/-- **A monomorphism of stacks induces isomorphisms of automorphism groups.** -/
theorem IsMonomorphism.inducesIsoOnAutomorphismGroups {f : X.Hom Y} (hf : f.IsMonomorphism)
    (x : X.toSchPseudofunctor.obj (.mk (op T))) : f.InducesIsoOnAutomorphismGroups x :=
  hf.isFiberwiseFullyFaithful.inducesIsoOnAutomorphismGroups x

end Hom

end TauCeti.AlgebraicGeometry.StackInGroupoids
