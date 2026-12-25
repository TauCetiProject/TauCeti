/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.Preadditive
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Pi.Basic
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.HomGroupoid
public import TauCeti.CategoryTheory.Sites.Limits

/-!
# Products of bandings

Let `F i`, for `i : I`, be a family of pseudofunctors `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` on a site
`(C, J)` and `TauCeti.Stack.pi F` their product, whose fibre over `U` is the product of the fibres
of the `F i`. If `b i` is an `A i`-banding of `F i` and `hc` exhibits a fan `c` as a limit of the
sheaves of abelian groups `A i` (for instance `limit.isLimit` for the product `∏ᶜ A`, or, for two
factors indexed by `WalkingPair`, for `A ⨯ B`), then the product carries the `c.pt`-banding
`CategoryTheory.Pseudofunctor.AbelianBanding.pi b hc`: the band automorphism of a section `a` of
`c.pt` at a family `x` of objects is the family of the band automorphisms of the projections of `a`
at the `x i`. With it:

* the projections `π F i : pi F ⟶ F i` are compatible with the projections `c.proj i` of the fan
  (`TauCeti.Stack.pi.bandCompatible_π`), and a transformation into the product is compatible with
  a morphism into `c.pt` if and only if its projections are compatible with the projections of the
  morphism (`TauCeti.Stack.pi.bandCompatible_iff_comp_π`);
* the strong transformation into the product induced by transformations `a i : K ⟶ F i`
  compatible with morphisms `φ i : B ⟶ A i` is compatible with the induced morphism `B ⟶ c.pt`
  (`TauCeti.Stack.pi.bandCompatible_lift`);
* the product of band-preserving transformations preserves the product bands
  (`TauCeti.Stack.pi.bandPreserving_piMap`), and more generally the product of transformations
  compatible with morphisms `φ i : A i ⟶ A' i` is compatible with the product of the `φ i`
  (`TauCeti.Stack.pi.bandCompatible_piMap`); with the products of modifications this is a functor
  on families of band-preserving transformations (`TauCeti.Stack.pi.piMapFunctor`);
* when all the `A i` are one sheaf `A` and `I` is finite, a transformation `η` out of the product
  is compatible with the addition `∑ i, p i : P ⟶ A` of a power `P` of `A` with projections `p i`
  if and only if it sends the family of the band automorphisms of sections `a i` to the band
  automorphism of `∑ i, a i` (`TauCeti.Stack.pi.bandCompatible_sum_iff`);
* the restriction of the product banding to a slice corresponds to the product of the restricted
  bandings under the equivalence `TauCeti.Stack.pi.overEquivalence` between the restriction of the
  product and the product of the restrictions
  (`TauCeti.Stack.pi.bandPreserving_overEquivalence_hom`,
  `TauCeti.Stack.pi.bandPreserving_overEquivalence_inv`, and
  `TauCeti.Stack.pi.bandCompatible_overEquivalence_hom`,
  `TauCeti.Stack.pi.bandCompatible_overEquivalence_inv` for an arbitrary limit fan on the slice).

When `I` is finite and the `F i` are gerbes, the product is a gerbe
(`TauCeti.Stack.pi.isGerbe`, in `TauCeti.CategoryTheory.Sites.Descent.Gerbe.Product`).

## Main declarations

* `CategoryTheory.Pseudofunctor.AbelianBanding.pi`: the product banding.
* `CategoryTheory.Pseudofunctor.AbelianBanding.pair`: two bandings by one sheaf, as a family indexed
  by `WalkingPair`.
* `TauCeti.Stack.pi.bandCompatible_π`, `TauCeti.Stack.pi.bandCompatible_iff_comp_π`,
  `TauCeti.Stack.pi.bandCompatible_lift`, `TauCeti.Stack.pi.bandCompatible_piMap`,
  `TauCeti.Stack.pi.bandPreserving_piMap`: compatibility of the projections, of transformations
  into the product, of induced transformations and of products of transformations with the bands.
* `TauCeti.Stack.pi.piMapFunctor`: functoriality of the product in band-preserving transformations
  and their modifications.
* `TauCeti.Stack.pi.bandCompatible_sum_iff`: transformations out of the product compatible
  with the addition.
* `TauCeti.Stack.pi.bandPreserving_overEquivalence_hom`,
  `TauCeti.Stack.pi.bandPreserving_overEquivalence_inv`: the product banding commutes with
  restriction to a slice.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Definition 31.1
-/

public section

universe w t v u v' u'

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.AbelianBanding

open TauCeti.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type w}
  {F : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}
  {A : I → Sheaf J AddCommGrpCat.{max w t}} (b : ∀ i, (F i).AbelianBanding J (A i))
  {c : Fan A} (hc : IsLimit c)

/-- The band isomorphisms of the product banding: sections of `c.pt` are families of sections of
the `A i`, which the `b i` identify with families of automorphisms of the components. -/
private noncomputable def piMulEquiv (U : C) (x : (TauCeti.Stack.pi F).obj (.mk (op U))) :
    Multiplicative (c.pt.obj.obj (op U)) ≃* Aut x :=
  -- Viewing `x` as a family makes the product structure of `Aut x` available to elaboration.
  let x' : pi.Fiber F (op U) := x
  ((Sheaf.fanSectionsAddEquiv hc (op U)).toMultiplicative.trans
    (MulEquiv.piMultiplicative _)).trans
    ((MulEquiv.piCongrRight fun i ↦ (b i).mulEquiv U (x' i)).trans (Pi.autMulEquiv x').symm)

private lemma piMulEquiv_asIso_hom (U : C) (x : (TauCeti.Stack.pi F).obj (.mk (op U)))
    (a : Multiplicative (c.pt.obj.obj (op U))) (i : I) :
    (piMulEquiv b hc U x a).asIso.hom i =
      ((b i).mulEquiv U (x i) (.ofAdd ((c.proj i).hom.app (op U) a.toAdd))).asIso.hom :=
  let x' : pi.Fiber F (op U) := x
  -- Unfolding the composite of multiplicative equivalences leaves the inverse of
  -- `Pi.autMulEquiv` applied to the family of band automorphisms of the sections of the factors.
  (congrArg (fun e : x' ≅ x' ↦ e.hom i) (Pi.autMulEquiv_symm_apply_asIso x' fun i ↦
    (b i).mulEquiv U (x' i) (.ofAdd (Sheaf.fanSectionsAddEquiv hc (op U) a.toAdd i)))).trans
    (congrArg (fun s ↦ ((b i).mulEquiv U (x i) (.ofAdd s)).asIso.hom)
      (Sheaf.fanSectionsAddEquiv_apply hc (op U) a.toAdd i))

/-- The product of bandings: for `A i`-bandings `b i` of the `F i` and a limit fan `c` of the
`A i`, the `c.pt`-banding of the product `pi F` whose band automorphism of a section `a` at a
family `x` has as components the band automorphisms of the projections of `a` at the `x i`. -/
noncomputable def pi : (TauCeti.Stack.pi F).AbelianBanding J c.pt where
  mulEquiv := piMulEquiv b hc
  mapAut_mulEquiv f x a := Aut.ext <| Iso.ext <| funext fun i ↦ by
    rw [Functor.mapAut_apply_asIso]
    simp only [Functor.mapIso_hom, pi.map_map_apply, piMulEquiv_asIso_hom, map_mulEquiv_hom,
      toAdd_ofAdd, NatTrans.naturality_apply]
    -- The two sides differ only by `pi.map_obj_apply`, which holds by definition; it cannot be
    -- rewritten since the band automorphisms depend on the object.
    rfl
  autMulEquivOfIso_mulEquiv e a := Aut.ext <| Iso.ext <| funext fun i ↦ by
    simp only [Aut.autMulEquivOfIso_apply_asIso, Iso.trans_hom, Iso.symm_hom, pi.comp_apply',
      piMulEquiv_asIso_hom]
    exact (b i).inv_comp_mulEquiv_hom_comp (Pi.isoApp e i) _

/-- The components of the band automorphisms of the product banding are the band automorphisms of
the projections. -/
@[simp]
lemma pi_mulEquiv_asIso_hom (U : C) (x : (TauCeti.Stack.pi F).obj (.mk (op U)))
    (a : Multiplicative (c.pt.obj.obj (op U))) (i : I) :
    ((pi b hc).mulEquiv U x a).asIso.hom i =
      ((b i).mulEquiv U (x i) (.ofAdd ((c.proj i).hom.app (op U) a.toAdd))).asIso.hom :=
  piMulEquiv_asIso_hom b hc U x a i

section Pair

variable {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}} {A : Sheaf J AddCommGrpCat.{t}}

/-- The family, indexed by `WalkingPair`, of two bandings by the same sheaf `A`. -/
-- Exposed so that its two members are `bF` and `bG` by definition.
@[expose]
def pair (bF : F.AbelianBanding J A) (bG : G.AbelianBanding J A) :
    ∀ j, (pairFunction F G j).AbelianBanding J A
  | .left => bF
  | .right => bG

@[simp]
lemma pair_left (bF : F.AbelianBanding J A) (bG : G.AbelianBanding J A) :
    pair bF bG .left = bF :=
  rfl

@[simp]
lemma pair_right (bF : F.AbelianBanding J A) (bG : G.AbelianBanding J A) :
    pair bF bG .right = bG :=
  rfl

end Pair

end CategoryTheory.Pseudofunctor.AbelianBanding

namespace TauCeti.Stack.pi

open CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type w}
  {F : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}
  {A : I → Sheaf J AddCommGrpCat.{max w t}} (b : ∀ i, (F i).AbelianBanding J (A i))
  {c : Fan A} (hc : IsLimit c)

/-- The projections of the product are compatible with the projections of the fan. -/
instance bandCompatible_π (i : I) :
    BandCompatible (c.proj i) (AbelianBanding.pi b hc) (b i) (π F i) :=
  (bandCompatible_iff_map_mulEquiv_hom (b i) _ _).2 fun U x a ↦
    AbelianBanding.pi_mulEquiv_asIso_hom b hc U x a i

/-- A strong transformation `η : K ⟶ pi F` is compatible with a morphism `u : B ⟶ c.pt` if and
only if each of its projections `η ≫ π F i` is compatible with the projection `u ≫ c.proj i`. -/
theorem bandCompatible_iff_comp_π
    {K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}
    {B : Sheaf J AddCommGrpCat.{max w t}} (bK : K.AbelianBanding J B) (u : B ⟶ c.pt)
    (η : K ⟶ TauCeti.Stack.pi F) :
    BandCompatible u bK (AbelianBanding.pi b hc) η ↔
      ∀ i, BandCompatible (u ≫ c.proj i) bK (b i) (η ≫ π F i) :=
  ⟨fun _ i ↦ BandCompatible.comp (AbelianBanding.pi b hc) u (c.proj i) η (π F i),
    fun h ↦ (bandCompatible_iff_map_mulEquiv_hom _ _ _).2 fun U x s ↦ funext fun i ↦ by
      rw [AbelianBanding.pi_mulEquiv_asIso_hom]
      -- The `i`-th component of the image under `η` is by definition the image under
      -- `η ≫ π F i`, and the section of `u ≫ c.proj i` is by definition the projection of the
      -- section of `u`.
      exact BandCompatible.map_mulEquiv_hom (b i) (u ≫ c.proj i) (η ≫ π F i) U x s⟩

/-- The strong transformation `lift a : K ⟶ pi F` induced by transformations `a i : K ⟶ F i`
compatible with morphisms `φ i : B ⟶ A i` is compatible with the morphism `B ⟶ c.pt` induced by
the `φ i`. -/
theorem bandCompatible_lift {K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}
    {B : Sheaf J AddCommGrpCat.{max w t}} (bK : K.AbelianBanding J B) (φ : ∀ i, B ⟶ A i)
    (a : ∀ i, K ⟶ F i) [∀ i, BandCompatible (φ i) bK (b i) (a i)] :
    BandCompatible (Fan.IsLimit.lift hc φ) bK (AbelianBanding.pi b hc) (lift a) :=
  (bandCompatible_iff_comp_π b hc bK _ _).2 fun i ↦ by
    rw [Fan.IsLimit.fac]
    exact .of_iso (liftCompπ a i).symm

variable {G : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}

/-- The product of transformations `η i : F i ⟶ G i` compatible with morphisms
`φ i : A i ⟶ A' i` is compatible with the product of the `φ i`, the morphism between the points
of limit fans of the `A i` and of the `A' i` induced by the `c.proj i ≫ φ i`. -/
theorem bandCompatible_piMap {A' : I → Sheaf J AddCommGrpCat.{max w t}}
    (bG : ∀ i, (G i).AbelianBanding J (A' i)) {c' : Fan A'} (hc' : IsLimit c')
    (φ : ∀ i, A i ⟶ A' i) (η : ∀ i, F i ⟶ G i) [∀ i, BandCompatible (φ i) (b i) (bG i) (η i)] :
    BandCompatible (Fan.IsLimit.lift hc' fun i ↦ c.proj i ≫ φ i) (AbelianBanding.pi b hc)
      (AbelianBanding.pi bG hc') (piMap η) :=
  have (i : I) : BandCompatible (c.proj i ≫ φ i) (AbelianBanding.pi b hc) (bG i) (π F i ≫ η i) :=
    BandCompatible.comp (b i) _ _ _ _
  bandCompatible_lift bG hc' (AbelianBanding.pi b hc) _ _

/-- The product of band-preserving transformations preserves the product bands. -/
instance bandPreserving_piMap (bG : ∀ i, (G i).AbelianBanding J (A i)) (η : ∀ i, F i ⟶ G i)
    [∀ i, BandPreserving (b i) (bG i) (η i)] :
    BandPreserving (AbelianBanding.pi b hc) (AbelianBanding.pi bG hc) (piMap η) := by
  have h := bandCompatible_piMap b hc bG hc (fun i ↦ 𝟙 (A i)) η
  rwa [Fan.IsLimit.hom_ext hc (Fan.IsLimit.lift hc fun i ↦ c.proj i ≫ 𝟙 (A i)) (𝟙 c.pt)
    fun i ↦ by simp [Fan.IsLimit.fac],
    bandCompatible_id_iff] at h

/-- **Functoriality of the product of banded pseudofunctors**: the functor sending a family of
band-preserving transformations `F i ⟶ G i` to its product `pi F ⟶ pi G`, and a family of
modifications to its product. -/
-- Exposed so that the endpoints of the product of modifications are definitionally the products.
@[expose, simps]
noncomputable def piMapFunctor (bG : ∀ i, (G i).AbelianBanding J (A i)) :
    (∀ i, BandedMorphism.HomCategory (b i) (bG i)) ⥤
      BandedMorphism.HomCategory (AbelianBanding.pi b hc) (AbelianBanding.pi bG hc) where
  obj η := .mk (piMap fun i ↦ (η i).obj)
  map m := ObjectProperty.homMk (piMap₂ fun i ↦ (m i).hom)
  map_id _ := ObjectProperty.hom_ext _ (piMap₂_id _)
  map_comp _ _ := ObjectProperty.hom_ext _ (piMap₂_comp _ _)

/-- **Compatibility with the addition.** For a finite family of pseudofunctors banded by the same
sheaf `A`, a transformation `η` from the product to an `A`-banded pseudofunctor is compatible with
the addition `∑ i, p i : P ⟶ A` of a power `P` of `A` with projections `p i` if and only if it sends
the family of the band automorphisms of sections `a i` of `A` to the band automorphism of their
sum. -/
theorem bandCompatible_sum_iff [Fintype I] {A : Sheaf J AddCommGrpCat.{max w t}}
    (b : ∀ i, (F i).AbelianBanding J A) {P : Sheaf J AddCommGrpCat.{max w t}} {p : I → (P ⟶ A)}
    (hc : IsLimit (Fan.mk P p))
    {H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}} (bH : H.AbelianBanding J A)
    (η : TauCeti.Stack.pi F ⟶ H) :
    BandCompatible (∑ i, p i) (AbelianBanding.pi b hc) bH η ↔
      ∀ (U : C) (x : (TauCeti.Stack.pi F).obj (.mk (op U))) (a : I → A.obj.obj (op U)),
        (η.app (.mk (op U))).toFunctor.map (X := x) (Y := x)
            (fun i ↦ ((b i).mulEquiv U (x i) (.ofAdd (a i))).asIso.hom) =
          (bH.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x) (.ofAdd (∑ i, a i))).asIso.hom := by
  rw [bandCompatible_iff_map_mulEquiv_hom]
  refine forall₂_congr fun U x ↦ ?_
  -- Sections `s` of `P` are the families `e s` of sections of `A`.
  let e := Sheaf.fanSectionsAddEquiv hc (op U)
  have he (s : P.obj.obj (op U)) (i : I) : e s i = (p i).hom.app (op U) s :=
    Sheaf.fanSectionsAddEquiv_apply hc (op U) s i
  have hsum (s : P.obj.obj (op U)) : (∑ i, p i).hom.app (op U) s = ∑ i, e s i := by
    have h := congrArg (fun f ↦ f s) ((sheafToPresheaf J AddCommGrpCat.{max w t} ⋙
      (evaluation _ _).obj (op U)).map_sum p Finset.univ)
    simpa [he, AddCommGrpCat.sum_apply] using h
  have hband (s : P.obj.obj (op U)) :
      ((AbelianBanding.pi b hc).mulEquiv U x (.ofAdd s)).asIso.hom =
        fun i ↦ ((b i).mulEquiv U (x i) (.ofAdd (e s i))).asIso.hom := funext fun i ↦ by
    rw [he]
    exact AbelianBanding.pi_mulEquiv_asIso_hom b hc U x _ i
  refine ⟨fun h a ↦ ?_, fun h s ↦ ?_⟩
  · have h' := h (.ofAdd (e.symm a))
    rw [hband, toAdd_ofAdd, hsum, AddEquiv.apply_symm_apply] at h'
    exact h'
  · obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective s
    rw [hband, toAdd_ofAdd, hsum]
    exact h _

section Over

variable {U : C}

section Fan

variable {cU : Fan fun i ↦ (J.overPullback AddCommGrpCat U).obj (A i)} (hcU : IsLimit cU)

/-- The equivalence from the restriction of the product to a slice to the product of the
restrictions is compatible with the comparison `u` of the restriction of the band `c.pt` with a
product `cU.pt` of the restrictions of the `A i`. -/
theorem bandCompatible_overEquivalence_hom
    (u : (J.overPullback AddCommGrpCat U).obj c.pt ⟶ cU.pt)
    (hu : ∀ i, u ≫ cU.proj i = (J.overPullback AddCommGrpCat U).map (c.proj i)) :
    BandCompatible u ((AbelianBanding.pi b hc).over U)
      (AbelianBanding.pi (fun i ↦ (b i).over U) hcU) (overEquivalence F U).hom :=
  (bandCompatible_iff_comp_π (fun i ↦ (b i).over U) hcU _ u _).2 fun i ↦ by
    rw [hu, overEquivalence_hom]
    exact .of_iso (liftCompπ
      (fun i ↦ (Over.forget U).op.toPseudofunctor.whiskerLeft (π F i)) i).symm

/-- The equivalence from the product of the restrictions to a slice to the restriction of the
product is compatible with the comparison `u` of a product `cU.pt` of the restrictions of the `A i`
with the restriction of the band `c.pt`. -/
theorem bandCompatible_overEquivalence_inv
    (u : cU.pt ⟶ (J.overPullback AddCommGrpCat U).obj c.pt)
    (hu : ∀ i, u ≫ (J.overPullback AddCommGrpCat U).map (c.proj i) = cU.proj i) :
    BandCompatible u (AbelianBanding.pi (fun i ↦ (b i).over U) hcU)
      ((AbelianBanding.pi b hc).over U) (overEquivalence F U).inv :=
  (bandCompatible_iff_map_mulEquiv_hom _ _ _).2 fun X x a ↦ funext fun i ↦ by
    rw [overEquivalence_inv_app_map, AbelianBanding.over_mulEquiv,
      AbelianBanding.pi_mulEquiv_asIso_hom (fun i ↦ (b i).over U) hcU]
    refine Eq.trans ?_ (AbelianBanding.pi_mulEquiv_asIso_hom b hc X.left x _ i).symm
    rw [← hu i, AbelianBanding.over_mulEquiv]
    -- The sections of `u ≫ (J.overPullback _ U).map (c.proj i)` over `X` are by definition those
    -- of `u` over `X` followed by those of `c.proj i` over `X.left`.
    rfl

end Fan

variable (hcU : IsLimit (Fan.mk ((J.overPullback AddCommGrpCat U).obj c.pt)
  fun i ↦ (J.overPullback AddCommGrpCat U).map (c.proj i)))

/-- **The product banding commutes with restriction to a slice**: the equivalence from the
restriction of the product to the product of the restrictions preserves the bands, for the
restriction to the slice of the fan of the `A i`. -/
theorem bandPreserving_overEquivalence_hom :
    BandPreserving ((AbelianBanding.pi b hc).over U)
      (AbelianBanding.pi (fun i ↦ (b i).over U) hcU) (overEquivalence F U).hom :=
  (bandCompatible_id_iff _).1
    (bandCompatible_overEquivalence_hom b hc hcU (𝟙 _) fun _ ↦ Category.id_comp _)

/-- The inverse of the equivalence from the restriction of the product to the product of the
restrictions preserves the bands. -/
theorem bandPreserving_overEquivalence_inv :
    BandPreserving (AbelianBanding.pi (fun i ↦ (b i).over U) hcU)
      ((AbelianBanding.pi b hc).over U) (overEquivalence F U).inv :=
  (bandCompatible_id_iff _).1
    (bandCompatible_overEquivalence_inv b hc hcU (𝟙 _) fun _ ↦ Category.id_comp _)

end Over

end TauCeti.Stack.pi

end
