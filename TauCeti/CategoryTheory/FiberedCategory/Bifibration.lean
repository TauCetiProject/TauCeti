/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.CommSq
public import TauCeti.CategoryTheory.FiberedCategory.Cocleavage
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-!
# Bifibration adjunctions and Beck–Chevalley comparisons

When a functor `p : 𝒳 ⥤ 𝒮` admits both a cleavage `L` and a cocleavage `K`, every morphism
`f : R ⟶ S` in `𝒮` induces a pushforward–pullback adjunction `K.pushforward f ⊣ L.pullback f`
between the fibres `Fiber p R` and `Fiber p S`. The unit and counit are determined by factoring
cartesian and cocartesian lifts against each other, and under the conjugate correspondence these
adjunctions match the identity, composition, and comparison isomorphisms of `K` and `L`.

When `p` is fibred (`p.IsFibered`), a commutative square `h ≫ q = f ≫ u` in `𝒮` induces a
canonical comparison isomorphism between the composite pullback functors and hence, as its mate,
the Beck–Chevalley natural transformation
`beckChevalley K L sq : L.pullback h ⋙ K.pushforward f ⟶ K.pushforward q ⋙ L.pullback u`.
We characterize `beckChevalley K L sq` by its universal factorization property, show that when `p`
is also opfibred (`p.op.IsFibered`) it agrees with the mate of the pushforward square isomorphism,
prove compatibility with identity squares and horizontal and vertical pasting of commutative
squares, and prove independence of the chosen cleavage and cocleavage up to the canonical
comparison isomorphisms.

## Main declarations

* `CategoryTheory.Functor.pushforwardPullbackAdjunction`: the adjunction
  `K.pushforward f ⊣ L.pullback f`.
* `CategoryTheory.Functor.Cleavage.pullbackCommSqIso` and
  `CategoryTheory.Functor.Cocleavage.pushforwardCommSqIso`: the comparison isomorphisms attached
  to a commutative square.
* `CategoryTheory.Functor.beckChevalley`: the Beck–Chevalley transformation
  `L.pullback h ⋙ K.pushforward f ⟶ K.pushforward q ⋙ L.pullback u` for a commutative square
  `h ≫ q = f ≫ u`.
* `CategoryTheory.Functor.beckChevalley_app_fac` and
  `CategoryTheory.Functor.beckChevalley_app_uniq`: characterization of the components of
  `beckChevalley`.
* `CategoryTheory.Functor.beckChevalley_eq_mateEquiv_pushforwardCommSqIso`: agreement with the
  mate of the pushforward square isomorphism when `p` is also opfibred.
* `CategoryTheory.Functor.beckChevalley_horiz_id`, `CategoryTheory.Functor.beckChevalley_vert_id`,
  `CategoryTheory.Functor.beckChevalley_horiz_comp`, and
  `CategoryTheory.Functor.beckChevalley_vert_comp`: compatibility with identity squares and
  horizontal and vertical pasting.
* `CategoryTheory.Functor.beckChevalley_congr` and
  `CategoryTheory.Functor.isIso_beckChevalley_iff`: independence of the chosen cleavage and
  cocleavage.

## References

* [A. Grothendieck, M. Raynaud, *SGA 1*](https://arxiv.org/abs/math/0206203), Exposé VI
* [B. Jacobs, *Categorical Logic and Type Theory*](https://doi.org/10.1016/S0049-237X(99)80001-2),
  §§1.9, 9.1
* [M. Shulman, *Framed bicategories and monoidal fibrations*](https://arxiv.org/abs/0706.1286),
  §§4–5
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Category Bicategory Fiber Adjunction Opposite

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

/-! ### The pushforward–pullback adjunction -/

section Adjunction

variable (K : p.Cocleavage) (L : p.Cleavage)

/-- For a functor `p : 𝒳 ⥤ 𝒮` equipped with a cocleavage `K` and a cleavage `L`, pushforward
along `f : R ⟶ S` is left adjoint to pullback along `f`. -/
noncomputable def pushforwardPullbackAdjunction {R S : 𝒮} (f : R ⟶ S) :
    K.pushforward f ⊣ L.pullback f :=
  Adjunction.mkOfHomEquiv
    { homEquiv a b := (K.homEquiv f).trans (L.homEquiv f).symm
      homEquiv_naturality_left_symm _ _ := by
        dsimp only [Cocleavage.pushforward, Cleavage.pullback]
        apply K.hom_ext
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Cocleavage.homEquiv_symm_apply,
          Cocleavage.desc_fac, Cleavage.homEquiv_apply_coe, Functor.map_comp, Category.assoc,
          Cocleavage.desc_fac_assoc]
      homEquiv_naturality_right _ _ := by
        dsimp only [Cocleavage.pushforward, Cleavage.pullback]
        apply L.hom_ext
        simp only [Equiv.trans_apply, Cleavage.homEquiv_symm_apply, Cocleavage.homEquiv_apply_coe,
          Functor.map_comp, Category.assoc, Cleavage.lift_fac, Cleavage.lift_fac_assoc] }

lemma pushforwardPullbackAdjunction_homEquiv {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R)
    (b : Fiber p S) :
    (pushforwardPullbackAdjunction K L f).homEquiv a b = (K.homEquiv f).trans (L.homEquiv f).symm :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) a) b

@[reassoc]
lemma pushforwardPullbackAdjunction_homEquiv_apply_fac {R S : 𝒮} (f : R ⟶ S) {a : Fiber p R}
    {b : Fiber p S} (ψ : (K.pushforward f).obj a ⟶ b) :
    fiberInclusion.map ((pushforwardPullbackAdjunction K L f).homEquiv a b ψ) ≫ L.hom f b =
      K.hom f a ≫ fiberInclusion.map ψ := by
  dsimp only [Cocleavage.pushforward] at ψ
  rw [pushforwardPullbackAdjunction_homEquiv, Equiv.trans_apply, Cleavage.homEquiv_symm_apply,
    Cleavage.lift_fac, Cocleavage.homEquiv_apply_coe]

@[reassoc]
lemma pushforwardPullbackAdjunction_homEquiv_symm_apply_fac {R S : 𝒮} (f : R ⟶ S) {a : Fiber p R}
    {b : Fiber p S} (ψ : a ⟶ (L.pullback f).obj b) :
    K.hom f a ≫ fiberInclusion.map (((pushforwardPullbackAdjunction K L f).homEquiv a b).symm ψ) =
      fiberInclusion.map ψ ≫ L.hom f b := by
  dsimp only [Cleavage.pullback] at ψ
  rw [pushforwardPullbackAdjunction_homEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Cocleavage.homEquiv_symm_apply, Cocleavage.desc_fac, Cleavage.homEquiv_apply_coe]

@[reassoc (attr := simp)]
lemma pushforwardPullbackAdjunction_unit_app_fac {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) :
    fiberInclusion.map ((pushforwardPullbackAdjunction K L f).unit.app a) ≫ L.hom f (K.obj f a) =
      K.hom f a := by
  have hu : (pushforwardPullbackAdjunction K L f).homEquiv a ((K.pushforward f).obj a) (𝟙 _) =
      (pushforwardPullbackAdjunction K L f).unit.app a := by
    rw [Adjunction.homEquiv_unit, Functor.map_id]
    exact Category.comp_id _
  have hfac := pushforwardPullbackAdjunction_homEquiv_apply_fac K L f
    (𝟙 ((K.pushforward f).obj a))
  dsimp only [Cocleavage.pushforward] at hu hfac
  rwa [hu, Functor.map_id, Category.comp_id] at hfac

@[reassoc (attr := simp)]
lemma pushforwardPullbackAdjunction_counit_app_fac {R S : 𝒮} (f : R ⟶ S) (b : Fiber p S) :
    K.hom f (L.obj f b) ≫ fiberInclusion.map ((pushforwardPullbackAdjunction K L f).counit.app b) =
      L.hom f b := by
  have hc : ((pushforwardPullbackAdjunction K L f).homEquiv ((L.pullback f).obj b) b).symm
      (𝟙 _) = (pushforwardPullbackAdjunction K L f).counit.app b := by
    simp only [Adjunction.homEquiv_counit, Functor.map_id, Category.id_comp]
  have hfac := pushforwardPullbackAdjunction_homEquiv_symm_apply_fac K L f
    (𝟙 ((L.pullback f).obj b))
  dsimp only [Cleavage.pullback] at hc hfac
  rwa [hc, Functor.map_id, Category.id_comp] at hfac

/-- The conjugate of `(K.pushforwardId R).symm` under `pushforwardPullbackAdjunction` and the
identity adjunction is `L.pullbackId R`. -/
lemma conjugateIsoEquiv_pushforwardId (R : 𝒮) :
    conjugateIsoEquiv (pushforwardPullbackAdjunction K L (𝟙 R)) Adjunction.id
        (K.pushforwardId R).symm =
      L.pullbackId R := by
  refine Iso.ext (NatTrans.ext (funext fun a ↦ Fiber.hom_ext ?_))
  dsimp only [Cocleavage.pushforward, Cleavage.pullback]
  simp

/-- The conjugate of `K.pushforwardIso K' f` under `pushforwardPullbackAdjunction` is
`L'.pullbackIso L f`. -/
lemma conjugateIsoEquiv_pushforwardIso (K' : p.Cocleavage) (L' : p.Cleavage) {R S : 𝒮}
    (f : R ⟶ S) :
    conjugateIsoEquiv (pushforwardPullbackAdjunction K' L' f) (pushforwardPullbackAdjunction K L f)
        (K.pushforwardIso K' f) =
      L'.pullbackIso L f := by
  refine Iso.ext (NatTrans.ext (funext fun b ↦ L.hom_ext ?_))
  dsimp only [Cocleavage.pushforward, Cleavage.pullback]
  simp

/-- The conjugate of `(K.pushforwardComp' f g fg h).symm` under `pushforwardPullbackAdjunction` is
`L.pullbackComp' f g fg h`. -/
lemma conjugateIsoEquiv_pushforwardComp' [p.IsFibered] [p.op.IsFibered] {R S T : 𝒮} (f : R ⟶ S)
    (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) :
    conjugateIsoEquiv (pushforwardPullbackAdjunction K L fg)
        ((pushforwardPullbackAdjunction K L f).comp (pushforwardPullbackAdjunction K L g))
        (K.pushforwardComp' f g fg h).symm =
      L.pullbackComp' f g fg h := by
  refine Iso.ext (NatTrans.ext (funext fun a ↦ ?_))
  have := L.isCartesian_hom_comp_hom f g fg h a
  apply hom_ext_of_isCartesian fg (L.hom f (L.obj g a) ≫ L.hom g a)
  dsimp only [Functor.comp_obj, Cocleavage.pushforward, Cleavage.pullback]
  simp

end Adjunction

/-! ### Square comparison isomorphisms for pullbacks and pushforwards -/

section CommSqIso

variable {R' R S' S : 𝒮} {h : R' ⟶ R} {f : R' ⟶ S'} {q : R ⟶ S} {u : S' ⟶ S}
  (sq : CommSq h f q u)

/-- For a commutative square `h ≫ q = f ≫ u`, the canonical isomorphism
`L.pullback q ⋙ L.pullback h ≅ L.pullback u ⋙ L.pullback f`. -/
noncomputable def Cleavage.pullbackCommSqIso [p.IsFibered] (L : p.Cleavage) :
    L.pullback q ⋙ L.pullback h ≅ L.pullback u ⋙ L.pullback f :=
  (L.pullbackComp' h q (f ≫ u) sq.w).symm ≪≫ L.pullbackComp' f u (f ≫ u) rfl

@[reassoc (attr := simp)]
lemma Cleavage.pullbackCommSqIso_hom_app_fac [p.IsFibered] (L : p.Cleavage) (a : Fiber p S) :
    fiberInclusion.map ((L.pullbackCommSqIso sq).hom.app a) ≫ L.hom f (L.obj u a) ≫ L.hom u a =
      L.hom h (L.obj q a) ≫ L.hom q a := by
  simp [Cleavage.pullbackCommSqIso]

@[reassoc (attr := simp)]
lemma Cleavage.pullbackCommSqIso_inv_app_fac [p.IsFibered] (L : p.Cleavage) (a : Fiber p S) :
    fiberInclusion.map ((L.pullbackCommSqIso sq).inv.app a) ≫ L.hom h (L.obj q a) ≫ L.hom q a =
      L.hom f (L.obj u a) ≫ L.hom u a := by
  simp [Cleavage.pullbackCommSqIso]

private lemma eqToHom_comp_cleavage_hom (L : p.Cleavage) {R S : 𝒮} {f₁ f₂ : R ⟶ S} (hf : f₁ = f₂)
    (a : Fiber p S) :
    eqToHom (congrArg (fun g ↦ fiberInclusion.obj (L.obj g a)) hf) ≫ L.hom f₂ a = L.hom f₁ a := by
  subst hf
  simp

private lemma cocleavage_hom_comp_eqToHom (K : p.Cocleavage) {R S : 𝒮} {f₁ f₂ : R ⟶ S}
    (hf : f₁ = f₂) (a : Fiber p R) :
    K.hom f₁ a ≫ eqToHom (congrArg (fun g ↦ fiberInclusion.obj (K.obj g a)) hf) = K.hom f₂ a := by
  subst hf
  simp

/-- `Cat.Hom.isoMk (L.pullbackCommSqIso sq)` agrees with `L.pseudofunctor.isoMapOfCommSq` on the
corresponding commutative square in `LocallyDiscrete 𝒮ᵒᵖ`. -/
lemma Cleavage.pullbackCommSqIso_eq_isoMapOfCommSq [p.IsFibered] (L : p.Cleavage) :
    Cat.Hom.isoMk (L.pullbackCommSqIso sq) =
      L.pseudofunctor.isoMapOfCommSq sq.op.flip.toLoc := by
  refine Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun a ↦ ?_)))
  have := L.isCartesian_hom_comp_hom f u (f ≫ u) rfl a
  apply hom_ext_of_isCartesian (f ≫ u) (L.hom f (L.obj u a) ≫ L.hom u a)
  rw [Pseudofunctor.isoMapOfCommSq, Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso]
  simp only [Cleavage.pullbackCommSqIso, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
    Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatTrans_comp]
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [Cleavage.pullbackComp'_hom_app_fac, Cleavage.pullbackComp'_inv_app_fac]
  erw [Cleavage.pullbackComp'_hom_app_fac]
  simp only [eqToIso, Cat.Hom₂.eqToHom_toNatTrans]
  erw [eqToHom_app, eqToHom_map, eqToHom_comp_cleavage_hom L sq.w a,
    Cleavage.pullbackComp'_inv_app_fac]
  rfl

/-- For a commutative square `h ≫ q = f ≫ u`, the canonical isomorphism
`K.pushforward f ⋙ K.pushforward u ≅ K.pushforward h ⋙ K.pushforward q`. -/
noncomputable def Cocleavage.pushforwardCommSqIso [p.op.IsFibered] (K : p.Cocleavage) :
    K.pushforward f ⋙ K.pushforward u ≅ K.pushforward h ⋙ K.pushforward q :=
  (K.pushforwardComp' f u (f ≫ u) rfl).symm ≪≫ K.pushforwardComp' h q (f ≫ u) sq.w

@[reassoc (attr := simp)]
lemma Cocleavage.pushforwardCommSqIso_hom_app_fac [p.op.IsFibered] (K : p.Cocleavage)
    (a : Fiber p R') :
    K.hom f a ≫ K.hom u (K.obj f a) ≫
        fiberInclusion.map ((K.pushforwardCommSqIso sq).hom.app a) =
      K.hom h a ≫ K.hom q (K.obj h a) := by
  simp [Cocleavage.pushforwardCommSqIso]

@[reassoc (attr := simp)]
lemma Cocleavage.pushforwardCommSqIso_inv_app_fac [p.op.IsFibered] (K : p.Cocleavage)
    (a : Fiber p R') :
    K.hom h a ≫ K.hom q (K.obj h a) ≫
        fiberInclusion.map ((K.pushforwardCommSqIso sq).inv.app a) =
      K.hom f a ≫ K.hom u (K.obj f a) := by
  simp [Cocleavage.pushforwardCommSqIso]

/-- `Cat.Hom.isoMk (K.pushforwardCommSqIso sq)` agrees with `K.pseudofunctor.isoMapOfCommSq` on the
corresponding commutative square in `LocallyDiscrete 𝒮`. -/
lemma Cocleavage.pushforwardCommSqIso_eq_isoMapOfCommSq [p.op.IsFibered] (K : p.Cocleavage) :
    Cat.Hom.isoMk (K.pushforwardCommSqIso sq) =
      K.pseudofunctor.isoMapOfCommSq sq.flip.toLoc := by
  refine Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun a ↦ ?_)))
  have hcomp := K.isCocartesian_hom_comp_hom f u (f ≫ u) rfl a
  apply hom_ext_of_isCocartesian (f ≫ u) (K.hom f a ≫ K.hom u (K.obj f a))
  rw [Pseudofunctor.isoMapOfCommSq, Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso]
  simp only [Cocleavage.pushforwardCommSqIso, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
    Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatTrans_comp]
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [Cocleavage.pushforwardComp'_inv_app_fac_assoc, Cocleavage.pushforwardComp'_hom_app_fac]
  erw [Cocleavage.pushforwardComp'_inv_app_fac_assoc]
  simp only [eqToIso, Cat.Hom₂.eqToHom_toNatTrans]
  erw [eqToHom_app, eqToHom_map]
  erw [← Category.assoc, cocleavage_hom_comp_eqToHom K sq.w.symm a,
    Cocleavage.pushforwardComp'_hom_app_fac]
  rfl

end CommSqIso

/-! ### Beck–Chevalley transformations -/

section BeckChevalley

variable (K : p.Cocleavage) (L : p.Cleavage) [p.IsFibered]
variable {R' R S' S : 𝒮} {h : R' ⟶ R} {f : R' ⟶ S'} {q : R ⟶ S} {u : S' ⟶ S}

/-- The canonical Beck–Chevalley transformation
`L.pullback h ⋙ K.pushforward f ⟶ K.pushforward q ⋙ L.pullback u` associated to a commutative
square `h ≫ q = f ≫ u`, defined as the mate of `L.pullbackCommSqIso sq`. -/
noncomputable def beckChevalley (sq : CommSq h f q u) :
    L.pullback h ⋙ K.pushforward f ⟶ K.pushforward q ⋙ L.pullback u :=
  (mateEquiv (pushforwardPullbackAdjunction K L q) (pushforwardPullbackAdjunction K L f)).symm
    (L.pullbackCommSqIso sq).hom

lemma mateEquiv_beckChevalley (sq : CommSq h f q u) :
    mateEquiv (pushforwardPullbackAdjunction K L q) (pushforwardPullbackAdjunction K L f)
        (beckChevalley K L sq) =
      (L.pullbackCommSqIso sq).hom :=
  (mateEquiv _ _).right_inv _

/-- The component of `beckChevalley K L sq` at `a : Fiber p R` is characterized by the square
relation `K.hom f (L.obj h a) ≫ φ ≫ L.hom u (K.obj q a) = L.hom h a ≫ K.hom q a`. -/
@[reassoc (attr := simp)]
lemma beckChevalley_app_fac (sq : CommSq h f q u) (a : Fiber p R) :
    K.hom f (L.obj h a) ≫ fiberInclusion.map ((beckChevalley K L sq).app a) ≫
        L.hom u (K.obj q a) =
      L.hom h a ≫ K.hom q a := by
  have hu : (L.pullback h).map ((pushforwardPullbackAdjunction K L q).unit.app a) ≫
        (L.pullbackCommSqIso sq).hom.app (K.obj q a) =
      (pushforwardPullbackAdjunction K L f).unit.app (L.obj h a) ≫
        (L.pullback f).map ((beckChevalley K L sq).app a) :=
    unit_mateEquiv_symm (pushforwardPullbackAdjunction K L q)
      (pushforwardPullbackAdjunction K L f) (L.pullbackCommSqIso sq).hom a
  dsimp only [Cocleavage.pushforward, Cleavage.pullback] at hu ⊢
  have hfac := congrArg (fun φ ↦ fiberInclusion.map φ ≫ L.hom f (L.obj u (K.obj q a)) ≫
    L.hom u (K.obj q a)) hu
  simpa using hfac.symm

/-- Uniqueness of the Beck–Chevalley component: any morphism in `Fiber p S'` satisfying the
cartesian–cocartesian square relation equals `(beckChevalley K L sq).app a`. -/
lemma beckChevalley_app_uniq (sq : CommSq h f q u) (a : Fiber p R)
    (τ : K.obj f (L.obj h a) ⟶ L.obj u (K.obj q a))
    (hτ : K.hom f (L.obj h a) ≫ fiberInclusion.map τ ≫ L.hom u (K.obj q a) =
      L.hom h a ≫ K.hom q a) :
    τ = (beckChevalley K L sq).app a := by
  apply K.hom_ext
  have _hlift : p.IsHomLift f (K.hom f (L.obj h a) ≫ fiberInclusion.map τ) := by
    simpa only [Category.comp_id] using
      (inferInstance : p.IsHomLift (f ≫ 𝟙 S') (K.hom f (L.obj h a) ≫ fiberInclusion.map τ))
  have _hlift' : p.IsHomLift f
      (K.hom f (L.obj h a) ≫ fiberInclusion.map ((beckChevalley K L sq).app a)) := by
    simpa only [Category.comp_id] using
      (inferInstance : p.IsHomLift (f ≫ 𝟙 S')
        (K.hom f (L.obj h a) ≫ fiberInclusion.map ((beckChevalley K L sq).app a)))
  exact IsStronglyCartesian.ext p u (L.hom u (K.obj q a)) f (by
    simp only [Category.assoc, hτ, beckChevalley_app_fac])

/-- When `p` is also opfibred, `beckChevalley K L sq` coincides with the mate of
`K.pushforwardCommSqIso sq`. -/
lemma beckChevalley_eq_mateEquiv_pushforwardCommSqIso [p.op.IsFibered] (sq : CommSq h f q u) :
    beckChevalley K L sq =
      mateEquiv (pushforwardPullbackAdjunction K L h) (pushforwardPullbackAdjunction K L u)
        (K.pushforwardCommSqIso sq).hom := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  symm
  apply beckChevalley_app_uniq
  dsimp only [Cocleavage.pushforward, Cleavage.pullback]
  simp [Category.assoc]

/-- The Beck–Chevalley transformation of a horizontally degenerate square is given by the identity
pullback isomorphisms. -/
lemma beckChevalley_horiz_id (f : R ⟶ S) (sq : CommSq (𝟙 R) f f (𝟙 S)) (a : Fiber p R) :
    (beckChevalley K L sq).app a =
      (K.pushforward f).map ((L.pullbackId R).hom.app a) ≫
        (L.pullbackId S).inv.app (K.obj f a) := by
  symm
  apply beckChevalley_app_uniq
  dsimp only [Cocleavage.pushforward, Cleavage.pullback]
  simp

/-- The Beck–Chevalley transformation of a vertically degenerate square is given by the identity
pushforward isomorphisms. -/
lemma beckChevalley_vert_id (h : R' ⟶ R) (sq : CommSq h (𝟙 R') (𝟙 R) h) (a : Fiber p R) :
    (beckChevalley K L sq).app a =
      (K.pushforwardId R').hom.app (L.obj h a) ≫
        (L.pullback h).map ((K.pushforwardId R).inv.app a) := by
  symm
  apply beckChevalley_app_uniq
  dsimp only [Cocleavage.pushforward, Cleavage.pullback]
  simp

/-- Horizontal pasting of Beck–Chevalley transformations. -/
lemma beckChevalley_horiz_comp {R'' S'' : 𝒮} {h₁ : R'' ⟶ R'} {h₂ : R' ⟶ R}
    {f' : R'' ⟶ S''} {m : R' ⟶ S'} {u₁ : S'' ⟶ S'} {u₂ : S' ⟶ S}
    (sq₁ : CommSq h₁ f' m u₁) (sq₂ : CommSq h₂ m q u₂) (sq : CommSq (h₁ ≫ h₂) f' q (u₁ ≫ u₂))
    (a : Fiber p R) :
    (beckChevalley K L sq).app a =
      (K.pushforward f').map ((L.pullbackComp h₁ h₂).hom.app a) ≫
        (beckChevalley K L sq₁).app (L.obj h₂ a) ≫
        (L.pullback u₁).map ((beckChevalley K L sq₂).app a) ≫
        (L.pullbackComp u₁ u₂).inv.app (K.obj q a) := by
  symm
  apply beckChevalley_app_uniq
  dsimp only [Cocleavage.pushforward, Cleavage.pullback]
  simp [Cleavage.pullbackComp'_hom_app_fac_assoc]

/-- Vertical pasting of Beck–Chevalley transformations when `p` is also opfibred. -/
lemma beckChevalley_vert_comp [p.op.IsFibered] {R'' S'' : 𝒮} {f₁ : R' ⟶ R''} {f₂ : R'' ⟶ S'}
    {q₁ : R ⟶ S''} {q₂ : S'' ⟶ S} {m : R'' ⟶ S''}
    (sq₁ : CommSq h f₁ q₁ m) (sq₂ : CommSq m f₂ q₂ u) (sq : CommSq h (f₁ ≫ f₂) (q₁ ≫ q₂) u)
    (a : Fiber p R) :
    (beckChevalley K L sq).app a =
      (K.pushforwardComp f₁ f₂).hom.app (L.obj h a) ≫
        (K.pushforward f₂).map ((beckChevalley K L sq₁).app a) ≫
        (beckChevalley K L sq₂).app (K.obj q₁ a) ≫
        (L.pullback u).map ((K.pushforwardComp q₁ q₂).inv.app a) := by
  symm
  apply beckChevalley_app_uniq
  dsimp only [Cocleavage.pushforward, Cleavage.pullback]
  simp

/-- Independence of `beckChevalley` from the choice of cocleavage and cleavage: changing `(K, L)`
to `(K', L')` conjugates `beckChevalley` by the canonical comparison isomorphisms. -/
lemma beckChevalley_congr (K' : p.Cocleavage) (L' : p.Cleavage) (sq : CommSq h f q u)
    (a : Fiber p R) :
    (K.pushforward f).map ((L.pullbackIso L' h).hom.app a) ≫
        (K.pushforwardIso K' f).hom.app (L'.obj h a) ≫
        (beckChevalley K' L' sq).app a =
      (beckChevalley K L sq).app a ≫
        (L.pullback u).map ((K.pushforwardIso K' q).hom.app a) ≫
        (L.pullbackIso L' u).hom.app (K'.obj q a) := by
  dsimp only [Cocleavage.pushforward, Cleavage.pullback]
  apply K.hom_ext
  have _hlift₁ : p.IsHomLift f
      (K.hom f (L.obj h a) ≫
        fiberInclusion.map ((K.pushforward f).map ((L.pullbackIso L' h).hom.app a) ≫
          (K.pushforwardIso K' f).hom.app (L'.obj h a) ≫
          (beckChevalley K' L' sq).app a)) := by
    simpa only [Category.comp_id] using
      (inferInstance : p.IsHomLift (f ≫ 𝟙 S')
        (K.hom f (L.obj h a) ≫
          fiberInclusion.map ((K.pushforward f).map ((L.pullbackIso L' h).hom.app a) ≫
            (K.pushforwardIso K' f).hom.app (L'.obj h a) ≫
            (beckChevalley K' L' sq).app a)))
  have _hlift₂ : p.IsHomLift f
      (K.hom f (L.obj h a) ≫
        fiberInclusion.map ((beckChevalley K L sq).app a ≫
          (L.pullback u).map ((K.pushforwardIso K' q).hom.app a) ≫
          (L.pullbackIso L' u).hom.app (K'.obj q a))) := by
    simpa only [Category.comp_id] using
      (inferInstance : p.IsHomLift (f ≫ 𝟙 S')
        (K.hom f (L.obj h a) ≫
          fiberInclusion.map ((beckChevalley K L sq).app a ≫
            (L.pullback u).map ((K.pushforwardIso K' q).hom.app a) ≫
            (L.pullbackIso L' u).hom.app (K'.obj q a))))
  apply IsStronglyCartesian.ext p u (L'.hom u (K'.obj q a)) f
  simp

/-- The Beck–Chevalley condition at an object `a` does not depend on the choice of cocleavage or
cleavage. -/
lemma isIso_beckChevalley_app_iff (K' : p.Cocleavage) (L' : p.Cleavage) (sq : CommSq h f q u)
    (a : Fiber p R) :
    IsIso ((beckChevalley K L sq).app a) ↔ IsIso ((beckChevalley K' L' sq).app a) := by
  have hc := beckChevalley_congr K L K' L' sq a
  constructor <;> intro _
  · have : IsIso ((K.pushforward f).map ((L.pullbackIso L' h).hom.app a) ≫
        (K.pushforwardIso K' f).hom.app (L'.obj h a) ≫ (beckChevalley K' L' sq).app a) := by
      rw [hc]
      infer_instance
    rw [← Category.assoc] at this
    exact IsIso.of_isIso_comp_left
      ((K.pushforward f).map ((L.pullbackIso L' h).hom.app a) ≫
        (K.pushforwardIso K' f).hom.app (L'.obj h a))
      ((beckChevalley K' L' sq).app a)
  · have : IsIso ((beckChevalley K L sq).app a ≫
        (L.pullback u).map ((K.pushforwardIso K' q).hom.app a) ≫
        (L.pullbackIso L' u).hom.app (K'.obj q a)) := by
      rw [← hc]
      infer_instance
    exact IsIso.of_isIso_comp_right ((beckChevalley K L sq).app a)
      ((L.pullback u).map ((K.pushforwardIso K' q).hom.app a) ≫
        (L.pullbackIso L' u).hom.app (K'.obj q a))

/-- Whether `beckChevalley K L sq` is a natural isomorphism does not depend on the choice of
cocleavage or cleavage. -/
lemma isIso_beckChevalley_iff (K' : p.Cocleavage) (L' : p.Cleavage) (sq : CommSq h f q u) :
    IsIso (beckChevalley K L sq) ↔ IsIso (beckChevalley K' L' sq) := by
  simp only [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' fun a ↦ isIso_beckChevalley_app_iff K L K' L' sq a

end BeckChevalley

end CategoryTheory.Functor
