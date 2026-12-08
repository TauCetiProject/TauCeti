/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Pulling back equivariant groupoid lifts along functors

Let `L : EquivariantGroupoidLift Γ actions` be a coherent equivariant lift of a family of
categorical actions of a monoid `H` along a category `Γ`, and let `ψ : Λ ⥤ Γ` be a functor. This
file constructs the pulled-back lift `L.pullback ψ`, a lift along `Λ` of the actions
`actions (ψ l)`. Its joint pseudofunctor is the composite of `L.joint` with
`ψ × 𝟭 : Λ × SingleObj H ⥤ Γ × SingleObj H`, and its fiber comparison at `l` is the fiber
comparison of `L` at `ψ l`, precomposed with `Pseudofunctor.restrictFiberPullback`. So the
pulled-back lift has the prescribed fibers and actions of `L` at the points of the image of `ψ`,
with the same component fiber equivalences.

The restriction of the composite pseudofunctor to the fiber `{l} × SingleObj H` sends `a : H` to
the value of `L.joint` at `(ψ.map (𝟙 l), a)`. This is equal, but not definitionally equal, to the
value at `(𝟙 (ψ l), a)` of the restriction of `L.joint` to the fiber `{ψ l} × SingleObj H`. The
strong transformation `Pseudofunctor.restrictFiberPullback` compares the two restrictions; its
components are identities and its naturality isomorphisms are induced by `ψ.map_id` and the
unitors.

The normalized transport data of `L.pullback ψ` on the prescribed fibers are those of `L` along
the image of `ψ`: the transport functor along `g` is `L.transport (ψ.map g)`, the composition
isomorphisms and the isomorphisms commuting transport with the actions are those of `L`, and the
unit isomorphism is that of `L` after identifying `ψ.map (𝟙 l)` with `𝟙 (ψ l)`.

Applied to a quasi-inverse `Λ ⥤ Γ` of an equivalence of parameter groupoids, this transports a
lift along the equivalence, as in the descent of the families of local categories from the
groupoid of opers to the groupoid of local systems.

## Main declarations

* `TauCeti.EquivariantGroupoidLift.pullback`: the pullback of a lift along a functor;
* `TauCeti.EquivariantGroupoidLift.pullback_fiberEquivalence`,
  `TauCeti.EquivariantGroupoidLift.pullback_transport`: the pullback has the same fiber
  equivalences, and its transport functors are those of `L` along `ψ`;
* `TauCeti.EquivariantGroupoidLift.pullback_transportComp`,
  `TauCeti.EquivariantGroupoidLift.pullback_transportId_hom_app`,
  `TauCeti.EquivariantGroupoidLift.pullback_transportCommIso`: its composition and unit
  isomorphisms of transport, and its isomorphisms commuting transport with the actions, are those
  of `L`.

## References

* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007): the families of local categories over
  the groupoid of local Langlands parameters, and their descent to local systems.
-/

public section

universe w v u₃ v₃ u₂ v₁ u₁

namespace TauCeti.EquivariantGroupoidLift

open CategoryTheory Bicategory CategoryTheory.Prod

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H]
  {Λ : Type u₃} [Category.{v₃} Λ]
  {actions : Γ → LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
  (L : EquivariantGroupoidLift Γ actions) (ψ : Λ ⥤ Γ)

/-- The pullback of a coherent equivariant lift `L` along a functor `ψ : Λ ⥤ Γ`: a lift along `Λ`
of the actions `actions (ψ l)`. Its joint pseudofunctor is the composite of `L.joint` with
`ψ × 𝟭 : Λ × SingleObj H ⥤ Γ × SingleObj H`, and its fiber comparison at `l` is the fiber
comparison of `L` at `ψ l`, precomposed with `Pseudofunctor.restrictFiberPullback`. -/
-- The body is exposed so that the fiber equivalences and transport functors of the pullback are
-- definitionally those of `L`, as stated by `pullback_fiberEquivalence` and `pullback_transport`.
@[expose] noncomputable def pullback : EquivariantGroupoidLift Λ (fun l ↦ actions (ψ.obj l)) where
  joint := (ψ.prod (𝟭 (SingleObj H))).toPseudofunctor.comp L.joint
  comparison l :=
    (Pseudofunctor.restrictFiberPullback L.joint ψ l).vcomp (L.comparison (ψ.obj l))
  isEquivalence_comparison l := L.isEquivalence_comparison (ψ.obj l)

/-- The joint pseudofunctor of the pullback along `ψ` is the composite of `L.joint` with
`ψ × 𝟭`. -/
lemma pullback_joint :
    (L.pullback ψ).joint = (ψ.prod (𝟭 (SingleObj H))).toPseudofunctor.comp L.joint :=
  rfl

/-- The fiber comparison of the pullback along `ψ` at `l` is the fiber comparison of `L` at `ψ l`,
precomposed with `Pseudofunctor.restrictFiberPullback`. -/
lemma pullback_comparison (l : Λ) :
    (L.pullback ψ).comparison l =
      (Pseudofunctor.restrictFiberPullback L.joint ψ l).vcomp (L.comparison (ψ.obj l)) :=
  rfl

/-- The forward naturality 2-morphism of `(L.pullback ψ).comparison l` expands via
`Pseudofunctor.restrictFiberPullback_vcomp_naturality_hom`. -/
lemma pullback_comparison_naturality_hom (l : Λ)
    {a b : LocallyDiscrete (SingleObj H)} (f : a ⟶ b) :
    (((L.pullback ψ).comparison l).naturality f).hom =
      (α_ _ (𝟙 (L.joint.obj ⟨(ψ.obj l, b.as)⟩)) ((L.comparison (ψ.obj l)).app b)).inv ≫
        (ρ_ _ ≪≫ eqToIso (Pseudofunctor.restrictFiber_comp_prod_map L.joint ψ l f) ≪≫
          (λ_ _).symm).hom ▷ (L.comparison (ψ.obj l)).app b ≫
        (α_ (𝟙 (L.joint.obj ⟨(ψ.obj l, a.as)⟩)) _ ((L.comparison (ψ.obj l)).app b)).hom ≫
        𝟙 (L.joint.obj ⟨(ψ.obj l, a.as)⟩) ◁ ((L.comparison (ψ.obj l)).naturality f).hom ≫
        (α_ (𝟙 (L.joint.obj ⟨(ψ.obj l, a.as)⟩)) ((L.comparison (ψ.obj l)).app a)
          ((actions (ψ.obj l)).map f)).inv :=
  Pseudofunctor.restrictFiberPullback_vcomp_naturality_hom L.joint ψ l (L.comparison (ψ.obj l)) f

/-- The fiber equivalences of the pullback along `ψ` are those of `L` at the image of `ψ`. -/
@[simp]
lemma pullback_fiberEquivalence (l : Λ) :
    (L.pullback ψ).fiberEquivalence l = L.fiberEquivalence (ψ.obj l) :=
  rfl

/-- The joint functors `F (g, 1)` of the pullback along `ψ` are those of `L` at `ψ.map g`. -/
@[simp]
lemma pullback_jointMap {l l' : Λ} (g : l ⟶ l') :
    (L.pullback ψ).jointMap g = L.jointMap (ψ.map g) :=
  rfl

/-- The joint functors `F (𝟙 l, a)` of the pullback along `ψ` are those of `L` at `ψ l`; they are
equal, but not definitionally equal, since `ψ.map (𝟙 l)` is not definitionally `𝟙 (ψ l)`. -/
lemma pullback_jointAct (l : Λ) (a : SingleObj.star H ⟶ SingleObj.star H) :
    (L.pullback ψ).jointAct l a = L.jointAct (ψ.obj l) a :=
  congrArg Cat.Hom.toFunctor (Pseudofunctor.restrictFiber_comp_prod_map L.joint ψ l a.toLoc)

/-- The transport functors of the pullback along `ψ` are those of `L` along the image of `ψ`. -/
@[simp]
lemma pullback_transport {l l' : Λ} (g : l ⟶ l') :
    (L.pullback ψ).transport g = L.transport (ψ.map g) :=
  rfl

/-! ### The unit and composition isomorphisms of transport -/

/-- The unit comparison of the joint functors of the pullback along `ψ` is the unit comparison
`mapId'` of `L.joint` at `ψ.map (𝟙 l)`. -/
@[simp]
lemma pullback_jointMapId (l : Λ) :
    (L.pullback ψ).jointMapId l = Cat.Hom.toNatIso
      (L.joint.mapId' (ψ.map (𝟙 l) ×ₘ 𝟙 (SingleObj.star H)).toLoc (by rw [ψ.map_id]; rfl)) := by
  ext Y
  exact ((L.pullback ψ).jointMapId_hom_app l Y).trans
    (congrArg (fun α ↦ Cat.Hom₂.toNatTrans α |>.app Y)
      (PrelaxFunctor.map₂_comp_map₂_assoc L.joint.toPrelaxFunctor _ _ _ _))

/-- The composition comparisons of the joint functors of the pullback along `ψ` are those of `L`
along the image of `ψ`. -/
@[simp]
lemma pullback_jointMapComp {l l' l'' : Λ} (g : l ⟶ l') (h : l' ⟶ l'') (gh : l ⟶ l'')
    (hgh : g ≫ h = gh) :
    (L.pullback ψ).jointMapComp g h gh hgh =
      L.jointMapComp (ψ.map g) (ψ.map h) (ψ.map gh) (by rw [← hgh, ψ.map_comp]) := by
  ext Y
  exact ((L.pullback ψ).jointMapComp_hom_app g h gh hgh Y).trans
    ((congrArg (fun α ↦ Cat.Hom₂.toNatTrans α |>.app Y)
      (PrelaxFunctor.map₂_comp_map₂_assoc L.joint.toPrelaxFunctor _ _ _ _)).trans
        (L.jointMapComp_hom_app _ _ _ _ Y).symm)

/-- The composition isomorphisms of transport for the pullback along `ψ` are those of `L`
along the image of `ψ`. -/
@[simp]
lemma pullback_transportComp {l l' l'' : Λ} (g : l ⟶ l') (h : l' ⟶ l'') (gh : l ⟶ l'')
    (hgh : g ≫ h = gh) :
    (L.pullback ψ).transportComp g h gh hgh =
      L.transportComp (ψ.map g) (ψ.map h) (ψ.map gh) (by rw [← hgh, ψ.map_comp]) := by
  ext X
  simp only [transportComp_hom_app, pullback_fiberEquivalence, pullback_jointMapComp]
  -- The two sides differ only in the joint functors `F (ψ.map g, 1)` of the pullback, which are
  -- definitionally the joint functors of `L`.
  rfl

-- The unit isomorphism of transport along an arrow `x` equal to an identity, stated through the
-- unit comparison `mapId'` of the joint pseudofunctor at `x`.
private lemma map_mapId'_comp_counit {p : Γ} (x : p ⟶ p) (hx : x = 𝟙 p) (X : fiber actions p) :
    (L.fiberEquivalence p).functor.map
        ((L.joint.mapId' (x ×ₘ 𝟙 (SingleObj.star H)).toLoc (by rw [hx]; rfl)).hom.toNatTrans.app
          ((L.fiberEquivalence p).inverse.obj X)) ≫ (L.fiberEquivalence p).counit.app X =
      eqToHom (by rw [hx] : (L.transport x).obj X = (L.transport (𝟙 p)).obj X) ≫
        (L.transportId p).hom.app X := by
  subst hx
  rw [eqToHom_refl, Category.id_comp, transportId_hom_app, jointMapId_hom_app]

/-- The unit isomorphism of transport for the pullback along `ψ` is the unit isomorphism of `L`
at `ψ l`, after identifying `ψ.map (𝟙 l)` with `𝟙 (ψ l)`. -/
lemma pullback_transportId_hom_app (l : Λ) (X : fiber actions (ψ.obj l)) :
    ((L.pullback ψ).transportId l).hom.app X =
      eqToHom (by rw [pullback_transport, ψ.map_id]) ≫ (L.transportId (ψ.obj l)).hom.app X := by
  refine ((L.pullback ψ).transportId_hom_app l X).trans ?_
  simp only [pullback_fiberEquivalence, pullback_jointMapId]
  exact L.map_mapId'_comp_counit (ψ.map (𝟙 l)) (ψ.map_id l) X

/-! ### Commuting transport with the actions -/

/-- The naturality isomorphisms of the fiber comparisons of the pullback along `ψ` are those of
`L` at `ψ l`, after identifying `ψ.map (𝟙 l)` with `𝟙 (ψ l)`. -/
lemma pullback_comparisonNaturality_hom_app (l : Λ) (a : SingleObj.star H ⟶ SingleObj.star H)
    (Y : L.jointFiber (ψ.obj l)) :
    ((L.pullback ψ).comparisonNaturality l a).hom.app Y =
      (L.fiberEquivalence (ψ.obj l)).functor.map (eqToHom (by rw [ψ.map_id] :
          (L.joint.map (ψ.map (𝟙 l) ×ₘ a).toLoc).toFunctor.obj Y =
            (L.jointAct (ψ.obj l) a).obj Y)) ≫
        (L.comparisonNaturality (ψ.obj l) a).hom.app Y := by
  refine ((L.pullback ψ).comparisonNaturality_hom_app l a Y).trans ?_
  refine (Pseudofunctor.StrongTrans.comp_naturality_hom_app
    (Pseudofunctor.restrictFiberPullback L.joint ψ l) (L.comparison (ψ.obj l)) a.toLoc Y).trans ?_
  rw [Pseudofunctor.restrictFiberPullback_naturality]
  exact congrArg₂ (· ≫ ·)
    (congrArg ((L.comparison (ψ.obj l)).app ⟨SingleObj.star H⟩).toFunctor.map
      (Cat.rightUnitor_trans_leftUnitor_symm_eqToIso_hom_app
        (Pseudofunctor.restrictFiber_comp_prod_map L.joint ψ l a.toLoc) Y))
    (L.comparisonNaturality_hom_app (ψ.obj l) a Y).symm

/-- The inverses of the naturality isomorphisms of the fiber comparisons of the pullback along
`ψ` are those of `L` at `ψ l`, after identifying `ψ.map (𝟙 l)` with `𝟙 (ψ l)`. -/
lemma pullback_comparisonNaturality_inv_app (l : Λ) (a : SingleObj.star H ⟶ SingleObj.star H)
    (Y : L.jointFiber (ψ.obj l)) :
    ((L.pullback ψ).comparisonNaturality l a).inv.app Y =
      (L.comparisonNaturality (ψ.obj l) a).inv.app Y ≫
        (L.fiberEquivalence (ψ.obj l)).functor.map (eqToHom (by rw [ψ.map_id] :
          (L.jointAct (ψ.obj l) a).obj Y =
            (L.joint.map (ψ.map (𝟙 l) ×ₘ a).toLoc).toFunctor.obj Y)) := by
  refine ((L.pullback ψ).comparisonNaturality_inv_app l a Y).trans ?_
  refine (Pseudofunctor.StrongTrans.comp_naturality_inv_app
    (Pseudofunctor.restrictFiberPullback L.joint ψ l) (L.comparison (ψ.obj l)) a.toLoc Y).trans ?_
  rw [Pseudofunctor.restrictFiberPullback_naturality]
  exact congrArg₂ (· ≫ ·)
    (L.comparisonNaturality_inv_app (ψ.obj l) a Y).symm
    (congrArg ((L.comparison (ψ.obj l)).app ⟨SingleObj.star H⟩).toFunctor.map
      (Cat.rightUnitor_trans_leftUnitor_symm_eqToIso_inv_app
        (Pseudofunctor.restrictFiber_comp_prod_map L.joint ψ l a.toLoc) Y))

/-- The commuting isomorphisms of the joint functors of the pullback along `ψ` are those of `L`
along the image of `ψ`, after identifying `ψ.map (𝟙 l)` with `𝟙 (ψ l)`. -/
lemma pullback_jointActCommIso_hom_app {l l' : Λ} (g : l ⟶ l')
    (a : SingleObj.star H ⟶ SingleObj.star H) (Y : L.jointFiber (ψ.obj l)) :
    ((L.pullback ψ).jointActCommIso g a).hom.app Y =
      (L.jointMap (ψ.map g)).map (eqToHom (by rw [ψ.map_id] :
          (L.joint.map (ψ.map (𝟙 l) ×ₘ a).toLoc).toFunctor.obj Y =
            (L.jointAct (ψ.obj l) a).obj Y)) ≫
        (L.jointActCommIso (ψ.map g) a).hom.app Y ≫ eqToHom (by rw [ψ.map_id] :
          (L.jointAct (ψ.obj l') a).obj ((L.jointMap (ψ.map g)).obj Y) =
            (L.joint.map (ψ.map (𝟙 l') ×ₘ a).toLoc).toFunctor.obj
              ((L.jointMap (ψ.map g)).obj Y)) :=
  ((L.pullback ψ).jointActCommIso_hom_app g a Y).trans
    ((congrArg₂ (· ≫ ·) (congrArg (fun α ↦ Cat.Hom₂.toNatTrans α |>.app Y)
      ((Category.assoc _ _ _).trans
        (whisker_eq _ (PrelaxFunctor.map₂_comp_map₂ L.joint.toPrelaxFunctor _ _ _))))
      (congrArg (fun α ↦ Cat.Hom₂.toNatTrans α |>.app Y)
        (PrelaxFunctor.map₂_comp_map₂_assoc L.joint.toPrelaxFunctor _ _ _ _))).trans
      (L.mapComp'_inv_comp_mapComp'_hom_app (ψ.map g) _ _ (ψ.map_id l) (ψ.map_id l') a Y))

/-- The isomorphisms commuting transport with the actions for the pullback along `ψ` are those
of `L` along the image of `ψ`. -/
@[simp]
lemma pullback_transportCommIso {l l' : Λ} (g : l ⟶ l')
    (a : SingleObj.star H ⟶ SingleObj.star H) :
    (L.pullback ψ).transportCommIso g a = L.transportCommIso (ψ.map g) a := by
  ext X
  simp only [transportCommIso_hom_app, actInverseIso_hom_app, pullback_fiberEquivalence,
    pullback_jointMap, pullback_comparisonNaturality_hom_app]
  -- `simp` does not use the next two lemmas, whose objects match those of the goal only up to
  -- unfolding the pullback, so they are rewritten at the objects of the goal.
  rw [L.pullback_comparisonNaturality_inv_app ψ l a ((L.fiberEquivalence (ψ.obj l)).inverse.obj X),
    L.pullback_jointActCommIso_hom_app ψ g a ((L.fiberEquivalence (ψ.obj l)).inverse.obj X)]
  -- The correction terms `eqToHom` of `pullback_comparisonNaturality_inv_app` and
  -- `pullback_jointActCommIso_hom_app` cancel across the unit of the fiber comparison.
  have h {C D C' D' : Type _} [Category C] [Category D] [Category C'] [Category D'] (e : C ≌ D)
      (G : C ⥤ C') (e' : C' ⥤ D') {A B : C} (hAB : A = B) {P₁ P₂ : D} (u₁ : P₁ ⟶ P₂)
      (u₂ : P₂ ⟶ e.functor.obj A) {Q R : C'} (k : G.obj A ⟶ Q) (hQR : Q = R) {S : D'}
      (m : e'.obj Q ⟶ S) :
      e'.map (G.map (e.inverse.map (u₁ ≫ u₂ ≫ e.functor.map (eqToHom hAB)) ≫ e.unitInv.app B) ≫
          G.map (eqToHom hAB.symm) ≫ k ≫ eqToHom hQR) ≫ e'.map (eqToHom hQR.symm) ≫ m =
        e'.map (G.map (e.inverse.map (u₁ ≫ u₂) ≫ e.unitInv.app A) ≫ k) ≫ m := by
    subst hAB hQR
    simp
  exact h _ _ _ _ _ _ _ _ _

end TauCeti.EquivariantGroupoidLift
