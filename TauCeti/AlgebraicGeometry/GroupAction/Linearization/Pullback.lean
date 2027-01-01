/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Linearization
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-!
# Linearised sheaves pulled back along an invariant morphism

Let `G` be a monoid scheme over `S` acting on an `S`-scheme `X`, and let `p : X ⟶ Y` be a
`G`-invariant morphism: the action `a` and the projection `pr₂ : G × X ⟶ X` agree after `p`. The
target `Y` need not be an `S`-scheme. The pullback `p^* M` of a sheaf of modules on `Y` has a
canonical linearisation, the comparison `a^* p^* M ≅ pr₂^* p^* M`. This gives a functor from
sheaves of modules on `Y` to `G`-linearised sheaves of modules on `X`, which preserves
quasi-coherent, finite locally free and invertible sheaves.

## Main declarations

* `TauCeti.SchemeAction.Linearization.ofDescentData`: the linearisation given by a descent datum
  along `p`.
* `TauCeti.SchemeAction.Linearization.ofInvariant`: the canonical linearisation of `p^* M`.
* `TauCeti.SchemeAction.LinearizedModules.invariantPullback`: the functor `M ↦ p^* M` to
  linearised sheaves of modules.
* `TauCeti.SchemeAction.LinearizedQuasicoherentSheaf.invariantPullback`,
  `TauCeti.SchemeAction.LinearizedFiniteLocallyFreeSheaf.invariantPullback` and
  `TauCeti.SchemeAction.LinearizedInvertibleSheaf.invariantPullback`: its restrictions to
  quasi-coherent, finite locally free and invertible sheaves.
* `TauCeti.SchemeAction.LinearizedModules.invariantPullbackCompForgetIso`: forgetting the
  linearisation of `p^* M` leaves `p^* M`, also for the other three functors.
* `TauCeti.SchemeAction.LinearizedModules.invariantPullbackUnitIso`: the pullback of the structure
  sheaf is the structure sheaf with its trivial linearisation, also for the other three functors.

## References

* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*, in
  *Automorphic Forms, Shimura Varieties, and L-functions, Vol. I*, Perspectives in Mathematics 10,
  Academic Press (1990), Chapter III, Lemma 3.1(a): the functor `V ↦ π⁻¹ V` from vector bundles on
  the base of a torsor `π` to equivariant vector bundles on the torsor.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Scheme.Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.SchemeAction

variable {S : Scheme.{u}} {G : Over S} [MonObj G] {X : Over S} [ModObj G X]
  {Y : Scheme.{u}} (p : X.left ⟶ Y) (hp : γ[G,X].left ≫ p = (snd G X).left ≫ p)

/-- The linearisation given by a descent datum `D` along a `G`-invariant morphism `p : X ⟶ Y`: the
transition morphism `a^* M ≅ pr₂^* M` of `D` on `G × X`, where `M` is the sheaf of modules on `X`
underlying `D`. -/
def Linearization.ofDescentData {I : Type*} (D : modulesPseudofunctor.DescentData (fun _ : I ↦ p))
    (i : I) : Linearization G X (D.obj i) where
  iso := D.iso (γ[G,X].left ≫ p) γ[G,X].left (snd G X).left rfl hp.symm
  -- The proofs by tactics are elaborated last, so that the maps are those of the goal.
  cocycle := (modulesPullHom_comp_modulesPullHom_eq_iff _ _ _).mpr
    (D.pullHom_comp_pullHom_of_eq_hom (by exact hp) (by rfl) _ _ _ _ _ _)
  unit := (modulesPullHom_eq_id_iff _).mpr
    (D.pullHom_eq_id_of_eq_hom (by exact hp) (by rfl) _ _)

/-- The isomorphism of the linearisation given by a descent datum is its transition isomorphism. -/
@[simp]
lemma Linearization.ofDescentData_iso {I : Type*}
    (D : modulesPseudofunctor.DescentData (fun _ : I ↦ p)) (i : I) :
    (Linearization.ofDescentData (G := G) p hp D i).iso =
      D.iso (γ[G,X].left ≫ p) γ[G,X].left (snd G X).left rfl hp.symm :=
  (rfl)

/-- The canonical linearisation of the pullback `p^* M` along a `G`-invariant morphism
`p : X ⟶ Y`: the identification `a^* p^* M ≅ pr₂^* p^* M` coming from `a ≫ p = pr₂ ≫ p`. It is the
linearisation given by the canonical descent datum of `M`. -/
def Linearization.ofInvariant (M : Y.Modules) : Linearization G X ((pullback p).obj M) :=
  .ofDescentData p hp ((modulesPseudofunctor.toDescentData fun _ : Unit ↦ p).obj M) ()

/-- The isomorphism of the canonical linearisation of `p^* M` is the comparison
`a^* p^* M ≅ pr₂^* p^* M` of composite pullbacks. -/
@[simp]
lemma Linearization.ofInvariant_iso (M : Y.Modules) :
    (Linearization.ofInvariant (G := G) p hp M).iso = (pullbackCompIsoOfCommSq ⟨hp⟩).app M :=
  (Linearization.ofDescentData_iso p hp _ ()).trans
    (Iso.ext (modulesPseudofunctor_toDescentData_obj_hom (fun _ : Unit ↦ p) (i := ()) (j := ()) _
      rfl hp.symm M))

/-- Pullback of sheaves of modules along a `G`-invariant morphism `p : X ⟶ Y`, with values in the
`G`-linearised sheaves of modules on `X`. -/
@[expose, simps obj_obj obj_linearization]
def LinearizedModules.invariantPullback : Y.Modules ⥤ LinearizedModules G X where
  obj M := ⟨(pullback p).obj M, .ofInvariant p hp M⟩
  map f := homMk ((pullback p).map f) (by
    rw [Linearization.ofInvariant_iso, Linearization.ofInvariant_iso]
    exact ((pullbackCompIsoOfCommSq ⟨hp⟩).hom.naturality f).symm)
  map_id M := by ext1; simp
  map_comp f g := by ext1; simp

/-- The morphism of modules underlying the pullback of `f` is `p^* f`. -/
@[simp]
lemma LinearizedModules.invariantPullback_map_hom {M N : Y.Modules} (f : M ⟶ N) :
    ((LinearizedModules.invariantPullback (G := G) p hp).map f).hom = (pullback p).map f :=
  LinearizedModules.homMk_hom _ _

/-- Forgetting the linearisation of the pullback of a sheaf of modules leaves its pullback. -/
def LinearizedModules.invariantPullbackCompForgetIso :
    LinearizedModules.invariantPullback (G := G) p hp ⋙ LinearizedModules.forget G X ≅
      pullback p :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

@[simp]
lemma LinearizedModules.invariantPullbackCompForgetIso_hom_app (M : Y.Modules) :
    (LinearizedModules.invariantPullbackCompForgetIso (G := G) p hp).hom.app M = 𝟙 _ :=
  (rfl)

@[simp]
lemma LinearizedModules.invariantPullbackCompForgetIso_inv_app (M : Y.Modules) :
    (LinearizedModules.invariantPullbackCompForgetIso (G := G) p hp).inv.app M = 𝟙 _ :=
  (rfl)

/-- The pullback of the structure sheaf along an invariant morphism is the structure sheaf with
its trivial linearisation. -/
def LinearizedModules.invariantPullbackUnitIso :
    (LinearizedModules.invariantPullback (G := G) p hp).obj (𝟙_ Y.Modules) ≅
      LinearizedModules.trivial G X :=
  LinearizedModules.isoMk (pullbackObjUnitIso p) (by
    rw [invariantPullback_obj_linearization, Linearization.ofInvariant_iso,
      trivial_linearization, Linearization.trivial_iso]
    exact pullbackCompIsoOfCommSq_hom_app_unit_comp ⟨hp⟩)

/-- The morphism of modules underlying `invariantPullbackUnitIso` is `p^* 𝒪_Y ≅ 𝒪_X`. -/
@[simp]
lemma LinearizedModules.invariantPullbackUnitIso_hom_hom :
    (LinearizedModules.invariantPullbackUnitIso (G := G) p hp).hom.hom =
      (pullbackObjUnitIso p).hom :=
  LinearizedModules.isoMk_hom_hom _ _

/-- The morphism of modules underlying the inverse of `invariantPullbackUnitIso` is the inverse of
`p^* 𝒪_Y ≅ 𝒪_X`. -/
@[simp]
lemma LinearizedModules.invariantPullbackUnitIso_inv_hom :
    (LinearizedModules.invariantPullbackUnitIso (G := G) p hp).inv.hom =
      (pullbackObjUnitIso p).inv :=
  LinearizedModules.isoMk_inv_hom _ _

/-- Pullback of quasi-coherent sheaves along a `G`-invariant morphism `p : X ⟶ Y`, with values in
the `G`-linearised quasi-coherent sheaves on `X`. -/
@[expose]
def LinearizedQuasicoherentSheaf.invariantPullback :
    QuasicoherentSheaf Y ⥤ LinearizedQuasicoherentSheaf G X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ LinearizedModules.invariantPullback p hp)
    fun M ↦ isQuasicoherent_pullback p M.obj

/-- The linearised sheaf of modules underlying the pullback of `M` is the pullback of the sheaf of
modules underlying `M`. -/
@[simp]
lemma LinearizedQuasicoherentSheaf.invariantPullback_obj_obj (M : QuasicoherentSheaf Y) :
    ((LinearizedQuasicoherentSheaf.invariantPullback (G := G) p hp).obj M).obj =
      (LinearizedModules.invariantPullback p hp).obj M.obj :=
  rfl

/-- The morphism of linearised sheaves of modules underlying the pullback of `f` is the pullback
of the morphism of modules underlying `f`. -/
@[simp]
lemma LinearizedQuasicoherentSheaf.invariantPullback_map_hom {M N : QuasicoherentSheaf Y}
    (f : M ⟶ N) :
    ((LinearizedQuasicoherentSheaf.invariantPullback (G := G) p hp).map f).hom =
      (LinearizedModules.invariantPullback p hp).map f.hom :=
  rfl

/-- Forgetting the linearisation of the pullback of a quasi-coherent sheaf leaves its
pullback as a quasi-coherent sheaf. -/
def LinearizedQuasicoherentSheaf.invariantPullbackCompForgetIso :
    LinearizedQuasicoherentSheaf.invariantPullback (G := G) p hp ⋙
      LinearizedQuasicoherentSheaf.forget G X ≅ QuasicoherentSheaf.pullback p :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ ((QuasicoherentSheaf.pullbackCompιIso p).symm.app M))
    fun f ↦ ObjectProperty.hom_ext _
      ((congrArg (· ≫ _) (LinearizedModules.invariantPullback_map_hom p hp f.hom)).trans
        ((QuasicoherentSheaf.pullbackCompιIso p).inv.naturality f))

@[simp]
lemma LinearizedQuasicoherentSheaf.invariantPullbackCompForgetIso_hom_app_hom
    (M : QuasicoherentSheaf Y) :
    ((LinearizedQuasicoherentSheaf.invariantPullbackCompForgetIso (G := G) p hp).hom.app M).hom =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj p M).symm :=
  QuasicoherentSheaf.pullbackCompιIso_inv_app p M

@[simp]
lemma LinearizedQuasicoherentSheaf.invariantPullbackCompForgetIso_inv_app_hom
    (M : QuasicoherentSheaf Y) :
    ((LinearizedQuasicoherentSheaf.invariantPullbackCompForgetIso (G := G) p hp).inv.app M).hom =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj p M) :=
  QuasicoherentSheaf.pullbackCompιIso_hom_app p M

/-- The pullback of the structure sheaf along an invariant morphism is the structure sheaf with
its trivial linearisation, as linearised quasi-coherent sheaves. -/
def LinearizedQuasicoherentSheaf.invariantPullbackUnitIso :
    (LinearizedQuasicoherentSheaf.invariantPullback (G := G) p hp).obj
        (𝟙_ (QuasicoherentSheaf Y)) ≅
      LinearizedQuasicoherentSheaf.trivial G X :=
  ObjectProperty.isoMk _ (LinearizedModules.invariantPullbackUnitIso p hp)

/-- The morphism of linearised sheaves of modules underlying `invariantPullbackUnitIso` is the one
for sheaves of modules. -/
@[simp]
lemma LinearizedQuasicoherentSheaf.invariantPullbackUnitIso_hom_hom :
    (LinearizedQuasicoherentSheaf.invariantPullbackUnitIso (G := G) p hp).hom.hom =
      (LinearizedModules.invariantPullbackUnitIso p hp).hom :=
  (rfl)

/-- The morphism of linearised sheaves of modules underlying the inverse of
`invariantPullbackUnitIso` is the inverse of the one for sheaves of modules. -/
@[simp]
lemma LinearizedQuasicoherentSheaf.invariantPullbackUnitIso_inv_hom :
    (LinearizedQuasicoherentSheaf.invariantPullbackUnitIso (G := G) p hp).inv.hom =
      (LinearizedModules.invariantPullbackUnitIso p hp).inv :=
  (rfl)

/-- Pullback of finite locally free sheaves along a `G`-invariant morphism `p : X ⟶ Y`, with values
in the `G`-linearised finite locally free sheaves on `X`. -/
@[expose]
def LinearizedFiniteLocallyFreeSheaf.invariantPullback :
    FiniteLocallyFreeSheaf Y ⥤ LinearizedFiniteLocallyFreeSheaf G X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ LinearizedModules.invariantPullback p hp)
    fun M ↦ isFiniteLocallyFree_pullback p M.property

/-- The linearised sheaf of modules underlying the pullback of `M` is the pullback of the sheaf of
modules underlying `M`. -/
@[simp]
lemma LinearizedFiniteLocallyFreeSheaf.invariantPullback_obj_obj (M : FiniteLocallyFreeSheaf Y) :
    ((LinearizedFiniteLocallyFreeSheaf.invariantPullback (G := G) p hp).obj M).obj =
      (LinearizedModules.invariantPullback p hp).obj M.obj :=
  rfl

/-- The morphism of linearised sheaves of modules underlying the pullback of `f` is the pullback
of the morphism of modules underlying `f`. -/
@[simp]
lemma LinearizedFiniteLocallyFreeSheaf.invariantPullback_map_hom {M N : FiniteLocallyFreeSheaf Y}
    (f : M ⟶ N) :
    ((LinearizedFiniteLocallyFreeSheaf.invariantPullback (G := G) p hp).map f).hom =
      (LinearizedModules.invariantPullback p hp).map f.hom :=
  rfl

/-- Forgetting the linearisation of the pullback of a finite locally free sheaf leaves its
pullback as a finite locally free sheaf. -/
def LinearizedFiniteLocallyFreeSheaf.invariantPullbackCompForgetIso :
    LinearizedFiniteLocallyFreeSheaf.invariantPullback (G := G) p hp ⋙
      LinearizedFiniteLocallyFreeSheaf.forget G X ≅ FiniteLocallyFreeSheaf.pullback p :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ ((FiniteLocallyFreeSheaf.pullbackCompιIso p).symm.app M))
    fun f ↦ ObjectProperty.hom_ext _
      ((congrArg (· ≫ _) (LinearizedModules.invariantPullback_map_hom p hp f.hom)).trans
        ((FiniteLocallyFreeSheaf.pullbackCompιIso p).inv.naturality f))

@[simp]
lemma LinearizedFiniteLocallyFreeSheaf.invariantPullbackCompForgetIso_hom_app_hom
    (M : FiniteLocallyFreeSheaf Y) :
    ((LinearizedFiniteLocallyFreeSheaf.invariantPullbackCompForgetIso (G := G) p hp).hom.app
      M).hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p M).symm :=
  FiniteLocallyFreeSheaf.pullbackCompιIso_inv_app p M

@[simp]
lemma LinearizedFiniteLocallyFreeSheaf.invariantPullbackCompForgetIso_inv_app_hom
    (M : FiniteLocallyFreeSheaf Y) :
    ((LinearizedFiniteLocallyFreeSheaf.invariantPullbackCompForgetIso (G := G) p hp).inv.app
      M).hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p M) :=
  FiniteLocallyFreeSheaf.pullbackCompιIso_hom_app p M

/-- The pullback of the structure sheaf along an invariant morphism is the structure sheaf with
its trivial linearisation, as linearised finite locally free sheaves. -/
def LinearizedFiniteLocallyFreeSheaf.invariantPullbackUnitIso :
    (LinearizedFiniteLocallyFreeSheaf.invariantPullback (G := G) p hp).obj
        (𝟙_ (FiniteLocallyFreeSheaf Y)) ≅
      LinearizedFiniteLocallyFreeSheaf.trivial G X :=
  ObjectProperty.isoMk _ (LinearizedModules.invariantPullbackUnitIso p hp)

/-- The morphism of linearised sheaves of modules underlying `invariantPullbackUnitIso` is the one
for sheaves of modules. -/
@[simp]
lemma LinearizedFiniteLocallyFreeSheaf.invariantPullbackUnitIso_hom_hom :
    (LinearizedFiniteLocallyFreeSheaf.invariantPullbackUnitIso (G := G) p hp).hom.hom =
      (LinearizedModules.invariantPullbackUnitIso p hp).hom :=
  (rfl)

/-- The morphism of linearised sheaves of modules underlying the inverse of
`invariantPullbackUnitIso` is the inverse of the one for sheaves of modules. -/
@[simp]
lemma LinearizedFiniteLocallyFreeSheaf.invariantPullbackUnitIso_inv_hom :
    (LinearizedFiniteLocallyFreeSheaf.invariantPullbackUnitIso (G := G) p hp).inv.hom =
      (LinearizedModules.invariantPullbackUnitIso p hp).inv :=
  (rfl)

/-- Pullback of invertible sheaves along a `G`-invariant morphism `p : X ⟶ Y`, with values in the
`G`-linearised invertible sheaves on `X`. -/
@[expose]
def LinearizedInvertibleSheaf.invariantPullback :
    InvertibleSheaf Y ⥤ LinearizedInvertibleSheaf G X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ LinearizedModules.invariantPullback p hp)
    fun M ↦ SheafOfModules.isInvertible_pullback p M.obj

/-- The linearised sheaf of modules underlying the pullback of `M` is the pullback of the sheaf of
modules underlying `M`. -/
@[simp]
lemma LinearizedInvertibleSheaf.invariantPullback_obj_obj (M : InvertibleSheaf Y) :
    ((LinearizedInvertibleSheaf.invariantPullback (G := G) p hp).obj M).obj =
      (LinearizedModules.invariantPullback p hp).obj M.obj :=
  rfl

/-- The morphism of linearised sheaves of modules underlying the pullback of `f` is the pullback
of the morphism of modules underlying `f`. -/
@[simp]
lemma LinearizedInvertibleSheaf.invariantPullback_map_hom {M N : InvertibleSheaf Y}
    (f : M ⟶ N) :
    ((LinearizedInvertibleSheaf.invariantPullback (G := G) p hp).map f).hom =
      (LinearizedModules.invariantPullback p hp).map f.hom :=
  rfl

/-- Forgetting the linearisation of the pullback of an invertible sheaf leaves its pullback as an
invertible sheaf. -/
def LinearizedInvertibleSheaf.invariantPullbackCompForgetIso :
    LinearizedInvertibleSheaf.invariantPullback (G := G) p hp ⋙
      LinearizedInvertibleSheaf.forget G X ≅ InvertibleSheaf.pullback p :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ ObjectProperty.hom_ext _
    ((Category.comp_id _).trans
      ((LinearizedModules.invariantPullback_map_hom p hp f.hom).trans (Category.id_comp _).symm))

@[simp]
lemma LinearizedInvertibleSheaf.invariantPullbackCompForgetIso_hom_app (M : InvertibleSheaf Y) :
    (LinearizedInvertibleSheaf.invariantPullbackCompForgetIso (G := G) p hp).hom.app M = 𝟙 _ :=
  (rfl)

@[simp]
lemma LinearizedInvertibleSheaf.invariantPullbackCompForgetIso_inv_app (M : InvertibleSheaf Y) :
    (LinearizedInvertibleSheaf.invariantPullbackCompForgetIso (G := G) p hp).inv.app M = 𝟙 _ :=
  (rfl)

/-- The pullback of the structure sheaf along an invariant morphism is the structure sheaf with
its trivial linearisation, as linearised invertible sheaves. -/
def LinearizedInvertibleSheaf.invariantPullbackUnitIso :
    (LinearizedInvertibleSheaf.invariantPullback (G := G) p hp).obj (𝟙_ (InvertibleSheaf Y)) ≅
      LinearizedInvertibleSheaf.trivial G X :=
  ObjectProperty.isoMk _ (LinearizedModules.invariantPullbackUnitIso p hp)

/-- The morphism of linearised sheaves of modules underlying `invariantPullbackUnitIso` is the one
for sheaves of modules. -/
@[simp]
lemma LinearizedInvertibleSheaf.invariantPullbackUnitIso_hom_hom :
    (LinearizedInvertibleSheaf.invariantPullbackUnitIso (G := G) p hp).hom.hom =
      (LinearizedModules.invariantPullbackUnitIso p hp).hom :=
  (rfl)

/-- The morphism of linearised sheaves of modules underlying the inverse of
`invariantPullbackUnitIso` is the inverse of the one for sheaves of modules. -/
@[simp]
lemma LinearizedInvertibleSheaf.invariantPullbackUnitIso_inv_hom :
    (LinearizedInvertibleSheaf.invariantPullbackUnitIso (G := G) p hp).inv.hom =
      (LinearizedModules.invariantPullbackUnitIso p hp).inv :=
  (rfl)

end TauCeti.SchemeAction
