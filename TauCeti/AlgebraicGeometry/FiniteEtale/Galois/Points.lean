/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Galois
public import TauCeti.CategoryTheory.Galois.ContAction
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Examples
import TauCeti.AlgebraicGeometry.Morphisms.Etale.SeparablyClosedPoints
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.RingTheory.Etale.Splitting

/-!
# Points of finite étale schemes over a field

Let `K` be a field and `X` a finite étale `K`-scheme. For a separably closed extension `M` of `K`,
the set `X(M)` of `M`-valued points is finite, its cardinality is the degree of `X`, and it does not
change when `M` is replaced by a larger domain.

If `Ω` is a separable closure of `K`, then `X(Ω)` with its action of `Gal(Ω/K)` is the finite Galois
set that corresponds to `X` under `TauCeti.FiniteEtaleScheme.galoisEquivalence K Ω`.

If `M` is algebraically closed, but not necessarily algebraic over `K`, then the morphisms `X ⟶ Y`
of finite étale `K`-schemes are the same as the `Gal(M/K)`-equivariant maps `X(M) → Y(M)`. This
applies for example to `M = ℂ` and a subfield `K` of `ℂ`. It reduces to the separable closure of `K`
in `M`, because every element of its Galois group extends to an automorphism of `M`.

## Main definitions

* `TauCeti.FiniteEtaleScheme.algPointsEquiv X Ω`: the identification of `X(Ω)` with the Galois set
  of `X`.
* `TauCeti.FiniteEtaleScheme.homEquivAlgPoints M`: the identification of `X ⟶ Y` with the
  equivariant maps `X(M) → Y(M)`.
* `TauCeti.FiniteEtaleScheme.isoOfAlgPointsEquiv`: the isomorphism `X ≅ Y` given by an equivariant
  bijection `X(M) ≃ Y(M)`.

## Main results

* `TauCeti.FiniteEtaleScheme.specOverMap_comp_bijective`: for `M` separably closed, the map
  `X(M) → X(M')` is bijective.
* `TauCeti.FiniteEtaleScheme.natCard_algPoints`: the cardinality of `X(M)` is the degree of `X`.
* `TauCeti.FiniteEtaleScheme.hom_ext_algPoints`: morphisms that agree on `X(M)` are equal.
* `TauCeti.FiniteEtaleScheme.algPointsMap_bijective_of_isGalois`: the morphisms `X ⟶ Y` are the
  equivariant maps `X(Ω) → Y(Ω)`, for a separable closure `Ω` of `K`.
* `TauCeti.FiniteEtaleScheme.algPointsEquiv_specOverMap_comp`: the value of `algPointsEquiv` at the
  point of `Spec A` given by a homomorphism `A → Ω`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé V, §8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite FintypeCatDiscrete
open CategoryTheory.Over (AlgPoints)
open scoped CategoryTheory.Over
open TauCeti.AlgebraicGeometry (specOverMap specOverMap_left)

universe u

namespace TauCeti.FiniteEtaleScheme

noncomputable section

variable {K : Type u} [Field K] {X Y : FiniteEtaleScheme (Spec (.of K))}

/-! ### Points and coordinate algebras -/

section Coordinate

/-- The coordinate algebra of a finite étale scheme over `K`. -/
private abbrev coordinateAlg (X : FiniteEtaleScheme (Spec (.of K))) : CommAlgCat.{u} K :=
  ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse.obj X).unop.obj

variable (K) in
/-- The spectrum of a finite étale algebra, as the value of the anti-equivalence, is `algSpec`. -/
private def functorCompιIso :
    (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).functor ⋙
      (finiteEtaleSchemeProperty (Spec (.of K))).ι ≅
        (CommAlgCat.finiteEtale _).ι.op ⋙ algSpec (.of K) :=
  eqToIso (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor_comp_ι (.of K))

/-- A finite étale scheme over `K` is the spectrum of its coordinate algebra. -/
private def isoSpecCoordinateAlg (X : FiniteEtaleScheme (Spec (.of K))) :
    X.obj ≅ (algSpec (.of K)).obj (op (coordinateAlg X)) :=
  (finiteEtaleSchemeProperty (Spec (.of K))).ι.mapIso
    ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).counitIso.app X).symm ≪≫
      (functorCompιIso K).app _

/-- The points of a finite étale `K`-scheme are the points of its coordinate algebra. The source
`algSpec` of `N` is `Spec N` with its structure morphism by definition. -/
private def coordinateEquiv (X : FiniteEtaleScheme (Spec (.of K))) (N : Type u) [CommRing N]
    [Algebra K N] : AlgPoints X.obj N ≃ (coordinateAlg X →ₐ[K] N) :=
  CommAlgCat.pointsFunctorObjEquivAlgHomOfIso (isoSpecCoordinateAlg X) (.of K N)

variable {M N : Type u} [CommRing M] [Algebra K M] [CommRing N] [Algebra K N]

private theorem coordinateEquiv_map (τ : M →ₐ[K] N) (P : AlgPoints X.obj M) :
    coordinateEquiv X N (specOverMap τ ≫ P) = τ.comp (coordinateEquiv X M P) := by
  rw [← TauCeti.AlgebraicGeometry.algSpec_map_ofHom_op]
  exact CommAlgCat.pointsFunctorObjEquivAlgHomOfIso_map _ (CommAlgCat.ofHom τ) P

private instance : Algebra.Etale K (coordinateAlg X) :=
  ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse.obj X).unop.property.2

/-- A finite étale `K`-scheme has finitely many points in every domain over `K`. -/
instance [IsDomain M] : Finite (AlgPoints X.obj M) :=
  have : Module.Finite K (coordinateAlg X) := Algebra.FormallyUnramified.finite_of_free K _
  .of_equiv _ (coordinateEquiv X M).symm

variable (X) in
/-- **The points of a finite étale `K`-scheme do not change beyond a separably closed field.** For a
`K`-homomorphism `τ : Ω → M` from a separably closed extension `Ω` of `K` to a domain `M`, the map
`X(Ω) → X(M)` is bijective. -/
theorem specOverMap_comp_bijective {Ω : Type u} [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    [IsDomain M] (τ : Ω →ₐ[K] M) :
    Function.Bijective (fun P : AlgPoints X.obj Ω ↦ (specOverMap τ ≫ P : AlgPoints X.obj M)) := by
  have h : coordinateEquiv X M ∘ (specOverMap τ ≫ ·) = τ.comp ∘ coordinateEquiv X Ω :=
    funext fun P ↦ coordinateEquiv_map τ P
  rw [← (coordinateEquiv X M).bijective.of_comp_iff', h,
    (coordinateEquiv X Ω).bijective.of_comp_iff]
  exact TauCeti.Algebra.Etale.comp_algHom_bijective K _ τ

end Coordinate

/-! ### Points in separably closed fields -/

variable {Ω M : Type u} [Field Ω] [Algebra K Ω] [Field M] [Algebra K M]

variable (X M) in
/-- The geometric fibre of a finite étale `K`-scheme at `Spec M` is its set of points in `M`. -/
private def fiberEquivAlgPoints [IsSepClosed M] :
    (fiber (Spec.algebraMap K M)).obj X ≃ AlgPoints X.obj M :=
  ((fiberCompInclIso (Spec.algebraMap K M)).app X).toEquiv

private theorem fiberEquivAlgPoints_apply [IsSepClosed M]
    (y : (fiber (Spec.algebraMap K M)).obj X) :
    fiberEquivAlgPoints X M y = (fiberCompInclIso (Spec.algebraMap K M)).hom.app X y := by
  rw [fiberEquivAlgPoints, Iso.toEquiv_fun, Iso.app_hom]

private theorem fiberEquivAlgPoints_map [IsSepClosed M] (f : X ⟶ Y)
    (y : (fiber (Spec.algebraMap K M)).obj X) :
    fiberEquivAlgPoints Y M ((fiber (Spec.algebraMap K M)).map f y) =
      fiberEquivAlgPoints X M y ≫ f.hom :=
  fiberCompInclIso_hom_app_map f y

private theorem fiberEquivAlgPoints_smul [IsSepClosed M] (σ : Gal(M/K))
    (y : (fiber (Spec.algebraMap K M)).obj X) :
    fiberEquivAlgPoints X M (σ • y) = σ • fiberEquivAlgPoints X M y :=
  Over.OverMorphism.ext <| (fiberCompInclIso_hom_app_smul_left K M X σ y).trans
    (Over.pointGaloisAction_smul_left _ σ _).symm

variable (M) in
/-- **Morphisms of finite étale `K`-schemes that agree on points in a separably closed field are
equal.** -/
theorem hom_ext_algPoints [IsSepClosed M] {f g : X ⟶ Y}
    (h : ∀ P : AlgPoints X.obj M, P ≫ f.hom = P ≫ g.hom) : f = g := by
  exact ObjectProperty.hom_ext _ (AlgebraicGeometry.hom_ext_of_etale_of_isSepClosed h)

private theorem algPointsMap_injective [IsSepClosed M] :
    Function.Injective fun f : X ⟶ Y ↦ Over.algPointsMap M f.hom :=
  fun _ _ h ↦ hom_ext_algPoints M fun P ↦ by simpa using DFunLike.congr_fun h P

variable (X M) in
/-- **The number of points of a finite étale `K`-scheme in a separably closed field is its
degree.** -/
theorem natCard_algPoints [IsSepClosed M] (s : Spec (.of K)) :
    Nat.card (AlgPoints X.obj M) = X.obj.hom.finrank s := by
  rw [Subsingleton.elim s (Spec.algebraMap K M default), ← natCard_fiber_obj,
    Nat.card_congr (fiberEquivAlgPoints X M)]

/-! ### The Galois set of a finite étale scheme -/

/-- On the spectrum of `A`, the comparison of the fibre with homomorphisms is given by the unit. -/
private theorem fiberIsoFiniteEtaleFiber_hom_app_functor_obj (A : (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ)
    [IsSepClosed Ω] (φ : A.unop.obj →ₐ[K] Ω) (y : (fiber (Spec.algebraMap K Ω)).obj
      ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).functor.obj A))
    (hy : fiberEquivAlgPoints _ Ω y =
      (algSpec (.of K)).map (CommAlgCat.ofHom φ).op ≫ (functorCompιIso K).inv.app A) :
    (fiberIsoFiniteEtaleFiber K Ω).hom.app _ y =
      φ.comp ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).unitIso.hom.app
        A).unop.hom.hom := by
  let G := finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)
  have h : (G.counitIso.inv.app (G.functor.obj A)).hom ≫ (functorCompιIso K).hom.app _ =
      (functorCompιIso K).hom.app A ≫ (algSpec (.of K)).map (G.unitIso.hom.app A).unop.hom.op := by
    refine Eq.trans ?_ ((functorCompιIso K).hom.naturality (G.unitIso.hom.app A))
    simp [G, Equivalence.counitInv_app_functor]
  have h' : ((algSpec (.of K)).map (CommAlgCat.ofHom φ).op ≫ (functorCompιIso K).inv.app A) ≫
      (G.counitIso.inv.app (G.functor.obj A)).hom ≫ (functorCompιIso K).hom.app _ =
        (algSpec (.of K)).map ((G.unitIso.hom.app A).unop.hom ≫ CommAlgCat.ofHom φ).op := by
    rw [h, Category.assoc, Iso.inv_hom_id_app_assoc, op_comp, Functor.map_comp]
  have h₀ := algSpec_map_fiberIsoFiniteEtaleFiber_hom_app K Ω (G.functor.obj A) y
  refine (AlgebraicGeometry.algSpecHomEquivAlgHom (R := .of K) _ (.of K Ω)).symm.injective ?_
  refine (AlgebraicGeometry.algSpecHomEquivAlgHom_symm_apply _).trans (h₀.trans ?_)
  refine Eq.trans ?_ (h'.trans (AlgebraicGeometry.algSpecHomEquivAlgHom_symm_apply _).symm)
  rw [← hy, fiberEquivAlgPoints_apply]
  simp only [functorCompιIso, eqToIso.hom, eqToHom_app]
  -- Both sides end with an `eqToHom` to the spectrum of the coordinate algebra `B`, which is
  -- written as `B` on one side and as `CommAlgCat.of K B` on the other.
  rfl

section IsGalois

variable [IsSepClosed Ω] [IsGalois K Ω]

variable (X Ω) in
/-- **The Galois set of a finite étale scheme is its set of points.** For a separable closure `Ω` of
`K`, the points of `X` in `Ω` are the elements of the finite `Gal(Ω/K)`-set that corresponds to `X`
under `galoisEquivalence K Ω`. -/
def algPointsEquiv : AlgPoints X.obj Ω ≃
    (ContAction.fiberFunctor Gal(Ω/K)).obj ((galoisEquivalence K Ω).functor.obj X) :=
  (fiberEquivAlgPoints X Ω).symm.trans <|
    (FintypeCat.equivEquivIso.symm ((fiberIsoFiniteEtaleFiber K Ω).app X)).trans
      ((ContAction.fiberFunctor Gal(Ω/K)).mapIso
        ((eqToIso (galoisEquivalence_functor K Ω).symm).app X)).toEquiv

private theorem algPointsEquiv_fiberEquivAlgPoints (y : (fiber (Spec.algebraMap K Ω)).obj X) :
    algPointsEquiv X Ω (fiberEquivAlgPoints X Ω y) = (ContAction.fiberFunctor Gal(Ω/K)).map
      ((eqToHom (galoisEquivalence_functor K Ω).symm).app X)
        ((fiberIsoFiniteEtaleFiber K Ω).hom.app X y) := by
  rw [algPointsEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  -- What remains are the values of `FintypeCat.equivEquivIso.symm` and `Iso.toEquiv`
  -- (`FintypeCat.equivEquivIso_symm_apply_apply`, `Iso.toEquiv_fun`). These lemmas do not rewrite
  -- here, because the two equivalences meet in the set `A →ₐ[K] Ω`, which one of them writes as the
  -- fibre of `A` and the other as the underlying set of `galoisFiber K Ω` at `A`.
  rfl

/-- The identification of `X(Ω)` with the Galois set of `X` is natural in `X`. Not `@[simp]`, since
`simp` unfolds the abbreviation `ContAction.fiberFunctor`. -/
theorem algPointsEquiv_comp (f : X ⟶ Y) (P : AlgPoints X.obj Ω) :
    algPointsEquiv Y Ω (P ≫ f.hom) = (ContAction.fiberFunctor Gal(Ω/K)).map
      ((galoisEquivalence K Ω).functor.map f) (algPointsEquiv X Ω P) := by
  obtain ⟨y, rfl⟩ := (fiberEquivAlgPoints X Ω).surjective P
  rw [← fiberEquivAlgPoints_map, algPointsEquiv_fiberEquivAlgPoints,
    algPointsEquiv_fiberEquivAlgPoints, NatTrans.naturality_apply]
  have h := congrArg (ContAction.fiberFunctor Gal(Ω/K)).map
    ((eqToHom (galoisEquivalence_functor K Ω).symm).naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h ((fiberIsoFiniteEtaleFiber K Ω).hom.app X y)

variable (Ω) in
/-- **The Galois set of a spectrum.** Let `A` be a finite étale `K`-algebra. The point of `Spec A`
given by a `K`-homomorphism `φ : A → Ω` corresponds to `φ`, as an element of the Galois set
`A →ₐ[K] Ω` of `Spec A` (`specCompGaloisEquivalenceFunctorIso`). -/
theorem algPointsEquiv_specOverMap_comp (A : CommAlgCat.FiniteEtale.{u} K) (φ : A.obj →ₐ[K] Ω) :
    algPointsEquiv ((spec (.of K)).obj (op A)) Ω (specOverMap φ ≫ (specObjObjIso (.of K) A).inv) =
      (ContAction.fiberFunctor Gal(Ω/K)).map
        ((specCompGaloisEquivalenceFunctorIso K Ω).inv.app (op A)) φ := by
  let G := finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)
  let t := eqToIso (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor (.of K))
  let P : AlgPoints ((spec (.of K)).obj (op A)).obj Ω :=
    specOverMap φ ≫ (specObjObjIso (.of K) A).inv
  have hP : P ≫ (t.inv.app (op A)).hom =
      (algSpec (.of K)).map (CommAlgCat.ofHom φ).op ≫ (functorCompιIso K).inv.app (op A) := by
    refine Over.OverMorphism.ext ?_
    simp only [Over.mk_left, eqToIso.inv, eqToHom_app, ObjectProperty.eqToHom_hom, Category.assoc,
      Over.comp_left, specOverMap_left, AlgHom.toRingHom_eq_coe, specObjObjIso_inv_left,
      Over.eqToHom_left, functorCompιIso, algSpec_map_left_ofAlgHom, P, t]
    exact congrArg (_ ≫ ·) (eqToHom_trans _ _)
  -- `P` is the image of a point of `G.functor.obj (op A)`, the other form of `Spec A`.
  have hP' : P = (P ≫ (t.inv.app (op A)).hom) ≫ (t.hom.app (op A)).hom := by
    rw [Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app,
      ObjectProperty.FullSubcategory.id_hom, Category.comp_id]
  obtain ⟨y, hy⟩ := (fiberEquivAlgPoints (G.functor.obj (op A)) Ω).surjective
    (P ≫ (t.inv.app (op A)).hom)
  refine (congrArg _ hP').trans ?_
  rw [algPointsEquiv_comp, ← hy, algPointsEquiv_fiberEquivAlgPoints]
  refine (congrArg _ (congrArg _
    (fiberIsoFiniteEtaleFiber_hom_app_functor_obj (op A) φ y (hy.trans hP)))).trans ?_
  have h : (galoisFiber K Ω).map (G.unitIso.hom.app (op A)) ≫
      (eqToHom (galoisEquivalence_functor K Ω).symm).app (G.functor.obj (op A)) ≫
        (galoisEquivalence K Ω).functor.map (t.hom.app (op A)) =
      (specCompGaloisEquivalenceFunctorIso K Ω).inv.app (op A) := by
    rw [specCompGaloisEquivalenceFunctorIso_inv_app]
    simp [G, t, eqToHom_map]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (congrArg (ContAction.fiberFunctor Gal(Ω/K)).map h) φ)
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg _ (congrArg _ (galoisFiber_map_hom_apply K Ω _ φ).symm)

variable (X) in
/-- The identification of `X(Ω)` with the Galois set of `X` is `Gal(Ω/K)`-equivariant. Not
`@[simp]`, since `simp` unfolds the abbreviation `ContAction.fiberFunctor`. -/
theorem algPointsEquiv_smul (σ : Gal(Ω/K)) (P : AlgPoints X.obj Ω) :
    algPointsEquiv X Ω (σ • P) = σ • algPointsEquiv X Ω P := by
  obtain ⟨y, rfl⟩ := (fiberEquivAlgPoints X Ω).surjective P
  rw [← fiberEquivAlgPoints_smul, algPointsEquiv_fiberEquivAlgPoints,
    algPointsEquiv_fiberEquivAlgPoints]
  refine (congrArg _ ((fiberIsoFiniteEtaleFiber_hom_app_smul K Ω X σ y).trans
    (AlgEquiv.smul_algHom_def σ _).symm)).trans ?_
  -- `Gal(Ω/K)` acts on the underlying set of `galoisFiber K Ω` by its action on `A →ₐ[K] Ω`
  -- (`galoisFiber_obj_ρ_apply`).
  exact ContAction.fiberFunctor_map_smul _ σ _

variable (X Y Ω) in
/-- **Morphisms of finite étale `K`-schemes are Galois-equivariant maps of points in a separable
closure** `Ω` of `K`. If `K` is imperfect, then `Ω` is not algebraically closed, and
`homEquivAlgPoints` does not apply to it. -/
theorem algPointsMap_bijective_of_isGalois :
    Function.Bijective fun f : X ⟶ Y ↦ Over.algPointsMap Ω f.hom := by
  refine ⟨algPointsMap_injective, fun u ↦ ?_⟩
  obtain ⟨f, hf⟩ := (galoisEquivalence K Ω).functor.map_surjective <|
    ContAction.fiberHomEquiv.symm
      { toFun z := algPointsEquiv Y Ω (u ((algPointsEquiv X Ω).symm z))
        map_smul' σ z := by
          obtain ⟨P, rfl⟩ := (algPointsEquiv X Ω).surjective z
          rw [Equiv.symm_apply_apply, ← algPointsEquiv_smul, Equiv.symm_apply_apply, map_smul,
            algPointsEquiv_smul, id_eq] }
  refine ⟨f, MulActionHom.ext fun P ↦ (algPointsEquiv Y Ω).injective ?_⟩
  rw [Over.algPointsMap_apply, algPointsEquiv_comp, hf,
    ContAction.fiberFunctor_map_fiberHomEquiv_symm]
  exact congrArg (fun Q ↦ algPointsEquiv Y Ω (u Q)) ((algPointsEquiv X Ω).symm_apply_apply P)

end IsGalois

/-! ### Morphisms and equivariant maps of points -/

section IsAlgClosed

variable [IsAlgClosed M]

private theorem exists_comp_hom_eq (u : AlgPoints X.obj M →[Gal(M/K)] AlgPoints Y.obj M) :
    ∃ f : X ⟶ Y, ∀ P : AlgPoints X.obj M, P ≫ f.hom = u P := by
  -- The points in `M` are the points in the separable closure `Kˢ` of `K` in `M`, and every
  -- element of `Gal(Kˢ/K)` extends to `M`.
  have : IsSepClosed (separableClosure K M) := IsSepClosure.sep_closed K
  have : IsGalois K (separableClosure K M) := IsSepClosure.isGalois
  let τ : separableClosure K M →ₐ[K] M := (separableClosure K M).val
  let e (Z : FiniteEtaleScheme (Spec (.of K))) :
      AlgPoints Z.obj (separableClosure K M) ≃ AlgPoints Z.obj M :=
    .ofBijective _ (specOverMap_comp_bijective Z τ)
  have he (Z P) : e Z P = specOverMap τ ≫ P := rfl
  obtain ⟨f, hf⟩ := (algPointsMap_bijective_of_isGalois X Y (separableClosure K M)).2
    { toFun P := (e Y).symm (u (e X P))
      map_smul' σ P := by
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective_of_isAlgClosed (Ω := M) σ
        have h (Z P) : e Z (AlgEquiv.restrictNormalHom (separableClosure K M) σ • P) =
            σ • e Z P := Over.specOverMap_comp_smul_of_comp_eq _
          (AlgHom.ext fun x ↦ AlgEquiv.restrictNormal_commutes σ (separableClosure K M) x) P
        rw [Equiv.symm_apply_eq, id_eq, h, h, map_smul, Equiv.apply_symm_apply] }
  refine ⟨f, (e X).surjective.forall.2 fun P ↦ ?_⟩
  have hP : P ≫ f.hom = (e Y).symm (u (e X P)) :=
    (Over.algPointsMap_apply f.hom P).symm.trans (DFunLike.congr_fun hf P)
  rw [he, Category.assoc, hP, ← he, Equiv.apply_symm_apply, he]

variable (M) in
/-- **Morphisms of finite étale `K`-schemes are Galois-equivariant maps of points.** Let `M` be an
algebraically closed extension of `K`, for example `M = ℂ` for a subfield `K` of `ℂ`. A morphism
`X ⟶ Y` over `K` is the same as a `Gal(M/K)`-equivariant map `X(M) → Y(M)`. The extension `M/K`
need not be algebraic. -/
def homEquivAlgPoints :
    (X ⟶ Y) ≃ (AlgPoints X.obj M →[Gal(M/K)] AlgPoints Y.obj M) :=
  .ofBijective (fun f ↦ Over.algPointsMap M f.hom)
    ⟨algPointsMap_injective,
      fun u ↦ (exists_comp_hom_eq u).imp fun f hf ↦ MulActionHom.ext fun P ↦ by simp [hf]⟩

/-- The equivariant map attached to a morphism `f` is composition with `f`. -/
@[simp]
theorem homEquivAlgPoints_apply (f : X ⟶ Y) :
    homEquivAlgPoints M f = Over.algPointsMap M f.hom :=
  (rfl)

/-- The morphism attached to an equivariant map `u` acts on points by `u`. -/
@[simp]
theorem comp_homEquivAlgPoints_symm_hom (u : AlgPoints X.obj M →[Gal(M/K)] AlgPoints Y.obj M)
    (P : AlgPoints X.obj M) : P ≫ ((homEquivAlgPoints M).symm u).hom = u P := by
  rw [← Over.algPointsMap_apply, ← homEquivAlgPoints_apply, Equiv.apply_symm_apply]

/-- A `Gal(M/K)`-equivariant bijection `X(M) ≃ Y(M)`, for an algebraically closed extension `M` of
`K`, comes from an isomorphism of finite étale `K`-schemes. -/
def isoOfAlgPointsEquiv (e : AlgPoints X.obj M ≃ AlgPoints Y.obj M)
    (he : ∀ (σ : Gal(M/K)) P, e (σ • P) = σ • e P) : X ≅ Y where
  hom := (homEquivAlgPoints M).symm ⟨e, he⟩
  inv := (homEquivAlgPoints M).symm ⟨e.symm, fun σ P ↦ by simp [Equiv.symm_apply_eq, he]⟩
  hom_inv_id := hom_ext_algPoints M fun P ↦ by
    rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, comp_homEquivAlgPoints_symm_hom,
      comp_homEquivAlgPoints_symm_hom, ObjectProperty.FullSubcategory.id_hom, Category.comp_id]
    exact e.symm_apply_apply P
  inv_hom_id := hom_ext_algPoints M fun P ↦ by
    rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, comp_homEquivAlgPoints_symm_hom,
      comp_homEquivAlgPoints_symm_hom, ObjectProperty.FullSubcategory.id_hom, Category.comp_id]
    exact e.apply_symm_apply P

/-- The isomorphism attached to an equivariant bijection `e` acts on points by `e`. -/
@[simp]
theorem comp_isoOfAlgPointsEquiv_hom_hom (e : AlgPoints X.obj M ≃ AlgPoints Y.obj M)
    (he : ∀ (σ : Gal(M/K)) P, e (σ • P) = σ • e P) (P : AlgPoints X.obj M) :
    P ≫ (isoOfAlgPointsEquiv e he).hom.hom = e P :=
  comp_homEquivAlgPoints_symm_hom _ P

/-- The inverse of the isomorphism attached to an equivariant bijection `e` acts on points by
`e⁻¹`. -/
@[simp]
theorem comp_isoOfAlgPointsEquiv_inv_hom (e : AlgPoints X.obj M ≃ AlgPoints Y.obj M)
    (he : ∀ (σ : Gal(M/K)) P, e (σ • P) = σ • e P) (P : AlgPoints Y.obj M) :
    P ≫ (isoOfAlgPointsEquiv e he).inv.hom = e.symm P :=
  comp_homEquivAlgPoints_symm_hom _ P

end IsAlgClosed

variable (M) in
/-- A finite étale `K`-scheme with exactly one point in a separably closed extension of `K` is a
terminal object, that is, it is `Spec K`. -/
def isTerminalOfUniqueAlgPoints [IsSepClosed M] [Unique (AlgPoints X.obj M)] :
    Limits.IsTerminal X :=
  .isTerminalOfObj (fiber (Spec.algebraMap K M) ⋙ FintypeCat.incl) X <|
    (Limits.Types.isTerminalEquivUnique _).symm (fiberEquivAlgPoints X M).unique

end

end TauCeti.FiniteEtaleScheme
