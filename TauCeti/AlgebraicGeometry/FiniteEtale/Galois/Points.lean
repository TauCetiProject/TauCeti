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
import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.RingTheory.Etale.Splitting

/-!
# Points of finite étale schemes over a field

Let `K` be a field and `X` a finite étale `K`-scheme. For a separably closed extension `M` of `K`,
the set `X(M)` of `M`-valued points is finite, its cardinality is the degree of `X`, and it does not
change when `M` is replaced by a larger field.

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

variable (K) in
/-- The coordinate algebra of a finite étale scheme over `K`, as a contravariant functor. -/
private abbrev coordinateAlg :
    FiniteEtaleScheme (Spec (.of K)) ⥤ (CommAlgCat.{u} (CommRingCat.of K))ᵒᵖ :=
  (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse ⋙ (CommAlgCat.finiteEtale _).ι.op

variable (K) in
/-- A finite étale scheme over `K` is the spectrum of its coordinate algebra. -/
private def isoSpecCoordinateAlg :
    (finiteEtaleSchemeProperty (Spec (.of K))).ι ≅ coordinateAlg K ⋙ algSpec (.of K) :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).counitIso.symm
      _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (by
      rw [finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor, spec_comp_ι])) ≪≫
    (Functor.associator _ _ _).symm

/-- The points of a finite étale `K`-scheme, as morphisms out of `algSpec`, are the points of its
coordinate algebra. -/
private def algSpecCoordinateEquiv (X : FiniteEtaleScheme (Spec (.of K)))
    (B : CommAlgCat.{u} (CommRingCat.of K)) :
    ((algSpec (.of K)).obj (op B) ⟶ X.obj) ≃ (((coordinateAlg K).obj X).unop →ₐ[K] B) :=
  ((isoSpecCoordinateAlg K).app X).homToEquiv.trans
    (AlgebraicGeometry.algSpecHomEquivAlgHom (R := .of K) ((coordinateAlg K).obj X).unop B)

private theorem algSpecCoordinateEquiv_apply {B : CommAlgCat.{u} (CommRingCat.of K)}
    (P : (algSpec (.of K)).obj (op B) ⟶ X.obj) :
    algSpecCoordinateEquiv X B P = AlgebraicGeometry.algSpecHomEquivAlgHom (R := .of K)
      ((coordinateAlg K).obj X).unop B (P ≫ (isoSpecCoordinateAlg K).hom.app X) :=
  rfl

private theorem algSpecCoordinateEquiv_map {B B' : CommAlgCat.{u} (CommRingCat.of K)} (τ : B ⟶ B')
    (P : (algSpec (.of K)).obj (op B) ⟶ X.obj) :
    algSpecCoordinateEquiv X B' ((algSpec (.of K)).map τ.op ≫ P) =
      τ.hom.comp (algSpecCoordinateEquiv X B P) := by
  rw [algSpecCoordinateEquiv_apply, algSpecCoordinateEquiv_apply, Category.assoc]
  exact AlgebraicGeometry.algSpecHomEquivAlgHom_map_comp τ _

private theorem algSpecCoordinateEquiv_comp {B : CommAlgCat.{u} (CommRingCat.of K)} (f : X ⟶ Y)
    (P : (algSpec (.of K)).obj (op B) ⟶ X.obj) :
    algSpecCoordinateEquiv Y B (P ≫ f.hom) =
      (algSpecCoordinateEquiv X B P).comp ((coordinateAlg K).map f).unop.hom := by
  have h := (isoSpecCoordinateAlg K).hom.naturality f
  rw [ObjectProperty.ι_map] at h
  rw [algSpecCoordinateEquiv_apply, algSpecCoordinateEquiv_apply, Category.assoc, h,
    ← Category.assoc]
  exact AlgebraicGeometry.algSpecHomEquivAlgHom_comp _ _

/-- The points of a finite étale `K`-scheme are the points of its coordinate algebra. The source
`algSpec` of `N` is `Spec N` with its structure morphism by definition. -/
private def coordinateEquiv (X : FiniteEtaleScheme (Spec (.of K))) (N : Type u) [Field N]
    [Algebra K N] : AlgPoints X.obj N ≃ (((coordinateAlg K).obj X).unop →ₐ[K] N) :=
  algSpecCoordinateEquiv X (.of K N)

variable {M N : Type u} [Field M] [Algebra K M] [Field N] [Algebra K N]

private theorem coordinateEquiv_map (τ : M →ₐ[K] N) (P : AlgPoints X.obj M) :
    coordinateEquiv X N (specOverMap τ ≫ P) = τ.comp (coordinateEquiv X M P) := by
  have h : (algSpec (.of K)).map (CommAlgCat.ofHom τ).op = specOverMap τ :=
    Over.OverMorphism.ext <| by
      rw [algSpec_map_left_ofAlgHom, specOverMap_left, AlgHom.toRingHom_eq_coe]
  rw [← h]
  exact algSpecCoordinateEquiv_map (CommAlgCat.ofHom τ) P

private theorem coordinateEquiv_comp (f : X ⟶ Y) (P : AlgPoints X.obj N) :
    coordinateEquiv Y N (P ≫ f.hom) =
      (coordinateEquiv X N P).comp ((coordinateAlg K).map f).unop.hom :=
  algSpecCoordinateEquiv_comp (B := .of K N) f P

private theorem coordinateEquiv_smul (σ : N ≃ₐ[K] N) (P : AlgPoints X.obj N) :
    coordinateEquiv X N (σ • P) = σ • coordinateEquiv X N P := by
  rw [Over.pointGaloisAction_smul_eq_specOverMap_comp, coordinateEquiv_map,
    AlgEquiv.smul_algHom_def]

private instance : (coordinateAlg K).Full := inferInstanceAs (_ ⋙ _).Full

private instance : (coordinateAlg K).Faithful := inferInstanceAs (_ ⋙ _).Faithful

private instance : Algebra.Etale K ((coordinateAlg K).obj X).unop :=
  ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse.obj X).unop.property.2

end Coordinate

/-! ### Points in separably closed fields -/

variable {Ω M : Type u} [Field Ω] [Algebra K Ω] [Field M] [Algebra K M]

/-- **The points of a finite étale `K`-scheme do not change beyond a separably closed field.** For a
`K`-homomorphism `τ : Ω → M` of field extensions of `K` with `Ω` separably closed, the map
`X(Ω) → X(M)` is bijective. -/
theorem specOverMap_comp_bijective [IsSepClosed Ω] (τ : Ω →ₐ[K] M) :
    Function.Bijective (fun P : AlgPoints X.obj Ω ↦ (specOverMap τ ≫ P : AlgPoints X.obj M)) := by
  have h : coordinateEquiv X M ∘ (specOverMap τ ≫ ·) = τ.comp ∘ coordinateEquiv X Ω :=
    funext fun P ↦ coordinateEquiv_map τ P
  rw [← (coordinateEquiv X M).bijective.of_comp_iff', h,
    (coordinateEquiv X Ω).bijective.of_comp_iff]
  exact TauCeti.Algebra.Etale.comp_algHom_bijective K _ τ

variable (M) in
/-- **Morphisms of finite étale `K`-schemes that agree on points in a separably closed field are
equal.** -/
theorem hom_ext_algPoints [IsSepClosed M] {f g : X ⟶ Y}
    (h : ∀ P : AlgPoints X.obj M, P ≫ f.hom = P ≫ g.hom) : f = g := by
  refine (coordinateAlg K).map_injective (Quiver.Hom.unop_inj (CommAlgCat.hom_ext
    (AlgHom.ext fun a ↦ Algebra.Etale.pi_id_injective K M _ (funext fun φ ↦ ?_))))
  obtain ⟨P, rfl⟩ := (coordinateEquiv X M).surjective φ
  have hP := congrArg (coordinateEquiv Y M) (h P)
  rw [coordinateEquiv_comp, coordinateEquiv_comp] at hP
  exact AlgHom.congr_fun hP a

variable (X M) in
/-- **The number of points of a finite étale `K`-scheme in a separably closed field is its
degree.** -/
theorem natCard_algPoints [IsSepClosed M] (s : Spec (.of K)) :
    Nat.card (AlgPoints X.obj M) = X.obj.hom.finrank s := by
  let x : Spec (.of M) ⟶ Spec (.of K) := ((algSpec (.of K)).obj (op (.of K M))).hom
  rw [Subsingleton.elim s (x default), ← natCard_fiber_obj X x]
  exact (Nat.card_congr ((fiberCompInclIso x).app X).toEquiv).symm

/-- A finite étale `K`-scheme has finitely many points in every field extension of `K`. -/
instance : Finite (AlgPoints X.obj M) :=
  have : Module.Finite K ((coordinateAlg K).obj X).unop :=
    Algebra.FormallyUnramified.finite_of_free K _
  .of_equiv _ (coordinateEquiv X M).symm

/-! ### The Galois set of a finite étale scheme -/

section IsGalois

variable [IsSepClosed Ω] [IsGalois K Ω]

private theorem exists_comp_hom_eq_of_isGalois
    (u : AlgPoints X.obj Ω →[Gal(Ω/K)] AlgPoints Y.obj Ω) :
    ∃ f : X ⟶ Y, ∀ P : AlgPoints X.obj Ω, P ≫ f.hom = u P := by
  let v : (((coordinateAlg K).obj X).unop →ₐ[K] Ω) →[Gal(Ω/K)]
      (((coordinateAlg K).obj Y).unop →ₐ[K] Ω) :=
    { toFun φ := coordinateEquiv Y Ω (u ((coordinateEquiv X Ω).symm φ))
      map_smul' σ φ := by
        obtain ⟨P, rfl⟩ := (coordinateEquiv X Ω).surjective φ
        rw [Equiv.symm_apply_apply, ← coordinateEquiv_smul, Equiv.symm_apply_apply, map_smul,
          coordinateEquiv_smul, id_eq] }
  obtain ⟨f, hf⟩ := (coordinateAlg K).map_surjective
    (CommAlgCat.ofHom ((Algebra.Etale.algHomEquivMulActionHom Ω).symm v)).op
  refine ⟨f, fun P ↦ (coordinateEquiv Y Ω).injective ?_⟩
  rw [coordinateEquiv_comp, hf]
  refine AlgHom.ext fun a ↦ ?_
  refine (Algebra.Etale.apply_algHomEquivMulActionHom_symm_apply v _ a).trans ?_
  exact AlgHom.congr_fun (congrArg (fun Q ↦ coordinateEquiv Y Ω (u Q))
    ((coordinateEquiv X Ω).symm_apply_apply P)) a

variable (X Ω) in
/-- **The Galois set of a finite étale scheme is its set of points.** For a separable closure `Ω` of
`K`, the points of `X` in `Ω` are the elements of the finite `Gal(Ω/K)`-set that corresponds to `X`
under `galoisEquivalence K Ω`. -/
def algPointsEquiv : AlgPoints X.obj Ω ≃
    (ContAction.fiberFunctor Gal(Ω/K)).obj ((galoisEquivalence K Ω).functor.obj X) :=
  (coordinateEquiv X Ω).trans ((ContAction.fiberFunctor Gal(Ω/K)).mapIso
    ((eqToIso (galoisEquivalence_functor K Ω).symm).app X)).toEquiv

private theorem algPointsEquiv_apply (P : AlgPoints X.obj Ω) :
    algPointsEquiv X Ω P = (ContAction.fiberFunctor Gal(Ω/K)).map
      ((eqToHom (galoisEquivalence_functor K Ω).symm).app X) (coordinateEquiv X Ω P) :=
  rfl

/-- The identification of `X(Ω)` with the Galois set of `X` is natural in `X`. Not `@[simp]`, since
`simp` unfolds the abbreviation `ContAction.fiberFunctor`. -/
theorem algPointsEquiv_comp (f : X ⟶ Y) (P : AlgPoints X.obj Ω) :
    algPointsEquiv Y Ω (P ≫ f.hom) = (ContAction.fiberFunctor Gal(Ω/K)).map
      ((galoisEquivalence K Ω).functor.map f) (algPointsEquiv X Ω P) := by
  rw [algPointsEquiv_apply, algPointsEquiv_apply, coordinateEquiv_comp]
  have h := congrArg (ContAction.fiberFunctor Gal(Ω/K)).map
    ((eqToHom (galoisEquivalence_functor K Ω).symm).naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h (coordinateEquiv X Ω P)

/-- The identification of `X(Ω)` with the Galois set of `X` is `Gal(Ω/K)`-equivariant. Not
`@[simp]`, since `simp` unfolds the abbreviation `ContAction.fiberFunctor`. -/
theorem algPointsEquiv_smul (σ : Gal(Ω/K)) (P : AlgPoints X.obj Ω) :
    algPointsEquiv X Ω (σ • P) = σ • algPointsEquiv X Ω P := by
  rw [algPointsEquiv_apply, algPointsEquiv_apply, coordinateEquiv_smul]
  exact ContAction.fiberFunctor_map_smul _ σ _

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
    .ofBijective _ (specOverMap_comp_bijective τ)
  have he (Z P) : e Z P = specOverMap τ ≫ P := rfl
  obtain ⟨f, hf⟩ := exists_comp_hom_eq_of_isGalois (X := X) (Y := Y) (Ω := separableClosure K M)
    { toFun P := (e Y).symm (u (e X P))
      map_smul' σ P := by
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective_of_isAlgClosed (Ω := M) σ
        have h (Z P) : e Z (AlgEquiv.restrictNormalHom (separableClosure K M) σ • P) =
            σ • e Z P := Over.specOverMap_comp_smul_of_comp_eq _
          (AlgHom.ext fun x ↦ AlgEquiv.restrictNormal_commutes σ (separableClosure K M) x) P
        rw [Equiv.symm_apply_eq, id_eq, h, h, map_smul, Equiv.apply_symm_apply] }
  refine ⟨f, (e X).surjective.forall.2 fun P ↦ ?_⟩
  have hP : P ≫ f.hom = (e Y).symm (u (e X P)) := hf P
  rw [he, Category.assoc, hP, ← he, Equiv.apply_symm_apply, he]

variable (M) in
/-- **Morphisms of finite étale `K`-schemes are Galois-equivariant maps of points.** Let `M` be an
algebraically closed extension of `K`, for example `M = ℂ` for a subfield `K` of `ℂ`. A morphism
`X ⟶ Y` over `K` is the same as a `Gal(M/K)`-equivariant map `X(M) → Y(M)`. The extension `M/K`
need not be algebraic. -/
def homEquivAlgPoints :
    (X ⟶ Y) ≃ (AlgPoints X.obj M →[Gal(M/K)] AlgPoints Y.obj M) :=
  .ofBijective (fun f ↦ Over.algPointsMap M f.hom)
    ⟨fun _ _ h ↦ hom_ext_algPoints M fun P ↦ by simpa using DFunLike.congr_fun h P,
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
      comp_homEquivAlgPoints_symm_hom]
    exact (e.symm_apply_apply P).trans (Category.comp_id P).symm
  inv_hom_id := hom_ext_algPoints M fun P ↦ by
    rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, comp_homEquivAlgPoints_symm_hom,
      comp_homEquivAlgPoints_symm_hom]
    exact (e.apply_symm_apply P).trans (Category.comp_id P).symm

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
  have : IsSepClosed (separableClosure K M) := IsSepClosure.sep_closed K
  have : IsGalois K (separableClosure K M) := IsSepClosure.isGalois
  let e : AlgPoints X.obj (separableClosure K M) ≃ AlgPoints X.obj M :=
    .ofBijective _ (specOverMap_comp_bijective (separableClosure K M).val)
  have : Subsingleton (AlgPoints X.obj (separableClosure K M)) := e.subsingleton
  .ofUniqueHom
    (fun _ ↦ (exists_comp_hom_eq_of_isGalois (Ω := separableClosure K M)
      ⟨fun _ ↦ e.symm default, fun _ _ ↦ Subsingleton.elim _ _⟩).choose)
    fun _ _ ↦ hom_ext_algPoints M fun _ ↦ Subsingleton.elim _ _

end

end TauCeti.FiniteEtaleScheme
