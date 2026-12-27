/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Representable
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Weierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Weierstrass
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Representability
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# The universal marked Weierstrass curve

Let `K` be a commutative ring and `N ≥ 1`. A `μ_N`-marked Weierstrass curve `U` over a `K`-algebra
`R` is *universal* (`TauCeti.MuMarkedWeierstrassCurve.IsUniversal`) if every marked curve over every
`K`-algebra `A` is the base change of `U` along exactly one homomorphism `R → A` of `K`-algebras. In
other words, `R` corepresents the functor of marked Weierstrass curves
(`TauCeti.MuMarkedWeierstrassCurve.functor`), with universal element `U`. No isomorphisms are
divided out: the equation is part of the structure.

If `N` is invertible in `K`, a universal marked curve exists
(`TauCeti.MuMarkedWeierstrassCurve.exists_isUniversal`), also when `Y₁(N)` is not a fine moduli
space. Over the ring `K[a₁, ⋯, a₆][Δ⁻¹]` there is a universal elliptic Weierstrass equation. The
closed immersions of `μ_N` into its `N`-torsion are represented by a finite étale scheme, whose ring
of functions is `R`.

## Main declarations

* `TauCeti.MuMarkedWeierstrassCurve.functor`: the functor of marked curves on `K`-algebras.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal`: the universal property.
* `TauCeti.MuMarkedWeierstrassCurve.isUniversal_iff`: the universal property, in terms of unique
  homomorphisms.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.lift`: the homomorphism classifying a marked curve.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.algEquiv`: uniqueness.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.coaction`: the coaction `R → R[u, u⁻¹, r, s, t]`,
  which classifies the transform of `U` by the universal change of variables.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.baseChange`: the base change of a universal marked
  curve to `K' ⊗ R` is universal over `K'`.
* `TauCeti.MuMarkedWeierstrassCurve.exists_isUniversal`: existence, if `N` is invertible in `K`.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.flat`: flatness of the ring over which it lives, if
  `N` is invertible in `K`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* N. M. Katz and B. Mazur, *Arithmetic moduli of elliptic curves*, Annals of Math. Studies 108,
  Princeton University Press, 1985, Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry WeierstrassCurve
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme TauCeti.WeierstrassChange
open scoped TensorProduct

universe u

namespace TauCeti.MuMarkedWeierstrassCurve

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N]

section Existence

/-! ### Marked curves as objects of `Ell/K` with a level structure -/

variable {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- A marking of an elliptic Weierstrass equation, as a structure of the multiplicative level
problem. -/
private noncomputable def levelStructure (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (mu (Spec (.of A)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X) [hα : IsMonHom α]
    [hα' : IsClosedImmersion α.left] :
    (ModuliProblem.multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K)) :=
  (ModuliProblem.multiplicativeLevelEquiv (W.toEllObjOver K)).symm ⟨α, hα, hα'⟩

private theorem levelStructure_muHomPullback {W : WeierstrassCurve A} [W.IsElliptic]
    {W' : WeierstrassCurve B} [W'.IsElliptic] (f : W'.toEllObjOver K ⟶ W.toEllObjOver K)
    (α : (mu (Spec (.of A)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X) [IsMonHom α]
    [IsClosedImmersion α.left] :
    levelStructure (K := K) W' (EllipticCurveGeom.muHomPullback N f.isPullback f.zero_total α) =
      (ModuliProblem.multiplicativeLevel (Spec (.of K)) N).map f.op (levelStructure W α) := by
  refine (ModuliProblem.multiplicativeLevelEquiv (W'.toEllObjOver K)).injective (Subtype.ext ?_)
  rw [ModuliProblem.multiplicativeLevelEquiv_map]
  simp only [levelStructure, Equiv.apply_symm_apply]

variable (D : (ModuliProblem.multiplicativeLevel (Spec (.of K)) N).RelRepData)

variable (K) in
/-- The universal elliptic Weierstrass curve over `K[a₁, ⋯, a₆][Δ⁻¹]`, as an object of `Ell/K`. -/
private noncomputable abbrev universalObj : EllObj (Spec (.of K)) :=
  (Universal.ellipticCurveOver K).toEllObjOver K

variable (K) in
/-- The arrow of `Ell/K` which exhibits an elliptic Weierstrass equation as a base change of the
universal one. -/
private noncomputable def toUniversalCurve (W : WeierstrassCurve A) [W.IsElliptic] :
    W.toEllObjOver K ⟶ universalObj K :=
  toEllObjOverMap (W.specializeEllipticOver K) (W.map_specializeEllipticOver K).symm

private theorem toUniversalCurve_base (W : WeierstrassCurve A) [W.IsElliptic] :
    (toUniversalCurve K W).base =
      Spec.map (CommRingCat.ofHom (W.specializeEllipticOver K : _ →+* A)) :=
  toEllObjOverMap_base _ _

private theorem toEllObjOverMap_comp_toUniversalCurve {W : WeierstrassCurve A} [W.IsElliptic]
    {W' : WeierstrassCurve B} [W'.IsElliptic] (φ : A →ₐ[K] B) (h : W' = W.map (φ : A →+* B)) :
    toEllObjOverMap φ h ≫ toUniversalCurve K W = toUniversalCurve K W' := by
  subst h
  simp only [toUniversalCurve, toEllObjOverMap_comp, specializeEllipticOver_map]

/-- The point of the scheme `D.rep` of markings of the universal curve which classifies a marked
curve. -/
private noncomputable def classifyingMap (X : MuMarkedWeierstrassCurve A N) :
    Spec (.of A) ⟶ (D.rep (universalObj K)).left :=
  (D.classify (toUniversalCurve K X.curve) (levelStructure X.curve X.marking)).base

private theorem classifyingMap_comp_hom (X : MuMarkedWeierstrassCurve A N) :
    classifyingMap D X ≫ (D.rep (universalObj K)).hom = (toUniversalCurve K X.curve).base := by
  have h := congrArg EllObj.Hom.base (D.classify_comp_baseChangeFunctorHom
    (toUniversalCurve K X.curve) (levelStructure X.curve X.marking))
  rwa [EllObj.comp_base, EllObj.baseChangeFunctorHom_base] at h

private theorem classifyingMap_map (X : MuMarkedWeierstrassCurve A N) (φ : A →ₐ[K] B) :
    classifyingMap D (X.map (φ : A →+* B)) =
      Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ classifyingMap D X := by
  let f : (X.curve.map (φ : A →+* B)).toEllObjOver K ⟶ X.curve.toEllObjOver K :=
    toEllObjOverMap φ rfl
  have hX : X.map (φ : A →+* B) =
      X.pullback (X.curve.map (φ : A →+* B)) f.isPullback f.zero_total := by
    rw [map_def]
    exact pullback_congr _ _ _ _ _ rfl (by simp [f])
  have h : f ≫ D.classify (toUniversalCurve K X.curve) (levelStructure X.curve X.marking) =
      D.classify (toUniversalCurve K (X.curve.map (φ : A →+* B)))
        (levelStructure _ (EllipticCurveGeom.muHomPullback N f.isPullback f.zero_total
          X.marking)) := by
    rw [D.comp_classify, toEllObjOverMap_comp_toUniversalCurve, levelStructure_muHomPullback]
  rw [hX, ← toEllObjOverMap_base (W := X.curve) φ rfl]
  -- the curve and the marking of a pullback are the given ones by definition
  exact (congrArg EllObj.Hom.base h.symm).trans (EllObj.comp_base _ _)

private theorem classifyingMap_injective :
    Function.Injective (classifyingMap (A := A) D) := by
  intro X Y h
  have hφ : (toUniversalCurve K X.curve).base = (toUniversalCurve K Y.curve).base := by
    rw [← classifyingMap_comp_hom, ← classifyingMap_comp_hom, h]
  have hc : X.curve = Y.curve := by
    rw [toUniversalCurve_base, toUniversalCurve_base] at hφ
    have hφ' := congrArg CommRingCat.Hom.hom (Spec.map_injective hφ)
    dsimp only [CommRingCat.hom_ofHom] at hφ'
    rw [← X.curve.map_specializeEllipticOver K, hφ', map_specializeEllipticOver]
  obtain ⟨W, α⟩ := X
  obtain ⟨W', β⟩ := Y
  dsimp only at hc
  subst hc
  have hk : D.classify (toUniversalCurve K W) (levelStructure W α) =
      D.classify (toUniversalCurve K W) (levelStructure W β) :=
    EllObj.hom_ext_of_comp ((universalObj K).baseChangeFunctorHom (D.rep (universalObj K)))
      (by simp) h
  have hs := D.map_classify_universal (toUniversalCurve K W) (levelStructure W α)
  rw [hk, D.map_classify_universal] at hs
  exact mk_inj.mpr (congrArg Subtype.val
    ((ModuliProblem.multiplicativeLevelEquiv _).symm.injective hs)).symm

private theorem exists_classifyingMap_eq (b : Spec (.of A) ⟶ (D.rep (universalObj K)).left)
    (hb : b ≫ (D.rep (universalObj K)).hom ≫ (universalObj K).structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    ∃ X : MuMarkedWeierstrassCurve A N, classifyingMap D X = b := by
  obtain ⟨φ, hφ⟩ := exists_algHom_SpecMap_eq (R := K) (A := Universal.EllipticRingOver K)
    (b ≫ (D.rep (universalObj K)).hom) ((Category.assoc _ _ _).trans hb)
  let W := (Universal.ellipticCurveOver K).map (φ : _ →+* A)
  have hW : (toUniversalCurve K W).base = b ≫ (D.rep (universalObj K)).hom := by
    rw [toUniversalCurve_base, specializeEllipticOver_map_ellipticCurveOver, ← hφ,
      AlgHom.toRingHom_eq_coe]
  let k : W.toEllObjOver K ⟶ (universalObj K).baseChangeFunctor.obj (D.rep (universalObj K)) :=
    EllObj.Hom.lift ((universalObj K).baseChangeFunctorHom _) (toUniversalCurve K W) b
      (by rw [EllObj.baseChangeFunctorHom_base]; exact hW.symm)
  let α := ModuliProblem.multiplicativeLevelEquiv (W.toEllObjOver K)
    ((ModuliProblem.multiplicativeLevel (Spec (.of K)) N).map k.op (D.universal (universalObj K)))
  have := α.property.1
  have := α.property.2
  refine ⟨⟨W, α.val⟩, ?_⟩
  have hk : D.classify (toUniversalCurve K W) (levelStructure W α.val) = k :=
    D.hom_ext_universal
      ((D.classify_comp_baseChangeFunctorHom _ _).trans (EllObj.Hom.lift_comp _ _ _ _).symm)
      ((D.map_classify_universal _ _).trans (Equiv.symm_apply_apply _ _))
  exact (congrArg EllObj.Hom.base hk).trans (EllObj.Hom.lift_base _ _ _ _)

end Existence

/-! ### Universal marked curves -/

variable (K N) in
/-- The functor of `μ_N`-marked Weierstrass curves on `K`-algebras. Homomorphisms act by base
change. -/
@[expose, simps obj] noncomputable def functor : CommAlgCat.{u} K ⥤ Type u where
  obj A := MuMarkedWeierstrassCurve A N
  map φ := ↾fun X ↦ X.map (φ.hom : _ →+* _)
  map_id _ := ConcreteCategory.hom_ext _ _ fun X ↦ X.map_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun X ↦ by simp [AlgHom.comp_toRingHom]

/-- The functor of marked curves sends a homomorphism to base change along it. -/
@[simp]
theorem functor_map_apply {A B : CommAlgCat.{u} K} (φ : A ⟶ B) (X : MuMarkedWeierstrassCurve A N) :
    (functor K N).map φ X = X.map (φ.hom : A →+* B) :=
  (rfl)

variable {R : Type u} [CommRing R] [Algebra K R]

variable (K) in
/-- A marked curve `U` over a `K`-algebra `R` is **universal** if `R` corepresents the functor of
marked curves on `K`-algebras, with universal element `U`. Equivalently, every marked curve over
every `K`-algebra `A` is the base change of `U` along exactly one homomorphism `R → A` of
`K`-algebras (`isUniversal_iff`). -/
def IsUniversal (U : MuMarkedWeierstrassCurve R N) : Prop :=
  ∃ e : (functor K N).CorepresentableBy (.of K R), e.homEquiv (𝟙 _) = U

namespace IsUniversal

variable {U : MuMarkedWeierstrassCurve R N} (hU : U.IsUniversal K)
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- The ring of a universal marked curve corepresents the functor of marked curves. -/
noncomputable def corepresentableBy : (functor K N).CorepresentableBy (.of K R) :=
  hU.choose

/-- The bijection of the corepresentation sends a homomorphism to the base change of the universal
marked curve along it. -/
@[simp]
theorem corepresentableBy_homEquiv_apply {A : CommAlgCat.{u} K} (φ : .of K R ⟶ A) :
    hU.corepresentableBy.homEquiv φ = U.map (φ.hom : R →+* A) := by
  rw [Functor.CorepresentableBy.homEquiv_eq, corepresentableBy, hU.choose_spec, functor_map_apply]

/-- The homomorphism which **classifies** a marked curve `X` over a `K`-algebra `A`: the one along
which the universal marked curve is carried to `X`. -/
noncomputable def lift (X : MuMarkedWeierstrassCurve A N) : R →ₐ[K] A :=
  (hU.corepresentableBy.homEquiv (Y := .of K A) |>.symm X).hom

/-- The universal marked curve is carried to `X` by the homomorphism classifying `X`. -/
@[simp]
theorem map_lift (X : MuMarkedWeierstrassCurve A N) : U.map (hU.lift X : R →+* A) = X :=
  (hU.corepresentableBy_homEquiv_apply _).symm.trans (Equiv.apply_symm_apply _ X)

include hU in
/-- Homomorphisms out of `R` are equal if they carry the universal marked curve to the same
curve. -/
theorem algHom_ext {φ ψ : R →ₐ[K] A} (h : U.map (φ : R →+* A) = U.map (ψ : R →+* A)) :
    φ = ψ := by
  have h' : CommAlgCat.ofHom φ = CommAlgCat.ofHom ψ := hU.corepresentableBy.homEquiv.injective <| by
    rw [corepresentableBy_homEquiv_apply, corepresentableBy_homEquiv_apply, CommAlgCat.hom_ofHom,
      CommAlgCat.hom_ofHom, h]
  simpa only [CommAlgCat.hom_ofHom] using congrArg CommAlgCat.Hom.hom h'

/-- The classifying homomorphism is the only one which carries the universal marked curve to `X`. -/
theorem eq_lift {X : MuMarkedWeierstrassCurve A N} {φ : R →ₐ[K] A} (h : U.map (φ : R →+* A) = X) :
    φ = hU.lift X :=
  hU.algHom_ext (h.trans (hU.map_lift X).symm)

/-- A homomorphism classifies the marked curve which it produces. -/
@[simp]
theorem lift_map (φ : R →ₐ[K] A) : hU.lift (U.map (φ : R →+* A)) = φ :=
  (hU.eq_lift rfl).symm

/-- The universal marked curve is classified by the identity. -/
@[simp]
theorem lift_self : hU.lift U = AlgHom.id K R :=
  (hU.eq_lift (by rw [AlgHom.id_toRingHom, map_id])).symm

/-- Classifying homomorphisms commute with base change. -/
@[simp]
theorem lift_map_algHom (X : MuMarkedWeierstrassCurve A N) (φ : A →ₐ[K] B) :
    hU.lift (X.map (φ : A →+* B)) = φ.comp (hU.lift X) := by
  refine (hU.eq_lift ?_).symm
  rw [AlgHom.comp_toRingHom, ← map_map, map_lift]

end IsUniversal

/-- A marked curve `U` is universal if and only if every marked curve over every `K`-algebra is the
base change of `U` along exactly one homomorphism of `K`-algebras. -/
theorem isUniversal_iff {U : MuMarkedWeierstrassCurve R N} :
    U.IsUniversal K ↔ ∀ ⦃A : Type u⦄ [CommRing A] [Algebra K A] (X : MuMarkedWeierstrassCurve A N),
      ∃! φ : R →ₐ[K] A, U.map (φ : R →+* A) = X := by
  refine ⟨fun hU A _ _ X ↦ ⟨hU.lift X, hU.map_lift X, fun φ h ↦ hU.eq_lift h⟩, fun h ↦ ?_⟩
  -- the values of `Equiv.ofBijective f _` are those of `f` by definition
  refine ⟨{ homEquiv := .ofBijective (fun φ ↦ (functor K N).map φ U) ⟨fun φ ψ hφ ↦ ?_, fun X ↦ ?_⟩
            homEquiv_comp := fun φ ψ ↦ Functor.map_comp_apply (functor K N) ψ φ U },
    Functor.map_id_apply (functor K N) (.of K R) U⟩
  · dsimp only at hφ
    rw [functor_map_apply, functor_map_apply] at hφ
    exact CommAlgCat.hom_ext ((h _).unique hφ rfl)
  · obtain ⟨φ, hφ, -⟩ := h X
    refine ⟨CommAlgCat.ofHom φ, ?_⟩
    dsimp only
    rw [functor_map_apply, CommAlgCat.hom_ofHom, hφ]

namespace IsUniversal

variable {U : MuMarkedWeierstrassCurve R N} (hU : U.IsUniversal K)
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- The **coaction** `R → R[u, u⁻¹, r, s, t]` on the ring of the universal marked curve `U`. It
classifies the transform of `U` by the universal change of variables. -/
noncomputable def coaction : R →ₐ[K] ChangeRing R :=
  hU.lift (ChangeRing.universalChange R • U.map (algebraMap R (ChangeRing R)))

/-- The coaction carries the universal marked curve to its transform by the universal change of
variables. -/
@[simp]
theorem map_coaction : U.map (hU.coaction : R →+* ChangeRing R) =
    ChangeRing.universalChange R • U.map (algebraMap R (ChangeRing R)) :=
  hU.map_lift _

/-- The coaction followed by the homomorphism given by a marked curve `X` and a change of variables
`C` classifies `C • X`. -/
theorem lift_coaction {A : Type u} [CommRing A] [Algebra K A] (X : MuMarkedWeierstrassCurve A N)
    (C : VariableChange A) (r : R) :
    ChangeRing.lift ((hU.lift X : R →+* A), C) (hU.coaction r) = hU.lift (C • X) r := by
  let ρ : ChangeRing R →ₐ[K] A :=
    { ChangeRing.lift ((hU.lift X : R →+* A), C) with
      commutes' := fun x ↦ by simp [IsScalarTower.algebraMap_apply K R (ChangeRing R)] }
  refine DFunLike.congr_fun (hU.eq_lift (φ := ρ.comp hU.coaction) ?_) r
  have hρ : (ρ : ChangeRing R →+* A) = ChangeRing.lift ((hU.lift X : R →+* A), C) :=
    AlgHom.toRingHom_mk _ _
  rw [AlgHom.comp_toRingHom, ← map_map, map_coaction, map_variableChange, map_map, hρ,
    ChangeRing.map_lift, ChangeRing.lift_comp_algebraMap, map_lift]

section AlgEquiv

variable {R' : Type u} [CommRing R'] [Algebra K R'] {U' : MuMarkedWeierstrassCurve R' N}
  (hU' : U'.IsUniversal K)

/-- **Universal marked curves are unique** up to a unique isomorphism of `K`-algebras:
`algEquiv` carries `U` to `U'` (`map_algEquiv`), and it is the only isomorphism which does
(`eq_algEquiv`). -/
noncomputable def algEquiv : R ≃ₐ[K] R' :=
  CommAlgCat.algEquivOfIso (hU.corepresentableBy.uniqueUpToIso hU'.corepresentableBy)

/-- The isomorphism `algEquiv` carries the universal marked curve `U` to `U'`. -/
@[simp]
theorem map_algEquiv : U.map (hU.algEquiv hU' : R →+* R') = U' := by
  have h := hU.corepresentableBy.homEquiv_uniqueUpToIso_hom hU'.corepresentableBy
  rw [corepresentableBy_homEquiv_apply, corepresentableBy_homEquiv_apply, CommAlgCat.hom_id,
    AlgHom.id_toRingHom, map_id] at h
  -- the isomorphism `CommAlgCat.algEquivOfIso i` is `i.hom` as a homomorphism, by definition
  exact h

/-- The isomorphism `algEquiv` is the classifying homomorphism. -/
@[simp]
theorem toAlgHom_algEquiv : (hU.algEquiv hU' : R →ₐ[K] R') = hU.lift U' :=
  hU.eq_lift (by rw [AlgEquiv.toAlgHom_toRingHom, map_algEquiv])

/-- An isomorphism of `K`-algebras which carries `U` to `U'` is `algEquiv`. -/
theorem eq_algEquiv {e : R ≃ₐ[K] R'} (h : U.map (e : R →+* R') = U') : e = hU.algEquiv hU' :=
  AlgEquiv.coe_toAlgHom_injective <|
    (hU.eq_lift (by rw [AlgEquiv.toAlgHom_toRingHom, h])).trans (hU.toAlgHom_algEquiv hU').symm

/-- The inverse of `algEquiv` is `algEquiv` with the two universal marked curves exchanged. -/
@[simp]
theorem algEquiv_symm : (hU.algEquiv hU').symm = hU'.algEquiv hU :=
  -- the inverse of `uniqueUpToIso` is defined by exchanging the two corepresentations
  (rfl)

end AlgEquiv

include hU in
/-- **Universal marked curves commute with extension of scalars**: if `U` over `R` is universal for
`K`-algebras, its base change to `K' ⊗[K] R` is universal for `K'`-algebras. -/
theorem baseChange (K' : Type u) [CommRing K'] [Algebra K K'] :
    (U.map ((Algebra.TensorProduct.includeRight : R →ₐ[K] K' ⊗[K] R) :
      R →+* K' ⊗[K] R)).IsUniversal K' := by
  refine isUniversal_iff.mpr fun A _ _ X ↦ ?_
  let : Algebra K A := .compHom A (algebraMap K K')
  have : IsScalarTower K K' A := .of_algebraMap_eq' rfl
  let e := Algebra.TensorProduct.liftEquivRight K K' R A
  have he (φ : K' ⊗[K] R →ₐ[K'] A) :
      (φ : K' ⊗[K] R →+* A).comp
        ((Algebra.TensorProduct.includeRight : R →ₐ[K] K' ⊗[K] R) : R →+* K' ⊗[K] R) =
          (e.symm φ : R →+* A) := by
    rw [Algebra.TensorProduct.liftEquivRight_symm_apply, AlgHom.comp_toRingHom,
      AlgHom.coe_restrictScalars]
  refine ⟨e (hU.lift X), ?_, fun ψ hψ ↦ ?_⟩
  · dsimp only
    rw [map_map, he, e.symm_apply_apply, map_lift]
  · dsimp only at hψ
    rw [map_map, he] at hψ
    exact e.symm_apply_eq.mp (hU.eq_lift hψ)

/-- The coaction commutes with extension of scalars. -/
theorem coaction_baseChange (K' : Type u) [CommRing K'] [Algebra K K'] (r : R) :
    (hU.baseChange K').coaction (1 ⊗ₜ r) =
      ChangeRing.mapAlgHom (Algebra.TensorProduct.includeRight : R →ₐ[K] K' ⊗[K] R)
        (hU.coaction r) := by
  let i : R →ₐ[K] K' ⊗[K] R := Algebra.TensorProduct.includeRight
  have h : ((hU.baseChange K').coaction.restrictScalars K).comp i =
      (ChangeRing.mapAlgHom i).comp hU.coaction := hU.algHom_ext <| by
    rw [AlgHom.comp_toRingHom, AlgHom.coe_restrictScalars, ← map_map, map_coaction,
      AlgHom.comp_toRingHom, ← map_map, map_coaction, map_variableChange, map_map, map_map,
      ChangeRing.toRingHom_mapAlgHom, ChangeRing.universalChange_map_map,
      ChangeRing.map_comp_algebraMap]
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, i,
    Algebra.TensorProduct.includeRight_apply] using DFunLike.congr_fun h r

end IsUniversal

variable (K N) in
/-- There is a universal marked curve over a flat `K`-algebra. -/
private theorem exists_isUniversal_flat (hN : IsUnit (N : K)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra K R) (U : MuMarkedWeierstrassCurve R N),
      U.IsUniversal K ∧ Module.Flat K R := by
  have hN' (b : Spec (.of K)) : (N : (Spec (.of K)).residueField b) ≠ 0 := by
    simpa using Scheme.intCast_residueField_ne_zero_of_isUnit (X := Spec (.of K)) (n := N)
      (by simpa using hN) b
  -- the scheme of markings of the universal elliptic curve is finite étale over an affine scheme
  let D := ModuliProblem.multiplicativeLevelRelRepData hN'
  let Z := D.rep (universalObj K)
  have : IsFinite Z.hom :=
    D.hasProperty_iff.mp (ModuliProblem.hasProperty_isFinite_multiplicativeLevel hN' D) _
  have : Etale Z.hom :=
    D.hasProperty_iff.mp (ModuliProblem.hasProperty_etale_multiplicativeLevel hN' D) _
  have : IsAffine (universalObj K).base := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine Z.left := isAffine_of_isAffineHom Z.hom
  let R := Γ(Z.left, ⊤)
  let e : Z.left ≅ Spec R := Z.left.isoSpec
  obtain ⟨a, ha⟩ := Spec.map_surjective
    (e.inv ≫ Z.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Universal.EllipticRingOver K))))
  let : Algebra K R := a.hom.toAlgebra
  have haR : CommRingCat.ofHom (algebraMap K R) = a := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  rw [← haR] at ha
  have hflat : Module.Flat K R := by
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap K (Universal.EllipticRingOver K)))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
        (inferInstanceAs (Module.Flat K (Universal.EllipticRingOver K))))
    exact RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp (ha ▸ inferInstance :
      Flat (Spec.map (CommRingCat.ofHom (algebraMap K R)))))
  obtain ⟨U, hU⟩ := exists_classifyingMap_eq D (A := R) e.inv ha.symm
  have hmap {A : Type u} [CommRing A] [Algebra K A] (φ : R →ₐ[K] A) :
      classifyingMap D (U.map (φ : R →+* A)) ≫ e.hom =
        Spec.map (CommRingCat.ofHom (φ : R →+* A)) := by
    rw [classifyingMap_map, hU, Category.assoc, e.inv_hom_id, Category.comp_id]
  refine ⟨R, inferInstance, inferInstance, U, isUniversal_iff.mpr fun A _ _ X ↦ ?_, hflat⟩
  have hX : (classifyingMap D X ≫ e.hom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
    rw [ha, Category.assoc, e.hom_inv_id_assoc, reassoc_of% classifyingMap_comp_hom D X]
    exact (toUniversalCurve K X.curve).base_structureMap
  obtain ⟨φ, hφ⟩ := exists_algHom_SpecMap_eq (R := K) (A := R) _ hX
  refine ⟨φ, classifyingMap_injective D ((cancel_mono e.hom).mp ((hmap φ).trans hφ)),
    fun ψ hψ ↦ Spec.homEquivAlgHom.symm.injective (Subtype.ext ?_)⟩
  rw [Spec.homEquivAlgHom_symm_apply_val, Spec.homEquivAlgHom_symm_apply_val, hφ, ← hψ]
  exact (hmap ψ).symm

variable (K N) in
/-- **The universal marked curve.** Let `N` be invertible in `K`. There is a universal `μ_N`-marked
Weierstrass curve over a `K`-algebra. -/
theorem exists_isUniversal (hN : IsUnit (N : K)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra K R) (U : MuMarkedWeierstrassCurve R N),
      U.IsUniversal K :=
  have ⟨R, _, _, U, hU, _⟩ := exists_isUniversal_flat K N hN
  ⟨R, _, _, U, hU⟩

/-- If `N` is invertible in `K`, the ring of the universal marked curve is flat over `K`. -/
theorem IsUniversal.flat {U : MuMarkedWeierstrassCurve R N} (hU : U.IsUniversal K)
    (hN : IsUnit (N : K)) : Module.Flat K R :=
  have ⟨_, _, _, _, hU', _⟩ := exists_isUniversal_flat K N hN
  .of_linearEquiv (hU.algEquiv hU').toLinearEquiv

end TauCeti.MuMarkedWeierstrassCurve
