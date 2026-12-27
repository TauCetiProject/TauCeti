/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Weierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Representability

/-!
# The universal marked Weierstrass curve

Let `K` be a commutative ring and `N ≥ 1`. A `μ_N`-marked Weierstrass curve `U` over a `K`-algebra
`R` is *universal* (`TauCeti.MuMarkedWeierstrassCurve.IsUniversal`) if every marked curve over every
`K`-algebra `A` is the base change of `U` along exactly one homomorphism `R → A` of `K`-algebras. In
other words, `R` corepresents the functor of marked Weierstrass curves. No isomorphisms are divided
out: the equation is part of the structure, so there is a universal marked curve for every `N`, also
when `Y₁(N)` is not a fine moduli space.

If `N` is invertible in `K`, a universal marked curve exists
(`TauCeti.MuMarkedWeierstrassCurve.exists_isUniversal`). Over the ring `K[a₁, ⋯, a₆][Δ⁻¹]` there is
a universal elliptic Weierstrass equation. The closed immersions of `μ_N` into its `N`-torsion are
represented by a finite étale scheme, whose ring of functions is `R`.

## Main declarations

* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal`: the universal property.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.lift`: the homomorphism classifying a marked curve.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.algEquiv`: uniqueness.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.baseChange`: the base change of a universal marked
  curve to `K' ⊗ R` is universal over `K'`.
* `TauCeti.MuMarkedWeierstrassCurve.exists_isUniversal`: existence.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.flat`: flatness of the ring over which it lives.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* N. M. Katz and B. Mazur, *Arithmetic moduli of elliptic curves*, Annals of Math. Studies 108,
  Princeton University Press, 1985, Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry WeierstrassCurve
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open scoped TensorProduct

universe u

namespace TauCeti.MuMarkedWeierstrassCurve

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N]

section Existence

/-! ### Marked curves as objects of `Ell/K` with a level structure -/

variable {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

variable (K) in
/-- The elliptic curve of a Weierstrass equation over a `K`-algebra, as an object of `Ell/K`. -/
private noncomputable abbrev ellObj (W : WeierstrassCurve A) [W.IsElliptic] :
    EllObj (Spec (.of K)) :=
  ⟨Spec (.of A), Spec.map (CommRingCat.ofHom (algebraMap K A)), W.toEllipticCurveGeom⟩

/-- The arrow of `Ell/K` given by base change of a Weierstrass equation along `φ : A → B`. The base
change `W'` is allowed to be only propositionally equal to `W.map φ`. -/
private noncomputable def ellObjMap {W : WeierstrassCurve A} [W.IsElliptic]
    {W' : WeierstrassCurve B} [W'.IsElliptic] (φ : A →ₐ[K] B) (h : W' = W.map (φ : A →+* B)) :
    ellObj K W' ⟶ ellObj K W where
  base := Spec.map (CommRingCat.ofHom (φ : A →+* B))
  base_structureMap := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.comp_algebraMap]
  total := W'.toEllipticCurveGeomIso.hom ≫ eqToHom (congrArg projModel h) ≫
    W.projModelBaseChange (φ : A →+* B) ≫ W.toEllipticCurveGeomIso.inv
  isPullback := by
    subst h
    simpa using W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (φ : A →+* B)
  zero_total := by
    subst h
    simpa using W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange (φ : A →+* B)

private theorem ellObjMap_comp {C : Type u} [CommRing C] [Algebra K C] {W : WeierstrassCurve A}
    [W.IsElliptic] {W' : WeierstrassCurve B} [W'.IsElliptic] {W'' : WeierstrassCurve C}
    [W''.IsElliptic] {φ : A →ₐ[K] B} {ψ : B →ₐ[K] C} {χ : A →ₐ[K] C}
    (h : W' = W.map (φ : A →+* B)) (h' : W'' = W'.map (ψ : B →+* C))
    (h'' : W'' = W.map (χ : A →+* C)) (hχ : ψ.comp φ = χ) :
    ellObjMap ψ h' ≫ ellObjMap φ h = ellObjMap χ h'' := by
  subst hχ
  ext
  simp only [EllObj.comp_total, ellObjMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [eqToHom_projModelBaseChange_comp_assoc _ _ h h']
  rfl

/-- A marking of an elliptic Weierstrass equation, as a structure of the multiplicative level
problem. -/
private noncomputable def levelStructure (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (mu (Spec (.of A)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X) [hα : IsMonHom α]
    [hα' : IsClosedImmersion α.left] :
    (ModuliProblem.multiplicativeLevel (Spec (.of K)) N).obj (op (ellObj K W)) :=
  (ModuliProblem.multiplicativeLevelEquiv (ellObj K W)).symm ⟨α, hα, hα'⟩

private theorem levelStructure_muHomPullback {W : WeierstrassCurve A} [W.IsElliptic]
    {W' : WeierstrassCurve B} [W'.IsElliptic] (f : ellObj K W' ⟶ ellObj K W)
    (α : (mu (Spec (.of A)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X) [IsMonHom α]
    [IsClosedImmersion α.left] :
    levelStructure (K := K) W' (EllipticCurveGeom.muHomPullback N f.isPullback f.zero_total α) =
      (ModuliProblem.multiplicativeLevel (Spec (.of K)) N).map f.op (levelStructure W α) := by
  refine (ModuliProblem.multiplicativeLevelEquiv (ellObj K W')).injective (Subtype.ext ?_)
  rw [ModuliProblem.multiplicativeLevelEquiv_map]
  simp only [levelStructure, Equiv.apply_symm_apply]

variable (K) in
/-- There is a universal elliptic Weierstrass curve over the `K`-algebra `K[a₁, ⋯, a₆][Δ⁻¹]`, which
is flat. -/
private theorem exists_universalCurve :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra K R) (_ : Module.Flat K R)
      (W₀ : WeierstrassCurve R) (_ : W₀.IsElliptic),
      ∀ {A : Type u} [CommRing A] [Algebra K A] (W : WeierstrassCurve A) [W.IsElliptic],
        ∃! φ : R →ₐ[K] A, W = W₀.map (φ : R →+* A) := by
  -- the `ℤ`-algebra structure for which every ring homomorphism is linear
  let : Algebra ℤ Universal.EllipticRing := Ring.toIntAlgebra _
  let i : Universal.EllipticRing →ₐ[ℤ] K ⊗[ℤ] Universal.EllipticRing :=
    Algebra.TensorProduct.includeRight
  have : Module.Flat ℤ Universal.EllipticRing :=
    .trans ℤ (MvPolynomial Coeff ℤ) Universal.EllipticRing
  refine ⟨K ⊗[ℤ] Universal.EllipticRing, inferInstance, inferInstance, inferInstance,
    Universal.ellipticCurve.map (i : _ →+* _), inferInstance, fun {A} _ _ W _ ↦ ?_⟩
  let e := Algebra.TensorProduct.liftEquivRight ℤ K Universal.EllipticRing A
  have he (φ : K ⊗[ℤ] Universal.EllipticRing →ₐ[K] A) :
      (φ : K ⊗[ℤ] Universal.EllipticRing →+* A).comp
        (i : Universal.EllipticRing →+* K ⊗[ℤ] Universal.EllipticRing) =
          (e.symm φ : Universal.EllipticRing →+* A) := rfl
  refine ⟨e W.specializeElliptic.toIntAlgHom, ?_, fun ψ hψ ↦ ?_⟩
  · dsimp only
    rw [WeierstrassCurve.map_map, he, e.symm_apply_apply]
    exact W.map_specializeElliptic.symm
  · have h : (e.symm ψ : Universal.EllipticRing →+* A) = W.specializeElliptic := by
      dsimp only at hψ
      rw [WeierstrassCurve.map_map, he] at hψ
      subst hψ
      exact (specializeElliptic_map_ellipticCurve _).symm
    exact e.symm_apply_eq.mp (AlgHom.ext (RingHom.congr_fun h))

variable {R : Type u} [CommRing R] [Algebra K R] {W₀ : WeierstrassCurve R} [W₀.IsElliptic]
  (hW₀ : ∀ {A : Type u} [CommRing A] [Algebra K A] (W : WeierstrassCurve A) [W.IsElliptic],
    ∃! φ : R →ₐ[K] A, W = W₀.map (φ : R →+* A))
  (D : (ModuliProblem.multiplicativeLevel (Spec (.of K)) N).RelRepData)

/-- The arrow of `Ell/K` which exhibits an elliptic Weierstrass equation as a base change of the
universal one. -/
private noncomputable def toUniversalCurve (W : WeierstrassCurve A) [W.IsElliptic] :
    ellObj K W ⟶ ellObj K W₀ :=
  ellObjMap _ (hW₀ W).choose_spec.1

private theorem ellObjMap_comp_toUniversalCurve {W : WeierstrassCurve A} [W.IsElliptic]
    {W' : WeierstrassCurve B} [W'.IsElliptic] (φ : A →ₐ[K] B) (h : W' = W.map (φ : A →+* B)) :
    ellObjMap φ h ≫ toUniversalCurve hW₀ W = toUniversalCurve hW₀ W' := by
  have hW := (hW₀ W).choose_spec.1
  refine ellObjMap_comp _ _ _ ((hW₀ W').unique ?_ (hW₀ W').choose_spec.1)
  rw [h]
  conv_lhs => rw [hW]
  rfl

/-- The point of the scheme `D.rep` of markings of the universal curve which classifies a marked
curve. -/
private noncomputable def classifyingMap (X : MuMarkedWeierstrassCurve A N) :
    Spec (.of A) ⟶ (D.rep (ellObj K W₀)).left :=
  (D.classify (toUniversalCurve hW₀ X.curve) (levelStructure X.curve X.marking)).base

private theorem classifyingMap_comp_hom (X : MuMarkedWeierstrassCurve A N) :
    classifyingMap hW₀ D X ≫ (D.rep (ellObj K W₀)).hom = (toUniversalCurve hW₀ X.curve).base := by
  have h := congrArg EllObj.Hom.base (D.classify_comp_baseChangeFunctorHom
    (toUniversalCurve hW₀ X.curve) (levelStructure X.curve X.marking))
  rwa [EllObj.comp_base, EllObj.baseChangeFunctorHom_base] at h

private theorem classifyingMap_map (X : MuMarkedWeierstrassCurve A N) (φ : A →ₐ[K] B) :
    classifyingMap hW₀ D (X.map (φ : A →+* B)) =
      Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ classifyingMap hW₀ D X := by
  let f : ellObj K (X.curve.map (φ : A →+* B)) ⟶ ellObj K X.curve := ellObjMap φ rfl
  have hX : X.map (φ : A →+* B) =
      X.pullback (X.curve.map (φ : A →+* B)) f.isPullback f.zero_total := by
    rw [map_def]
    exact pullback_congr _ _ _ _ _ rfl (by simp [f, ellObjMap])
  have h : f ≫ D.classify (toUniversalCurve hW₀ X.curve) (levelStructure X.curve X.marking) =
      D.classify (toUniversalCurve hW₀ (X.curve.map (φ : A →+* B)))
        (levelStructure _ (EllipticCurveGeom.muHomPullback N f.isPullback f.zero_total
          X.marking)) := by
    rw [D.comp_classify, ellObjMap_comp_toUniversalCurve, levelStructure_muHomPullback]
  rw [hX]
  -- the curve and the marking of a pullback are the given ones by definition
  exact congrArg EllObj.Hom.base h.symm

private theorem classifyingMap_injective :
    Function.Injective (classifyingMap (A := A) hW₀ D) := by
  intro X Y h
  have hφ : (toUniversalCurve hW₀ X.curve).base = (toUniversalCurve hW₀ Y.curve).base := by
    rw [← classifyingMap_comp_hom, ← classifyingMap_comp_hom, h]
  have hc : X.curve = Y.curve := by
    have hφ' := congrArg CommRingCat.Hom.hom (Spec.map_injective hφ)
    exact (hW₀ X.curve).choose_spec.1.trans
      ((congrArg W₀.map hφ').trans (hW₀ Y.curve).choose_spec.1.symm)
  obtain ⟨W, α⟩ := X
  obtain ⟨W', β⟩ := Y
  dsimp only at hc
  subst hc
  have hk : D.classify (toUniversalCurve hW₀ W) (levelStructure W α) =
      D.classify (toUniversalCurve hW₀ W) (levelStructure W β) :=
    EllObj.hom_ext_of_comp ((ellObj K W₀).baseChangeFunctorHom (D.rep (ellObj K W₀))) (by simp) h
  have hs := D.map_classify_universal (toUniversalCurve hW₀ W) (levelStructure W α)
  rw [hk, D.map_classify_universal] at hs
  exact mk_inj.mpr (congrArg Subtype.val
    ((ModuliProblem.multiplicativeLevelEquiv _).symm.injective hs)).symm

private theorem exists_classifyingMap_eq (b : Spec (.of A) ⟶ (D.rep (ellObj K W₀)).left)
    (hb : b ≫ (D.rep (ellObj K W₀)).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    ∃ X : MuMarkedWeierstrassCurve A N, classifyingMap hW₀ D X = b := by
  obtain ⟨f, hf⟩ := Spec.map_surjective (b ≫ (D.rep (ellObj K W₀)).hom)
  have hfK : f.hom.comp (algebraMap K R) = algebraMap K A := by
    rw [← Category.assoc, ← hf, ← Spec.map_comp] at hb
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hb)
  let φ : R →ₐ[K] A := { f.hom with commutes' := RingHom.congr_fun hfK }
  let W := W₀.map (φ : R →+* A)
  have hW : (toUniversalCurve hW₀ W).base = b ≫ (D.rep (ellObj K W₀)).hom := by
    rw [← hf]
    exact congrArg (fun ψ : R →ₐ[K] A ↦ Spec.map (CommRingCat.ofHom (ψ : R →+* A)))
      ((hW₀ W).unique (hW₀ W).choose_spec.1 rfl)
  let k : ellObj K W ⟶ (ellObj K W₀).baseChangeFunctor.obj (D.rep (ellObj K W₀)) :=
    EllObj.Hom.lift ((ellObj K W₀).baseChangeFunctorHom _) (toUniversalCurve hW₀ W) b
      (by rw [EllObj.baseChangeFunctorHom_base]; exact hW.symm)
  let α := ModuliProblem.multiplicativeLevelEquiv (ellObj K W)
    ((ModuliProblem.multiplicativeLevel (Spec (.of K)) N).map k.op (D.universal (ellObj K W₀)))
  have := α.property.1
  have := α.property.2
  refine ⟨⟨W, α.val⟩, ?_⟩
  have hk : D.classify (toUniversalCurve hW₀ W) (levelStructure W α.val) = k :=
    D.hom_ext_universal
      ((D.classify_comp_baseChangeFunctorHom _ _).trans (EllObj.Hom.lift_comp _ _ _ _).symm)
      ((D.map_classify_universal _ _).trans (Equiv.symm_apply_apply _ _))
  exact (congrArg EllObj.Hom.base hk).trans (EllObj.Hom.lift_base _ _ _ _)

end Existence

/-! ### Universal marked curves -/

variable {R : Type u} [CommRing R] [Algebra K R]

variable (K) in
/-- A marked curve `U` over a `K`-algebra `R` is **universal** if every marked curve over every
`K`-algebra `A` is the base change of `U` along exactly one homomorphism `R → A` of `K`-algebras. -/
def IsUniversal (U : MuMarkedWeierstrassCurve R N) : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] [Algebra K A] (X : MuMarkedWeierstrassCurve A N),
    ∃! φ : R →ₐ[K] A, U.map (φ : R →+* A) = X

namespace IsUniversal

variable {U : MuMarkedWeierstrassCurve R N} (hU : U.IsUniversal K)
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- The homomorphism which **classifies** a marked curve `X` over a `K`-algebra `A`: the one along
which the universal marked curve is carried to `X`. -/
noncomputable def lift (X : MuMarkedWeierstrassCurve A N) : R →ₐ[K] A :=
  (hU X).choose

/-- The universal marked curve is carried to `X` by the homomorphism classifying `X`. -/
@[simp]
theorem map_lift (X : MuMarkedWeierstrassCurve A N) : U.map (hU.lift X : R →+* A) = X :=
  (hU X).choose_spec.1

/-- The classifying homomorphism is the only one which carries the universal marked curve to `X`. -/
theorem eq_lift {X : MuMarkedWeierstrassCurve A N} {φ : R →ₐ[K] A} (h : U.map (φ : R →+* A) = X) :
    φ = hU.lift X :=
  (hU X).choose_spec.2 φ h

/-- A homomorphism classifies the marked curve which it produces. -/
@[simp]
theorem lift_map (φ : R →ₐ[K] A) : hU.lift (U.map (φ : R →+* A)) = φ :=
  (hU.eq_lift rfl).symm

include hU in
/-- Homomorphisms out of `R` are equal if they carry the universal marked curve to the same
curve. -/
theorem algHom_ext {φ ψ : R →ₐ[K] A} (h : U.map (φ : R →+* A) = U.map (ψ : R →+* A)) : φ = ψ :=
  (hU.eq_lift h).trans (hU.lift_map ψ)

/-- The universal marked curve is classified by the identity. -/
@[simp]
theorem lift_self : hU.lift U = AlgHom.id K R :=
  (hU.eq_lift U.map_id).symm

/-- Classifying homomorphisms commute with base change. -/
theorem lift_map_algHom (X : MuMarkedWeierstrassCurve A N) (φ : A →ₐ[K] B) :
    hU.lift (X.map (φ : A →+* B)) = φ.comp (hU.lift X) := by
  refine (hU.eq_lift ?_).symm
  rw [AlgHom.comp_toRingHom, ← map_map, map_lift]

section AlgEquiv

variable {R' : Type u} [CommRing R'] [Algebra K R'] {U' : MuMarkedWeierstrassCurve R' N}
  (hU' : U'.IsUniversal K)

/-- **Universal marked curves are unique** up to a unique isomorphism of `K`-algebras
(`map_algEquiv`). -/
noncomputable def algEquiv : R ≃ₐ[K] R' :=
  .ofAlgHom (hU.lift U') (hU'.lift U) (by rw [← lift_map_algHom, map_lift, lift_self])
    (by rw [← lift_map_algHom, map_lift, lift_self])

/-- The isomorphism `algEquiv` is the classifying homomorphism. -/
@[simp]
theorem coe_algEquiv : (hU.algEquiv hU' : R →ₐ[K] R') = hU.lift U' :=
  (rfl)

/-- The inverse of `algEquiv` is `algEquiv` with the two universal marked curves exchanged. -/
@[simp]
theorem algEquiv_symm : (hU.algEquiv hU').symm = hU'.algEquiv hU :=
  (rfl)

end AlgEquiv

include hU in
/-- **Universal marked curves commute with extension of scalars**: if `U` over `R` is universal for
`K`-algebras, its base change to `K' ⊗[K] R` is universal for `K'`-algebras. -/
theorem baseChange (K' : Type u) [CommRing K'] [Algebra K K'] :
    (U.map ((Algebra.TensorProduct.includeRight : R →ₐ[K] K' ⊗[K] R) :
      R →+* K' ⊗[K] R)).IsUniversal K' := by
  intro A _ _ X
  let : Algebra K A := .compHom A (algebraMap K K')
  have : IsScalarTower K K' A := .of_algebraMap_eq' rfl
  let e := Algebra.TensorProduct.liftEquivRight K K' R A
  have he (φ : K' ⊗[K] R →ₐ[K'] A) :
      (φ : K' ⊗[K] R →+* A).comp
        ((Algebra.TensorProduct.includeRight : R →ₐ[K] K' ⊗[K] R) : R →+* K' ⊗[K] R) =
          (e.symm φ : R →+* A) := rfl
  refine ⟨e (hU.lift X), ?_, fun ψ hψ ↦ ?_⟩
  · dsimp only
    rw [map_map, he, e.symm_apply_apply, map_lift]
  · dsimp only at hψ
    rw [map_map, he] at hψ
    exact e.symm_apply_eq.mp (hU.eq_lift hψ)

end IsUniversal

variable (K N) in
/-- There is a universal marked curve over a flat `K`-algebra. -/
private theorem exists_isUniversal_flat (hN : IsUnit (N : K)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra K R) (U : MuMarkedWeierstrassCurve R N),
      U.IsUniversal K ∧ Module.Flat K R := by
  obtain ⟨R₀, _, _, _, W₀, _, hW₀⟩ := exists_universalCurve K
  have hN' (b : Spec (.of K)) : (N : (Spec (.of K)).residueField b) ≠ 0 := by
    simpa using Scheme.intCast_residueField_ne_zero_of_isUnit (X := Spec (.of K)) (n := N)
      (by simpa using hN) b
  -- the scheme of markings of the universal elliptic curve is finite étale over an affine scheme
  let D := ModuliProblem.multiplicativeLevelRelRepData hN'
  let Z := D.rep (ellObj K W₀)
  have : IsFinite Z.hom :=
    D.hasProperty_iff.mp (ModuliProblem.hasProperty_isFinite_multiplicativeLevel hN' D) _
  have : Etale Z.hom :=
    D.hasProperty_iff.mp (ModuliProblem.hasProperty_etale_multiplicativeLevel hN' D) _
  have : IsAffine (ellObj K W₀).base := inferInstanceAs (IsAffine (Spec (.of R₀)))
  have : IsAffine Z.left := isAffine_of_isAffineHom Z.hom
  let R := Γ(Z.left, ⊤)
  let e : Z.left ≅ Spec R := Z.left.isoSpec
  obtain ⟨a, ha⟩ := Spec.map_surjective
    (e.inv ≫ Z.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K R₀)))
  let : Algebra K R := a.hom.toAlgebra
  have hflat : Module.Flat K R := by
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap K R₀))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr ‹_›)
    exact Flat.SpecMap_iff.mp (ha ▸ inferInstance : Flat (Spec.map a))
  obtain ⟨U, hU⟩ := exists_classifyingMap_eq hW₀ D (A := R) e.inv ha.symm
  have hmap {A : Type u} [CommRing A] [Algebra K A] (φ : R →ₐ[K] A) :
      classifyingMap hW₀ D (U.map (φ : R →+* A)) ≫ e.hom =
        Spec.map (CommRingCat.ofHom (φ : R →+* A)) := by
    rw [classifyingMap_map, hU, Category.assoc, e.inv_hom_id, Category.comp_id]
  refine ⟨R, inferInstance, inferInstance, U, fun A _ _ X ↦ ?_, hflat⟩
  obtain ⟨f, hf⟩ := Spec.map_surjective (classifyingMap hW₀ D X ≫ e.hom)
  have hfK : f.hom.comp (algebraMap K R) = algebraMap K A := by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective
      (?_ : Spec.map (a ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap K A))))
    rw [Spec.map_comp, ha, hf, Category.assoc, e.hom_inv_id_assoc,
      reassoc_of% classifyingMap_comp_hom hW₀ D X]
    exact (toUniversalCurve hW₀ X.curve).base_structureMap
  let φ : R →ₐ[K] A := { f.hom with commutes' := RingHom.congr_fun hfK }
  refine ⟨φ, classifyingMap_injective hW₀ D ((cancel_mono e.hom).mp ((hmap φ).trans hf)),
    fun ψ hψ ↦ AlgHom.ext (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Spec.map_injective (?_ : Spec.map (CommRingCat.ofHom (ψ : R →+* A)) = Spec.map f))))⟩
  rw [← hmap ψ, hψ, hf]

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
