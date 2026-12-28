/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.HomOfAlgHom
public import TauCeti.AlgebraicGeometry.Pullback.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Descent.Galois
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Base change and Galois descent of smooth proper curves

Let `X` be a regular proper curve over a field `k`, smooth and geometrically integral, and let
`K / k` be a field extension. The base change `X_K = X ×_k Spec K` is again a smooth geometrically
integral proper curve, now over `K` (`RegularProperCurveCat.baseChange`). Smoothness is what keeps
the base change regular; it is automatic when `k` is perfect.

An automorphism `g` of `K / k` acts on the scheme `X_K` through the second factor, over the action
of `g` on `Spec K` (`RegularProperCurveCat.baseChangeConj`). For `K / k` finite Galois, a morphism
`X_K ⟶ Y_K` over `K`, or a `K`-rational point of `X_K`, comes from `k` exactly when it commutes with
this conjugation, and then it comes from a unique morphism or point over `k`.

For `K / k` algebraic the function field of `X_K` is `k(X) ⊗[k] K`. Pullback along a base change
`f_K` is `f^* ⊗ 1`, pullback along the conjugation by `g` is `1 ⊗ g`, and every `K`-isomorphism
`k(Y) ⊗[k] K ≃ k(X) ⊗[k] K` comes from an isomorphism `X_K ≅ Y_K`.

## Main definitions

* `RegularProperCurveCat.baseChange`, with its projection `RegularProperCurveCat.baseChangeFst`.
* `RegularProperCurveCat.baseChangeMap`: the base change of a morphism.
* `RegularProperCurveCat.baseChangeConj`: the conjugation of `X_K` by an automorphism of `K / k`.
* `RegularProperCurveCat.baseChangePoint`: the base change of a rational point.
* `RegularProperCurveCat.functionFieldBaseChangeEquiv`: the function field of `X_K`.
* `RegularProperCurveCat.baseChangeIsoOfAlgEquiv`: the isomorphism `X_K ≅ Y_K` given by an
  isomorphism of function fields.

## Main results

* `RegularProperCurveCat.existsUnique_baseChangeMap_eq` and
  `RegularProperCurveCat.existsUnique_iso_baseChangeMap_eq`: Galois descent of morphisms and
  isomorphisms of curves.
* `RegularProperCurveCat.existsUnique_baseChangePoint_eq`: Galois descent of rational points.

These are applications to curves of the descent theorems of
`TauCeti.AlgebraicGeometry.Descent.Galois`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, Section 6.2.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

variable {k : Type u} [Field k]

section BaseChange

variable (X Y Z : RegularProperCurveCat k) (K : Type u) [Field K] [Algebra k K]
  [SmoothOfRelativeDimension 1 (X.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (X.toScheme ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Y.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Y.toScheme ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Z.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Z.toScheme ↘ Spec (.of k))]

/-- **The base change `X_K` of a smooth geometrically integral proper curve** `X` over `k` to a
field extension `K / k`, again a smooth geometrically integral proper curve. -/
noncomputable def baseChange : RegularProperCurveCat K :=
  let s := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let P := pullback (X.toScheme ↘ Spec (.of k)) s
  haveI : IsIntegral P :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral K s
  haveI : IsProper (P ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.snd (X.toScheme ↘ Spec (.of k)) s))
  haveI : SmoothOfRelativeDimension 1 (P ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd (X.toScheme ↘ Spec (.of k)) s))
  haveI := SmoothOfRelativeDimension.smooth 1 (P ↘ Spec (.of K))
  { toScheme := P
    isCurveOver := .of_smooth K P
    isDiscreteValuationRing_stalk := isDiscreteValuationRing_stalk_of_smooth K }

/-- The projection `X_K ⟶ X`. -/
noncomputable def baseChangeFst : (X.baseChange K).toScheme ⟶ X.toScheme :=
  pullback.fst _ _

/-- The square defining the base change is cartesian. -/
theorem isPullback_baseChange :
    IsPullback (X.baseChangeFst K) ((X.baseChange K).toScheme ↘ Spec (.of K))
      (X.toScheme ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
  IsPullback.of_hasPullback _ _

instance : SmoothOfRelativeDimension 1 ((X.baseChange K).toScheme ↘ Spec (.of K)) :=
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
    (X.isPullback_baseChange K) inferInstance

instance : GeometricallyIntegral ((X.baseChange K).toScheme ↘ Spec (.of K)) :=
  MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    (X.isPullback_baseChange K) inferInstance

instance : Surjective (X.baseChangeFst K) :=
  MorphismProperty.of_isPullback (X.isPullback_baseChange K).flip inferInstance

instance : Flat (X.baseChangeFst K) :=
  MorphismProperty.of_isPullback (X.isPullback_baseChange K).flip inferInstance

variable {X Y Z}

/-- The base change `f_K : X_K ⟶ Y_K` of a dominant `k`-morphism `f : X ⟶ Y` of smooth
geometrically integral proper curves. -/
noncomputable def baseChangeMap (f : X ⟶ Y) : X.baseChange K ⟶ Y.baseChange K :=
  let f' := (Y.isPullback_baseChange K).lift (X.baseChangeFst K ≫ f.hom)
    ((X.baseChange K).toScheme ↘ Spec (.of K)) (by
      rw [Category.assoc, comp_over, (X.isPullback_baseChange K).w])
  have h₁ : f' ≫ Y.baseChangeFst K = X.baseChangeFst K ≫ f.hom := IsPullback.lift_fst ..
  have h₂ : f' ≫ ((Y.baseChange K).toScheme ↘ Spec (.of K)) =
      (X.baseChange K).toScheme ↘ Spec (.of K) := IsPullback.lift_snd ..
  haveI : f'.IsOver (Spec (.of K)) := ⟨h₂⟩
  haveI : QuasiCompact (f.hom ≫ (Y.toScheme ↘ Spec (.of k))) := by
    rw [comp_over]; infer_instance
  haveI : QuasiCompact f.hom := .of_comp f.hom (Y.toScheme ↘ Spec (.of k))
  have h : IsPullback (X.baseChangeFst K) (f' ≫ ((Y.baseChange K).toScheme ↘ Spec (.of K)))
      (f.hom ≫ (Y.toScheme ↘ Spec (.of k))) (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [h₂, comp_over]
    exact X.isPullback_baseChange K
  haveI : IsDominant f' := .of_isPullback_of_flat (h.of_bot h₁.symm (Y.isPullback_baseChange K))
  ⟨f'⟩

/-- The base change of `f` lies over `f`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_hom_baseChangeFst (f : X ⟶ Y) :
    (baseChangeMap K f).hom ≫ Y.baseChangeFst K = X.baseChangeFst K ≫ f.hom :=
  IsPullback.lift_fst ..

variable {K} in
/-- Morphisms into `X_K` agree if they agree after projecting to `X` and to `Spec K`. -/
theorem baseChange_hom_ext {T : Scheme.{u}} {a b : T ⟶ (X.baseChange K).toScheme}
    (h₁ : a ≫ X.baseChangeFst K = b ≫ X.baseChangeFst K)
    (h₂ : a ≫ ((X.baseChange K).toScheme ↘ Spec (.of K)) =
      b ≫ ((X.baseChange K).toScheme ↘ Spec (.of K))) : a = b :=
  (X.isPullback_baseChange K).hom_ext h₁ h₂

/-- The base change of the identity is the identity. -/
@[simp]
theorem baseChangeMap_id : baseChangeMap K (𝟙 X) = 𝟙 (X.baseChange K) :=
  hom_ext <| baseChange_hom_ext (by simp) (by simp)

/-- The base change of a composite is the composite of the base changes. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_comp_baseChangeMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    baseChangeMap K f ≫ baseChangeMap K g = baseChangeMap K (f ≫ g) :=
  hom_ext <| baseChange_hom_ext (by simp) (by simp)

/-- A morphism of curves is determined by its base change to a field extension. -/
theorem baseChangeMap_injective : Function.Injective (baseChangeMap K : (X ⟶ Y) → _) :=
  fun f f' h ↦ hom_ext <| by
    have : Epi (X.baseChangeFst K) := Flat.epi_of_flat_of_surjective _
    rw [← cancel_epi (X.baseChangeFst K), ← baseChangeMap_hom_baseChangeFst, h,
      baseChangeMap_hom_baseChangeFst]

/-! ### The Galois action -/

variable (X) {K}

/-- **The conjugation of `X_K` by an automorphism `g` of `K / k`**: the automorphism of the scheme
`X_K` which is the identity on `X` and `Spec g` on `Spec K`. It is a morphism over `k`, not
over `K`. -/
noncomputable def baseChangeConj (g : K ≃ₐ[k] K) :
    (X.baseChange K).toScheme ⟶ (X.baseChange K).toScheme :=
  (X.isPullback_baseChange K).lift (X.baseChangeFst K)
    (((X.baseChange K).toScheme ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (g : K →+* K))) (by
      rw [(X.isPullback_baseChange K).w, Category.assoc,
        ← AffineInvariantQuotient.specComap_algEquiv,
        AffineInvariantQuotient.specComap_specAlgebraMap])

/-- The conjugation is a morphism over `X`. -/
@[reassoc (attr := simp)]
theorem baseChangeConj_baseChangeFst (g : K ≃ₐ[k] K) :
    X.baseChangeConj g ≫ X.baseChangeFst K = X.baseChangeFst K :=
  IsPullback.lift_fst ..

/-- The conjugation by `g` lies over the action of `g` on `Spec K`. -/
@[reassoc (attr := simp)]
theorem baseChangeConj_over (g : K ≃ₐ[k] K) :
    X.baseChangeConj g ≫ ((X.baseChange K).toScheme ↘ Spec (.of K)) =
      ((X.baseChange K).toScheme ↘ Spec (.of K)) ≫
        Spec.map (CommRingCat.ofHom (g : K →+* K)) :=
  IsPullback.lift_snd ..

/-- The conjugation by the identity is the identity. -/
@[simp]
theorem baseChangeConj_one : X.baseChangeConj (1 : K ≃ₐ[k] K) = 𝟙 _ :=
  baseChange_hom_ext (by simp) (by
    rw [baseChangeConj_over, AlgEquiv.aut_one, AlgEquiv.refl_toRingHom, CommRingCat.ofHom_id,
      Spec.map_id, Category.comp_id, Category.id_comp])

/-- The conjugation by `g * h` is the conjugation by `g` followed by the conjugation by `h`. -/
theorem baseChangeConj_mul (g h : K ≃ₐ[k] K) :
    X.baseChangeConj (g * h) = X.baseChangeConj g ≫ X.baseChangeConj h :=
  baseChange_hom_ext (by simp) (by
    rw [Category.assoc, baseChangeConj_over, baseChangeConj_over, baseChangeConj_over_assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgEquiv.aut_mul, AlgEquiv.toRingHom_trans])

instance (g : K ≃ₐ[k] K) : IsIso (X.baseChangeConj g) :=
  ⟨X.baseChangeConj g⁻¹, by simp [← baseChangeConj_mul], by simp [← baseChangeConj_mul]⟩

variable {X}

/-- The base change of a `k`-morphism commutes with conjugation. -/
@[reassoc]
theorem baseChangeMap_hom_baseChangeConj (f : X ⟶ Y) (g : K ≃ₐ[k] K) :
    (baseChangeMap K f).hom ≫ Y.baseChangeConj g = X.baseChangeConj g ≫ (baseChangeMap K f).hom :=
  baseChange_hom_ext (by simp) (by simp)

/-! ### Rational points -/

/-- The base change `x_K : Spec K ⟶ X_K` of a rational point `x : Spec k ⟶ X`. -/
noncomputable def baseChangePoint (x : Spec (.of k) ⟶ X.toScheme)
    (hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _) :
    Spec (.of K) ⟶ (X.baseChange K).toScheme :=
  (X.isPullback_baseChange K).lift (Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x) (𝟙 _)
    (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp])

/-- The base change of the point `x` lies over `x`. -/
@[reassoc (attr := simp)]
theorem baseChangePoint_baseChangeFst (x : Spec (.of k) ⟶ X.toScheme)
    (hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _) :
    baseChangePoint (K := K) x hx ≫ X.baseChangeFst K =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x :=
  IsPullback.lift_fst ..

variable (K) in
/-- A rational point is determined by its base change to a field extension. -/
theorem baseChangePoint_injective {x y : Spec (.of k) ⟶ X.toScheme}
    {hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _} {hy : y ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _}
    (h : baseChangePoint (K := K) x hx = baseChangePoint y hy) : x = y := by
  have : Epi (Spec.map (CommRingCat.ofHom (algebraMap k K))) := Flat.epi_of_flat_of_surjective _
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap k K))),
    ← baseChangePoint_baseChangeFst x hx, h, baseChangePoint_baseChangeFst]

/-- The base change of a rational point is a `K`-rational point. -/
@[reassoc (attr := simp)]
theorem baseChangePoint_over (x : Spec (.of k) ⟶ X.toScheme)
    (hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _) :
    baseChangePoint (K := K) x hx ≫ ((X.baseChange K).toScheme ↘ Spec (.of K)) = 𝟙 _ :=
  IsPullback.lift_snd ..

/-- The base change of `f` sends the base change of a point `x` to that of `f(x)`. -/
@[reassoc (attr := simp)]
theorem baseChangePoint_baseChangeMap (x : Spec (.of k) ⟶ X.toScheme)
    (hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _) (f : X ⟶ Y) :
    baseChangePoint x hx ≫ (baseChangeMap K f).hom =
      baseChangePoint (x ≫ f.hom) (by rw [Category.assoc, comp_over, hx]) :=
  baseChange_hom_ext (by simp) (by simp)

/-- The base change of a rational point is equivariant for conjugation. -/
@[reassoc]
theorem baseChangePoint_baseChangeConj (x : Spec (.of k) ⟶ X.toScheme)
    (hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _) (g : K ≃ₐ[k] K) :
    baseChangePoint x hx ≫ X.baseChangeConj g =
      Spec.map (CommRingCat.ofHom (g : K →+* K)) ≫ baseChangePoint x hx := by
  refine baseChange_hom_ext ?_ (by simp)
  rw [Category.assoc, Category.assoc, baseChangeConj_baseChangeFst, baseChangePoint_baseChangeFst,
    ← AffineInvariantQuotient.specComap_algEquiv,
    AffineInvariantQuotient.specComap_specAlgebraMap_assoc]

/-! ### Function fields -/

section FunctionField

variable [Algebra.IsAlgebraic k K]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (X K) in
/-- The function field of `X_K` is `k(X) ⊗[k] K`, for `K / k` algebraic. -/
noncomputable def functionFieldBaseChangeEquiv :
    X.toScheme.functionField ⊗[k] K ≃ₐ[K] (X.baseChange K).toScheme.functionField :=
  functionFieldTensorProductEquiv (X.isPullback_baseChange K)

/-- The function `a ⊗ c` on `X_K` is the pullback of `a` times the constant `c`. -/
@[simp]
theorem functionFieldBaseChangeEquiv_tmul (a : X.toScheme.functionField) (c : K) :
    X.functionFieldBaseChangeEquiv K (a ⊗ₜ c) = (X.baseChangeFst K).functionFieldMap a *
      algebraMap K (X.baseChange K).toScheme.functionField c :=
  functionFieldTensorProductEquiv_tmul ..

/-- The pullback of rational functions along a base change is the base change of the pullback. -/
@[simp]
theorem functionFieldMap_baseChangeMap (f : X ⟶ Y) (z : Y.toScheme.functionField ⊗[k] K) :
    (baseChangeMap K f).hom.functionFieldMap (Y.functionFieldBaseChangeEquiv K z) =
      X.functionFieldBaseChangeEquiv K
        (Algebra.TensorProduct.map (f.hom.functionFieldAlgHom k) (AlgHom.id k K) z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c =>
    have h : (baseChangeMap K f).hom.functionFieldMap ((Y.baseChangeFst K).functionFieldMap a) =
        (X.baseChangeFst K).functionFieldMap (f.hom.functionFieldMap a) := by
      simp only [← ConcreteCategory.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
        baseChangeMap_hom_baseChangeFst]
    rw [functionFieldBaseChangeEquiv_tmul, map_mul, h, Scheme.Hom.functionFieldMap_algebraMap]
    simp

/-- The pullback of rational functions along the conjugation by `g` is `1 ⊗ g`. -/
@[simp]
theorem functionFieldMap_baseChangeConj (g : K ≃ₐ[k] K) (z : X.toScheme.functionField ⊗[k] K) :
    (X.baseChangeConj g).functionFieldMap (X.functionFieldBaseChangeEquiv K z) =
      X.functionFieldBaseChangeEquiv K
        (Algebra.TensorProduct.congr (1 : _ ≃ₐ[k] _) g z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c =>
    have h : (X.baseChangeConj g).functionFieldMap ((X.baseChangeFst K).functionFieldMap a) =
        (X.baseChangeFst K).functionFieldMap a := by
      simp only [← ConcreteCategory.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
        baseChangeConj_baseChangeFst]
    rw [functionFieldBaseChangeEquiv_tmul, map_mul, h,
      Scheme.Hom.functionFieldMap_algebraMap_of_comp_eq _ (X.baseChangeConj_over g)]
    simp [Algebra.TensorProduct.congr_apply]

/-- Dominant morphisms `X_K ⟶ Y_K`, not necessarily over `K`, agree if they agree after projecting
to `Spec K` and pull rational functions back in the same way. -/
theorem baseChange_hom_ext_of_functionFieldMap {a b : (X.baseChange K).toScheme ⟶
      (Y.baseChange K).toScheme} [IsDominant a] [IsDominant b]
    (h₁ : a ≫ ((Y.baseChange K).toScheme ↘ Spec (.of K)) =
      b ≫ ((Y.baseChange K).toScheme ↘ Spec (.of K)))
    (h₂ : ∀ z, a.functionFieldMap (Y.functionFieldBaseChangeEquiv K z) =
      b.functionFieldMap (Y.functionFieldBaseChangeEquiv K z)) : a = b := by
  let _ : (X.baseChange K).toScheme.Over (Spec (.of K)) :=
    ⟨a ≫ ((Y.baseChange K).toScheme ↘ Spec (.of K))⟩
  have : a.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : b.IsOver (Spec (.of K)) := ⟨h₁.symm⟩
  refine Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of K)) (CommRingCat.hom_ext ?_)
  refine RingHom.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := (Y.functionFieldBaseChangeEquiv K).surjective y
  exact h₂ z

/-- **An isomorphism `X_K ≅ Y_K` from a `K`-isomorphism** `k(Y) ⊗[k] K ≃ k(X) ⊗[k] K`. -/
noncomputable def baseChangeIsoOfAlgEquiv
    (e : Y.toScheme.functionField ⊗[k] K ≃ₐ[K] X.toScheme.functionField ⊗[k] K) :
    X.baseChange K ≅ Y.baseChange K :=
  isoOfAlgEquiv <| (Y.functionFieldBaseChangeEquiv K).symm.trans <|
    e.trans (X.functionFieldBaseChangeEquiv K)

/-- The isomorphism given by `e` pulls rational functions back by `e`. -/
@[simp]
theorem functionFieldMap_baseChangeIsoOfAlgEquiv_hom
    (e : Y.toScheme.functionField ⊗[k] K ≃ₐ[K] X.toScheme.functionField ⊗[k] K)
    (z : Y.toScheme.functionField ⊗[k] K) :
    (baseChangeIsoOfAlgEquiv e).hom.hom.functionFieldMap (Y.functionFieldBaseChangeEquiv K z) =
      X.functionFieldBaseChangeEquiv K (e z) := by
  rw [← Scheme.Hom.functionFieldAlgHom_apply K, baseChangeIsoOfAlgEquiv, isoOfAlgEquiv_hom,
    functionFieldAlgHom_homOfAlgHom]
  simp

/-- The inverse of the isomorphism given by `e` pulls rational functions back by `e.symm`. -/
@[simp]
theorem functionFieldMap_baseChangeIsoOfAlgEquiv_inv
    (e : Y.toScheme.functionField ⊗[k] K ≃ₐ[K] X.toScheme.functionField ⊗[k] K)
    (z : X.toScheme.functionField ⊗[k] K) :
    (baseChangeIsoOfAlgEquiv e).inv.hom.functionFieldMap (X.functionFieldBaseChangeEquiv K z) =
      Y.functionFieldBaseChangeEquiv K (e.symm z) := by
  rw [← Scheme.Hom.functionFieldAlgHom_apply K, baseChangeIsoOfAlgEquiv, isoOfAlgEquiv_inv,
    functionFieldAlgHom_homOfAlgHom]
  simp

end FunctionField

/-! ### Galois descent -/

section Descent

variable [FiniteDimensional k K] [IsGalois k K]

/-- **Galois descent of morphisms of curves.** For `K / k` finite Galois, a `K`-morphism
`X_K ⟶ Y_K` commuting with conjugation is the base change of a unique `k`-morphism `X ⟶ Y`. -/
theorem existsUnique_baseChangeMap_eq (φ : X.baseChange K ⟶ Y.baseChange K)
    (hφ : ∀ g : K ≃ₐ[k] K, X.baseChangeConj g ≫ φ.hom = φ.hom ≫ Y.baseChangeConj g) :
    ∃! f : X ⟶ Y, baseChangeMap K f = φ := by
  obtain ⟨f, ⟨hf, hfφ⟩, huniq⟩ :=
    Scheme.existsUnique_comp_eq_and_comp_eq_comp_of_isFiniteEtaleTorsor
    (G := K ≃ₐ[k] K) (X.isPullback_baseChange K) (Y.isPullback_baseChange K).w
    X.baseChangeConj X.baseChangeConj_baseChangeFst
    (fun g ↦ by rw [baseChangeConj_over, AffineInvariantQuotient.specComap_algEquiv])
    Y.baseChangeConj Y.baseChangeConj_baseChangeFst φ.hom (comp_over _ _) hφ
  have : f.IsOver (Spec (.of k)) := ⟨hf⟩
  have : IsDominant (X.baseChangeFst K ≫ f) := hfφ ▸ inferInstance
  have : IsDominant f := .of_comp (X.baseChangeFst K) f
  refine ⟨⟨f⟩, hom_ext <| baseChange_hom_ext (by simp [hfφ]) (by simp), fun f' hf' ↦
    hom_ext <| huniq _ ⟨comp_over _ _, ?_⟩⟩
  rw [← hf', baseChangeMap_hom_baseChangeFst]

/-- **Galois descent of isomorphisms of curves.** For `K / k` finite Galois, a `K`-isomorphism
`X_K ≅ Y_K` commuting with conjugation is the base change of a unique `k`-isomorphism `X ≅ Y`. -/
theorem existsUnique_iso_baseChangeMap_eq (φ : X.baseChange K ≅ Y.baseChange K)
    (hφ : ∀ g : K ≃ₐ[k] K, X.baseChangeConj g ≫ φ.hom.hom = φ.hom.hom ≫ Y.baseChangeConj g) :
    ∃! e : X ≅ Y, baseChangeMap K e.hom = φ.hom := by
  obtain ⟨f, hf, -⟩ := existsUnique_baseChangeMap_eq φ.hom hφ
  obtain ⟨f', hf', -⟩ := existsUnique_baseChangeMap_eq φ.inv fun g ↦
    calc Y.baseChangeConj g ≫ φ.inv.hom
      _ = φ.inv.hom ≫ (φ.hom.hom ≫ Y.baseChangeConj g) ≫ φ.inv.hom := by simp
      _ = φ.inv.hom ≫ X.baseChangeConj g := by rw [← hφ]; simp
  exact ⟨⟨f, f', baseChangeMap_injective K (by simp [← baseChangeMap_comp_baseChangeMap, hf, hf']),
      baseChangeMap_injective K (by simp [← baseChangeMap_comp_baseChangeMap, hf, hf'])⟩, hf,
    fun e he ↦ Iso.ext (baseChangeMap_injective K (he.trans hf.symm))⟩

/-- **Galois descent of points.** For `K / k` finite Galois, a `K`-rational point of `X_K`
equivariant for conjugation is the base change of a unique rational point of `X`. -/
theorem existsUnique_baseChangePoint_eq (p : Spec (.of K) ⟶ (X.baseChange K).toScheme)
    (hp : p ≫ ((X.baseChange K).toScheme ↘ Spec (.of K)) = 𝟙 _)
    (hpg : ∀ g : K ≃ₐ[k] K,
      p ≫ X.baseChangeConj g = Spec.map (CommRingCat.ofHom (g : K →+* K)) ≫ p) :
    ∃! x : Spec (.of k) ⟶ X.toScheme, ∃ hx, baseChangePoint x hx = p := by
  obtain ⟨x, ⟨hx, hxp⟩, huniq⟩ :=
    Scheme.existsUnique_comp_eq_and_comp_eq_comp_of_isFiniteEtaleTorsor
    (G := K ≃ₐ[k] K)
    (IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩)
    (X.isPullback_baseChange K).w (AffineInvariantQuotient.specComap K (K ≃ₐ[k] K))
    (AffineInvariantQuotient.specComap_specAlgebraMap K (K ≃ₐ[k] K) k)
    (fun g ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    X.baseChangeConj X.baseChangeConj_baseChangeFst p hp
    fun g ↦ by rw [AffineInvariantQuotient.specComap_algEquiv, hpg]
  refine ⟨x, ⟨hx, baseChange_hom_ext (by simpa using hxp) (by simp [hp])⟩, ?_⟩
  rintro x' ⟨hx', rfl⟩
  exact huniq x' ⟨hx', (baseChangePoint_baseChangeFst x' hx').symm⟩

end Descent

end BaseChange

end TauCeti.AlgebraicGeometry.RegularProperCurveCat
