/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.QuadraticTwist
public import TauCeti.AlgebraicGeometry.Curves.Picard.JacobianMap.BaseChange
public import TauCeti.AlgebraicGeometry.Curves.QuadraticTwist

/-!
# Jacobians of quadratic twists of curves

Let `X` be a smooth proper geometrically integral curve over a perfect field `k`, let `w` be an
involution of `X` over `k`, and let `δ` be a sign character of a finite Galois extension `M / k`.
Suppose that `X` and its quadratic twist `X^δ` by `w` along `δ` have rational points. The
isomorphism `φ : X^δ_M ≅ X_M` induces an isomorphism `(Jac X^δ)_M ≅ (Jac X)_M`, whose conjugate by
`g ∈ Gal(M / k)` is the isomorphism itself if `δ g = 1`, and its composite with the involution
`Jac w` otherwise (`RegularProperCurveCat.smul_jacobianQuadraticTwistIso_hom`). So `Jac X^δ` is the
quadratic twist of `Jac X` by `Jac w` along `δ`.

It follows that, for every prime `ℓ`, the Galois representation `T_ℓ (Jac X^δ)` is the quadratic
twist of `T_ℓ (Jac X)` by the involution `T_ℓ (Jac w)`: an element `σ` of the absolute Galois group
of `k` acts on `T_ℓ (Jac X)` by `T_ℓ (Jac w) ^ e(σ) ∘ σ`, where `δ (σ|_M) = (-1) ^ e(σ)`
(`RegularProperCurveCat.tateModuleJacobianQuadraticTwistEquiv`). Under this identification the
morphisms between twists act as the morphisms over `M` which they descend
(`RegularProperCurveCat.tateModuleJacobianQuadraticTwistEquiv_tateMap`).

## Main definitions

* `RegularProperCurveCat.jacobianMapOfBaseChange`: the homomorphism `(Jac X)_M ⟶ (Jac Y)_M` induced
  by a morphism `X_M ⟶ Y_M`.
* `RegularProperCurveCat.jacobianQuadraticTwistIso`: the isomorphism `(Jac X^δ)_M ≅ (Jac X)_M`.
* `RegularProperCurveCat.tateModuleJacobianQuadraticTwistEquiv`: the Galois representation
  `T_ℓ (Jac X^δ)` is the quadratic twist of `T_ℓ (Jac X)`.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer, 1986, Sections 1 and 6.
* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9).
-/

public section

open CategoryTheory _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

noncomputable section

variable {k : Type u} [Field k] {X Y Z : RegularProperCurveCat k} {M : Type u} [Field M]
  [Algebra k M]

/-! ### Morphisms defined over an extension -/

section BaseChange

variable [SmoothOfRelativeDimension 1 (X.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (X.toScheme ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Y.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Y.toScheme ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Z.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Z.toScheme ↘ Spec (.of k))]
  {x₀ : Spec (.of k) ⟶ X.toScheme} (hx₀ : x₀ ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _)
  {y₀ : Spec (.of k) ⟶ Y.toScheme} (hy₀ : y₀ ≫ (Y.toScheme ↘ Spec (.of k)) = 𝟙 _)
  {z₀ : Spec (.of k) ⟶ Z.toScheme} (hz₀ : z₀ ≫ (Z.toScheme ↘ Spec (.of k)) = 𝟙 _)

/-- **The homomorphism `(Jac X)_M ⟶ (Jac Y)_M` induced by a morphism `f : X_M ⟶ Y_M`** over `M`,
which need not be defined over `k`. It does not depend on the rational points `x₀` and `y₀`
(`jacobianMapOfBaseChange_eq`). -/
def jacobianMapOfBaseChange (f : X.baseChange M ⟶ Y.baseChange M) :
    (jacobian (X.toScheme ↘ Spec (.of k))).baseChange M ⟶
      (jacobian (Y.toScheme ↘ Spec (.of k))).baseChange M :=
  jacobianMapOfIsPullback (X.isPullback_baseChange M) (Y.isPullback_baseChange M) hx₀ hy₀ f.hom
    (comp_over _ _)

/-- The homomorphism induced by `f` does not depend on the rational points. -/
theorem jacobianMapOfBaseChange_eq (f : X.baseChange M ⟶ Y.baseChange M)
    {x₁ : Spec (.of k) ⟶ X.toScheme} (hx₁ : x₁ ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _)
    {y₁ : Spec (.of k) ⟶ Y.toScheme} (hy₁ : y₁ ≫ (Y.toScheme ↘ Spec (.of k)) = 𝟙 _) :
    jacobianMapOfBaseChange hx₀ hy₀ f = jacobianMapOfBaseChange hx₁ hy₁ f :=
  jacobianMapOfIsPullback_eq ..

/-- The identity induces the identity. -/
@[simp]
theorem jacobianMapOfBaseChange_id :
    jacobianMapOfBaseChange hx₀ hx₀ (𝟙 (X.baseChange M)) = 𝟙 _ :=
  jacobianMapOfIsPullback_id ..

/-- Composites of morphisms over `M` induce composites of homomorphisms. -/
@[reassoc]
theorem jacobianMapOfBaseChange_comp (f : X.baseChange M ⟶ Y.baseChange M)
    (f' : Y.baseChange M ⟶ Z.baseChange M) :
    jacobianMapOfBaseChange hx₀ hy₀ f ≫ jacobianMapOfBaseChange hy₀ hz₀ f' =
      jacobianMapOfBaseChange hx₀ hz₀ (f ≫ f') :=
  jacobianMapOfIsPullback_comp ..

/-- The base change of a morphism over `k` induces the base change of the homomorphism of
Jacobians. -/
@[simp]
theorem jacobianMapOfBaseChange_baseChangeMap (f : X ⟶ Y) :
    jacobianMapOfBaseChange hx₀ hy₀ (baseChangeMap M f) =
      Hom.baseChange (jacobianMap f.hom (comp_over _ _) hx₀) M :=
  jacobianMapOfIsPullback_eq_baseChange _ _ _ _ _ _ _ _ (baseChangeMap_hom_baseChangeFst M f)

omit [SmoothOfRelativeDimension 1 (Y.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Y.toScheme ↘ Spec (.of k))] in
/-- The conjugation of `X_M` is the automorphism given by the cartesian square of `X_M`. -/
private theorem baseChangeConj_eq_baseChangeSpecComap (g : Gal(M/k)) :
    X.baseChangeConj g = (X.isPullback_baseChange M).baseChangeSpecComap g :=
  baseChange_hom_ext (by simp) (by simp [AffineInvariantQuotient.specComap_algEquiv])

/-- **Conjugation of the induced homomorphism.** If `f'` is the conjugate of `f : X_M ⟶ Y_M` by an
automorphism `g` of `M / k`, then the homomorphism induced by `f'` is the conjugate by `g` of the
homomorphism induced by `f`. -/
theorem smul_jacobianMapOfBaseChange (g : Gal(M/k)) {f f' : X.baseChange M ⟶ Y.baseChange M}
    (h : X.baseChangeConj g ≫ f.hom = f'.hom ≫ Y.baseChangeConj g) :
    g • jacobianMapOfBaseChange hx₀ hy₀ f = jacobianMapOfBaseChange hx₀ hy₀ f' :=
  smul_jacobianMapOfIsPullback _ _ _ _ g _ _ _ _ <| by
    simpa only [baseChangeConj_eq_baseChangeSpecComap] using h

/-- An involution of a curve induces an involution of its Jacobian. -/
theorem jacobianMap_hom_comp_self {w : X ⟶ X} (hw : w ≫ w = 𝟙 X) :
    jacobianMap w.hom (comp_over _ _) hx₀ ≫ jacobianMap w.hom (comp_over _ _) hx₀ = 𝟙 _ :=
  jacobianMap_comp_self_of_comp_self _ _ _ (by rw [← comp_hom, hw, id_hom])

end BaseChange

/-! ### Quadratic twists -/

variable [GeometricallyIntegral (X.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Y.toScheme ↘ Spec (.of k))] [PerfectField k]
  (w : X ⟶ X) (hw : w ≫ w = 𝟙 X) (v : Y ⟶ Y) (hv : v ≫ v = 𝟙 Y)
  [FiniteDimensional k M] [IsGalois k M] (δ : Gal(M/k) →* ℤˣ)
  {x₀ : Spec (.of k) ⟶ X.toScheme} (hx₀ : x₀ ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _)
  {x₀' : Spec (.of k) ⟶ (quadraticTwist w hw δ).toScheme}
  (hx₀' : x₀' ≫ ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k)) = 𝟙 _)
  {y₀ : Spec (.of k) ⟶ Y.toScheme} (hy₀ : y₀ ≫ (Y.toScheme ↘ Spec (.of k)) = 𝟙 _)
  {y₀' : Spec (.of k) ⟶ (quadraticTwist v hv δ).toScheme}
  (hy₀' : y₀' ≫ ((quadraticTwist v hv δ).toScheme ↘ Spec (.of k)) = 𝟙 _)

/-- **The Jacobian of the twist becomes isomorphic to the Jacobian of `X` over `M`**: the
isomorphism `(Jac X^δ)_M ≅ (Jac X)_M` induced by `φ : X^δ_M ≅ X_M`. -/
def jacobianQuadraticTwistIso :
    (jacobian ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k))).baseChange M ≅
      (jacobian (X.toScheme ↘ Spec (.of k))).baseChange M where
  hom := jacobianMapOfBaseChange hx₀' hx₀ (quadraticTwistBaseChangeIso w hw δ).hom
  inv := jacobianMapOfBaseChange hx₀ hx₀' (quadraticTwistBaseChangeIso w hw δ).inv
  hom_inv_id := by rw [jacobianMapOfBaseChange_comp, Iso.hom_inv_id, jacobianMapOfBaseChange_id]
  inv_hom_id := by rw [jacobianMapOfBaseChange_comp, Iso.inv_hom_id, jacobianMapOfBaseChange_id]

/-- The isomorphism `(Jac X^δ)_M ≅ (Jac X)_M` is induced by `φ`. -/
theorem jacobianQuadraticTwistIso_hom : (jacobianQuadraticTwistIso w hw δ hx₀ hx₀').hom =
    jacobianMapOfBaseChange hx₀' hx₀ (quadraticTwistBaseChangeIso w hw δ).hom :=
  (rfl)

/-- The isomorphism `(Jac X)_M ≅ (Jac X^δ)_M` is induced by `φ⁻¹`. -/
theorem jacobianQuadraticTwistIso_inv : (jacobianQuadraticTwistIso w hw δ hx₀ hx₀').inv =
    jacobianMapOfBaseChange hx₀ hx₀' (quadraticTwistBaseChangeIso w hw δ).inv :=
  (rfl)

/-- **The Jacobian of the twist is the twist of the Jacobian.** The conjugate by `g` of the
isomorphism `(Jac X^δ)_M ≅ (Jac X)_M` is the isomorphism itself if `δ g = 1`, and its composite with
the involution `Jac w` otherwise. -/
theorem smul_jacobianQuadraticTwistIso_hom (g : Gal(M/k)) :
    g • (jacobianQuadraticTwistIso w hw δ hx₀ hx₀').hom =
      (jacobianQuadraticTwistIso w hw δ hx₀ hx₀').hom ≫
        Hom.baseChange (if δ g = 1 then 𝟙 _ else jacobianMap w.hom (comp_over _ _) hx₀) M := by
  have h : jacobianMap (if δ g = 1 then 𝟙 X else w).hom (comp_over _ _) hx₀ =
      if δ g = 1 then 𝟙 _ else jacobianMap w.hom (comp_over _ _) hx₀ := by
    split_ifs
    · exact jacobianMap_id hx₀
    · rfl
  rw [jacobianQuadraticTwistIso_hom, ← h, ← jacobianMapOfBaseChange_baseChangeMap hx₀ hx₀,
    jacobianMapOfBaseChange_comp]
  refine smul_jacobianMapOfBaseChange _ _ g ?_
  rw [baseChangeConj_quadraticTwistBaseChangeIso_hom, twistedConj_def, comp_hom, Category.assoc]

/-! ### Tate modules -/

variable (ℓ : ℕ) [Fact ℓ.Prime] [Algebra M (SeparableClosure k)]
  [IsScalarTower k M (SeparableClosure k)]

/-- **The Tate module of the Jacobian of a quadratic twist.** Suppose that `X` and its twist `X^δ`
have rational points. Then `φ : X^δ_M ≅ X_M` identifies the Galois representation `T_ℓ (Jac X^δ)`
with the quadratic twist of `T_ℓ (Jac X)` by the involution `T_ℓ (Jac w)` along `δ`. -/
def tateModuleJacobianQuadraticTwistEquiv :
    ((jacobian ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k))).tateModuleGaloisRepresentation
      ℓ).Equiv
      (((jacobian (X.toScheme ↘ Spec (.of k))).tateModuleGaloisRepresentation ℓ).quadraticTwist
        (tateMap ℓ (jacobianMap w.hom (comp_over _ _) hx₀))
        (tateMap_mul_self_of_comp_self ℓ (jacobianMap_hom_comp_self hx₀ hw))
        (δ.comp (AlgEquiv.restrictNormalHom M))
        (commute_tateModuleGaloisRepresentation_tateMap ℓ _)) :=
  tateModuleQuadraticTwistEquiv ℓ (jacobianMap_hom_comp_self hx₀ hw) δ
    (jacobianQuadraticTwistIso w hw δ hx₀ hx₀')
    (smul_jacobianQuadraticTwistIso_hom w hw δ hx₀ hx₀')

/-- The equivalence `tateModuleJacobianQuadraticTwistEquiv` is induced by `φ`. -/
theorem tateModuleJacobianQuadraticTwistEquiv_apply
    (x : (jacobian ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k))).tateModule ℓ) :
    tateModuleJacobianQuadraticTwistEquiv w hw δ hx₀ hx₀' ℓ x = tateMapOfBaseChange ℓ
      (jacobianMapOfBaseChange hx₀' hx₀ (quadraticTwistBaseChangeIso w hw δ).hom) x := by
  rw [tateModuleJacobianQuadraticTwistEquiv, tateModuleQuadraticTwistEquiv_apply,
    jacobianQuadraticTwistIso_hom]

/-- The inverse of `tateModuleJacobianQuadraticTwistEquiv` is induced by `φ⁻¹`. -/
theorem tateModuleJacobianQuadraticTwistEquiv_symm_apply
    (x : (jacobian (X.toScheme ↘ Spec (.of k))).tateModule ℓ) :
    (tateModuleJacobianQuadraticTwistEquiv w hw δ hx₀ hx₀' ℓ).symm x = tateMapOfBaseChange ℓ
      (jacobianMapOfBaseChange hx₀ hx₀' (quadraticTwistBaseChangeIso w hw δ).inv) x := by
  rw [tateModuleJacobianQuadraticTwistEquiv, tateModuleQuadraticTwistEquiv_symm_apply,
    jacobianQuadraticTwistIso_inv]

/-- **Morphisms of twists on Tate modules.** Let `f' : X^δ ⟶ Y^δ` be the descent of a morphism
`f : X_M ⟶ Y_M`, which need not be defined over `k`. Then the identifications of the Tate modules of
the Jacobians of the twists carry the map induced by `f'` to the map induced by `f`. -/
theorem tateModuleJacobianQuadraticTwistEquiv_tateMap
    (f' : quadraticTwist w hw δ ⟶ quadraticTwist v hv δ) (f : X.baseChange M ⟶ Y.baseChange M)
    (hf : baseChangeMap M f' ≫ (quadraticTwistBaseChangeIso v hv δ).hom =
      (quadraticTwistBaseChangeIso w hw δ).hom ≫ f)
    (x : (jacobian ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k))).tateModule ℓ) :
    tateModuleJacobianQuadraticTwistEquiv v hv δ hy₀ hy₀' ℓ
        (tateMap ℓ (jacobianMap f'.hom (comp_over _ _) hx₀') x) =
      tateMapOfBaseChange ℓ (jacobianMapOfBaseChange hx₀ hy₀ f)
        (tateModuleJacobianQuadraticTwistEquiv w hw δ hx₀ hx₀' ℓ x) := by
  rw [tateModuleJacobianQuadraticTwistEquiv_apply, tateModuleJacobianQuadraticTwistEquiv_apply,
    ← tateMapOfBaseChange_baseChange (L := M), ← jacobianMapOfBaseChange_baseChangeMap hx₀' hy₀',
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← tateMapOfBaseChange_comp,
    ← tateMapOfBaseChange_comp, jacobianMapOfBaseChange_comp, jacobianMapOfBaseChange_comp, hf]

/-- The identifications of the Tate modules of the Jacobians of the twists carry the morphism of
twists induced by a morphism `f : X ⟶ Y` intertwining the involutions to `f`. -/
theorem tateModuleJacobianQuadraticTwistEquiv_tateMap_quadraticTwistMap (f : X ⟶ Y)
    (hf : w ≫ f = f ≫ v)
    (x : (jacobian ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k))).tateModule ℓ) :
    tateModuleJacobianQuadraticTwistEquiv v hv δ hy₀ hy₀' ℓ
        (tateMap ℓ (jacobianMap (quadraticTwistMap hw hv δ f hf).hom (comp_over _ _) hx₀') x) =
      tateMap ℓ (jacobianMap f.hom (comp_over _ _) hx₀)
        (tateModuleJacobianQuadraticTwistEquiv w hw δ hx₀ hx₀' ℓ x) := by
  rw [tateModuleJacobianQuadraticTwistEquiv_tateMap w hw v hv δ hx₀ hx₀' hy₀ hy₀' ℓ _ _
    (baseChangeMap_quadraticTwistMap w hw v hv δ f hf), jacobianMapOfBaseChange_baseChangeMap,
    tateMapOfBaseChange_baseChange]

/-- The identification of the Tate modules carries the involution of `X^δ` induced by `w` to the
involution `w` of `X`. -/
theorem tateModuleJacobianQuadraticTwistEquiv_tateMap_quadraticTwistInvolution
    (x : (jacobian ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k))).tateModule ℓ) :
    tateModuleJacobianQuadraticTwistEquiv w hw δ hx₀ hx₀' ℓ
        (tateMap ℓ (jacobianMap (quadraticTwistInvolution w hw δ).hom (comp_over _ _) hx₀') x) =
      tateMap ℓ (jacobianMap w.hom (comp_over _ _) hx₀)
        (tateModuleJacobianQuadraticTwistEquiv w hw δ hx₀ hx₀' ℓ x) := by
  rw [tateModuleJacobianQuadraticTwistEquiv_tateMap w hw w hw δ hx₀ hx₀' hx₀ hx₀' ℓ _ _
    (baseChangeMap_quadraticTwistInvolution w hw δ), jacobianMapOfBaseChange_baseChangeMap,
    tateMapOfBaseChange_baseChange]

end

end TauCeti.AlgebraicGeometry.RegularProperCurveCat
