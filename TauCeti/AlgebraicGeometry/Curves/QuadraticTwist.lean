/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.BaseChange
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence
public import TauCeti.RingTheory.TensorProduct.QuadraticTwist
import TauCeti.Algebra.Algebra.Hom.CodRestrictOfInjective
import TauCeti.AlgebraicGeometry.Curves.Genus.Birational
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.FieldTheory.FunctionField.ConstantExtension.QuadraticTwist

/-!
# Quadratic twists of curves with an involution

Let `X` be a geometrically integral regular proper curve over a field `k`, let `w` be an involution
of `X` over `k`, and let `δ` be a sign character of a finite Galois extension `M / k`.
Since `w` is defined over `k` and `w ^ 2 = 1`, the map with value `1` or `w` at `g`, according as
`δ g` is `1` or `-1`, is a cocycle. The *quadratic twist* `X^δ` is the twist of `X` by this cocycle,
a regular proper curve over `k` of the same genus as `X`. If `k` is perfect, which is assumed for
what follows, `X^δ` is smooth and geometrically integral, with an isomorphism
`φ : X^δ_M ≅ X_M` over `M` carrying the conjugation by `g` on `X^δ_M` to the conjugation by `g` on
`X_M` preceded by `1` or `w`.

The curve `X^δ` is constructed as the regular proper model of the quadratic twist of the function
field `k(X)` (`AlgEquiv.quadraticTwist`), and `φ` from the identification of the two function fields
over `M`. No effectivity of descent data for schemes is needed. Everything else is Galois descent of
morphisms along `φ` (`TauCeti.AlgebraicGeometry.Curves.BaseChange`).

A morphism `q : X ⟶ Z` invariant under `w` induces a morphism `X^δ ⟶ Z`, which is `q ∘ φ` over `M`.
If `q` is a quotient of `X` by `w`, in the sense that the functions pulled back along `q` are the
functions fixed by `w`, then the induced morphism is a quotient of `X^δ` by the involution induced
by `w`: twisting by `w` does not change the quotient by `w`.

## Main definitions

* `RegularProperCurveCat.quadraticTwist`: the twist `X^δ`.
* `RegularProperCurveCat.quadraticTwistFunctionFieldEquiv`: its function field is the quadratic
  twist of `k(X)`.
* `RegularProperCurveCat.quadraticTwistBaseChangeIso`: the isomorphism `φ : X^δ_M ≅ X_M`.
* `RegularProperCurveCat.twistedConj`: the twisted conjugation on `X_M`.
* `RegularProperCurveCat.quadraticTwistMap`: a morphism intertwining two involutions induces a
  morphism of twists.
* `RegularProperCurveCat.quadraticTwistInvolution`: the involution of `X^δ` induced by `w`.
* `RegularProperCurveCat.quadraticTwistInvariantMap`: a morphism `X ⟶ Z` invariant under `w`
  induces a morphism `X^δ ⟶ Z`.
* `RegularProperCurveCat.quadraticTwistPoint`: the rational point of `X^δ` corresponding to an
  equivariant rational point of `X_M`.

## Main results

* `RegularProperCurveCat.genus_quadraticTwist`: twisting preserves the genus.
* `RegularProperCurveCat.baseChangeConj_quadraticTwistBaseChangeIso_hom`: `φ` carries the
  conjugation to the twisted conjugation.
* `RegularProperCurveCat.existsUnique_iso_quadraticTwist`: the twist is unique up to a unique
  isomorphism compatible with `φ`.
* `RegularProperCurveCat.existsUnique_quadraticTwist_hom`: morphisms `X_M ⟶ Y_M` commuting with the
  twisted conjugations descend to the twists.
* `RegularProperCurveCat.functionFieldMap_quadraticTwistBaseChangeIso_inv`: `φ` on function fields,
  in terms of `RegularProperCurveCat.quadraticTwistFunctionFieldEquiv`.
* `RegularProperCurveCat.existsUnique_quadraticTwist_point`: each rational point of `X_M`
  equivariant for the twisted conjugations comes from exactly one rational point of `X^δ`.
* `RegularProperCurveCat.existsUnique_quadraticTwist_point_of_comp_eq`: in particular a rational
  point of `X` fixed by `w` gives a rational point of `X^δ`.
* `RegularProperCurveCat.quadraticTwistPoint_quadraticTwistMap`: the morphisms of twists on these
  points.
* `RegularProperCurveCat.mem_stalkSubring_quadraticTwist_iff`: the local rings at corresponding
  rational points of `X` and `X^δ`.
* `RegularProperCurveCat.baseChangeMap_quadraticTwistInvariantMap`: over `M`, the morphism induced
  by an invariant morphism `q` is `q ∘ φ`.
* `RegularProperCurveCat.existsUnique_quadraticTwistInvariantMap_comp_eq_iff`: twisting by `w` does
  not change the quotient by `w`. If `q : X ⟶ Z` is a quotient of `X` by `w`, the induced morphism
  `X^δ ⟶ Z` is a quotient of `X^δ` by the involution induced by `w`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, Section 6.2.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter III, §1.
-/

public section

open CategoryTheory Opposite _root_.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

variable {k : Type u} [Field k] {X Y Z : RegularProperCurveCat k}

/-- The involution of the function field `k(X)` given by an involution `w` of the curve `X`. -/
noncomputable def involutionAlgEquiv (w : X ⟶ X) (hw : w ≫ w = 𝟙 X) :
    X.toScheme.functionField ≃ₐ[k] X.toScheme.functionField :=
  have : IsIso w := ⟨w, hw, hw⟩
  w.hom.functionFieldAlgEquiv k

/-- The automorphism of `k(X)` given by `w` is the pullback of rational functions along `w`. -/
@[simp]
theorem involutionAlgEquiv_apply (w : X ⟶ X) (hw : w ≫ w = 𝟙 X) (a : X.toScheme.functionField) :
    involutionAlgEquiv w hw a = w.hom.functionFieldMap a :=
  have : IsIso w := ⟨w, hw, hw⟩
  Scheme.Hom.functionFieldAlgEquiv_apply ..

/-- The automorphism of `k(X)` given by an involution of `X` is an involution. -/
theorem involutionAlgEquiv_mul_self (w : X ⟶ X) (hw : w ≫ w = 𝟙 X) :
    involutionAlgEquiv w hw * involutionAlgEquiv w hw = 1 :=
  AlgEquiv.ext fun a ↦ by
    simpa using DFunLike.congr_fun
      (congrArg (fun f : X ⟶ X ↦ f.hom.functionFieldAlgHom k) hw) a

/-- A morphism invariant under an involution `w` pulls rational functions back to functions fixed
by `w`. -/
theorem involutionAlgEquiv_functionFieldMap_of_comp_eq {w : X ⟶ X} (hw : w ≫ w = 𝟙 X)
    {q : X ⟶ Y} (hq : w ≫ q = q) (a : Y.toScheme.functionField) :
    involutionAlgEquiv w hw (q.hom.functionFieldMap a) = q.hom.functionFieldMap a := by
  simpa [Scheme.Hom.functionFieldMap_comp] using congr($(hq).hom.functionFieldMap a)

/-- The pullback of rational functions along a morphism intertwining two involutions intertwines
the automorphisms of the function fields given by these involutions. -/
theorem functionFieldAlgHom_involutionAlgEquiv {w : X ⟶ X} (hw : w ≫ w = 𝟙 X) {v : Y ⟶ Y}
    (hv : v ≫ v = 𝟙 Y) {f : X ⟶ Y} (hf : w ≫ f = f ≫ v) (a : Y.toScheme.functionField) :
    f.hom.functionFieldAlgHom k (involutionAlgEquiv v hv a) =
      involutionAlgEquiv w hw (f.hom.functionFieldAlgHom k a) := by
  simpa using DFunLike.congr_fun
    (congrArg (fun f : X ⟶ Y ↦ f.hom.functionFieldAlgHom k) hf).symm a

/-- The twisted action on `k(X) ⊗ M`, in terms of the pullback along `1` or `w`. -/
private theorem quadraticTwistAction_involutionAlgEquiv (w : X ⟶ X) (hw : w ≫ w = 𝟙 X)
    {M : Type u} [Field M] [Algebra k M] (δ : (M ≃ₐ[k] M) →* ℤˣ) (g : M ≃ₐ[k] M)
    (z : X.toScheme.functionField ⊗[k] M) :
    (involutionAlgEquiv w hw).quadraticTwistAction (involutionAlgEquiv_mul_self w hw) δ g z =
      Algebra.TensorProduct.map ((if δ g = 1 then 𝟙 X else w).hom.functionFieldAlgHom k)
        (AlgHom.id k M) (Algebra.TensorProduct.congr (1 : _ ≃ₐ[k] _) g z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c =>
    split_ifs with h <;>
      simp [h, Algebra.TensorProduct.congr_apply, Scheme.Hom.functionFieldAlgHom_apply]

/-! ### The twisted conjugation -/

section TwistedConj

variable [SmoothOfRelativeDimension 1 (X.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (X.toScheme ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Y.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Y.toScheme ↘ Spec (.of k))]
  (w : X ⟶ X) (hw : w ≫ w = 𝟙 X) (v : Y ⟶ Y)
  {M : Type u} [Field M] [Algebra k M] (δ : (M ≃ₐ[k] M) →* ℤˣ)

/-- **The conjugation of `X_M` twisted by `w` along `δ`**: the conjugation by `g`, preceded by `w`
when `δ g = -1`. -/
noncomputable def twistedConj (g : M ≃ₐ[k] M) :
    (X.baseChange M).toScheme ⟶ (X.baseChange M).toScheme :=
  (baseChangeMap M (if δ g = 1 then 𝟙 X else w)).hom ≫ X.baseChangeConj g

/-- The twisted conjugation is the cocycle followed by the conjugation. -/
theorem twistedConj_def (g : M ≃ₐ[k] M) : twistedConj w δ g =
    (baseChangeMap M (if δ g = 1 then 𝟙 X else w)).hom ≫ X.baseChangeConj g :=
  (rfl)

variable {δ} in
/-- The twisted conjugation is the conjugation at the kernel of `δ`. -/
theorem twistedConj_of_eq_one {g : M ≃ₐ[k] M} (hg : δ g = 1) :
    twistedConj w δ g = X.baseChangeConj g := by
  simp [twistedConj_def, hg]

variable {δ} in
/-- The twisted conjugation is `w` followed by the conjugation off the kernel of `δ`. -/
theorem twistedConj_of_ne_one {g : M ≃ₐ[k] M} (hg : δ g ≠ 1) :
    twistedConj w δ g = (baseChangeMap M w).hom ≫ X.baseChangeConj g := by
  simp [twistedConj_def, hg]

/-- The twisted conjugation by `g` lies over the action of `g` on `Spec M`. -/
@[reassoc (attr := simp)]
theorem twistedConj_over (g : M ≃ₐ[k] M) :
    twistedConj w δ g ≫ ((X.baseChange M).toScheme ↘ Spec (.of M)) =
      ((X.baseChange M).toScheme ↘ Spec (.of M)) ≫ Spec.map (CommRingCat.ofHom (g : M →+* M)) := by
  rw [twistedConj_def, Category.assoc, baseChangeConj_over, comp_over_assoc]

/-- The twisted conjugation by the identity is the identity. -/
@[simp]
theorem twistedConj_one : twistedConj w δ 1 = 𝟙 _ := by
  simp [twistedConj_def]

include hw in
/-- The twisted conjugations form an action, because `w` is an involution defined over `k`. -/
theorem twistedConj_mul (g h : M ≃ₐ[k] M) :
    twistedConj w δ (g * h) = twistedConj w δ g ≫ twistedConj w δ h := by
  have hmul : (if δ (g * h) = 1 then 𝟙 X else w) =
      (if δ g = 1 then 𝟙 X else w) ≫ (if δ h = 1 then 𝟙 X else w) := by
    rw [map_mul]
    rcases Int.units_eq_one_or (δ g) with hg | hg <;>
      rcases Int.units_eq_one_or (δ h) with hh | hh <;> simp [hg, hh, hw]
  simp only [twistedConj_def, hmul, ← baseChangeMap_comp_baseChangeMap, comp_hom, Category.assoc,
    baseChangeConj_mul, baseChangeMap_hom_baseChangeConj_assoc]

/-- A morphism intertwining two involutions is equivariant for the twisted conjugations. -/
@[reassoc]
theorem twistedConj_baseChangeMap {f : X ⟶ Y} (hf : w ≫ f = f ≫ v) (g : M ≃ₐ[k] M) :
    twistedConj w δ g ≫ (baseChangeMap M f).hom = (baseChangeMap M f).hom ≫ twistedConj v δ g := by
  have h : (if δ g = 1 then 𝟙 X else w) ≫ f = f ≫ (if δ g = 1 then 𝟙 Y else v) := by
    split_ifs <;> simp [hf]
  have h' : (baseChangeMap M (if δ g = 1 then 𝟙 X else w)).hom ≫ (baseChangeMap M f).hom =
      (baseChangeMap M f).hom ≫ (baseChangeMap M (if δ g = 1 then 𝟙 Y else v)).hom := by
    simp only [← comp_hom, baseChangeMap_comp_baseChangeMap, h]
  rw [twistedConj_def, twistedConj_def, Category.assoc, ← baseChangeMap_hom_baseChangeConj,
    reassoc_of% h']

end TwistedConj

/-! ### The twist -/

variable [GeometricallyIntegral (X.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Y.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Z.toScheme ↘ Spec (.of k))]
  (w : X ⟶ X) (hw : w ≫ w = 𝟙 X) (v : Y ⟶ Y) (hv : v ≫ v = 𝟙 Y)
  {M : Type u} [Field M] [Algebra k M] [FiniteDimensional k M] (δ : (M ≃ₐ[k] M) →* ℤˣ)

section Construction

/-- The function field of the quadratic twist, as an object of `FunctionFieldCat k`. -/
private noncomputable def twistField : FunctionFieldCat k :=
  letI := ((involutionAlgEquiv w hw).isField_quadraticTwist (involutionAlgEquiv_mul_self w hw) δ
    (Algebra.TensorProduct.isField_of_isAlgebraic k _ M (.inr inferInstance))).toField
  .of ((involutionAlgEquiv w hw).quadraticTwist (involutionAlgEquiv_mul_self w hw) δ)
    (.of_algEquiv_quadraticTwist _ _ δ .refl Scheme.IsCurveOver.isFunctionField)

/-- `twistField` is the quadratic twist of `k(X)`, by definition. -/
private noncomputable def twistFieldEquiv :
    twistField w hw δ ≃ₐ[k]
      (involutionAlgEquiv w hw).quadraticTwist (involutionAlgEquiv_mul_self w hw) δ :=
  .refl

/-- **The quadratic twist `X^δ` of a curve `X` with an involution `w`** along a sign character `δ`
of the finite extension `M / k`: the regular proper curve over `k` whose function field is
the quadratic twist of `k(X)` by `w` along `δ` (`quadraticTwistFunctionFieldEquiv`). When `k` is
perfect and `M / k` is Galois it is characterized by `existsUnique_iso_quadraticTwist`. -/
noncomputable def quadraticTwist : RegularProperCurveCat k :=
  (twoChartModelFunctor k).obj (op (twistField w hw δ))

/-- The function field of the twist `X^δ` is the quadratic twist of `k(X)`. -/
noncomputable def quadraticTwistFunctionFieldEquiv :
    (quadraticTwist w hw δ).toScheme.functionField ≃ₐ[k]
      (involutionAlgEquiv w hw).quadraticTwist (involutionAlgEquiv_mul_self w hw) δ :=
  (twoChartModel.functionFieldEquiv (transcendental_modelGenerator (twistField w hw δ))).trans
    (twistFieldEquiv w hw δ)

end Construction

variable [IsGalois k M]

/-- **Quadratic twists preserve the genus.** -/
theorem genus_quadraticTwist :
    (quadraticTwist w hw δ).toScheme.genus k = X.toScheme.genus k := by
  have hX := isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := X.toScheme)
  have e := quadraticTwistFunctionFieldEquiv w hw δ
  rw [← Scheme.normalizationGenus_eq_genus, ← Scheme.normalizationGenus_eq_genus,
    Scheme.normalizationGenus_eq_genus_functionField (.of_algEquiv_quadraticTwist _ _ δ e hX),
    Scheme.normalizationGenus_eq_genus_functionField hX]
  exact genus_eq_of_algEquiv_quadraticTwist _ _ δ e Scheme.IsCurveOver.isFunctionField hX

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The identification of the function fields of `X^δ` and `X` over `M`. -/
private noncomputable def twistTensorEquiv :
    (quadraticTwist w hw δ).toScheme.functionField ⊗[k] M ≃ₐ[M] X.toScheme.functionField ⊗[k] M :=
  (AlgEquiv.ofCommutes (e := (Algebra.TensorProduct.congr
    (quadraticTwistFunctionFieldEquiv w hw δ) (1 : M ≃ₐ[k] M)).toRingEquiv) fun c ↦ by
      simp [Algebra.TensorProduct.right_algebraMap_apply]).trans <|
    (involutionAlgEquiv w hw).quadraticTwistBaseChangeEquiv (involutionAlgEquiv_mul_self w hw) δ

/-- `twistTensorEquiv` applies the identification of `k(X^δ)` with the quadratic twist, then the
identification of the twist with `k(X)` over `M`. -/
private theorem twistTensorEquiv_apply (z : (quadraticTwist w hw δ).toScheme.functionField ⊗[k] M) :
    twistTensorEquiv w hw δ z = (involutionAlgEquiv w hw).quadraticTwistBaseChangeEquiv
      (involutionAlgEquiv_mul_self w hw) δ (Algebra.TensorProduct.congr
        (quadraticTwistFunctionFieldEquiv w hw δ) (1 : M ≃ₐ[k] M) z) := by
  rw [twistTensorEquiv, AlgEquiv.trans_apply]
  exact congrArg _ ((AlgEquiv.ofCommutes_apply _ _ z).trans
    (congrFun (AlgEquiv.coe_toRingEquiv _) z))

/-- The identification of the function fields over `M` carries the twisted action to `1 ⊗ g`. -/
private theorem twistTensorEquiv_symm_quadraticTwistAction (g : M ≃ₐ[k] M)
    (z : X.toScheme.functionField ⊗[k] M) :
    (twistTensorEquiv w hw δ).symm ((involutionAlgEquiv w hw).quadraticTwistAction
        (involutionAlgEquiv_mul_self w hw) δ g z) =
      Algebra.TensorProduct.congr (1 : _ ≃ₐ[k] _) g ((twistTensorEquiv w hw δ).symm z) := by
  obtain ⟨z, rfl⟩ := (twistTensorEquiv w hw δ).surjective z
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_eq, twistTensorEquiv_apply,
    twistTensorEquiv_apply,
    ← AlgEquiv.quadraticTwistBaseChangeEquiv_tensorProductCongr]
  congr 1
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c => simp [Algebra.TensorProduct.congr_apply]

variable [PerfectField k]

/-- **The twist of a geometrically integral curve is geometrically integral.** -/
instance : GeometricallyIntegral ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k)) :=
  have := SmoothOfRelativeDimension.smooth 1 ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k))
  Scheme.geometricallyIntegral_of_isIntegrallyClosedIn_functionField _ <|
    .of_algEquiv_quadraticTwist _ _ δ (quadraticTwistFunctionFieldEquiv w hw δ)
      isIntegrallyClosedIn_functionField_of_geometricallyIntegral

/-- **The twist becomes isomorphic to `X` over `M`**: the isomorphism `φ : X^δ_M ≅ X_M` given by the
identification `k(X^δ) ⊗ M ≃ k(X) ⊗ M`. Its compatibility with conjugation is
`baseChangeConj_quadraticTwistBaseChangeIso_hom`. -/
noncomputable def quadraticTwistBaseChangeIso :
    (quadraticTwist w hw δ).baseChange M ≅ X.baseChange M :=
  baseChangeIsoOfAlgEquiv (twistTensorEquiv w hw δ).symm

/-- **The isomorphism `φ` on function fields.** Pullback of rational functions along `φ⁻¹` is the
identification `k(X^δ) ⊗ M ≃ k(X) ⊗ M`: it sends `a ⊗ c` to `a' * (1 ⊗ c)`, where `a'` is the
element of the quadratic twist of `k(X)` corresponding to `a`. -/
@[simp]
theorem functionFieldMap_quadraticTwistBaseChangeIso_inv
    (z : (quadraticTwist w hw δ).toScheme.functionField ⊗[k] M) :
    (quadraticTwistBaseChangeIso w hw δ).inv.hom.functionFieldMap
        ((quadraticTwist w hw δ).functionFieldBaseChangeEquiv M z) =
      X.functionFieldBaseChangeEquiv M
        ((involutionAlgEquiv w hw).quadraticTwistBaseChangeEquiv (involutionAlgEquiv_mul_self w hw)
          δ (Algebra.TensorProduct.congr (quadraticTwistFunctionFieldEquiv w hw δ)
            (1 : M ≃ₐ[k] M) z)) := by
  rw [quadraticTwistBaseChangeIso, functionFieldMap_baseChangeIsoOfAlgEquiv_inv,
    AlgEquiv.symm_symm, twistTensorEquiv_apply]

/-- Pullback of rational functions along `φ` is the inverse of the identification
`k(X^δ) ⊗ M ≃ k(X) ⊗ M`. -/
@[simp]
theorem functionFieldMap_quadraticTwistBaseChangeIso_hom
    (z : X.toScheme.functionField ⊗[k] M) :
    (quadraticTwistBaseChangeIso w hw δ).hom.hom.functionFieldMap
        (X.functionFieldBaseChangeEquiv M z) =
      (quadraticTwist w hw δ).functionFieldBaseChangeEquiv M
        ((Algebra.TensorProduct.congr (quadraticTwistFunctionFieldEquiv w hw δ)
          (1 : M ≃ₐ[k] M)).symm
            (((involutionAlgEquiv w hw).quadraticTwistBaseChangeEquiv
              (involutionAlgEquiv_mul_self w hw) δ).symm z)) := by
  rw [quadraticTwistBaseChangeIso, functionFieldMap_baseChangeIsoOfAlgEquiv_hom]
  refine congrArg _ ((AlgEquiv.symm_apply_eq _).2 ?_)
  rw [twistTensorEquiv_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- The element of the quadratic twist of `k(X)` corresponding to `a : k(X^δ)`, as a rational
function on `X_M`, is the pullback of `a` along `φ⁻¹`. -/
theorem functionFieldBaseChangeEquiv_quadraticTwistFunctionFieldEquiv
    (a : (quadraticTwist w hw δ).toScheme.functionField) :
    X.functionFieldBaseChangeEquiv M (quadraticTwistFunctionFieldEquiv w hw δ a) =
      (quadraticTwistBaseChangeIso w hw δ).inv.hom.functionFieldMap
        ((quadraticTwist w hw δ).functionFieldBaseChangeEquiv M (a ⊗ₜ 1)) := by
  rw [functionFieldMap_quadraticTwistBaseChangeIso_inv]
  simp [Algebra.TensorProduct.congr_apply, ← Algebra.TensorProduct.one_def]

/-! ### The cocycle -/

/-- **The cocycle of the twist.** The isomorphism `φ : X^δ_M ≅ X_M` carries the conjugation by `g`
to the twisted conjugation by `g`. -/
@[reassoc]
theorem baseChangeConj_quadraticTwistBaseChangeIso_hom (g : M ≃ₐ[k] M) :
    (quadraticTwist w hw δ).baseChangeConj g ≫ (quadraticTwistBaseChangeIso w hw δ).hom.hom =
      (quadraticTwistBaseChangeIso w hw δ).hom.hom ≫ twistedConj w δ g := by
  rw [twistedConj_def]
  refine baseChange_hom_ext_of_functionFieldMap (by simp) fun z ↦ ?_
  simp only [Scheme.Hom.functionFieldMap_comp, ConcreteCategory.comp_apply,
    quadraticTwistBaseChangeIso, functionFieldMap_baseChangeIsoOfAlgEquiv_hom,
    functionFieldMap_baseChangeConj, functionFieldMap_baseChangeMap]
  rw [← twistTensorEquiv_symm_quadraticTwistAction, quadraticTwistAction_involutionAlgEquiv]

/-- The inverse of `φ` carries the twisted conjugation by `g` to the conjugation by `g`. -/
@[reassoc]
theorem twistedConj_quadraticTwistBaseChangeIso_inv (g : M ≃ₐ[k] M) :
    twistedConj w δ g ≫ (quadraticTwistBaseChangeIso w hw δ).inv.hom =
      (quadraticTwistBaseChangeIso w hw δ).inv.hom ≫ (quadraticTwist w hw δ).baseChangeConj g := by
  calc _ = (quadraticTwistBaseChangeIso w hw δ).inv.hom ≫
        ((quadraticTwistBaseChangeIso w hw δ).hom.hom ≫ twistedConj w δ g) ≫
          (quadraticTwistBaseChangeIso w hw δ).inv.hom := by simp
    _ = _ := by rw [← baseChangeConj_quadraticTwistBaseChangeIso_hom]; simp

/-! ### Morphisms into and between twists -/

/-- **Morphisms between twists.** An `M`-morphism `X_M ⟶ Y_M` commuting with the twisted
conjugations descends to a unique `k`-morphism `X^δ ⟶ Y^δ`. -/
theorem existsUnique_quadraticTwist_hom (f : X.baseChange M ⟶ Y.baseChange M)
    (hf : ∀ g, twistedConj w δ g ≫ f.hom = f.hom ≫ twistedConj v δ g) :
    ∃! f' : quadraticTwist w hw δ ⟶ quadraticTwist v hv δ,
      baseChangeMap M f' ≫ (quadraticTwistBaseChangeIso v hv δ).hom =
        (quadraticTwistBaseChangeIso w hw δ).hom ≫ f := by
  simp_rw [← Iso.eq_comp_inv, Category.assoc]
  refine existsUnique_baseChangeMap_eq _ fun g ↦ ?_
  simp only [comp_hom, Category.assoc, baseChangeConj_quadraticTwistBaseChangeIso_hom_assoc,
    reassoc_of% (hf g), twistedConj_quadraticTwistBaseChangeIso_inv]

/-- **Uniqueness of the twist.** A curve `Y` over `k` with an isomorphism `ψ : Y_M ≅ X_M` carrying
the conjugation to the twisted conjugation is isomorphic to `X^δ`, by exactly one isomorphism
compatible with `ψ`. -/
theorem existsUnique_iso_quadraticTwist (ψ : Y.baseChange M ≅ X.baseChange M)
    (hψ : ∀ g, Y.baseChangeConj g ≫ ψ.hom.hom = ψ.hom.hom ≫ twistedConj w δ g) :
    ∃! e : Y ≅ quadraticTwist w hw δ,
      baseChangeMap M e.hom ≫ (quadraticTwistBaseChangeIso w hw δ).hom = ψ.hom := by
  simp_rw [← Iso.eq_comp_inv]
  refine existsUnique_iso_baseChangeMap_eq (ψ ≪≫ (quadraticTwistBaseChangeIso w hw δ).symm)
    fun g ↦ ?_
  simp only [Iso.trans_hom, Iso.symm_hom, comp_hom, Category.assoc, reassoc_of% (hψ g),
    twistedConj_quadraticTwistBaseChangeIso_inv]

variable {w v} in
/-- **Functoriality of the twist.** A morphism of curves intertwining two involutions induces a
morphism between their twists. -/
noncomputable def quadraticTwistMap (f : X ⟶ Y) (hf : w ≫ f = f ≫ v) :
    quadraticTwist w hw δ ⟶ quadraticTwist v hv δ :=
  (existsUnique_quadraticTwist_hom w hw v hv δ (baseChangeMap M f)
    (twistedConj_baseChangeMap w v δ hf)).choose

/-- Over `M`, the morphism of twists induced by `f` is the base change of `f`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_quadraticTwistMap (f : X ⟶ Y) (hf : w ≫ f = f ≫ v) :
    baseChangeMap M (quadraticTwistMap hw hv δ f hf) ≫ (quadraticTwistBaseChangeIso v hv δ).hom =
      (quadraticTwistBaseChangeIso w hw δ).hom ≫ baseChangeMap M f :=
  (existsUnique_quadraticTwist_hom w hw v hv δ (baseChangeMap M f)
    (twistedConj_baseChangeMap w v δ hf)).choose_spec.1

/-- The morphism of twists induced by `f` pulls rational functions back by the map of quadratic
twists induced by the pullback along `f`. -/
@[simp]
theorem quadraticTwistFunctionFieldEquiv_functionFieldMap_quadraticTwistMap (f : X ⟶ Y)
    (hf : w ≫ f = f ≫ v) (a : (quadraticTwist v hv δ).toScheme.functionField) :
    quadraticTwistFunctionFieldEquiv w hw δ
        ((quadraticTwistMap hw hv δ f hf).hom.functionFieldMap a) =
      (involutionAlgEquiv v hv).quadraticTwistMap (involutionAlgEquiv_mul_self v hv) δ
        (involutionAlgEquiv w hw) (involutionAlgEquiv_mul_self w hw) (f.hom.functionFieldAlgHom k)
        (functionFieldAlgHom_involutionAlgEquiv hw hv hf)
        (quadraticTwistFunctionFieldEquiv v hv δ a) := by
  have h : (quadraticTwistBaseChangeIso w hw δ).inv ≫
      baseChangeMap M (quadraticTwistMap hw hv δ f hf) =
        baseChangeMap M f ≫ (quadraticTwistBaseChangeIso v hv δ).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, baseChangeMap_quadraticTwistMap]
  have h' := DFunLike.congr_fun (congrArg (fun g ↦ Scheme.Hom.functionFieldAlgHom M (Hom.hom g)) h)
    ((quadraticTwist v hv δ).functionFieldBaseChangeEquiv M (a ⊗ₜ 1))
  simp only [comp_hom, Scheme.Hom.functionFieldAlgHom_comp, AlgHom.comp_apply,
    Scheme.Hom.functionFieldAlgHom_apply, functionFieldMap_baseChangeMap,
    Algebra.TensorProduct.map_tmul, map_one] at h'
  refine Subtype.ext ((X.functionFieldBaseChangeEquiv M).injective ?_)
  rw [functionFieldBaseChangeEquiv_quadraticTwistFunctionFieldEquiv,
    AlgEquiv.coe_quadraticTwistMap_apply, ← functionFieldMap_baseChangeMap,
    functionFieldBaseChangeEquiv_quadraticTwistFunctionFieldEquiv]
  exact h'

variable {w hw v hv δ} in
/-- Morphisms into a twist agree if they agree over `M`, read in `Y_M`. -/
theorem quadraticTwist_hom_ext {f f' : X ⟶ quadraticTwist v hv δ}
    (h : baseChangeMap M f ≫ (quadraticTwistBaseChangeIso v hv δ).hom =
      baseChangeMap M f' ≫ (quadraticTwistBaseChangeIso v hv δ).hom) : f = f' :=
  baseChangeMap_injective M ((cancel_mono _).1 h)

/-- The identity induces the identity of the twist. -/
@[simp]
theorem quadraticTwistMap_id : quadraticTwistMap hw hw δ (𝟙 X) (by simp) = 𝟙 _ :=
  quadraticTwist_hom_ext (by simp)

/-- The morphism of twists induced by a composite is the composite of the morphisms of twists. -/
@[reassoc (attr := simp)]
theorem quadraticTwistMap_comp_quadraticTwistMap (u : Z ⟶ Z) (hu : u ≫ u = 𝟙 Z) (f : X ⟶ Y)
    (hf : w ≫ f = f ≫ v) (f' : Y ⟶ Z) (hf' : v ≫ f' = f' ≫ u) :
    quadraticTwistMap hw hv δ f hf ≫ quadraticTwistMap hv hu δ f' hf' =
      quadraticTwistMap hw hu δ (f ≫ f') (by rw [reassoc_of% hf, hf', Category.assoc]) :=
  quadraticTwist_hom_ext (by simp [← baseChangeMap_comp_baseChangeMap])

/-- **The involution of the twist** induced by `w`. -/
noncomputable def quadraticTwistInvolution : quadraticTwist w hw δ ⟶ quadraticTwist w hw δ :=
  quadraticTwistMap hw hw δ w rfl

/-- Over `M`, the involution of the twist is `w`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_quadraticTwistInvolution :
    baseChangeMap M (quadraticTwistInvolution w hw δ) ≫ (quadraticTwistBaseChangeIso w hw δ).hom =
      (quadraticTwistBaseChangeIso w hw δ).hom ≫ baseChangeMap M w :=
  baseChangeMap_quadraticTwistMap ..

/-- The involution of the twist pulls rational functions back by the involution of the quadratic
twist of `k(X)`. -/
@[simp]
theorem quadraticTwistFunctionFieldEquiv_functionFieldMap_quadraticTwistInvolution
    (a : (quadraticTwist w hw δ).toScheme.functionField) :
    quadraticTwistFunctionFieldEquiv w hw δ
        ((quadraticTwistInvolution w hw δ).hom.functionFieldMap a) =
      (involutionAlgEquiv w hw).quadraticTwistInvolution (involutionAlgEquiv_mul_self w hw) δ
        (quadraticTwistFunctionFieldEquiv w hw δ a) := by
  have h : (involutionAlgEquiv w hw : _ →ₐ[k] _) = w.hom.functionFieldAlgHom k :=
    AlgHom.ext fun a ↦ by simp
  refine Subtype.ext ?_
  rw [quadraticTwistInvolution, quadraticTwistFunctionFieldEquiv_functionFieldMap_quadraticTwistMap,
    AlgEquiv.coe_quadraticTwistMap_apply, AlgEquiv.coe_quadraticTwistInvolution_apply,
    Algebra.TensorProduct.congr_apply, h, AlgEquiv.aut_one, AlgEquiv.refl_toAlgHom]

/-- The induced endomorphism of the twist is again an involution. -/
@[reassoc (attr := simp)]
theorem quadraticTwistInvolution_comp_self :
    quadraticTwistInvolution w hw δ ≫ quadraticTwistInvolution w hw δ = 𝟙 _ :=
  quadraticTwist_hom_ext <| by
    rw [← baseChangeMap_comp_baseChangeMap, Category.assoc, baseChangeMap_quadraticTwistInvolution,
      baseChangeMap_quadraticTwistInvolution_assoc, baseChangeMap_comp_baseChangeMap, hw]
    simp

/-- The morphisms of twists commute with the induced involutions. -/
@[reassoc]
theorem quadraticTwistInvolution_comp_quadraticTwistMap (f : X ⟶ Y) (hf : w ≫ f = f ≫ v) :
    quadraticTwistInvolution w hw δ ≫ quadraticTwistMap hw hv δ f hf =
      quadraticTwistMap hw hv δ f hf ≫ quadraticTwistInvolution v hv δ := by
  simp [quadraticTwistInvolution, hf]

/-! ### Rational points -/

/-- **Rational points of the twist.** A rational point `p` of `X_M` equivariant for the twisted
conjugations corresponds under `φ` to exactly one rational point of `X^δ`. -/
theorem existsUnique_quadraticTwist_point (p : Spec (.of M) ⟶ (X.baseChange M).toScheme)
    (hp : p ≫ ((X.baseChange M).toScheme ↘ Spec (.of M)) = 𝟙 _)
    (hpg : ∀ g : M ≃ₐ[k] M,
      p ≫ twistedConj w δ g = Spec.map (CommRingCat.ofHom (g : M →+* M)) ≫ p) :
    ∃! x : Spec (.of k) ⟶ (quadraticTwist w hw δ).toScheme, ∃ hx,
      baseChangePoint x hx ≫ (quadraticTwistBaseChangeIso w hw δ).hom.hom = p := by
  obtain ⟨x, ⟨hx, h⟩, huniq⟩ := existsUnique_baseChangePoint_eq
    (p ≫ (quadraticTwistBaseChangeIso w hw δ).inv.hom) (by simp [hp]) fun g ↦ by
      rw [Category.assoc, ← twistedConj_quadraticTwistBaseChangeIso_inv, reassoc_of% (hpg g)]
  refine ⟨x, ⟨hx, by simp [h]⟩, ?_⟩
  rintro x' ⟨hx', h'⟩
  exact huniq x' ⟨hx', by simp [← h']⟩

/-- **The rational point of the twist `X^δ`** corresponding under `φ` to a rational point `p` of
`X_M` equivariant for the twisted conjugations. -/
noncomputable def quadraticTwistPoint (p : Spec (.of M) ⟶ (X.baseChange M).toScheme)
    (hp : p ≫ ((X.baseChange M).toScheme ↘ Spec (.of M)) = 𝟙 _)
    (hpg : ∀ g : M ≃ₐ[k] M,
      p ≫ twistedConj w δ g = Spec.map (CommRingCat.ofHom (g : M →+* M)) ≫ p) :
    Spec (.of k) ⟶ (quadraticTwist w hw δ).toScheme :=
  (existsUnique_quadraticTwist_point w hw δ p hp hpg).choose

/-- The point `quadraticTwistPoint` is a section of `X^δ ⟶ Spec k`. -/
@[reassoc (attr := simp)]
theorem quadraticTwistPoint_over (p : Spec (.of M) ⟶ (X.baseChange M).toScheme)
    (hp : p ≫ ((X.baseChange M).toScheme ↘ Spec (.of M)) = 𝟙 _)
    (hpg : ∀ g : M ≃ₐ[k] M,
      p ≫ twistedConj w δ g = Spec.map (CommRingCat.ofHom (g : M →+* M)) ≫ p) :
    quadraticTwistPoint w hw δ p hp hpg ≫
      ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k)) = 𝟙 _ :=
  (existsUnique_quadraticTwist_point w hw δ p hp hpg).choose_spec.1.choose

/-- Over `M`, the point `quadraticTwistPoint` corresponds to `p` under `φ`. -/
@[reassoc (attr := simp)]
theorem baseChangePoint_quadraticTwistPoint (p : Spec (.of M) ⟶ (X.baseChange M).toScheme)
    (hp : p ≫ ((X.baseChange M).toScheme ↘ Spec (.of M)) = 𝟙 _)
    (hpg : ∀ g : M ≃ₐ[k] M,
      p ≫ twistedConj w δ g = Spec.map (CommRingCat.ofHom (g : M →+* M)) ≫ p) :
    baseChangePoint (quadraticTwistPoint w hw δ p hp hpg) (quadraticTwistPoint_over ..) ≫
      (quadraticTwistBaseChangeIso w hw δ).hom.hom = p :=
  (existsUnique_quadraticTwist_point w hw δ p hp hpg).choose_spec.1.choose_spec

variable {w hw δ} in
/-- Rational points of a twist agree if they agree over `M`, read in `X_M`. -/
theorem quadraticTwist_point_ext {x y : Spec (.of k) ⟶ (quadraticTwist w hw δ).toScheme}
    {hx : x ≫ ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k)) = 𝟙 _}
    {hy : y ≫ ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k)) = 𝟙 _}
    (h : baseChangePoint x hx ≫ (quadraticTwistBaseChangeIso w hw δ).hom.hom =
      baseChangePoint y hy ≫ (quadraticTwistBaseChangeIso w hw δ).hom.hom) : x = y :=
  baseChangePoint_injective M ((cancel_mono _).1 h)

/-- The morphism of twists induced by `f` sends the point corresponding to `p` to the point
corresponding to `f(p)`. -/
@[reassoc (attr := simp)]
theorem quadraticTwistPoint_quadraticTwistMap (p : Spec (.of M) ⟶ (X.baseChange M).toScheme)
    (hp : p ≫ ((X.baseChange M).toScheme ↘ Spec (.of M)) = 𝟙 _)
    (hpg : ∀ g : M ≃ₐ[k] M,
      p ≫ twistedConj w δ g = Spec.map (CommRingCat.ofHom (g : M →+* M)) ≫ p)
    (f : X ⟶ Y) (hf : w ≫ f = f ≫ v) :
    quadraticTwistPoint w hw δ p hp hpg ≫ (quadraticTwistMap hw hv δ f hf).hom =
      quadraticTwistPoint v hv δ (p ≫ (baseChangeMap M f).hom) (by simp [hp]) (fun g ↦ by
        rw [Category.assoc, ← twistedConj_baseChangeMap w v δ hf, reassoc_of% (hpg g)]) := by
  refine quadraticTwist_point_ext (hx := by simp) (hy := by simp) ?_
  rw [← baseChangePoint_baseChangeMap _ (quadraticTwistPoint_over ..), Category.assoc, ← comp_hom,
    baseChangeMap_quadraticTwistMap, comp_hom, baseChangePoint_quadraticTwistPoint_assoc,
    baseChangePoint_quadraticTwistPoint]

/-- The involution of the twist fixes the point corresponding to `p` if `w` fixes `p`. -/
@[reassoc (attr := simp)]
theorem quadraticTwistPoint_quadraticTwistInvolution
    (p : Spec (.of M) ⟶ (X.baseChange M).toScheme)
    (hp : p ≫ ((X.baseChange M).toScheme ↘ Spec (.of M)) = 𝟙 _)
    (hpg : ∀ g : M ≃ₐ[k] M,
      p ≫ twistedConj w δ g = Spec.map (CommRingCat.ofHom (g : M →+* M)) ≫ p)
    (hwp : p ≫ (baseChangeMap M w).hom = p) :
    quadraticTwistPoint w hw δ p hp hpg ≫ (quadraticTwistInvolution w hw δ).hom =
      quadraticTwistPoint w hw δ p hp hpg := by
  rw [quadraticTwistInvolution, quadraticTwistPoint_quadraticTwistMap]
  simp only [hwp]

omit [PerfectField k] [FiniteDimensional k M] [IsGalois k M] in
/-- The base change of a rational point fixed by `w` is equivariant for the twisted
conjugations. -/
@[reassoc]
theorem baseChangePoint_twistedConj [SmoothOfRelativeDimension 1 (X.toScheme ↘ Spec (.of k))]
    (x : Spec (.of k) ⟶ X.toScheme) (hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _)
    (hwx : x ≫ w.hom = x) (g : M ≃ₐ[k] M) :
    baseChangePoint x hx ≫ twistedConj w δ g =
      Spec.map (CommRingCat.ofHom (g : M →+* M)) ≫ baseChangePoint x hx := by
  have h : x ≫ (if δ g = 1 then 𝟙 X else w).hom = x := by split_ifs <;> simp [hwx]
  rw [twistedConj_def, baseChangePoint_baseChangeMap_assoc, ← baseChangePoint_baseChangeConj]
  simp only [h]

/-- **A rational point fixed by the involution gives a rational point of the twist.** If
`x : Spec k ⟶ X` is a rational point with `w(x) = x`, then exactly one rational point of `X^δ`
corresponds to `x` over `M`. -/
theorem existsUnique_quadraticTwist_point_of_comp_eq (x : Spec (.of k) ⟶ X.toScheme)
    (hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _) (hwx : x ≫ w.hom = x) :
    ∃! x' : Spec (.of k) ⟶ (quadraticTwist w hw δ).toScheme, ∃ hx',
      baseChangePoint x' hx' ≫ (quadraticTwistBaseChangeIso w hw δ).hom.hom =
        baseChangePoint x hx :=
  existsUnique_quadraticTwist_point w hw δ _ (baseChangePoint_over x hx)
    (baseChangePoint_twistedConj w δ x hx hwx)

/-- **Local rings at corresponding rational points of `X` and `X^δ`.** Let the rational points `x'`
of `X^δ` and `x` of `X` correspond over `M`, and let the rational functions `a` on `X^δ` and `b` on
`X` agree over `M`. Then `a` is regular at `x'` exactly when `b` is regular at `x`. -/
theorem mem_stalkSubring_quadraticTwist_iff {x : Spec (.of k) ⟶ X.toScheme}
    {hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _}
    {x' : Spec (.of k) ⟶ (quadraticTwist w hw δ).toScheme}
    {hx' : x' ≫ ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k)) = 𝟙 _}
    (h : baseChangePoint x' hx' ≫ (quadraticTwistBaseChangeIso w hw δ).hom.hom =
      baseChangePoint x hx) {a : (quadraticTwist w hw δ).toScheme.functionField}
    {b : X.toScheme.functionField}
    (hab : (quadraticTwistFunctionFieldEquiv w hw δ a : X.toScheme.functionField ⊗[k] M) =
      b ⊗ₜ 1) (p : Spec (.of k)) :
    a ∈ (quadraticTwist w hw δ).toScheme.stalkSubring (x' p) ↔
      b ∈ X.toScheme.stalkSubring (x p) := by
  have := Scheme.IsCurveOver.valuationRing_stalk k X.toScheme
  have := Scheme.IsCurveOver.valuationRing_stalk k (quadraticTwist w hw δ).toScheme
  -- Both functions pull back to the same function on `X_M`, and both points lie below `x_M`.
  let q : Spec (.of M) := IsLocalRing.closedPoint M
  let y := baseChangePoint x hx q
  have hy : X.baseChangeFst M y = x p := by
    rw [← Scheme.Hom.comp_apply, baseChangePoint_baseChangeFst, Scheme.Hom.comp_apply]
    exact congrArg x (Subsingleton.elim _ _)
  have hy' : ((quadraticTwistBaseChangeIso w hw δ).inv.hom ≫
      (quadraticTwist w hw δ).baseChangeFst M) y = x' p := by
    rw [← Scheme.Hom.comp_apply, ← h, Category.assoc, hom_inv_id_hom_assoc,
      baseChangePoint_baseChangeFst, Scheme.Hom.comp_apply]
    exact congrArg x' (Subsingleton.elim _ _)
  have hfun : ((quadraticTwistBaseChangeIso w hw δ).inv.hom ≫
      (quadraticTwist w hw δ).baseChangeFst M).functionFieldMap a =
        (X.baseChangeFst M).functionFieldMap b := by
    have := functionFieldBaseChangeEquiv_quadraticTwistFunctionFieldEquiv w hw δ a
    rw [hab] at this
    simpa using this.symm
  rw [← hy, ← hy', ← Scheme.Hom.functionFieldMap_mem_stalkSubring_iff (X.baseChangeFst M) y,
    ← Scheme.Hom.functionFieldMap_mem_stalkSubring_iff (_ ≫ _) y, hfun]

/-! ### Morphisms invariant under the involution -/

section Invariant

variable {w} (q : X ⟶ Z) (hq : w ≫ q = q)

omit [GeometricallyIntegral (Z.toScheme ↘ Spec (.of k))] [IsGalois k M] [PerfectField k] in
include hq in
/-- **A morphism invariant under the involution descends to the twist.** A morphism `q : X ⟶ Z`
with `w ≫ q = q` induces the morphism `X^δ ⟶ Z` pulling a function `a` back to the element
`q^* a ⊗ 1` of the quadratic twist of `k(X)`. Over `M` it is `q ∘ φ`
(`baseChangeMap_quadraticTwistInvariantMap`). -/
noncomputable def quadraticTwistInvariantMap : quadraticTwist w hw δ ⟶ Z :=
  homOfAlgHom <| ((quadraticTwistFunctionFieldEquiv w hw δ).symm : _ →ₐ[k] _).comp <|
    ((Algebra.TensorProduct.includeLeft :
      X.toScheme.functionField →ₐ[k] X.toScheme.functionField ⊗[k] M).comp
      (q.hom.functionFieldAlgHom k)).codRestrict
        ((involutionAlgEquiv w hw).quadraticTwist (involutionAlgEquiv_mul_self w hw) δ) fun a ↦ by
          rw [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
            Scheme.Hom.functionFieldAlgHom_apply]
          exact (involutionAlgEquiv w hw).tmul_one_mem_quadraticTwist
            (involutionAlgEquiv_mul_self w hw) δ
            (involutionAlgEquiv_functionFieldMap_of_comp_eq hw hq a)

omit [GeometricallyIntegral (Z.toScheme ↘ Spec (.of k))] [IsGalois k M] [PerfectField k] in
/-- The morphism `X^δ ⟶ Z` induced by an invariant morphism `q` pulls a function `a` back to the
element `q^* a ⊗ 1` of the quadratic twist of `k(X)`. -/
@[simp]
theorem quadraticTwistFunctionFieldEquiv_functionFieldMap_quadraticTwistInvariantMap
    (a : Z.toScheme.functionField) :
    (quadraticTwistFunctionFieldEquiv w hw δ
        ((quadraticTwistInvariantMap hw δ q hq).hom.functionFieldMap a) :
          X.toScheme.functionField ⊗[k] M) = q.hom.functionFieldMap a ⊗ₜ 1 := by
  rw [← Scheme.Hom.functionFieldAlgHom_apply k, quadraticTwistInvariantMap,
    functionFieldAlgHom_homOfAlgHom]
  simp [Scheme.Hom.functionFieldAlgHom_apply]

/-- **Over `M`, the morphism induced by `q` is `q ∘ φ`.** -/
@[simp, reassoc]
theorem baseChangeMap_quadraticTwistInvariantMap :
    baseChangeMap M (quadraticTwistInvariantMap hw δ q hq) =
      (quadraticTwistBaseChangeIso w hw δ).hom ≫ baseChangeMap M q := by
  refine hom_ext (baseChange_hom_ext_of_functionFieldMap (by simp) fun z ↦ ?_)
  simp only [comp_hom, Scheme.Hom.functionFieldMap_comp, ConcreteCategory.comp_apply,
    functionFieldMap_baseChangeMap, functionFieldMap_quadraticTwistBaseChangeIso_hom]
  refine congrArg _ ((AlgEquiv.eq_symm_apply _).2 ((AlgEquiv.eq_symm_apply _).2 ?_))
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c =>
    simp [Algebra.TensorProduct.congr_apply, Scheme.Hom.functionFieldAlgHom_apply]

omit [GeometricallyIntegral (Z.toScheme ↘ Spec (.of k))] in
/-- **The morphism induced by `q` is invariant under the involution of the twist.** -/
@[reassoc (attr := simp)]
theorem quadraticTwistInvolution_comp_quadraticTwistInvariantMap :
    quadraticTwistInvolution w hw δ ≫ quadraticTwistInvariantMap hw δ q hq =
      quadraticTwistInvariantMap hw δ q hq :=
  functionFieldAlgHom_injective <| AlgHom.ext fun a ↦
    (quadraticTwistFunctionFieldEquiv w hw δ).injective <| Subtype.ext <| by
      simp [Scheme.Hom.functionFieldAlgHom_apply, Algebra.TensorProduct.congr_apply,
        involutionAlgEquiv_functionFieldMap_of_comp_eq hw hq]

/-- **The morphism induced by `q` on rational points.** If the rational points `x'` of `X^δ` and
`x` of `X` correspond under `φ`, the induced morphism sends `x'` to `q(x)`. -/
theorem comp_quadraticTwistInvariantMap_eq_comp {x : Spec (.of k) ⟶ X.toScheme}
    {hx : x ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _}
    {x' : Spec (.of k) ⟶ (quadraticTwist w hw δ).toScheme}
    {hx' : x' ≫ ((quadraticTwist w hw δ).toScheme ↘ Spec (.of k)) = 𝟙 _}
    (h : baseChangePoint x' hx' ≫ (quadraticTwistBaseChangeIso w hw δ).hom.hom =
      baseChangePoint x hx) :
    x' ≫ (quadraticTwistInvariantMap hw δ q hq).hom = x ≫ q.hom := by
  refine baseChangePoint_injective M (hx := by rw [Category.assoc, comp_over, hx'])
    (hy := by rw [Category.assoc, comp_over, hx]) ?_
  rw [← baseChangePoint_baseChangeMap _ hx', baseChangeMap_quadraticTwistInvariantMap, comp_hom,
    reassoc_of% h, baseChangePoint_baseChangeMap]

section Quotient

variable (hrange : ∀ a, a ∈ (q.hom.functionFieldAlgHom k).range ↔ w.hom.functionFieldMap a = a)
include hrange

omit [GeometricallyIntegral (Z.toScheme ↘ Spec (.of k))] in
/-- **The functions pulled back from a quotient by the involution.** If the functions pulled
back along `q` are exactly those fixed by `w`, then the functions pulled back along the induced
morphism `X^δ ⟶ Z` are exactly those fixed by the involution of `X^δ`. -/
theorem mem_range_functionFieldAlgHom_quadraticTwistInvariantMap_iff
    (z : (quadraticTwist w hw δ).toScheme.functionField) :
    z ∈ ((quadraticTwistInvariantMap hw δ q hq).hom.functionFieldAlgHom k).range ↔
      (quadraticTwistInvolution w hw δ).hom.functionFieldMap z = z := by
  rw [← (quadraticTwistFunctionFieldEquiv w hw δ).injective.eq_iff,
    quadraticTwistFunctionFieldEquiv_functionFieldMap_quadraticTwistInvolution,
    AlgEquiv.quadraticTwistInvolution_eq_self_iff, AlgHom.mem_range]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨q.hom.functionFieldMap b, involutionAlgEquiv_functionFieldMap_of_comp_eq hw hq b, ?_⟩
    rw [Scheme.Hom.functionFieldAlgHom_apply,
      quadraticTwistFunctionFieldEquiv_functionFieldMap_quadraticTwistInvariantMap]
  · rintro ⟨a, ha, hz⟩
    obtain ⟨b, rfl⟩ :=
      (AlgHom.mem_range _).1 ((hrange a).2 (by rwa [involutionAlgEquiv_apply] at ha))
    refine ⟨b, (quadraticTwistFunctionFieldEquiv w hw δ).injective (Subtype.ext ?_)⟩
    rw [Scheme.Hom.functionFieldAlgHom_apply,
      quadraticTwistFunctionFieldEquiv_functionFieldMap_quadraticTwistInvariantMap, ← hz,
      Scheme.Hom.functionFieldAlgHom_apply]

omit [GeometricallyIntegral (Z.toScheme ↘ Spec (.of k))] in
/-- **The quotient of the twist by its involution is the quotient of `X` by `w`.** If the
functions pulled back along `q` are exactly those fixed by `w`, a dominant morphism from `X^δ`
factors through the induced morphism `X^δ ⟶ Z`, necessarily uniquely, exactly when it is invariant
under the involution of `X^δ`. -/
theorem existsUnique_quadraticTwistInvariantMap_comp_eq_iff {Y' : RegularProperCurveCat k}
    (g : quadraticTwist w hw δ ⟶ Y') :
    (∃! h : Z ⟶ Y', quadraticTwistInvariantMap hw δ q hq ≫ h = g) ↔
      quadraticTwistInvolution w hw δ ≫ g = g := by
  refine ⟨fun ⟨h, hh, _⟩ ↦ by
    rw [← hh, quadraticTwistInvolution_comp_quadraticTwistInvariantMap_assoc], fun hg ↦ ?_⟩
  let i := (quadraticTwistInvariantMap hw δ q hq).hom.functionFieldAlgHom k
  have hgi (b : Y'.toScheme.functionField) : g.hom.functionFieldAlgHom k b ∈ i.range := by
    rw [mem_range_functionFieldAlgHom_quadraticTwistInvariantMap_iff hw δ q hq hrange,
      Scheme.Hom.functionFieldAlgHom_apply]
    simpa [Scheme.Hom.functionFieldMap_comp] using congr($(hg).hom.functionFieldMap b)
  have hfac : quadraticTwistInvariantMap hw δ q hq ≫
      homOfAlgHom ((g.hom.functionFieldAlgHom k).codRestrictOfInjective i i.injective hgi) = g :=
    functionFieldAlgHom_injective <| by
      simp only [comp_hom, Scheme.Hom.functionFieldAlgHom_comp, functionFieldAlgHom_homOfAlgHom]
      exact AlgHom.codRestrictOfInjective_comp _ i i.injective hgi
  exact ⟨_, hfac, fun h hh ↦
    (cancel_epi (quadraticTwistInvariantMap hw δ q hq)).1 (hh.trans hfac.symm)⟩

end Quotient

end Invariant

end TauCeti.AlgebraicGeometry.RegularProperCurveCat
