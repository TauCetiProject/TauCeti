/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Representable
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Diamond
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Universal.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm
import Mathlib.RingTheory.Flat.IsBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Weak arithmetic modular forms and extension of scalars

Let `K` be a commutative ring in which `N ≥ 1` is invertible, and let `K'` be a flat `K`-algebra,
for example an extension of a field of characteristic zero. A weak arithmetic modular form of weight
`k` on `Γ₁(N)` over `K` is a rule on marked Weierstrass curves over all `K`-algebras. Such a rule
restricts to the marked curves over `K'`-algebras, which gives a form over `K'`
(`TauCeti.weakArithmeticForms.extendScalars`). This file proves that the resulting map
`K' ⊗ M(N, K) → M(N, K')` is an isomorphism (`TauCeti.weakArithmeticForms.baseChangeEquiv`).

The proof describes forms by the universal marked curve `U` over a `K`-algebra `R`. A form is
determined by its value at `U`. An element of `R` is the value of a form of weight `k` if and only
if the coaction `R → R[u, u⁻¹, r, s, t]` sends it to `u⁻ᵏ` times itself, where the coaction
classifies the transform of `U` by the universal change of variables
(`TauCeti.MuMarkedWeierstrassCurve.IsUniversal.mem_range_eval_iff`). So the module of forms is the
kernel of a linear map between two modules which commute with extension of scalars, and kernels
commute with flat extension of scalars.

If `K → K'` is faithfully flat, the forms over `K'` which come from `K` are recognized by their
value at one marked curve, provided that this value determines a form
(`TauCeti.weakArithmeticForms.mem_range_extendScalars_iff`).

No condition is imposed at the cusps, and the modules of forms are in general not finitely
generated.

## Main declarations

The last four assume that `N` is invertible in `K`.

* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.mem_range_eval_iff`: forms as functions on the
  universal marked curve.
* `TauCeti.weakArithmeticForms.extendScalars`: extension of scalars, as a semilinear map.
* `TauCeti.weakArithmeticForms.extendScalars_weakArithmeticDiamond`: extension of scalars commutes
  with the diamond operators.
* `TauCeti.weakArithmeticForms.baseChangeEquiv`: the isomorphism `K' ⊗ M(N, K) ≃ M(N, K')`, if `K'`
  is flat over `K`. It commutes with the diamond operators
  (`TauCeti.weakArithmeticForms.baseChangeEquiv_weakArithmeticDiamond`).
* `TauCeti.weakArithmeticForms.extendScalars_injective`: `M(N, K) → M(N, K')` is injective if
  `K → K'` is.
* `TauCeti.weakArithmeticForms.span_range_extendScalars_eq_top`: the forms which come from `K` span
  `M(N, K')` if `K'` is flat over `K`.
* `TauCeti.weakArithmeticForms.mem_range_extendScalars_iff`: descent of coefficients, if
  `K'` is faithfully flat over `K`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §§1.2, 1.6 and 1.7.
-/

public section

open TauCeti.WeierstrassCurve TauCeti.WeierstrassChange WeierstrassCurve
open scoped TensorProduct

universe u

namespace TauCeti

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Forms as functions on the universal marked curve -/

namespace MuMarkedWeierstrassCurve.IsUniversal

variable {R : Type u} [CommRing R] [Algebra K R] {U : MuMarkedWeierstrassCurve R N}
  (hU : U.IsUniversal K)

/-- A weak arithmetic modular form is determined by its value at the universal marked curve. -/
theorem apply_eq_lift {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    f A X = hU.lift X (f (.of K R) U) := by
  conv_lhs => rw [← hU.map_lift X]
  exact hf.apply_map (A := .of K R) (hU.lift X) U

/-- An element `r` of the ring of the universal marked curve which the coaction multiplies by `u⁻ᵏ`
gives a weak arithmetic modular form of weight `k`, whose value at `X` is the image of `r` under the
homomorphism classifying `X`. -/
theorem isWeakArithmeticForm {r : R}
    (hr : hU.coaction r = ↑((ChangeRing.universalChange R).u ^ (-k)) * algebraMap R _ r) :
    IsWeakArithmeticForm k fun (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) ↦
      hU.lift X r where
  hasWeight A := hasWeight_iff.mpr fun C X ↦ by
    rw [← hU.lift_coaction X C r, hr, map_mul, ChangeRing.lift_algebraMap,
      ChangeRing.lift_universalChange_u_zpow, RingHom.coe_coe]
  apply_map φ X := by rw [lift_map_algHom, AlgHom.comp_apply]

include hU in
/-- Weak arithmetic modular forms which agree at the universal marked curve are equal. -/
theorem eval_injective : Function.Injective (U.eval K k) := fun f g h ↦
  Subtype.ext <| funext₂ fun A X ↦ by
    rw [hU.apply_eq_lift (mem_weakArithmeticForms.mp f.property),
      hU.apply_eq_lift (mem_weakArithmeticForms.mp g.property), ← eval_apply, ← eval_apply, h]

/-- **Weak arithmetic modular forms are the functions of weight `k` on the universal marked curve**:
the values of the forms of weight `k` at the universal marked curve are the elements which the
coaction multiplies by `u⁻ᵏ`. -/
theorem mem_range_eval_iff {r : R} : r ∈ LinearMap.range (U.eval K k) ↔
    hU.coaction r = ↑((ChangeRing.universalChange R).u ^ (-k)) * algebraMap R _ r := by
  refine ⟨?_, fun hr ↦ ⟨⟨_, mem_weakArithmeticForms.mpr (hU.isWeakArithmeticForm hr)⟩,
    by simp [eval_apply]⟩⟩
  rintro ⟨f, rfl⟩
  rw [← eval_map, hU.map_coaction, eval_smul, ← IsScalarTower.coe_toAlgHom K R (ChangeRing R),
    eval_map, RingHom.coe_coe]

end MuMarkedWeierstrassCurve.IsUniversal

/-! ### Extension of scalars -/

section ExtendScalars

variable (K' : Type u) [CommRing K'] [Algebra K K']

namespace weakArithmeticForms

/-- **Extension of scalars on rules**: a rule on marked curves over `K`-algebras is restricted to
the marked curves over `K'`-algebras. -/
noncomputable def extendScalarsRule :
    (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) →+*
      ∀ A : CommAlgCat.{u} K', MuMarkedWeierstrassCurve A N → A where
  toFun f A X := f (CommAlgCat.restrictScalarsObj (algebraMap K K') A) X
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {K'} in
/-- The defining equation of extension of scalars. -/
@[simp]
theorem extendScalarsRule_apply (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A)
    (A : CommAlgCat.{u} K') (X : MuMarkedWeierstrassCurve A N) :
    extendScalarsRule K' f A X = f (CommAlgCat.restrictScalarsObj (algebraMap K K') A) X :=
  (rfl)

/-- Extension of scalars on rules is semilinear. -/
@[simp]
theorem extendScalarsRule_smul (a : K)
    (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) :
    extendScalarsRule K' (a • f) = algebraMap K K' a • extendScalarsRule K' f :=
  funext₂ fun A X ↦ by
    simp only [extendScalarsRule_apply, Algebra.smul_def, Pi.smul_apply]
    -- `K` acts on the restriction of scalars of `A` through `K'` by definition
    rfl

end weakArithmeticForms

open weakArithmeticForms

namespace IsWeakArithmeticForm

variable {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
  (hf : IsWeakArithmeticForm k f)

include hf

/-- Extension of scalars preserves weak arithmetic modular forms and their weight. -/
theorem extendScalars : IsWeakArithmeticForm k (extendScalarsRule K' f) where
  -- by definition, `extendScalarsRule K' f` is `f` on restrictions of scalars, and these change
  -- neither the ring `A` nor the function underlying `φ`
  hasWeight A := hf.hasWeight (CommAlgCat.restrictScalarsObj (algebraMap K K') A)
  apply_map φ X := hf.apply_map
    (CommAlgCat.restrictScalarsMap (algebraMap K K') (CommAlgCat.ofHom φ)).hom X

variable {K'} in
/-- The value of the extension of scalars of `f` at a marked curve over a `K'`-algebra `A` is the
value of `f`, for any structure of a `K`-algebra on `A` which is compatible with that over `K'`. -/
theorem extendScalarsRule_of {A : Type u} [CommRing A] [Algebra K A] [Algebra K' A]
    [IsScalarTower K K' A] (X : MuMarkedWeierstrassCurve A N) :
    extendScalarsRule K' f (.of K' A) X = f (.of K A) X := by
  -- the identity of `A`, between its two structures of a `K`-algebra
  let φ := CommAlgCat.restrictScalarsHomMk (A := .of K' A) (D := .of K A) (algebraMap K K')
    (RingHom.id A) (IsScalarTower.algebraMap_eq K K' A).symm
  have hφ (a : A) : φ.hom a = a :=
    CommAlgCat.restrictScalarsHomMk_hom_apply (A := .of K' A) (D := .of K A) (algebraMap K K')
      (RingHom.id A) (IsScalarTower.algebraMap_eq K K' A).symm a
  rw [extendScalarsRule_apply]
  have h := hf.apply_map φ.hom X
  rw [show (φ.hom : A →+* A) = RingHom.id A from RingHom.ext hφ, X.map_id] at h
  exact (h.trans (hφ _)).symm

/-- Extension of scalars of a weak arithmetic modular form along the identity of `K` is the
identity. -/
theorem extendScalarsRule_self : extendScalarsRule K f = f :=
  funext₂ fun A X ↦ hf.extendScalarsRule_of (K' := K) (A := A) X

/-- Extension of scalars of a weak arithmetic modular form is transitive in towers
`K → K' → K''`. -/
theorem extendScalarsRule_extendScalarsRule (K'' : Type u) [CommRing K''] [Algebra K K'']
    [Algebra K' K''] [IsScalarTower K K' K''] :
    extendScalarsRule K'' (extendScalarsRule K' f) = extendScalarsRule K'' f :=
  funext₂ fun A X ↦ by
    let : Algebra K' A := .compHom A (algebraMap K' K'')
    let : Algebra K A := .compHom A (algebraMap K K'')
    -- the algebra structures of `A` over `K` and `K'` factor through `K''` by definition
    have : IsScalarTower K' K'' A := .of_algebraMap_eq' rfl
    have : IsScalarTower K K'' A := .of_algebraMap_eq' rfl
    have : IsScalarTower K K' A := .of_algebraMap_eq fun x ↦
      congrArg (algebraMap K'' A) (IsScalarTower.algebraMap_apply K K' K'' x)
    exact ((hf.extendScalars K').extendScalarsRule_of (K' := K'') (A := A) X).trans
      ((hf.extendScalarsRule_of (K' := K') (A := A) X).trans
        (hf.extendScalarsRule_of (K' := K'') (A := A) X).symm)

end IsWeakArithmeticForm

namespace weakArithmeticForms

/-- **Extension of scalars** of weak arithmetic modular forms along `K → K'`, as a semilinear
map. -/
noncomputable def extendScalars (k : ℤ) :
    weakArithmeticForms K N k →ₛₗ[algebraMap K K'] weakArithmeticForms K' N k where
  toFun f := ⟨extendScalarsRule K' f.val,
    mem_weakArithmeticForms.mpr ((mem_weakArithmeticForms.mp f.property).extendScalars K')⟩
  map_add' _ _ := rfl
  map_smul' a f := Subtype.ext (extendScalarsRule_smul K' a f.val)

@[simp]
theorem coe_extendScalars (f : weakArithmeticForms K N k) :
    (extendScalars K' k f : ∀ A : CommAlgCat.{u} K', MuMarkedWeierstrassCurve A N → A) =
      extendScalarsRule K' f.val :=
  (rfl)

variable {K'} in
/-- The value of the extension of scalars of `f` at a marked curve over a `K'`-algebra `A` is the
value of `f`. -/
@[simp]
theorem eval_extendScalars {A : Type u} [CommRing A] [Algebra K A] [Algebra K' A]
    [IsScalarTower K K' A] (X : MuMarkedWeierstrassCurve A N) (f : weakArithmeticForms K N k) :
    X.eval K' k (extendScalars K' k f) = X.eval K k f := by
  rw [MuMarkedWeierstrassCurve.eval_apply, MuMarkedWeierstrassCurve.eval_apply, coe_extendScalars]
  exact (mem_weakArithmeticForms.mp f.property).extendScalarsRule_of X

/-- Extension of scalars along the identity of `K` is the identity. -/
@[simp]
theorem extendScalars_self (f : weakArithmeticForms K N k) : extendScalars K k f = f :=
  Subtype.ext <| by
    rw [coe_extendScalars, (mem_weakArithmeticForms.mp f.property).extendScalarsRule_self]

/-- Extension of scalars is transitive in towers `K → K' → K''`. -/
@[simp]
theorem extendScalars_extendScalars (K'' : Type u) [CommRing K''] [Algebra K K''] [Algebra K' K'']
    [IsScalarTower K K' K''] (f : weakArithmeticForms K N k) :
    extendScalars K'' k (extendScalars K' k f) = extendScalars K'' k f :=
  Subtype.ext <| by
    rw [coe_extendScalars, coe_extendScalars, coe_extendScalars,
      (mem_weakArithmeticForms.mp f.property).extendScalarsRule_extendScalarsRule K' K'']

/-- Extension of scalars commutes with the diamond operators. -/
@[simp]
theorem extendScalars_weakArithmeticDiamond (d : (ZMod N)ˣ) (f : weakArithmeticForms K N k) :
    extendScalars K' k (weakArithmeticDiamond K N k d f) =
      weakArithmeticDiamond K' N k d (extendScalars K' k f) := by
  ext A X
  simp

/-- If `N` is invertible in `K`, extension of scalars of weak arithmetic modular forms along an
injective map `K → K'` is injective. -/
theorem extendScalars_injective [FaithfulSMul K K'] (hN : IsUnit (N : K)) :
    Function.Injective (extendScalars (K := K) (N := N) K' k) := fun f g h ↦ by
  obtain ⟨R, _, _, U, hU⟩ := MuMarkedWeierstrassCurve.exists_isUniversal K N hN
  have := hU.flat hN
  let i : R →ₐ[K] K' ⊗[K] R := Algebra.TensorProduct.includeRight
  refine hU.eval_injective (Algebra.TensorProduct.includeRight_injective
    (FaithfulSMul.algebraMap_injective K K') (?_ : i _ = i _))
  rw [← MuMarkedWeierstrassCurve.eval_map, ← MuMarkedWeierstrassCurve.eval_map,
    ← eval_extendScalars (K' := K'), h, eval_extendScalars]

end weakArithmeticForms

/-! ### Flat base change -/

namespace MuMarkedWeierstrassCurve.IsUniversal

variable {R : Type u} [CommRing R] [Algebra K R] {U : MuMarkedWeierstrassCurve R N}
  (hU : U.IsUniversal K)

variable (k) in
/-- The linear map whose kernel is the space of functions of weight `k` on the universal marked
curve. -/
private noncomputable def weightDefect : R →ₗ[K] ChangeRing R :=
  hU.coaction.toLinearMap -
    LinearMap.mulLeft K (↑((ChangeRing.universalChange R).u ^ (-k)) : ChangeRing R) ∘ₗ
      (IsScalarTower.toAlgHom K R (ChangeRing R)).toLinearMap

private theorem weightDefect_apply (r : R) : hU.weightDefect k r =
    hU.coaction r - ↑((ChangeRing.universalChange R).u ^ (-k)) * algebraMap R _ r :=
  rfl

private theorem exact_eval_weightDefect : Function.Exact (U.eval K k) (hU.weightDefect k) :=
  fun r ↦ by rw [weightDefect_apply, sub_eq_zero, ← hU.mem_range_eval_iff, LinearMap.mem_range,
    Set.mem_range]

private theorem weightDefect_baseChange (r : R) :
    (hU.baseChange K').weightDefect k (1 ⊗ₜ r) =
      ChangeRing.mapAlgHom (Algebra.TensorProduct.includeRight : R →ₐ[K] K' ⊗[K] R)
        (hU.weightDefect k r) := by
  simp only [weightDefect_apply, hU.coaction_baseChange K', map_sub, map_mul,
    ChangeRing.mapAlgHom_apply, ChangeRing.map_universalChange_u_zpow, ChangeRing.map_algebraMap,
    RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]

end MuMarkedWeierstrassCurve.IsUniversal

namespace weakArithmeticForms

section BaseChange

/-- The structure of a `K`-module on the forms over `K'` given by `K → K'`. It is used only to state
that extension of scalars is a base change map. -/
private noncomputable abbrev moduleOfAlgebra : Module K (weakArithmeticForms K' N k) :=
  .compHom _ (algebraMap K K')

-- the low priority keeps the structure of a `K`-module on the forms over `K` itself
attribute [local instance 10] moduleOfAlgebra

private theorem isScalarTower_of_algebra : IsScalarTower K K' (weakArithmeticForms K' N k) :=
  -- `K` acts through `K'` by definition of `Module.compHom`
  .of_algebraMap_smul fun _ _ ↦ rfl

attribute [local instance] isScalarTower_of_algebra

/-- Extension of scalars as a `K`-linear map. -/
private noncomputable def extendScalarsLinearMap (k : ℤ) :
    weakArithmeticForms K N k →ₗ[K] weakArithmeticForms K' N k :=
  { extendScalars K' k with map_smul' := (extendScalars K' k).map_smulₛₗ }

private theorem coe_extendScalarsLinearMap :
    ⇑(extendScalarsLinearMap (K := K) (N := N) K' k) = extendScalars K' k :=
  rfl

variable [Module.Flat K K'] (hN : IsUnit (N : K))

include hN in
/-- Extension of scalars of weak arithmetic modular forms is a base change map. -/
private theorem isBaseChange_extendScalarsLinearMap :
    IsBaseChange K' (extendScalarsLinearMap (K := K) (N := N) K' k) := by
  obtain ⟨R, _, _, U, hU⟩ := MuMarkedWeierstrassCurve.exists_isUniversal K N hN
  let i : R →ₐ[K] K' ⊗[K] R := Algebra.TensorProduct.includeRight
  -- `i` is `r ↦ 1 ⊗ₜ r` by definition
  have hi : IsBaseChange K' i.toLinearMap := TensorProduct.isBaseChange K R K'
  refine IsBaseChange.of_left_exact K' _ (h₂ := i.toLinearMap)
    (h₃ := (ChangeRing.mapAlgHom i).toLinearMap) (f := U.eval K k) (g := hU.weightDefect k)
    (f' := (U.map (i : R →+* K' ⊗[K] R)).eval K' k) (g' := (hU.baseChange K').weightDefect k)
    (LinearMap.ext fun f ↦ ?_) (LinearMap.ext fun r ↦ (hU.weightDefect_baseChange K' r).symm) hi
    (ChangeRing.isBaseChange_mapAlgHom hi) hU.exact_eval_weightDefect hU.eval_injective
    (hU.baseChange K').exact_eval_weightDefect (hU.baseChange K').eval_injective
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    coe_extendScalarsLinearMap, eval_extendScalars, MuMarkedWeierstrassCurve.eval_map,
    AlgHom.toLinearMap_apply]

/-- **Weak arithmetic modular forms commute with flat extension of scalars.** Let `N` be invertible
in `K` and let `K'` be a flat `K`-algebra, for example an extension of a field `K`. Then
`K' ⊗ M(N, K) ≃ M(N, K')` for the modules `M` of weak arithmetic modular forms of weight `k`, by
`a ⊗ f ↦ a • f` (`baseChangeEquiv_tmul`). -/
noncomputable def baseChangeEquiv (k : ℤ) :
    K' ⊗[K] weakArithmeticForms K N k ≃ₗ[K'] weakArithmeticForms K' N k :=
  (isBaseChange_extendScalarsLinearMap K' hN).equiv

@[simp]
theorem baseChangeEquiv_tmul (a : K') (f : weakArithmeticForms K N k) :
    baseChangeEquiv K' hN k (a ⊗ₜ f) = a • extendScalars K' k f := by
  rw [baseChangeEquiv, IsBaseChange.equiv_tmul, coe_extendScalarsLinearMap]

/-- The inverse of `baseChangeEquiv` sends the forms which come from `K` to `1 ⊗ f`. -/
@[simp]
theorem baseChangeEquiv_symm_extendScalars (f : weakArithmeticForms K N k) :
    (baseChangeEquiv K' hN k).symm (extendScalars K' k f) = 1 ⊗ₜ f := by
  rw [LinearEquiv.symm_apply_eq, baseChangeEquiv_tmul, one_smul]

/-- The isomorphism `K' ⊗ M(N, K) ≃ M(N, K')` commutes with the diamond operators. -/
theorem baseChangeEquiv_weakArithmeticDiamond (d : (ZMod N)ˣ)
    (t : K' ⊗[K] weakArithmeticForms K N k) :
    baseChangeEquiv K' hN k ((weakArithmeticDiamond K N k d).baseChange K' t) =
      weakArithmeticDiamond K' N k d (baseChangeEquiv K' hN k t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f => simp

include hN in
/-- If `N` is invertible in `K` and `K'` is flat over `K`, the weak arithmetic modular forms over
`K'` are spanned by those which come from `K`. -/
theorem span_range_extendScalars_eq_top :
    Submodule.span K' (Set.range (extendScalars (K := K) (N := N) K' k)) = ⊤ := by
  rw [← coe_extendScalarsLinearMap]
  exact (isBaseChange_extendScalarsLinearMap K' hN).span_range_eq_top

end BaseChange

section FaithfullyFlat

variable [Module.FaithfullyFlat K K'] (hN : IsUnit (N : K))

include hN in
/-- **Descent of coefficients.** Let `N` be invertible in `K` and let `K → K'` be faithfully flat.
Let `X` be a marked curve over a `K`-algebra `A` at which a weak arithmetic modular form over `K` of
weight `k` is determined by its value, and let `φ : A → B` be a homomorphism into a `K'`-algebra
such that `K' ⊗ A → B` is injective. Then a form over `K'` comes from `K` if and only if its value
at the base change of `X` to `B` lies in the image of `A`.

This is a faithfully flat analogue of the `q`-expansion principle (Katz, §1.6), in which `X` is a
Tate curve. That principle also covers extensions such as `ℤ[1/N] ⊂ ℂ`, which are not faithfully
flat and are not covered here. -/
theorem mem_range_extendScalars_iff {A B : Type u} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra K' B] [IsScalarTower K K' B] {X : MuMarkedWeierstrassCurve A N}
    (hX : Function.Injective (X.eval K k)) (φ : A →ₐ[K] B)
    (hφ : Function.Injective (φ.toLinearMap.liftBaseChange K'))
    (g : weakArithmeticForms K' N k) :
    g ∈ Set.range (extendScalars (K := K) K' k) ↔
      (X.map (φ : A →+* B)).eval K' k g ∈ Set.range φ := by
  have hf (f : weakArithmeticForms K N k) :
      (X.map (φ : A →+* B)).eval K' k (extendScalars K' k f) = φ (X.eval K k f) :=
    (eval_extendScalars _ f).trans (X.eval_map φ f)
  obtain ⟨t, rfl⟩ := (baseChangeEquiv K' hN k).surjective g
  have ht (t : K' ⊗[K] weakArithmeticForms K N k) :
      (φ.toLinearMap ∘ₗ X.eval K k).liftBaseChange K' t =
        (X.map (φ : A →+* B)).eval K' k (baseChangeEquiv K' hN k t) := by
    induction t with
    | tmul b f => simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
        baseChangeEquiv_tmul, map_smul, hf, AlgHom.toLinearMap_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := LinearMap.liftBaseChange_comp_mem_range_iff hX hφ (t := t)
  rw [ht] at h
  refine Iff.trans (exists_congr fun f ↦ ?_) h.symm
  rw [← baseChangeEquiv_symm_extendScalars K' hN, LinearEquiv.symm_apply_eq]

end FaithfullyFlat

end weakArithmeticForms

end ExtendScalars

end TauCeti
