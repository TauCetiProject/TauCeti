/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Representable
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Universal
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm
import TauCeti.RingTheory.Flat.IsBaseChange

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

* `TauCeti.MuMarkedWeierstrassCurve.eval`: evaluation of forms at a marked curve.
* `TauCeti.MuMarkedWeierstrassCurve.IsUniversal.mem_range_eval_iff`: forms as functions on the
  universal marked curve.
* `TauCeti.weakArithmeticForms.extendScalars`: extension of scalars, as a semilinear map.
* `TauCeti.weakArithmeticForms.baseChangeEquiv`: the isomorphism `K' ⊗ M(N, K) ≃ M(N, K')`.
* `TauCeti.weakArithmeticForms.extendScalars_injective`: `M(N, K) → M(N, K')` is injective if
  `K → K'` is.
* `TauCeti.weakArithmeticForms.span_range_extendScalars`: the forms which come from `K` span
  `M(N, K')` if `K'` is flat over `K`.
* `TauCeti.weakArithmeticForms.mem_range_extendScalars_iff`: descent of coefficients.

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

namespace MuMarkedWeierstrassCurve

section Eval

variable {A : Type u} [CommRing A] [Algebra K A]

variable (K k) in
/-- **Evaluation at a marked curve** `X` over a `K`-algebra `A`, on the weak arithmetic modular
forms of weight `k` over `K`. -/
def eval (X : MuMarkedWeierstrassCurve A N) : weakArithmeticForms K N k →ₗ[K] A where
  toFun f := f.val (.of K A) X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The defining equation of evaluation at a marked curve. -/
theorem eval_apply (X : MuMarkedWeierstrassCurve A N) (f : weakArithmeticForms K N k) :
    X.eval K k f = f.val (.of K A) X :=
  (rfl)

/-- The value of a weak arithmetic modular form commutes with base change. -/
@[simp]
theorem eval_map {B : Type u} [CommRing B] [Algebra K B] (X : MuMarkedWeierstrassCurve A N)
    (φ : A →ₐ[K] B) (f : weakArithmeticForms K N k) :
    (X.map (φ : A →+* B)).eval K k f = φ (X.eval K k f) :=
  (mem_weakArithmeticForms.mp f.property).apply_map (A := .of K A) (B := .of K B) φ X

end Eval

namespace IsUniversal

variable {R : Type u} [CommRing R] [Algebra K R] {U : MuMarkedWeierstrassCurve R N}
  (hU : U.IsUniversal K)

/-- A weak arithmetic modular form is determined by its value at the universal marked curve. -/
theorem apply_eq_lift {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    f A X = hU.lift X (f (.of K R) U) := by
  conv_lhs => rw [← hU.map_lift X]
  exact hf.apply_map (A := .of K R) (hU.lift X) U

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
  have hρ : (ρ : ChangeRing R →+* A) = ChangeRing.lift ((hU.lift X : R →+* A), C) := rfl
  rw [AlgHom.comp_toRingHom, ← map_map, map_coaction, map_variableChange, map_map, hρ,
    ChangeRing.map_lift, ChangeRing.lift_comp_algebraMap, map_lift]

/-- An element `r` of the ring of the universal marked curve which the coaction multiplies by `u⁻ᵏ`
gives a weak arithmetic modular form of weight `k`, whose value at `X` is the image of `r` under the
homomorphism classifying `X`. -/
theorem isWeakArithmeticForm {r : R}
    (hr : hU.coaction r = ↑((ChangeRing.universalChange R).u ^ (-k)) * algebraMap R _ r) :
    IsWeakArithmeticForm k fun (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) ↦
      hU.lift X r where
  hasWeight A := hasWeight_iff.mpr fun C X ↦ by
    have hu : Units.map (ChangeRing.lift ((hU.lift X : R →+* A), C) : ChangeRing R →* A)
        (ChangeRing.universalChange R).u = C.u :=
      congrArg VariableChange.u (ChangeRing.map_lift ((hU.lift X : R →+* A), C))
    rw [← hU.lift_coaction X C r, hr, map_mul, ChangeRing.lift_algebraMap, ← hu, ← map_zpow,
      Units.coe_map, MonoidHom.coe_ofClass]
    simp only [RingHom.coe_coe]
  apply_map φ X := by rw [lift_map_algHom, AlgHom.comp_apply]

include hU in
/-- Weak arithmetic modular forms which agree at the universal marked curve are equal. -/
theorem eval_injective : Function.Injective (U.eval K k) := fun f g h ↦
  Subtype.ext <| funext₂ fun A X ↦ by
    rw [hU.apply_eq_lift (mem_weakArithmeticForms.mp f.property),
      hU.apply_eq_lift (mem_weakArithmeticForms.mp g.property)]
    exact congrArg _ h

/-- **Weak arithmetic modular forms are the functions of weight `k` on the universal marked curve**:
the values of the forms of weight `k` at the universal marked curve are the elements which the
coaction multiplies by `u⁻ᵏ`. -/
theorem mem_range_eval_iff {r : R} : r ∈ LinearMap.range (U.eval K k) ↔
    hU.coaction r = ↑((ChangeRing.universalChange R).u ^ (-k)) * algebraMap R _ r := by
  refine ⟨?_, fun hr ↦ ⟨⟨_, mem_weakArithmeticForms.mpr (hU.isWeakArithmeticForm hr)⟩,
    by simp [eval_apply]⟩⟩
  rintro ⟨f, rfl⟩
  have h := ((mem_weakArithmeticForms.mp f.property).hasWeight (.of K (ChangeRing R))).apply_smul
    (ChangeRing.universalChange R) (U.map (algebraMap R (ChangeRing R)))
  rw [← hU.map_coaction] at h
  exact (eval_map U hU.coaction f).symm.trans (h.trans
    (congrArg _ (eval_map U (IsScalarTower.toAlgHom K R (ChangeRing R)) f)))

end IsUniversal

end MuMarkedWeierstrassCurve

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
theorem extendScalarsRule_apply (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A)
    (A : CommAlgCat.{u} K') (X : MuMarkedWeierstrassCurve A N) :
    extendScalarsRule K' f A X = f (CommAlgCat.restrictScalarsObj (algebraMap K K') A) X :=
  (rfl)

end weakArithmeticForms

open weakArithmeticForms

namespace IsWeakArithmeticForm

variable {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
  (hf : IsWeakArithmeticForm k f)

include hf

/-- Extension of scalars preserves weak arithmetic modular forms and their weight. -/
theorem extendScalars : IsWeakArithmeticForm k (extendScalarsRule K' f) where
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
  have h := hf.apply_map φ.hom X
  rw [show (φ.hom : A →+* A) = RingHom.id A from RingHom.ext hφ, X.map_id] at h
  exact (h.trans (hφ _)).symm

end IsWeakArithmeticForm

namespace weakArithmeticForms

/-- **Extension of scalars** of weak arithmetic modular forms along `K → K'`, as a semilinear
map. -/
noncomputable def extendScalars (k : ℤ) :
    weakArithmeticForms K N k →ₛₗ[algebraMap K K'] weakArithmeticForms K' N k where
  toFun f := ⟨extendScalarsRule K' f.val,
    mem_weakArithmeticForms.mpr ((mem_weakArithmeticForms.mp f.property).extendScalars K')⟩
  map_add' _ _ := rfl
  map_smul' a f := Subtype.ext <| funext₂ fun A X ↦ by
    simp only [extendScalarsRule_apply, Algebra.smul_def, SetLike.val_smul, Pi.smul_apply]
    -- `K` acts on the restriction of scalars of `A` through `K'` by definition
    rfl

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
    X.eval K' k (extendScalars K' k f) = X.eval K k f :=
  (mem_weakArithmeticForms.mp f.property).extendScalarsRule_of X

/-- Extension of scalars along the identity of `K` is the identity. -/
@[simp]
theorem extendScalars_self (f : weakArithmeticForms K N k) : extendScalars K k f = f :=
  Subtype.ext <| funext₂ fun A X ↦
    (mem_weakArithmeticForms.mp f.property).extendScalarsRule_of (K' := K) (A := A) X

/-- Extension of scalars is transitive in towers `K → K' → K''`. -/
@[simp]
theorem extendScalars_extendScalars (K'' : Type u) [CommRing K''] [Algebra K K''] [Algebra K' K'']
    [IsScalarTower K K' K''] (f : weakArithmeticForms K N k) :
    extendScalars K'' k (extendScalars K' k f) = extendScalars K'' k f :=
  Subtype.ext <| funext₂ fun A X ↦ by
    let : Algebra K' A := .compHom A (algebraMap K' K'')
    let : Algebra K A := .compHom A (algebraMap K K'')
    have : IsScalarTower K' K'' A := .of_algebraMap_eq' rfl
    have : IsScalarTower K K'' A := .of_algebraMap_eq' rfl
    have : IsScalarTower K K' A := .of_algebraMap_eq fun x ↦
      congrArg (algebraMap K'' A) (IsScalarTower.algebraMap_apply K K' K'' x)
    exact (eval_extendScalars (K' := K'') X (extendScalars K' k f)).trans
      ((eval_extendScalars X f).trans (eval_extendScalars (K' := K'') X f).symm)

/-- Extension of scalars of weak arithmetic modular forms along an injective map `K → K'` is
injective. -/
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

/-- The coaction commutes with extension of scalars. -/
theorem coaction_baseChange (r : R) :
    (hU.baseChange K').coaction (1 ⊗ₜ r) =
      ChangeRing.mapAlgHom (Algebra.TensorProduct.includeRight : R →ₐ[K] K' ⊗[K] R)
        (hU.coaction r) := by
  let i : R →ₐ[K] K' ⊗[K] R := Algebra.TensorProduct.includeRight
  refine DFunLike.congr_fun (hU.algHom_ext
    (φ := ((hU.baseChange K').coaction.restrictScalars K).comp i)
    (ψ := (ChangeRing.mapAlgHom i).comp hU.coaction) ?_) r
  have h := (hU.baseChange K').map_coaction
  rw [map_map] at h
  refine h.trans ?_
  rw [AlgHom.comp_toRingHom, ← map_map, map_coaction, map_variableChange, map_map, map_map,
    ChangeRing.coe_mapAlgHom, ChangeRing.universalChange_map_map, ChangeRing.map_comp_algebraMap]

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
  let j := ChangeRing.map ((Algebra.TensorProduct.includeRight : R →ₐ[K] K' ⊗[K] R) :
    R →+* K' ⊗[K] R)
  have hu : Units.map (j : ChangeRing R →* ChangeRing (K' ⊗[K] R))
      (ChangeRing.universalChange R).u =
        (ChangeRing.universalChange (K' ⊗[K] R)).u :=
    congrArg VariableChange.u (ChangeRing.universalChange_map_map _)
  rw [weightDefect_apply, weightDefect_apply, hU.coaction_baseChange K', map_sub, map_mul, ← hu,
    ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass, ChangeRing.mapAlgHom_apply,
    ChangeRing.mapAlgHom_apply, ChangeRing.mapAlgHom_apply, ChangeRing.map_algebraMap]
  -- `includeRight r` is `1 ⊗ₜ r` by definition
  rfl

/-- Extension of scalars of weak arithmetic modular forms is a base change map, for any compatible
structure of a `K`-module on the forms over `K'`. -/
private theorem isBaseChange_extendScalars [Module.Flat K K']
    [Module K (weakArithmeticForms K' N k)] [IsScalarTower K K' (weakArithmeticForms K' N k)]
    (h : weakArithmeticForms K N k →ₗ[K] weakArithmeticForms K' N k)
    (hh : ∀ f, h f = extendScalars K' k f) (hU : U.IsUniversal K) : IsBaseChange K' h := by
  let i : R →ₐ[K] K' ⊗[K] R := Algebra.TensorProduct.includeRight
  have hi : IsBaseChange K' i.toLinearMap := TensorProduct.isBaseChange K R K'
  refine IsBaseChange.of_left_exact_of_injective K' (h₂ := i.toLinearMap)
    (h₃ := (ChangeRing.mapAlgHom i).toLinearMap) (f := U.eval K k) (g := hU.weightDefect k)
    (f' := (U.map (i : R →+* K' ⊗[K] R)).eval K' k) (g' := (hU.baseChange K').weightDefect k)
    (LinearMap.ext fun f ↦ ?_) (LinearMap.ext fun r ↦ (hU.weightDefect_baseChange K' r).symm) hi
    (ChangeRing.isBaseChange_mapAlgHom hi).liftBaseChange_injective hU.exact_eval_weightDefect
    hU.eval_injective (hU.baseChange K').exact_eval_weightDefect (hU.baseChange K').eval_injective
  refine Eq.trans ?_ ((congrArg _ (hh f)).trans (eval_extendScalars _ f)).symm
  exact (eval_map U i f).symm

end MuMarkedWeierstrassCurve.IsUniversal

namespace weakArithmeticForms

/-- **Weak arithmetic modular forms commute with flat extension of scalars.** Let `N` be invertible
in `K` and let `K'` be a flat `K`-algebra, for example an extension of a field `K`. Then
`K' ⊗ M(N, K) ≃ M(N, K')` for the modules `M` of weak arithmetic modular forms of weight `k`, by
`a ⊗ f ↦ a • f` (`baseChangeEquiv_tmul`). -/
noncomputable def baseChangeEquiv [Module.Flat K K'] (hN : IsUnit (N : K)) (k : ℤ) :
    K' ⊗[K] weakArithmeticForms K N k ≃ₗ[K'] weakArithmeticForms K' N k :=
  let : Module K (weakArithmeticForms K' N k) := .compHom _ (algebraMap K K')
  have : IsScalarTower K K' (weakArithmeticForms K' N k) := .of_algebraMap_smul fun _ _ ↦ rfl
  let h : weakArithmeticForms K N k →ₗ[K] weakArithmeticForms K' N k :=
    { extendScalars K' k with map_smul' := (extendScalars K' k).map_smulₛₗ }
  have hh : IsBaseChange K' h := by
    obtain ⟨R, _, _, U, hU⟩ := MuMarkedWeierstrassCurve.exists_isUniversal K N hN
    exact MuMarkedWeierstrassCurve.IsUniversal.isBaseChange_extendScalars K' h (fun _ ↦ rfl) hU
  hh.equiv

section BaseChange

variable [Module.Flat K K'] (hN : IsUnit (N : K))

@[simp]
theorem baseChangeEquiv_tmul (a : K') (f : weakArithmeticForms K N k) :
    baseChangeEquiv K' hN k (a ⊗ₜ f) = a • extendScalars K' k f := by
  let : Module K (weakArithmeticForms K' N k) := .compHom _ (algebraMap K K')
  have : IsScalarTower K K' (weakArithmeticForms K' N k) := .of_algebraMap_smul fun _ _ ↦ rfl
  exact IsBaseChange.equiv_tmul _ a f

include hN in
/-- The weak arithmetic modular forms over `K'` are spanned by those which come from `K`. -/
theorem span_range_extendScalars :
    Submodule.span K' (Set.range (extendScalars (K := K) (N := N) K' k)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun g ↦ ?_
  obtain ⟨t, rfl⟩ := (baseChangeEquiv K' hN k).surjective g
  induction t with
  | tmul a f =>
    rw [baseChangeEquiv_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  | add x y hx hy => simpa using add_mem hx hy

end BaseChange

section FaithfullyFlat

variable [Module.FaithfullyFlat K K'] (hN : IsUnit (N : K))

include hN in
/-- **Descent of coefficients.** Let `K → K'` be faithfully flat, let `X` be a marked curve over a
`K`-algebra `A` at which a weak arithmetic modular form over `K` of weight `k` is determined by its
value, and let `φ : A → B` be a homomorphism into a `K'`-algebra such that `K' ⊗ A → B` is
injective. Then a form over `K'` comes from `K` if and only if its value at the base change of `X`
to `B` lies in the image of `A`.

This is Katz's argument that the coefficients of the `q`-expansion of a modular form detect where it
is defined; there `X` is a Tate curve. -/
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
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, (hf f).symm⟩
  · rintro ⟨a, ha⟩
    obtain ⟨t, rfl⟩ := (baseChangeEquiv K' hN k).surjective g
    -- the value of `t` at `X`, in `K' ⊗ A`, is `1 ⊗ a`
    have ht (t : K' ⊗[K] weakArithmeticForms K N k) :
        φ.toLinearMap.liftBaseChange K' ((X.eval K k).baseChange K' t) =
          (X.map (φ : A →+* B)).eval K' k (baseChangeEquiv K' hN k t) := by
      induction t with
      | tmul b f => simp only [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
          baseChangeEquiv_tmul, map_smul, hf, AlgHom.toLinearMap_apply]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hta : (X.eval K k).baseChange K' t = 1 ⊗ₜ a := hφ <| by
      rw [ht, ← ha, LinearMap.liftBaseChange_tmul, one_smul, AlgHom.toLinearMap_apply]
    -- hence `a` vanishes in the cokernel of the evaluation at `X`
    obtain ⟨f, rfl⟩ : a ∈ LinearMap.range (X.eval K k) := by
      refine (Submodule.Quotient.mk_eq_zero _).mp
        (Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := K') _ ?_)
      have h := congrArg ((LinearMap.range (X.eval K k)).mkQ.baseChange K') hta
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.range_mkQ_comp,
        LinearMap.baseChange_zero, LinearMap.zero_apply, LinearMap.baseChange_tmul] at h
      simpa using h.symm
    have hf' : t = 1 ⊗ₜ f := Module.Flat.lTensor_preserves_injective_linearMap (M := K') _ hX hta
    exact ⟨f, by rw [hf', baseChangeEquiv_tmul, one_smul]⟩

end FaithfullyFlat

end weakArithmeticForms

end ExtendScalars

end TauCeti
