/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi
public import TauCeti.FieldTheory.FunctionField.Place.Completion.ModuleTopology
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Semilocal.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Scalar extension of an integral closure to the completions at finitely many places

Let `F / k` be an algebraic function field, `R ⊆ F` a `k`-subalgebra with fraction field `F`,
and `F' / F` a finite extension with `R'` the integral closure of `R` in `F'`. For a finite set
`T` of places of `F`, write `K_T = ∏_{P ∈ T} F_P` for the product of the completions. This file
identifies the scalar extension of `R'` to `K_T` with the product of the completions of `F'` at
the places lying over `T`:

`K_T ⊗[R] R' ≃+* ∏_{P' ∣ T} F'_{P'}`,  `a ⊗ b ↦ (a_P · b)_{P'}`

(`TauCeti.piCompletionTensorEquiv`), and likewise for a finite family of extensions `F'ᵢ`, with
`R_Z = ∏ᵢ R'ᵢ` (`TauCeti.piCompletionTensorPiEquiv`). Up to the commutativity of the tensor
product, `K_T ⊗[R] R_Z` is the boundary algebra `R_Z ⊗_R K_T` of Moret-Bailly's approximation
argument.

The isomorphism is assembled from three identifications. Since `F'` is the localization of `R'`
at the nonzero elements of `R`, the extension `F' / F` is the base change of `R' / R`, so
`F_P ⊗[R] R' ≃ F_P ⊗[F] F'`; the tensor product commutes with the finite product `K_T`; and the
semilocal decomposition `F_P ⊗[F] F' ≃ ∏_{P' ∣ P} F'_{P'}`
(`TauCeti.Place.completionSemilocalEquiv`) splits each factor along the places above `P`.

The isomorphism for a family is semilinear over `K_T`: scaling by `c ∈ K_T` multiplies the
component at `P' ∣ P` by the image of `c_P` (`TauCeti.piCompletionTensorPiEquiv_smul`). Since
each `F'_{P'}` carries its module topology over `F_P`
(`TauCeti.Place.isModuleTopology_completion`), the inverse isomorphism is continuous for any
topology on `K_T ⊗[R] R_Z` making addition and scalar multiplication by `K_T` continuous, such as
its module topology over `K_T`, and so is the inverse isomorphism of unit groups.

The units of the boundary algebra over a holomorphy ring are described in
`TauCeti.FieldTheory.FunctionField.HolomorphyRing.CompletionTensor`.

## Main definitions

* `TauCeti.piCompletionTensorHom k' F' R T`: the ring homomorphism
  `K_T ⊗[R] R' →+* ∏_{P' ∣ T} F'_{P'}`, `a ⊗ b ↦ (a_P · b)_{P'}`.
* `TauCeti.piCompletionTensorEquiv`: the same map as a ring isomorphism, for finite `T`.
* `TauCeti.piCompletionTensorPiEquiv`: the ring isomorphism
  `K_T ⊗[R] ∏ᵢ R'ᵢ ≃+* ∏ᵢ ∏_{P' ∣ T} F'_{i, P'}` for a finite family of extensions.
* `TauCeti.piCompletionTensorPiUnitsEquiv`: the induced isomorphism of unit groups
  `(K_T ⊗[R] ∏ᵢ R'ᵢ)ˣ ≃* ∏ᵢ ∏_{P' ∣ T} F'_{i, P'}ˣ`.
* `TauCeti.piCompletionTensorPiEquivOfIsFunctionField` and
  `TauCeti.piCompletionTensorPiUnitsEquivOfIsFunctionField`: the same isomorphisms for an algebraic
  function field `F / k`, where the finiteness of the local integral closures is automatic.

## Main results

* `TauCeti.piCompletionTensorHom_bijective`: the map `K_T ⊗[R] R' → ∏_{P' ∣ T} F'_{P'}` is
  bijective for finite `T`, when the local integral closures are finite over the valuation rings at
  the places of `T`.
* `TauCeti.continuous_piCompletionTensorPiEquiv_symm` and
  `TauCeti.continuous_piCompletionTensorPiUnitsEquiv_symm`, with their function-field forms
  `TauCeti.continuous_piCompletionTensorPiEquivOfIsFunctionField_symm` and
  `TauCeti.continuous_piCompletionTensorPiUnitsEquivOfIsFunctionField_symm`: the inverse
  isomorphisms are continuous, for any topology on the boundary algebra `K_T ⊗[R] R_Z` making
  addition and scalar multiplication by `K_T` continuous.

## References

* L. Moret-Bailly, *Groupes de Picard et problèmes de Skolem II*, Ann. Sci. ÉNS 22 (1989),
  proof of Lemme 3.10.3.
* [J.-P. Serre, *Local Fields*][serre1968], Chapter II, §3, Theorem 1.
-/

public section

open scoped TensorProduct PlaceCompletionExtension nonZeroDivisors

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

section Extension

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k' F'] [Algebra k F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

section Hom

variable [Algebra.IsIntegral F F'] (k' F') (R : Subalgebra k F) (T : Set (Place k F))

/-- The ring homomorphism `(∏_{P ∈ T} F_P) ⊗[R] R' →+* ∏_{P' ∣ T} F'_{P'}`, where `R'` is the
integral closure of `R` in `F'`: the component at a place `P'` of `F'` lying over `P ∈ T` sends
`a ⊗ b` to the image of `a_P` under the completed extension `F_P → F'_{P'}`, times the image of
`b` in `F'_{P'}`. It is bijective under the hypotheses of `TauCeti.piCompletionTensorHom_bijective`:
`T` finite, `F` the fraction field of `R`, `F' / F` finite, `k' / k` integral, and the local
integral closures finite over the valuation rings at the places of `T`. -/
noncomputable def piCompletionTensorHom :
    (∀ P : T, P.val.Completion) ⊗[R] integralClosure R F' →+*
      ∀ P' : {P' : Place k' F' | P'.restrict k F ∈ T}, P'.val.Completion :=
  letI : Algebra R (∀ P' : {P' : Place k' F' | P'.restrict k F ∈ T}, P'.val.Completion) :=
    (RingHom.pi fun P' ↦ (P'.val.completionEmbedding : F' →+* _).comp
      ((algebraMap F F').comp R.val.toRingHom)).toAlgebra
  (Algebra.TensorProduct.lift (S := R)
    { toRingHom := RingHom.pi fun P' ↦
        ((P'.val.restrict k F).completionExtension P'.val rfl).comp
          (Pi.evalRingHom (fun P : T ↦ P.val.Completion) ⟨_, P'.prop⟩)
      commutes' := fun r ↦ funext fun P' ↦ by
        simp [RingHom.algebraMap_toAlgebra, Subalgebra.algebraMap_def,
          Place.completionExtension_completionEmbedding] }
    { toRingHom := RingHom.pi fun P' ↦
        (P'.val.completionEmbedding : F' →+* _).comp (integralClosure R F').val.toRingHom
      commutes' := fun r ↦ funext fun P' ↦ by
        simp [RingHom.algebraMap_toAlgebra, Subalgebra.algebraMap_def] }
    fun _ _ ↦ .all _ _).toRingHom

variable {k' F' R T}

/-- `TauCeti.piCompletionTensorHom` acts componentwise on pure tensors. -/
@[simp]
theorem piCompletionTensorHom_tmul (a : ∀ P : T, P.val.Completion) (b : integralClosure R F')
    (P' : {P' : Place k' F' | P'.restrict k F ∈ T}) :
    piCompletionTensorHom k' F' R T (a ⊗ₜ b) P' =
      (P'.val.restrict k F).completionExtension P'.val rfl (a ⟨_, P'.prop⟩) *
        P'.val.completionEmbedding (b : F') :=
  (rfl)

end Hom

section Equiv

variable [Algebra.IsIntegral F F'] in
/-- Reindexing the product over the places above `T` along the fibres of the restriction. -/
private noncomputable def piFibreAddEquiv (T : Set (Place k F)) :
    (∀ P : T, ∀ Q : {P' : Place k' F' // P'.restrict k F = P.val}, Q.val.Completion) ≃+
      ∀ P' : {P' : Place k' F' | P'.restrict k F ∈ T}, P'.val.Completion where
  toFun c P' := c ⟨_, P'.prop⟩ ⟨P'.val, rfl⟩
  invFun d P Q := d ⟨Q.val, show Q.val.restrict k F ∈ T by rw [Q.prop]; exact P.prop⟩
  left_inv c := funext fun ⟨P, _⟩ ↦ funext fun ⟨Q, hQ⟩ ↦ by
    obtain rfl : Q.restrict k F = P := hQ
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable [Algebra.IsIntegral F F'] in
/-- The component of `piFibreAddEquiv T c` at `P'` is the component of `c` at the fibre of `P'`. -/
private theorem piFibreAddEquiv_apply (T : Set (Place k F))
    (c : ∀ P : T, ∀ Q : {P' : Place k' F' // P'.restrict k F = P.val}, Q.val.Completion)
    (P' : {P' : Place k' F' | P'.restrict k F ∈ T}) :
    piFibreAddEquiv T c P' = c ⟨_, P'.prop⟩ ⟨P'.val, rfl⟩ :=
  rfl

variable [FiniteDimensional F F'] [Algebra.IsIntegral k k']

variable {R : Subalgebra k F} [IsFractionRing R F] {T : Set (Place k F)}
  [∀ P : T, Module.Finite P.val.integers (integralClosure P.val.integers F')]

/-- **`(∏_{P ∈ T} F_P) ⊗[R] R' → ∏_{P' ∣ T} F'_{P'}` is bijective** for a finite set `T` of places,
when `F` is the fraction field of `R` and `R'` is the integral closure of `R` in `F'`. The local
integral closures are assumed finite over the valuation rings, as they are for every finite
extension of an algebraic function field
(`TauCeti.Place.moduleFinite_integralClosure_of_isFunctionField`). -/
theorem piCompletionTensorHom_bijective (hT : T.Finite) :
    Function.Bijective (piCompletionTensorHom k' F' R T) := by
  have := hT.fintype
  classical
  have := IsIntegralClosure.isLocalization R F F' (integralClosure R F')
  -- `F'` is the base change of `R'` along `R → F`, so `F_P ⊗[R] R' ≃ F_P ⊗[F] F'`.
  have hR' : IsBaseChange F (IsScalarTower.toAlgHom R (integralClosure R F') F').toLinearMap :=
    (Algebra.isPushout_of_isLocalization R⁰ F (integralClosure R F') F').symm.out
  have hP (P : T) := hR'.comp (TensorProduct.isBaseChange F F' P.val.Completion)
  have hPtmul (P : T) (a : P.val.Completion) (b : integralClosure R F') :
      (hP P).equiv (a ⊗ₜ b) = a ⊗ₜ[F] (b : F') := by
    simp [IsBaseChange.equiv_tmul, TensorProduct.smul_tmul']
  -- Split off the factors of `∏_{P ∈ T} F_P`, then decompose each along the places above `P`.
  let e := (TensorProduct.piLeft R (integralClosure R F')
      fun P : T ↦ P.val.Completion).toAddEquiv.trans
    ((AddEquiv.piCongrRight fun P ↦ (hP P).equiv.toAddEquiv.trans
      (AddEquivClass.toAddEquiv (Place.completionSemilocalEquiv k' F' P.val))).trans
        (piFibreAddEquiv T))
  -- On a pure tensor, the component of `e` at `P'` is the semilocal decomposition of `a_P ⊗ b`.
  have he_tmul (a : ∀ P : T, P.val.Completion) (b : integralClosure R F')
      (P' : {P' : Place k' F' | P'.restrict k F ∈ T}) :
      e (a ⊗ₜ b) P' = Place.completionSemilocalEquiv k' F' (⟨_, P'.prop⟩ : T).val
        (a ⟨_, P'.prop⟩ ⊗ₜ[F] (b : F')) ⟨P'.val, rfl⟩ := by
    simp only [e, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv,
      LinearEquiv.coe_addEquiv_apply, AddEquiv.coe_toAddEquiv, AddEquiv.piCongrRight_apply,
      piFibreAddEquiv_apply, TensorProduct.piLeft_tmul]
    -- `hPtmul` matches this factor only up to unfolding the module structure on `F_P` that
    -- `TensorProduct.piLeft` uses, so it is applied with `congrArg` rather than rewritten.
    exact congrFun (congrArg (Place.completionSemilocalEquiv k' F' _)
      (hPtmul ⟨_, P'.prop⟩ (a ⟨_, P'.prop⟩) b)) _
  have he (x) : piCompletionTensorHom k' F' R T x = e x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [RingHom.map_add, e.map_add, hx, hy]
    | tmul a b =>
      funext P'
      rw [he_tmul, Place.completionSemilocalEquiv_tmul, Place.algebraMap_completionFibreAlgebra,
        piCompletionTensorHom_tmul]
  rw [show ⇑(piCompletionTensorHom k' F' R T) = e from funext he]
  exact e.bijective

variable (k' F' R) in
/-- **The scalar extension of an integral closure to finitely many completions**: for a finite
set `T` of places of `F`, with `F` the fraction field of `R` and `R'` the integral closure of `R`
in `F'`, the ring isomorphism

`(∏_{P ∈ T} F_P) ⊗[R] R' ≃+* ∏_{P' ∣ T} F'_{P'}`

sending `a ⊗ b` to the family of the products of the images of `a_P` and `b` in `F'_{P'}`. The local
integral closures are assumed finite over the valuation rings at the places of `T`. -/
noncomputable def piCompletionTensorEquiv (hT : T.Finite) :
    (∀ P : T, P.val.Completion) ⊗[R] integralClosure R F' ≃+*
      ∀ P' : {P' : Place k' F' | P'.restrict k F ∈ T}, P'.val.Completion :=
  RingEquiv.ofBijective (piCompletionTensorHom k' F' R T) (piCompletionTensorHom_bijective hT)

/-- `TauCeti.piCompletionTensorEquiv` acts as `TauCeti.piCompletionTensorHom`. -/
@[simp]
theorem coe_piCompletionTensorEquiv (hT : T.Finite) :
    ⇑(piCompletionTensorEquiv k' F' R hT) = piCompletionTensorHom k' F' R T :=
  (rfl)

end Equiv

end Extension

/-! ### Finite families of extensions -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {k' F' : ι → Type*} [∀ i, Field (k' i)] [∀ i, Field (F' i)] [∀ i, Algebra k (k' i)]
  [∀ i, Algebra (k' i) (F' i)] [∀ i, Algebra k (F' i)] [∀ i, Algebra F (F' i)]
  [∀ i, IsScalarTower k (k' i) (F' i)] [∀ i, IsScalarTower k F (F' i)]
  [∀ i, FiniteDimensional F (F' i)] [∀ i, Algebra.IsIntegral k (k' i)]
  {T : Set (Place k F)}

section Equiv

variable (k' F') (R : Subalgebra k F) [IsFractionRing R F]
  [∀ i, ∀ P : T, Module.Finite P.val.integers (integralClosure P.val.integers (F' i))]

/-- **The scalar extension of a product of integral closures to finitely many completions**: for
a finite family of finite extensions `F'ᵢ / F` with integral closures `R'ᵢ` of `R`, and a finite
set `T` of places of `F`, the ring isomorphism

`(∏_{P ∈ T} F_P) ⊗[R] ∏ᵢ R'ᵢ ≃+* ∏ᵢ ∏_{P' ∣ T} F'_{i, P'}`.

Up to the commutativity of the tensor product, the source is the boundary algebra
`R_Z ⊗_R K_T` of the product `R_Z = ∏ᵢ R'ᵢ`. The local integral closures are assumed finite over the
valuation rings at the places of `T`. -/
noncomputable def piCompletionTensorPiEquiv (hT : T.Finite) :
    (∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)) ≃+*
      ∀ i, ∀ P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}, P'.val.Completion :=
  (Algebra.TensorProduct.piRight R R _ fun i ↦ integralClosure R (F' i)).toRingEquiv.trans
    (RingEquiv.piCongrRight fun i ↦ piCompletionTensorEquiv (k' i) (F' i) R hT)

variable {k' F' R}

/-- `TauCeti.piCompletionTensorPiEquiv` acts componentwise on pure tensors. -/
@[simp]
theorem piCompletionTensorPiEquiv_tmul (hT : T.Finite) (a : ∀ P : T, P.val.Completion)
    (b : ∀ i, integralClosure R (F' i)) (i : ι)
    (P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}) :
    piCompletionTensorPiEquiv k' F' R hT (a ⊗ₜ b) i P' =
      (P'.val.restrict k F).completionExtension P'.val rfl (a ⟨_, P'.prop⟩) *
        P'.val.completionEmbedding (b i : F' i) := by
  simp [piCompletionTensorPiEquiv]

/-- `TauCeti.piCompletionTensorPiEquiv` is semilinear over `∏_{P ∈ T} F_P`: scaling by `c`
multiplies the component at a place `P' ∣ P` by the image of `c_P` in `F'_{i, P'}`. -/
@[simp]
theorem piCompletionTensorPiEquiv_smul (hT : T.Finite) (c : ∀ P : T, P.val.Completion)
    (x : (∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i))) (i : ι)
    (P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}) :
    piCompletionTensorPiEquiv k' F' R hT (c • x) i P' =
      (P'.val.restrict k F).completionExtension P'.val rfl (c ⟨_, P'.prop⟩) *
        piCompletionTensorPiEquiv k' F' R hT x i P' := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [TensorProduct.smul_tmul', mul_assoc]
  | add x y hx hy => simp [smul_add, hx, hy, mul_add]

/-- The inverse of `TauCeti.piCompletionTensorPiEquiv` is continuous on each factor
`F'_{i, P'}`: it is semilinear along `c ↦ Pi.single P c`, hence determined by its values on an
`F_P`-basis of `F'_{i, P'}`, whose coordinates are continuous. -/
private theorem continuous_piCompletionTensorPiEquiv_symm_single (hT : T.Finite)
    [TopologicalSpace ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousAdd ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousSMul (∀ P : T, P.val.Completion)
      ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [∀ i, DecidableEq {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}] (i : ι)
    (P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}) :
    Continuous fun y : P'.val.Completion ↦
      (piCompletionTensorPiEquiv k' F' R hT).symm (Pi.single i (Pi.single P' y)) := by
  classical
  set e := piCompletionTensorPiEquiv k' F' R hT
  set f := fun y : P'.val.Completion ↦ e.symm (Pi.single i (Pi.single P' y))
  let _ := (P'.val.restrict k F).completionExtensionAlgebra P'.val rfl
  have := Place.finiteDimensional_completion (P'.val.restrict k F) P'.val rfl
  have := Place.isModuleTopology_completion (P'.val.restrict k F) P'.val rfl
  let b := Module.finBasis (P'.val.restrict k F).Completion P'.val.Completion
  have hsmul (c : (P'.val.restrict k F).Completion) (y : P'.val.Completion) :
      f (c • y) = (Pi.single (⟨_, P'.prop⟩ : T) c : ∀ P : T, P.val.Completion) • f y := by
    refine e.injective ?_
    simp only [f, RingEquiv.apply_symm_apply]
    funext i₂ P₂
    rw [piCompletionTensorPiEquiv_smul, RingEquiv.apply_symm_apply]
    by_cases hi : i₂ = i
    · subst hi
      by_cases hP₂ : P₂ = P'
      · subst hP₂
        simp [Algebra.smul_def, Place.algebraMap_completionExtensionAlgebra]
      · simp [Pi.single_eq_of_ne hP₂]
    · simp [Pi.single_eq_of_ne hi]
  have hfy (y : P'.val.Completion) : f y = ∑ j, (Pi.single (⟨_, P'.prop⟩ : T) (b.coord j y) :
      ∀ P : T, P.val.Completion) • f (b j) := by
    have hδ : (Pi.single i (Pi.single P' y) :
          ∀ i, ∀ P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}, P'.val.Completion) =
        ∑ j, Pi.single i (Pi.single P' (b.coord j y • b j)) := by
      conv_lhs => rw [← b.sum_repr y]
      exact map_sum ((AddMonoidHom.single (fun i ↦
        ∀ P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}, P'.val.Completion) i).comp
        (AddMonoidHom.single
          (fun P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T} ↦ P'.val.Completion) P'))
        _ _
    simp only [← hsmul, f, hδ]
    exact map_sum e.symm.toAddEquiv _ _
  rw [show f = _ from funext hfy]
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_single (A := fun P : T ↦ P.val.Completion) ⟨_, P'.prop⟩).comp
      (IsModuleTopology.continuous_of_linearMap (b.coord j))).smul continuous_const

/-- The inverse of `TauCeti.piCompletionTensorPiEquiv` is continuous for any topology on the
boundary algebra `(∏_{P ∈ T} F_P) ⊗[R] ∏ᵢ R'ᵢ` making addition and the scalar multiplication by
`∏_{P ∈ T} F_P` continuous, such as its module topology over `∏_{P ∈ T} F_P`. -/
theorem continuous_piCompletionTensorPiEquiv_symm (hT : T.Finite)
    [TopologicalSpace ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousAdd ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousSMul (∀ P : T, P.val.Completion)
      ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))] :
    Continuous (piCompletionTensorPiEquiv k' F' R hT).symm := by
  classical
  have (i : ι) : Finite {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T} :=
    (hT.biUnion fun P _ ↦ Place.finite_setOf_restrict_eq k F (F' := F' i) P).subset
      (fun P' hP' ↦ Set.mem_biUnion hP' rfl) |>.to_subtype
  have (i : ι) := Fintype.ofFinite {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}
  set e := piCompletionTensorPiEquiv k' F' R hT
  -- Split a family into its components and use continuity on each factor.
  have he (x : ∀ i, ∀ P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}, P'.val.Completion) :
      e.symm x = ∑ i, ∑ P', e.symm (Pi.single i (Pi.single P' (x i P'))) := by
    have hx : x = ∑ i, ∑ P', Pi.single i (Pi.single P' (x i P')) := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← Finset.univ_sum_single (x i)]
      exact map_sum (AddMonoidHom.single _ i) _ _
    conv_lhs => rw [hx]
    exact (map_sum e.symm.toAddEquiv _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ map_sum e.symm.toAddEquiv _ _)
  rw [show ⇑e.symm = _ from funext he]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun P' _ ↦
    (continuous_piCompletionTensorPiEquiv_symm_single hT i P').comp
      ((continuous_apply P').comp (continuous_apply i))

variable (k' F' R) in
/-- The isomorphism of unit groups
`((∏_{P ∈ T} F_P) ⊗[R] ∏ᵢ R'ᵢ)ˣ ≃* ∏ᵢ ∏_{P' ∣ T} F'_{i, P'}ˣ` induced by
`TauCeti.piCompletionTensorPiEquiv`. -/
noncomputable def piCompletionTensorPiUnitsEquiv (hT : T.Finite) :
    ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))ˣ ≃*
      ∀ i, ∀ P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}, P'.val.Completionˣ :=
  (Units.mapEquiv (piCompletionTensorPiEquiv k' F' R hT).toMulEquiv).trans
    (MulEquiv.piUnits.trans (MulEquiv.piCongrRight fun _ ↦ MulEquiv.piUnits))

/-- The components of `TauCeti.piCompletionTensorPiUnitsEquiv` are those of
`TauCeti.piCompletionTensorPiEquiv`. -/
@[simp]
theorem coe_piCompletionTensorPiUnitsEquiv_apply (hT : T.Finite)
    (u : ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))ˣ) (i : ι)
    (P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}) :
    (piCompletionTensorPiUnitsEquiv k' F' R hT u i P' : P'.val.Completion) =
      piCompletionTensorPiEquiv k' F' R hT u i P' :=
  (rfl)

/-- The inverse of `TauCeti.piCompletionTensorPiUnitsEquiv` is continuous for any topology on the
boundary algebra `(∏_{P ∈ T} F_P) ⊗[R] ∏ᵢ R'ᵢ` making addition and the scalar multiplication by
`∏_{P ∈ T} F_P` continuous, the unit groups carrying their usual topologies. -/
theorem continuous_piCompletionTensorPiUnitsEquiv_symm (hT : T.Finite)
    [TopologicalSpace ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousAdd ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousSMul (∀ P : T, P.val.Completion)
      ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))] :
    Continuous (piCompletionTensorPiUnitsEquiv k' F' R hT).symm :=
  (continuous_piCompletionTensorPiEquiv_symm hT).units_map _ |>.comp <|
    (ContinuousMulEquiv.piUnits).symm.continuous.comp <|
      continuous_pi fun i ↦ (ContinuousMulEquiv.piUnits).symm.continuous.comp (continuous_apply i)

end Equiv

/-! ### Algebraic function fields -/

section FunctionField

variable (R : Subalgebra k F) [IsFractionRing R F]

variable (k' F') in
/-- `TauCeti.piCompletionTensorPiEquiv` for an algebraic function field `F / k`, where the local
integral closures are finite over the valuation rings
(`TauCeti.Place.moduleFinite_integralClosure_of_isFunctionField`). -/
noncomputable def piCompletionTensorPiEquivOfIsFunctionField (hF : IsFunctionField k F)
    (hT : T.Finite) :
    (∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)) ≃+*
      ∀ i, ∀ P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}, P'.val.Completion :=
  haveI (i : ι) (P : T) := Place.moduleFinite_integralClosure_of_isFunctionField (F' i) P.val hF
  piCompletionTensorPiEquiv k' F' R hT

/-- `TauCeti.piCompletionTensorPiEquivOfIsFunctionField` acts componentwise on pure tensors. -/
@[simp]
theorem piCompletionTensorPiEquivOfIsFunctionField_tmul (hF : IsFunctionField k F)
    (hT : T.Finite) (a : ∀ P : T, P.val.Completion) (b : ∀ i, integralClosure R (F' i)) (i : ι)
    (P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}) :
    piCompletionTensorPiEquivOfIsFunctionField k' F' R hF hT (a ⊗ₜ b) i P' =
      (P'.val.restrict k F).completionExtension P'.val rfl (a ⟨_, P'.prop⟩) *
        P'.val.completionEmbedding (b i : F' i) :=
  haveI (i : ι) (P : T) := Place.moduleFinite_integralClosure_of_isFunctionField (F' i) P.val hF
  piCompletionTensorPiEquiv_tmul hT a b i P'

/-- `TauCeti.piCompletionTensorPiEquivOfIsFunctionField` is semilinear over `∏_{P ∈ T} F_P`:
scaling by `c` multiplies the component at a place `P' ∣ P` by the image of `c_P`. -/
@[simp]
theorem piCompletionTensorPiEquivOfIsFunctionField_smul (hF : IsFunctionField k F)
    (hT : T.Finite) (c : ∀ P : T, P.val.Completion)
    (x : (∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i))) (i : ι)
    (P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}) :
    piCompletionTensorPiEquivOfIsFunctionField k' F' R hF hT (c • x) i P' =
      (P'.val.restrict k F).completionExtension P'.val rfl (c ⟨_, P'.prop⟩) *
        piCompletionTensorPiEquivOfIsFunctionField k' F' R hF hT x i P' :=
  haveI (i : ι) (P : T) := Place.moduleFinite_integralClosure_of_isFunctionField (F' i) P.val hF
  piCompletionTensorPiEquiv_smul hT c x i P'

/-- The inverse of `TauCeti.piCompletionTensorPiEquivOfIsFunctionField` is continuous for any
topology on the boundary algebra `(∏_{P ∈ T} F_P) ⊗[R] ∏ᵢ R'ᵢ` making addition and the scalar
multiplication by `∏_{P ∈ T} F_P` continuous, such as its module topology over `∏_{P ∈ T} F_P`. -/
theorem continuous_piCompletionTensorPiEquivOfIsFunctionField_symm
    (hF : IsFunctionField k F) (hT : T.Finite)
    [TopologicalSpace ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousAdd ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousSMul (∀ P : T, P.val.Completion)
      ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))] :
    Continuous (piCompletionTensorPiEquivOfIsFunctionField k' F' R hF hT).symm :=
  haveI (i : ι) (P : T) := Place.moduleFinite_integralClosure_of_isFunctionField (F' i) P.val hF
  continuous_piCompletionTensorPiEquiv_symm hT

variable (k' F') in
/-- `TauCeti.piCompletionTensorPiUnitsEquiv` for an algebraic function field `F / k`, where the
local integral closures are finite over the valuation rings
(`TauCeti.Place.moduleFinite_integralClosure_of_isFunctionField`). -/
noncomputable def piCompletionTensorPiUnitsEquivOfIsFunctionField (hF : IsFunctionField k F)
    (hT : T.Finite) :
    ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))ˣ ≃*
      ∀ i, ∀ P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}, P'.val.Completionˣ :=
  haveI (i : ι) (P : T) := Place.moduleFinite_integralClosure_of_isFunctionField (F' i) P.val hF
  piCompletionTensorPiUnitsEquiv k' F' R hT

/-- The components of `TauCeti.piCompletionTensorPiUnitsEquivOfIsFunctionField` are those of
`TauCeti.piCompletionTensorPiEquivOfIsFunctionField`. -/
@[simp]
theorem coe_piCompletionTensorPiUnitsEquivOfIsFunctionField_apply (hF : IsFunctionField k F)
    (hT : T.Finite) (u : ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))ˣ)
    (i : ι) (P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}) :
    (piCompletionTensorPiUnitsEquivOfIsFunctionField k' F' R hF hT u i P' : P'.val.Completion) =
      piCompletionTensorPiEquivOfIsFunctionField k' F' R hF hT u i P' :=
  (rfl)

/-- The inverse of `TauCeti.piCompletionTensorPiUnitsEquivOfIsFunctionField` is continuous for any
topology on the boundary algebra `(∏_{P ∈ T} F_P) ⊗[R] ∏ᵢ R'ᵢ` making addition and the scalar
multiplication by `∏_{P ∈ T} F_P` continuous, such as its module topology over `∏_{P ∈ T} F_P`. -/
theorem continuous_piCompletionTensorPiUnitsEquivOfIsFunctionField_symm
    (hF : IsFunctionField k F) (hT : T.Finite)
    [TopologicalSpace ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousAdd ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))]
    [ContinuousSMul (∀ P : T, P.val.Completion)
      ((∀ P : T, P.val.Completion) ⊗[R] (∀ i, integralClosure R (F' i)))] :
    Continuous (piCompletionTensorPiUnitsEquivOfIsFunctionField k' F' R hF hT).symm :=
  haveI (i : ι) (P : T) := Place.moduleFinite_integralClosure_of_isFunctionField (F' i) P.val hF
  continuous_piCompletionTensorPiUnitsEquiv_symm hT

end FunctionField

end Family

end TauCeti
