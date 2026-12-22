/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Localized.Triangular

import TauCeti.QuantumGroups.HalfAlgebra.Serre.Integral.Comparison

/-!
# Specialization of the localized integral form

Let `R = ℤ[v, v⁻¹, (vⁿ − 1)⁻¹ : n > 0]`, let `K` be a field containing `R`, and let `U_R` be the
localized integral form inside the quantized enveloping algebra over `K` at `v`. Let `L` be any
field under `R`, that is, a field with a chosen nonzero element `q` that is not a root of unity.
This file proves that `L ⊗_R U_R` is the quantized enveloping algebra over `L` at `q`, generator
for generator.

The map `R → L` need not be injective: `L` can have positive characteristic, and in characteristic
zero `q` can be algebraic.

The generators of `L ⊗_R U_R` satisfy the relations of the quantized enveloping algebra `U_L`;
for the relations in the two halves this is the specialization of the half algebra. The resulting
map `U_L → L ⊗_R U_R` is bijective, because the triangular decompositions of `U_L` and of `U_R`
identify it with the identity of `L ⊗ f_R ⊗ R[Y] ⊗ f_R`.

## Main definitions

* `localizedFormBaseChangeEquiv`: the isomorphism `L ⊗_R U_R ≃ U_L`.
* `localizedFormSpecialize`: the specialization map `U_R → U_L`.

## Main results

* `isBaseChange_localizedFormSpecialize`: the specialization map is the scalar extension along
  `R → L`.
* `localizedFormSpecialize_localizedTriangularEquiv`: the specialization map is compatible with
  the triangular decompositions.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3 and §33.1.
-/

public section

noncomputable section

open TensorProduct TauCeti.SerreCoefficientRing

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (K L : Type*) [Field K] [Algebra SerreCoefficientRing K]
  [Field L] [Algebra SerreCoefficientRing L]

local notation "𝓡" => SerreCoefficientRing
local notation "v" => algebraMap SerreCoefficientRing K (parameter : SerreCoefficientRing)
local notation "q" => algebraMap SerreCoefficientRing L (parameter : SerreCoefficientRing)
local notation "χ₀" => braiding D
local notation "h₀" => braiding_symm D
local notation "H₀" => Half (braiding D) (braiding_symm D)
local notation "U" => QuantizedEnvelopingAlgebra D
  (algebraMap SerreCoefficientRing K (parameter : SerreCoefficientRing))
local notation "U'" => QuantizedEnvelopingAlgebra D
  (algebraMap SerreCoefficientRing L (parameter : SerreCoefficientRing))

/-! ### The generators of the scalar extension -/

/-- The map `f_R → U_R`, `θᵢ ↦ Eᵢ`. -/
private def positiveToForm : H₀ →ₐ[𝓡] localizedForm D K :=
  (localizedPositiveHalf D K).codRestrict _ fun x =>
    localizedPositive_le_localizedForm D K (range_localizedPositiveHalf D K ▸ ⟨x, rfl⟩)

/-- The map `f_R → U_R`, `θᵢ ↦ Fᵢ`. -/
private def negativeToForm : H₀ →ₐ[𝓡] localizedForm D K :=
  (localizedNegativeHalf D K).codRestrict _ fun x =>
    localizedNegative_le_localizedForm D K (range_localizedNegativeHalf D K ▸ ⟨x, rfl⟩)

/-- The map `R[Y] → U_R`, `e_y ↦ K_y`. -/
private def torusToForm : AddMonoidAlgebra 𝓡 Y →ₐ[𝓡] localizedForm D K :=
  (localizedTorusAlgHom D K).codRestrict _ fun a =>
    localizedTorus_le_localizedForm D K (range_localizedTorusAlgHom D K ▸ ⟨a, rfl⟩)

private theorem positiveToForm_generator (i : ι) :
    positiveToForm D K (halfGenerator χ₀ h₀ i) = ⟨e D v i, e_mem_localizedForm D K i⟩ :=
  Subtype.ext (localizedPositiveHalf_generator D K i)

private theorem negativeToForm_generator (i : ι) :
    negativeToForm D K (halfGenerator χ₀ h₀ i) = ⟨f D v i, f_mem_localizedForm D K i⟩ :=
  Subtype.ext (localizedNegativeHalf_generator D K i)

variable {D L} in
/-- If a map out of the half algebra over `R` sends the generators to `x`, then the radical of
Lusztig's form over `L` vanishes on `x`. -/
private theorem lift_eq_zero_of_mem_halfRadical {A : Type*} [Ring A] [Algebra 𝓡 A] [Algebra L A]
    [IsScalarTower 𝓡 L A] (φ : H₀ →ₐ[𝓡] A) {x : ι → A}
    (hφ : ∀ i, φ (halfGenerator χ₀ h₀ i) = x i) {r : FreeAlgebra L ι}
    (hr : r ∈ halfRadical (cartanBraiding D q)) : FreeAlgebra.lift L x r = 0 := by
  let g : Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₐ[L] A :=
    (AlgHom.liftEquiv 𝓡 L _ _ (φ.comp (halfIntegralFormEquiv D).symm.toAlgHom)).comp
      (halfIntegralFormBaseChangeEquiv D).symm.toAlgHom
  have hg : g.comp (halfMk _ (cartanBraiding_symm D q)) = FreeAlgebra.lift L x := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    have hi : (halfIntegralFormEquiv D).symm (halfIntegralGenerator D i) =
        halfGenerator χ₀ h₀ i :=
      (halfIntegralFormEquiv D).symm_apply_eq.2 (halfIntegralFormEquiv_generator D i).symm
    simp [g, hi, hφ]
  rw [← hg, AlgHom.comp_apply, (halfMk_eq_zero_iff _ _ r).2 hr, map_zero]

/-- The generators `1 ⊗ Eᵢ`, `1 ⊗ Fᵢ` and `1 ⊗ K_y` of `L ⊗ U_R` satisfy the relations of the
quantized enveloping algebra over `L`. -/
private def tensorTuple : GeneratorTuple D q (L ⊗[𝓡] localizedForm D K) :=
  let j : localizedForm D K →ₐ[𝓡] L ⊗[𝓡] localizedForm D K := Algebra.TensorProduct.includeRight
  { e := fun i => j (⟨e D v i, e_mem_localizedForm D K i⟩)
    f := fun i => j (⟨f D v i, f_mem_localizedForm D K i⟩)
    k := fun y => j (⟨k D v y, k_mem_localizedForm D K y⟩)
    k_zero := by
      rw [← map_one j]
      exact congrArg j (Subtype.ext (k_zero D v))
    k_mul_k := fun y z => by
      rw [← map_mul]
      exact congrArg j (Subtype.ext (k_mul_k D v y z))
    conjugate_e := fun y i => by
      rw [← map_mul, ← map_mul, ← algebraMap_parameter_zpow, algebraMap_smul, ← map_smul]
      refine congrArg j (Subtype.ext ?_)
      have h := k_mul_e_mul_k_neg D v y i
      rwa [← algebraMap_parameter_zpow, algebraMap_smul] at h
    conjugate_f := fun y i => by
      rw [← map_mul, ← map_mul, ← algebraMap_parameter_zpow, algebraMap_smul, ← map_smul]
      refine congrArg j (Subtype.ext ?_)
      have h := k_mul_f_mul_k_neg D v y i
      rwa [← algebraMap_parameter_zpow, algebraMap_smul] at h
    commutator_self := fun i => by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_sub,
        ← algebraMap_inv_parameter_pow_sub_inv (D.symmetrizer_pos i), algebraMap_smul, ← map_smul]
      refine congrArg j (Subtype.ext ?_)
      have h := e_mul_f_sub_f_mul_e_self D v i
      rw [← algebraMap_inv_parameter_pow_sub_inv (D.symmetrizer_pos i), algebraMap_smul,
        simpleK_def, simpleKInv_def] at h
      exact h
    commutator_ne := fun {i l} hil => by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_zero j]
      exact congrArg j (Subtype.ext (e_mul_f_sub_f_mul_e_of_ne D v hil))
    radical_e := fun _ hr => lift_eq_zero_of_mem_halfRadical (j.comp (positiveToForm D K))
      (fun i => congrArg j (positiveToForm_generator D K i)) hr
    radical_f := fun _ hr => lift_eq_zero_of_mem_halfRadical (j.comp (negativeToForm D K))
      (fun i => congrArg j (negativeToForm_generator D K i)) hr }

private theorem tensorTuple_e (i : ι) : (tensorTuple D K L).e i =
      1 ⊗ₜ ⟨e D v i, e_mem_localizedForm D K i⟩ := (rfl)

private theorem tensorTuple_f (i : ι) : (tensorTuple D K L).f i =
      1 ⊗ₜ ⟨f D v i, f_mem_localizedForm D K i⟩ := (rfl)

private theorem tensorTuple_k (y : Y) : (tensorTuple D K L).k y =
      1 ⊗ₜ ⟨k D v y, k_mem_localizedForm D K y⟩ := (rfl)

/-! ### The isomorphism -/

private theorem lift_localizedPositiveHalf (x : H₀) :
    lift (tensorTuple D K L) (localizedPositiveHalf D L x) = 1 ⊗ₜ positiveToForm D K x := by
  have h : ((lift (tensorTuple D K L)).restrictScalars 𝓡).comp (localizedPositiveHalf D L) =
      (Algebra.TensorProduct.includeRight).comp (positiveToForm D K) :=
    half_algHom_ext_generators χ₀ h₀ fun i => by
      simp [tensorTuple_e, positiveToForm_generator]
  exact DFunLike.congr_fun h x

private theorem lift_localizedNegativeHalf (x : H₀) :
    lift (tensorTuple D K L) (localizedNegativeHalf D L x) = 1 ⊗ₜ negativeToForm D K x := by
  have h : ((lift (tensorTuple D K L)).restrictScalars 𝓡).comp (localizedNegativeHalf D L) =
      (Algebra.TensorProduct.includeRight).comp (negativeToForm D K) :=
    half_algHom_ext_generators χ₀ h₀ fun i => by
      simp [tensorTuple_f, negativeToForm_generator]
  exact DFunLike.congr_fun h x

private theorem lift_localizedTorusAlgHom (a : AddMonoidAlgebra 𝓡 Y) :
    lift (tensorTuple D K L) (localizedTorusAlgHom D L a) = 1 ⊗ₜ torusToForm D K a := by
  have h : ((lift (tensorTuple D K L)).restrictScalars 𝓡).comp (localizedTorusAlgHom D L) =
      (Algebra.TensorProduct.includeRight).comp (torusToForm D K) := by
    refine AddMonoidAlgebra.algHom_ext (fun y => ?_) (Subsingleton.elim _ _)
    have hy : torusToForm D K (AddMonoidAlgebra.single y 1) =
        ⟨k D v y, k_mem_localizedForm D K y⟩ :=
      Subtype.ext (by simp [torusToForm, localizedTorusAlgHom_apply])
    simp [localizedTorusAlgHom_apply, tensorTuple_k, hy]
  exact DFunLike.congr_fun h a

variable [FaithfulSMul 𝓡 K]

/-- The comparison map takes triangular products over `L` to triangular products over `R`. -/
private theorem lift_localizedTriangularMap (t : H₀ ⊗[𝓡] (AddMonoidAlgebra 𝓡 Y ⊗[𝓡] H₀)) :
    lift (tensorTuple D K L) (localizedTriangularMap D L t) =
      1 ⊗ₜ localizedTriangularEquiv D K t := by
  have h : ((lift (tensorTuple D K L)).toLinearMap.restrictScalars 𝓡) ∘ₗ
      localizedTriangularMap D L =
        TensorProduct.mk 𝓡 L _ 1 ∘ₗ (localizedTriangularEquiv D K).toLinearMap := by
    refine TensorProduct.ext_threefold' fun x a z => ?_
    have hK : localizedTriangularEquiv D K (x ⊗ₜ (a ⊗ₜ z)) =
        negativeToForm D K x * (torusToForm D K a * positiveToForm D K z) :=
      Subtype.ext (by
        rw [coe_localizedTriangularEquiv, localizedTriangularMap_tmul]
        rfl)
    simp [hK, lift_localizedPositiveHalf, lift_localizedNegativeHalf, lift_localizedTorusAlgHom]
  exact DFunLike.congr_fun h t

private theorem lift_tensorTuple_bijective : Function.Bijective (lift (tensorTuple D K L)) := by
  let e₁ := (isBaseChange_localizedTriangularMap D L).equiv
  let e₂ := (localizedTriangularEquiv D K).baseChange 𝓡 L _ _
  have h : (lift (tensorTuple D K L)).toLinearMap = (e₁.symm.trans e₂).toLinearMap := by
    refine (isBaseChange_localizedTriangularMap D L).algHom_ext _ _ fun t => ?_
    simp [e₁, e₂, lift_localizedTriangularMap, IsBaseChange.equiv_symm_apply]
  have h' : ⇑(lift (tensorTuple D K L)) = e₁.symm.trans e₂ := congrArg DFunLike.coe h
  rw [h']
  exact (e₁.symm.trans e₂).bijective

/-- **Specialization of the localized integral form.** Let `K` be a field containing the localized
coefficient ring `R`. For every field `L` under `R`, the scalar extension `L ⊗_R U_R` is the
quantized enveloping algebra over `L` at the image of the parameter, generator for generator. -/
def localizedFormBaseChangeEquiv : L ⊗[𝓡] localizedForm D K ≃ₐ[L] U' :=
  (AlgEquiv.ofBijective (lift (tensorTuple D K L)) (lift_tensorTuple_bijective D K L)).symm

private theorem localizedFormBaseChangeEquiv_eq_iff (x : L ⊗[𝓡] localizedForm D K) (u : U') :
    localizedFormBaseChangeEquiv D K L x = u ↔ x = lift (tensorTuple D K L) u :=
  AlgEquiv.symm_apply_eq _

/-- The specialization map `U_R → U_L`, sending each generator to the corresponding generator. -/
def localizedFormSpecialize : localizedForm D K →ₐ[𝓡] U' :=
  ((localizedFormBaseChangeEquiv D K L).toAlgHom.restrictScalars 𝓡).comp
    Algebra.TensorProduct.includeRight

/-- The isomorphism `L ⊗_R U_R ≃ U_L` is the linear extension of the specialization map. -/
@[simp]
theorem localizedFormBaseChangeEquiv_tmul (a : L) (u : localizedForm D K) :
    localizedFormBaseChangeEquiv D K L (a ⊗ₜ u) = a • localizedFormSpecialize D K L u := by
  rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul, mul_one]
  rfl

/-- `U_L` is the scalar extension of `U_R` along `R → L`. -/
theorem isBaseChange_localizedFormSpecialize :
    IsBaseChange L (localizedFormSpecialize D K L).toLinearMap :=
  .of_equiv (localizedFormBaseChangeEquiv D K L).toLinearEquiv fun u => by simp

@[simp]
theorem localizedFormSpecialize_e (i : ι) :
    localizedFormSpecialize D K L ⟨e D v i, e_mem_localizedForm D K i⟩ = e D q i :=
  (localizedFormBaseChangeEquiv_eq_iff D K L _ _).2 (by simp [tensorTuple_e])

@[simp]
theorem localizedFormSpecialize_f (i : ι) :
    localizedFormSpecialize D K L ⟨f D v i, f_mem_localizedForm D K i⟩ = f D q i :=
  (localizedFormBaseChangeEquiv_eq_iff D K L _ _).2 (by simp [tensorTuple_f])

@[simp]
theorem localizedFormSpecialize_k (y : Y) :
    localizedFormSpecialize D K L ⟨k D v y, k_mem_localizedForm D K y⟩ = k D q y :=
  (localizedFormBaseChangeEquiv_eq_iff D K L _ _).2 (by simp [tensorTuple_k])

/-- The specialization map is compatible with the triangular decompositions. -/
@[simp]
theorem localizedFormSpecialize_localizedTriangularEquiv
    (t : H₀ ⊗[𝓡] (AddMonoidAlgebra 𝓡 Y ⊗[𝓡] H₀)) :
    localizedFormSpecialize D K L (localizedTriangularEquiv D K t) =
      localizedTriangularMap D L t :=
  (localizedFormBaseChangeEquiv_eq_iff D K L _ _).2 (lift_localizedTriangularMap D K L t).symm

end TauCeti.QuantizedEnvelopingAlgebra
