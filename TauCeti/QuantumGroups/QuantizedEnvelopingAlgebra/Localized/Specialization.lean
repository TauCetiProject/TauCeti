/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Localized.Triangular

import TauCeti.Algebra.Group.Units.Hom
import TauCeti.RingTheory.TensorProduct.IsBaseChange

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
* `localizedFormSpecialize_inclusion_localizedFormPositive`,
  `localizedFormSpecialize_inclusion_localizedFormNegative`: the specialization map restricts to
  the specialization maps of `U_R⁺` and `U_R⁻`.

## References

* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*,
  arXiv:1506.00826, §3: the specialization of the localized form at every nonzero element of a field
  that is not a root of unity. There the specialization is the definition of the algebra over the
  field; here it is compared with the quantized enveloping algebra over that field.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.2, for the triangular decomposition over a field.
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
  (localizedPositiveHalf D K).codRestrict _ (localizedPositiveHalf_mem_localizedForm D K)

/-- The map `f_R → U_R`, `θᵢ ↦ Fᵢ`. -/
private def negativeToForm : H₀ →ₐ[𝓡] localizedForm D K :=
  (localizedNegativeHalf D K).codRestrict _ (localizedNegativeHalf_mem_localizedForm D K)

/-- The map `R[Y] → U_R`, `e_y ↦ K_y`. -/
private def torusToForm : AddMonoidAlgebra 𝓡 Y →ₐ[𝓡] localizedForm D K :=
  (localizedTorusAlgHom D K).codRestrict _ (localizedTorusAlgHom_mem_localizedForm D K)

private theorem coe_positiveToForm (x : H₀) :
    (positiveToForm D K x : U) = localizedPositiveHalf D K x := AlgHom.coe_codRestrict ..

private theorem coe_negativeToForm (x : H₀) :
    (negativeToForm D K x : U) = localizedNegativeHalf D K x := AlgHom.coe_codRestrict ..

private theorem coe_torusToForm (a : AddMonoidAlgebra 𝓡 Y) :
    (torusToForm D K a : U) = localizedTorusAlgHom D K a := AlgHom.coe_codRestrict ..

private theorem positiveToForm_generator (i : ι) :
    positiveToForm D K (halfGenerator χ₀ h₀ i) = ⟨e D v i, e_mem_localizedForm D K i⟩ :=
  Subtype.ext ((coe_positiveToForm D K _).trans (localizedPositiveHalf_generator D K i))

private theorem negativeToForm_generator (i : ι) :
    negativeToForm D K (halfGenerator χ₀ h₀ i) = ⟨f D v i, f_mem_localizedForm D K i⟩ :=
  Subtype.ext ((coe_negativeToForm D K _).trans (localizedNegativeHalf_generator D K i))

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
      rw [← map_mul, ← map_mul, ← map_units_zpow (algebraMap 𝓡 L), algebraMap_smul, ← map_smul]
      refine congrArg j (Subtype.ext ?_)
      have h := k_mul_e_mul_k_neg D v y i
      rwa [← map_units_zpow (algebraMap 𝓡 K), algebraMap_smul] at h
    conjugate_f := fun y i => by
      rw [← map_mul, ← map_mul, ← map_units_zpow (algebraMap 𝓡 L), algebraMap_smul, ← map_smul]
      refine congrArg j (Subtype.ext ?_)
      have h := k_mul_f_mul_k_neg D v y i
      rwa [← map_units_zpow (algebraMap 𝓡 K), algebraMap_smul] at h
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
      Subtype.ext ((coe_torusToForm D K _).trans (localizedTorusAlgHom_single_one D K y))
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
      Subtype.ext (by simp [coe_negativeToForm, coe_torusToForm, coe_positiveToForm])
    simp [hK, lift_localizedPositiveHalf, lift_localizedNegativeHalf, lift_localizedTorusAlgHom]
  exact DFunLike.congr_fun h t

private theorem lift_tensorTuple_bijective : Function.Bijective (lift (tensorTuple D K L)) :=
  ((isBaseChange_localizedTriangularMap D L).bijective_iff_of_comp_eq
    (g := TensorProduct.mk 𝓡 L _ 1 ∘ₗ (localizedTriangularEquiv D K).toLinearMap)
    (lift (tensorTuple D K L)).toLinearMap (lift_localizedTriangularMap D K L)).2
      ((TensorProduct.isBaseChange 𝓡 _ L).comp_equiv (localizedTriangularEquiv D K) _)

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

private theorem localizedFormSpecialize_apply (u : localizedForm D K) :
    localizedFormSpecialize D K L u = localizedFormBaseChangeEquiv D K L (1 ⊗ₜ u) := (rfl)

/-- The isomorphism `L ⊗_R U_R ≃ U_L` is the linear extension of the specialization map. -/
@[simp]
theorem localizedFormBaseChangeEquiv_tmul (a : L) (u : localizedForm D K) :
    localizedFormBaseChangeEquiv D K L (a ⊗ₜ u) = a • localizedFormSpecialize D K L u := by
  rw [localizedFormSpecialize_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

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

/-- The specialization map is compatible with the maps from the half algebra to the positive
parts. -/
@[simp]
theorem localizedFormSpecialize_localizedPositiveHalf (x : H₀)
    (hx : localizedPositiveHalf D K x ∈ localizedForm D K) :
    localizedFormSpecialize D K L ⟨localizedPositiveHalf D K x, hx⟩ =
      localizedPositiveHalf D L x := by
  rw [localizedFormSpecialize_apply, localizedFormBaseChangeEquiv_eq_iff,
    lift_localizedPositiveHalf]
  exact congrArg _ (Subtype.ext (coe_positiveToForm D K x).symm)

/-- The specialization map is compatible with the maps from the half algebra to the negative
parts. -/
@[simp]
theorem localizedFormSpecialize_localizedNegativeHalf (x : H₀)
    (hx : localizedNegativeHalf D K x ∈ localizedForm D K) :
    localizedFormSpecialize D K L ⟨localizedNegativeHalf D K x, hx⟩ =
      localizedNegativeHalf D L x := by
  rw [localizedFormSpecialize_apply, localizedFormBaseChangeEquiv_eq_iff,
    lift_localizedNegativeHalf]
  exact congrArg _ (Subtype.ext (coe_negativeToForm D K x).symm)

/-- The specialization map is compatible with the maps from `R[Y]` to the toral parts. -/
@[simp]
theorem localizedFormSpecialize_localizedTorusAlgHom (a : AddMonoidAlgebra 𝓡 Y)
    (ha : localizedTorusAlgHom D K a ∈ localizedForm D K) :
    localizedFormSpecialize D K L ⟨localizedTorusAlgHom D K a, ha⟩ =
      localizedTorusAlgHom D L a := by
  rw [localizedFormSpecialize_apply, localizedFormBaseChangeEquiv_eq_iff,
    lift_localizedTorusAlgHom]
  exact congrArg _ (Subtype.ext (coe_torusToForm D K a).symm)

/-- The specialization map of `U_R` restricts to that of `U_R⁺`. -/
@[simp]
theorem localizedFormSpecialize_inclusion_localizedFormPositive (u : localizedFormPositive D K) :
    localizedFormSpecialize D K L
        (Subalgebra.inclusion (localizedFormPositive_le_localizedForm D K) u) =
      localizedFormPositiveSpecialize D K L u := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 (range_localizedPositiveHalf D K ▸ hu)
  rw [localizedFormPositiveSpecialize_localizedPositiveHalf, Subalgebra.inclusion_mk,
    localizedFormSpecialize_localizedPositiveHalf, localizedPositiveHalf_apply]

/-- The specialization map of `U_R` restricts to that of `U_R⁻`. -/
@[simp]
theorem localizedFormSpecialize_inclusion_localizedFormNegative (u : localizedFormNegative D K) :
    localizedFormSpecialize D K L
        (Subalgebra.inclusion (localizedFormNegative_le_localizedForm D K) u) =
      localizedFormNegativeSpecialize D K L u := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 (range_localizedNegativeHalf D K ▸ hu)
  rw [localizedFormNegativeSpecialize_localizedNegativeHalf, Subalgebra.inclusion_mk,
    localizedFormSpecialize_localizedNegativeHalf, localizedNegativeHalf_apply]

/-- The inverse of `L ⊗_R U_R ≃ U_L` sends the specialization of `u` to `1 ⊗ u`. -/
@[simp]
theorem localizedFormBaseChangeEquiv_symm_localizedFormSpecialize (u : localizedForm D K) :
    (localizedFormBaseChangeEquiv D K L).symm (localizedFormSpecialize D K L u) = 1 ⊗ₜ u :=
  (AlgEquiv.symm_apply_eq _).2 (by simp)

@[simp]
theorem localizedFormBaseChangeEquiv_symm_e (i : ι) :
    (localizedFormBaseChangeEquiv D K L).symm (e D q i) =
      1 ⊗ₜ ⟨e D v i, e_mem_localizedForm D K i⟩ :=
  (AlgEquiv.symm_apply_eq _).2 (by simp)

@[simp]
theorem localizedFormBaseChangeEquiv_symm_f (i : ι) :
    (localizedFormBaseChangeEquiv D K L).symm (f D q i) =
      1 ⊗ₜ ⟨f D v i, f_mem_localizedForm D K i⟩ :=
  (AlgEquiv.symm_apply_eq _).2 (by simp)

@[simp]
theorem localizedFormBaseChangeEquiv_symm_k (y : Y) :
    (localizedFormBaseChangeEquiv D K L).symm (k D q y) =
      1 ⊗ₜ ⟨k D v y, k_mem_localizedForm D K y⟩ :=
  (AlgEquiv.symm_apply_eq _).2 (by simp)

/-- The specialization map is compatible with the triangular decompositions. -/
@[simp]
theorem localizedFormSpecialize_localizedTriangularEquiv
    (t : H₀ ⊗[𝓡] (AddMonoidAlgebra 𝓡 Y ⊗[𝓡] H₀)) :
    localizedFormSpecialize D K L (localizedTriangularEquiv D K t) =
      localizedTriangularMap D L t :=
  (localizedFormBaseChangeEquiv_eq_iff D K L _ _).2 (lift_localizedTriangularMap D K L t).symm

end TauCeti.QuantizedEnvelopingAlgebra
