/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.PositiveBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient.Chevalley
import TauCeti.Algebra.Algebra.Subalgebra.Equalizer
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Subalgebra.Prod
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.HalfGrading
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.Triangular
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Character
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient.Spanning

/-!
# The triangular decomposition of `U_R 1_μ`

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra, `U_R` the specialization of Lusztig's integral form
`U_A`, and `μ` a weight. This file studies the map `x ⊗ y ↦ x y 1_μ` from
`(R ⊗ U_A⁻) ⊗ (R ⊗ U_A⁺)` to the module `U_R 1_μ`, and the map `y ⊗ x ↦ y x 1_μ` in the opposite
order. Both are surjective, and both are bijective if `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientTriangularMap`,
  `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientOppositeTriangularMap`: the maps
  `x ⊗ y ↦ x y 1_μ` and `y ⊗ x ↦ y x 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientTriangularEquiv`,
  `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientOppositeTriangularEquiv`: these maps as
  isomorphisms of `R`-modules, when `U_A⁺` is flat over `A`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientTriangularMap_surjective`,
  `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientOppositeTriangularMap_surjective`: the maps are
  surjective, without a flatness hypothesis.
* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientTriangularMap_bijective`,
  `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientOppositeTriangularMap_bijective`: they are
  bijective when `U_A⁺` is flat over `A`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §23.2.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- The map `x ⊗ y ↦ x y 1_μ` from `(R ⊗ U_A⁻) ⊗ (R ⊗ U_A⁺)` to `U_R 1_μ`. -/
noncomputable def weightQuotientTriangularMap (μ : X) :
    NegativeBaseChange D R ⊗[R] PositiveBaseChange D R →ₗ[R] WeightQuotient D R μ :=
  ((integralFormWeightIdeal D R μ).mkQ.restrictScalars R) ∘ₗ
    LinearMap.mul' R (IntegralFormBaseChange D R) ∘ₗ
      TensorProduct.map (negativeToForm D R R).toLinearMap (positiveToForm D R R).toLinearMap

variable {D R}

@[simp]
theorem weightQuotientTriangularMap_tmul (μ : X) (x : NegativeBaseChange D R)
    (y : PositiveBaseChange D R) : weightQuotientTriangularMap D R μ (x ⊗ₜ y) =
      Submodule.Quotient.mk (negativeToForm D R R x * positiveToForm D R R y) := by
  simp [weightQuotientTriangularMap]

/-! ### Moving the torus past the positive half -/

/-- For `s` in the torus there is `s'` in the torus with `Eᵢ^(n) s = s' Eᵢ^(n)`, and the character
of `κ + n αᵢ` at `s'` is that of `κ` at `s`. -/
private theorem exists_specializedDividedE_mul_torusToForm (i : ι) (n : ℕ)
    (s : TorusBaseChange D R) : ∃ s' : TorusBaseChange D R,
      specializedDividedE D R i n * torusToForm D R R s =
        torusToForm D R R s' * specializedDividedE D R i n ∧
      ∀ κ : X, torusWeightCharacter D R (κ + n • D.root i) s' = torusWeightCharacter D R κ s := by
  -- The pairs `(s, s')` with the two properties form a subalgebra.
  let S : Subalgebra R (TorusBaseChange D R × TorusBaseChange D R) :=
    intertwiningSubalgebra (specializedDividedE D R i n)
        ((torusToForm D R R).comp (.snd R _ _)) ((torusToForm D R R).comp (.fst R _ _)) ⊓
      ⨅ κ : X, AlgHom.equalizer ((torusWeightCharacter D R (κ + n • D.root i)).comp (.snd R _ _))
        ((torusWeightCharacter D R κ).comp (.fst R _ _))
  have hS (a b : TorusBaseChange D R) : (a, b) ∈ S ↔
      specializedDividedE D R i n * torusToForm D R R a =
        torusToForm D R R b * specializedDividedE D R i n ∧
      ∀ κ : X, torusWeightCharacter D R (κ + n • D.root i) b = torusWeightCharacter D R κ a := by
    simp only [S, Algebra.mem_inf, Algebra.mem_iInf, mem_intertwiningSubalgebra,
      AlgHom.mem_equalizer, AlgHom.comp_apply, AlgHom.fst_apply, AlgHom.snd_apply]
  simp only [← hS]
  refine Subalgebra.exists_prodMk_mem_of_adjoin_eq_top
    (adjoin_range_torusK_union_range_torusBinomial D R) ?_ s
  rintro _ (⟨y, rfl⟩ | ⟨⟨y, c, m⟩, rfl⟩)
  · refine ⟨algebraMap ℤ[T;T⁻¹] R (T (-(n * D.pairing (D.root i) y))) • torusK D R y,
      (hS _ _).2 ⟨?_, fun κ => ?_⟩⟩
    · have h := congrArg (· * specializedK D R y)
        (specializedK_mul_specializedDividedE_mul_specializedK_neg D R y i n)
      simp only [mul_assoc, specializedK_mul_specializedK, neg_add_cancel, specializedK_zero,
        mul_one, smul_mul_assoc] at h
      rw [map_smul, torusToForm_torusK, smul_mul_assoc, h, smul_smul, ← map_mul, ← T_add,
        neg_add_cancel, T_zero, map_one, one_smul]
    · rw [map_smul, torusWeightCharacter_torusK, torusWeightCharacter_torusK, smul_eq_mul,
        ← map_mul, ← T_add]
      congr 2
      simp
  · refine ⟨torusBinomial D R y (c - n * D.pairing (D.root i) y) m,
      (hS _ _).2 ⟨?_, fun κ => ?_⟩⟩
    · simpa using specializedDividedE_mul_specializedToralBinomial D R y c m i n
    · rw [torusWeightCharacter_torusBinomial, torusWeightCharacter_torusBinomial]
      congr 2
      simp

/-- For a word `y` in the `Eᵢ^(n)`, of degree `ν`, and `t` in the torus there is `t'` in the torus
with `y t = t' y`, and the character of `κ + ν` at `t'` is that of `κ` at `t`. -/
private theorem exists_positiveToForm_mul_torusToForm (w : List (ι × ℕ)) (t : TorusBaseChange D R) :
    ∃ t' : TorusBaseChange D R,
      positiveToForm D R R (w.map fun p => positiveDividedE D R p.1 p.2).prod *
          torusToForm D R R t =
        torusToForm D R R t' *
          positiveToForm D R R (w.map fun p => positiveDividedE D R p.1 p.2).prod ∧
      ∀ κ : X, torusWeightCharacter D R (κ + (w.map fun p => p.2 • D.root p.1).sum) t' =
        torusWeightCharacter D R κ t := by
  induction w with
  | nil => exact ⟨t, by simp, by simp⟩
  | cons p w ih =>
    obtain ⟨t₁, h₁, h₁'⟩ := ih
    obtain ⟨t', h, h'⟩ := exists_specializedDividedE_mul_torusToForm p.1 p.2 t₁
    refine ⟨t', ?_, fun κ => ?_⟩
    · rw [List.map_cons, List.prod_cons, map_mul, positiveToForm_positiveDividedE, mul_assoc, h₁,
        ← mul_assoc, h, mul_assoc]
    · rw [List.map_cons, List.sum_cons, add_left_comm, add_comm, ← h₁' κ, ← h', add_comm]

/-! ### The decomposition -/

variable (D R)

/-- The products `x y 1_μ`, with `x` and `y` in the images of `R ⊗ U_A⁻` and `R ⊗ U_A⁺`, span
`U_R 1_μ`. -/
theorem weightQuotientTriangularMap_surjective (μ : X) :
    Function.Surjective (weightQuotientTriangularMap D R μ) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_dividedWords_weightGenerator, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  refine ⟨(p.1.map fun q => negativeDividedF D R q.1 q.2).prod ⊗ₜ
    (p.2.map fun q => positiveDividedE D R q.1 q.2).prod, ?_⟩
  simp only [weightQuotientTriangularMap_tmul, map_list_prod, List.map_map, Function.comp_def,
    negativeToForm_negativeDividedF, positiveToForm_positiveDividedE, dividedFWord_def,
    dividedEWord_def, smul_weightGenerator, ← Submodule.Quotient.mk_smul, smul_eq_mul]

section Flat

variable [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D (FractionRing ℤ[T;T⁻¹]))]

/-- The left inverse of `x ⊗ y ↦ x y 1_μ`, as a map on `U_R`: `x t y ↦ χ(t) x ⊗ y`, where `χ` is the
character of `μ + ν` and `ν` is the degree of `y`. -/
private noncomputable def triangularCoordinates [DecidableEq X] (μ : X) :
    IntegralFormBaseChange D R →ₗ[R] NegativeBaseChange D R ⊗[R] PositiveBaseChange D R :=
  LinearMap.lTensor _ (TensorProduct.lift
      (torusGradedAction D ((positiveGrading D R).coarsen (μ + ·))).toLinearMap) ∘ₗ
    (specializedTriangularEquiv D R).symm.toLinearMap

private theorem triangularCoordinates_apply [DecidableEq X] (μ : X) (x : NegativeBaseChange D R)
    (t : TorusBaseChange D R) (w : List (ι × ℕ)) :
    triangularCoordinates D R μ (negativeToForm D R R x * (torusToForm D R R t *
        positiveToForm D R R (w.map fun p => positiveDividedE D R p.1 p.2).prod)) =
      torusWeightCharacter D R (μ + (w.map fun p => p.2 • D.root p.1).sum) t •
        (x ⊗ₜ (w.map fun p => positiveDividedE D R p.1 p.2).prod) := by
  rw [triangularCoordinates, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    specializedTriangularEquiv_symm_mul, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
    AlgHom.toLinearMap_apply, torusGradedAction_apply_of_mem
      ((positiveGrading D R).mem_coarsen_of_mem (μ + ·)
        (prod_map_positiveDividedE_mem_positiveGrading w)), TensorProduct.tmul_smul]

private theorem triangularCoordinates_mul_torusToForm [DecidableEq X] (μ : X)
    (u : IntegralFormBaseChange D R) (t : TorusBaseChange D R) :
    triangularCoordinates D R μ (u * torusToForm D R R t) =
      torusWeightCharacter D R μ t • triangularCoordinates D R μ u := by
  have h : triangularCoordinates D R μ ∘ₗ LinearMap.mulRight R (torusToForm D R R t) =
      torusWeightCharacter D R μ t • triangularCoordinates D R μ := by
    refine specialized_linearMap_ext_triangular fun x s w => ?_
    obtain ⟨t', h, h'⟩ := exists_positiveToForm_mul_torusToForm w t
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply,
      triangularCoordinates_apply, mul_assoc, mul_assoc, h, ← mul_assoc (torusToForm D R R s),
      ← map_mul, triangularCoordinates_apply, map_mul, h', mul_comm, mul_smul]
  simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun h u

private theorem integralFormWeightIdeal_le_ker_triangularCoordinates [DecidableEq X] (μ : X) :
    (integralFormWeightIdeal D R μ).restrictScalars R ≤
      LinearMap.ker (triangularCoordinates D R μ) := by
  intro x hx
  rw [Submodule.restrictScalars_mem, integralFormWeightIdeal_def] at hx
  induction hx using Submodule.closure_induction with
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul_mem u x hx =>
    rw [LinearMap.mem_ker, smul_eq_mul]
    obtain ⟨y, rfl⟩ | ⟨p, rfl⟩ := hx
    · have h := triangularCoordinates_mul_torusToForm D R μ u (torusK D R y)
      rw [torusToForm_torusK, torusWeightCharacter_torusK] at h
      rw [mul_sub, map_sub, h, ← Algebra.commutes, ← Algebra.smul_def, map_smul, sub_self]
    · have h := triangularCoordinates_mul_torusToForm D R μ u (torusBinomial D R p.1 p.2.1 p.2.2)
      rw [torusToForm_torusBinomial, torusWeightCharacter_torusBinomial] at h
      rw [mul_sub, map_sub, h, ← Algebra.commutes, ← Algebra.smul_def, map_smul, sub_self]

/-- The left inverse of `x ⊗ y ↦ x y 1_μ`: the map that `triangularCoordinates` induces on
`U_R 1_μ`. -/
private noncomputable def weightQuotientCoordinates [DecidableEq X] (μ : X) :
    WeightQuotient D R μ →ₗ[R] NegativeBaseChange D R ⊗[R] PositiveBaseChange D R :=
  Submodule.liftQ (R₂ := R) (M₂ := NegativeBaseChange D R ⊗[R] PositiveBaseChange D R) _
      (triangularCoordinates D R μ) (integralFormWeightIdeal_le_ker_triangularCoordinates D R μ) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (integralFormWeightIdeal D R μ)).symm.toLinearMap

private theorem weightQuotientCoordinates_mk [DecidableEq X] (μ : X)
    (u : IntegralFormBaseChange D R) : weightQuotientCoordinates D R μ (Submodule.Quotient.mk u) =
      triangularCoordinates D R μ u := by
  rw [weightQuotientCoordinates, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]

private theorem weightQuotientCoordinates_comp_weightQuotientTriangularMap [DecidableEq X] (μ : X) :
    weightQuotientCoordinates D R μ ∘ₗ weightQuotientTriangularMap D R μ = LinearMap.id := by
  refine TensorProduct.ext (LinearMap.ext fun x => LinearMap.ext_on_range
    (Algebra.span_range_list_prod_eq_top (adjoin_range_positiveDividedE D R)) fun w => ?_)
  have h := triangularCoordinates_apply D R μ x 1 w
  simp only [map_one, one_mul, one_smul] at h
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearMap.id_apply]
  rw [weightQuotientTriangularMap_tmul, weightQuotientCoordinates_mk, h]

/-- `x ⊗ y ↦ x y 1_μ` is injective when `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`. -/
theorem weightQuotientTriangularMap_injective (μ : X) :
    Function.Injective (weightQuotientTriangularMap D R μ) := by
  classical
  exact LinearMap.injective_of_comp_eq_id _ _
    (weightQuotientCoordinates_comp_weightQuotientTriangularMap D R μ)

/-- `x ⊗ y ↦ x y 1_μ` is bijective when `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`. -/
theorem weightQuotientTriangularMap_bijective (μ : X) :
    Function.Bijective (weightQuotientTriangularMap D R μ) :=
  ⟨weightQuotientTriangularMap_injective D R μ, weightQuotientTriangularMap_surjective D R μ⟩

/-- **The triangular decomposition of `U_R 1_μ`.** When `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`,
`x ⊗ y ↦ x y 1_μ` is an isomorphism `(R ⊗ U_A⁻) ⊗ (R ⊗ U_A⁺) ≃ U_R 1_μ` of `R`-modules, for every
commutative `A`-algebra `R` and every weight `μ`. -/
noncomputable def weightQuotientTriangularEquiv (μ : X) :
    NegativeBaseChange D R ⊗[R] PositiveBaseChange D R ≃ₗ[R] WeightQuotient D R μ :=
  .ofBijective _ (weightQuotientTriangularMap_bijective D R μ)

/-- The linear map underlying `weightQuotientTriangularEquiv` is `x ⊗ y ↦ x y 1_μ`. -/
@[simp]
theorem weightQuotientTriangularEquiv_toLinearMap (μ : X) :
    (weightQuotientTriangularEquiv D R μ).toLinearMap = weightQuotientTriangularMap D R μ :=
  LinearMap.ext fun z => by
    rw [LinearEquiv.coe_toLinearMap, weightQuotientTriangularEquiv, LinearEquiv.ofBijective_apply]

/-- The coordinates of `1_μ` are `1 ⊗ 1`. -/
@[simp]
theorem weightQuotientTriangularEquiv_symm_weightGenerator (μ : X) :
    (weightQuotientTriangularEquiv D R μ).symm (weightGenerator D R μ) = 1 ⊗ₜ 1 := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientTriangularEquiv, LinearEquiv.ofBijective_apply,
    weightQuotientTriangularMap_tmul, map_one, map_one, mul_one, weightGenerator_def]

variable {D R}

@[simp]
theorem weightQuotientTriangularEquiv_tmul (μ : X) (x : NegativeBaseChange D R)
    (y : PositiveBaseChange D R) : weightQuotientTriangularEquiv D R μ (x ⊗ₜ y) =
      Submodule.Quotient.mk (negativeToForm D R R x * positiveToForm D R R y) := by
  rw [weightQuotientTriangularEquiv, LinearEquiv.ofBijective_apply,
    weightQuotientTriangularMap_tmul]

/-- The triangular coordinates of `x y 1_μ` are `x ⊗ y`. -/
@[simp]
theorem weightQuotientTriangularEquiv_symm_mk_mul (μ : X) (x : NegativeBaseChange D R)
    (y : PositiveBaseChange D R) : (weightQuotientTriangularEquiv D R μ).symm
      (Submodule.Quotient.mk (negativeToForm D R R x * positiveToForm D R R y)) = x ⊗ₜ y := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientTriangularEquiv_tmul]

end Flat

/-! ### The opposite order -/

/-- The map `y ⊗ x ↦ y x 1_μ` from `(R ⊗ U_A⁺) ⊗ (R ⊗ U_A⁻)` to `U_R 1_μ`. -/
noncomputable def weightQuotientOppositeTriangularMap (μ : X) :
    PositiveBaseChange D R ⊗[R] NegativeBaseChange D R →ₗ[R] WeightQuotient D R μ :=
  ((integralFormWeightIdeal D R μ).mkQ.restrictScalars R) ∘ₗ
    LinearMap.mul' R (IntegralFormBaseChange D R) ∘ₗ
      TensorProduct.map (positiveToForm D R R).toLinearMap (negativeToForm D R R).toLinearMap

variable {D R} in
@[simp]
theorem weightQuotientOppositeTriangularMap_tmul (μ : X) (y : PositiveBaseChange D R)
    (x : NegativeBaseChange D R) : weightQuotientOppositeTriangularMap D R μ (y ⊗ₜ x) =
      Submodule.Quotient.mk (positiveToForm D R R y * negativeToForm D R R x) := by
  simp [weightQuotientOppositeTriangularMap]

/-- The Chevalley involution carries `x ⊗ y ↦ x y 1_(-μ)` to `y ⊗ x ↦ y x 1_μ`. -/
theorem weightQuotientOppositeTriangularMap_eq (μ : X) :
    weightQuotientOppositeTriangularMap D R μ =
      (weightQuotientChevalleyEquiv D R μ).symm.toLinearMap ∘ₗ
        weightQuotientTriangularMap D R (-μ) ∘ₗ
          (TensorProduct.congr (positiveEquivNegative D R).toLinearEquiv
            (positiveEquivNegative D R).symm.toLinearEquiv).toLinearMap := by
  refine TensorProduct.ext' fun y x => ?_
  simp

/-- The products `y x 1_μ`, with `y` and `x` in the images of `R ⊗ U_A⁺` and `R ⊗ U_A⁻`, span
`U_R 1_μ`. -/
theorem weightQuotientOppositeTriangularMap_surjective (μ : X) :
    Function.Surjective (weightQuotientOppositeTriangularMap D R μ) := by
  rw [weightQuotientOppositeTriangularMap_eq, LinearMap.coe_comp, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.surjective _).comp
    ((weightQuotientTriangularMap_surjective D R (-μ)).comp (LinearEquiv.surjective _))

section Flat

variable [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D (FractionRing ℤ[T;T⁻¹]))]

/-- `y ⊗ x ↦ y x 1_μ` is injective when `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`. -/
theorem weightQuotientOppositeTriangularMap_injective (μ : X) :
    Function.Injective (weightQuotientOppositeTriangularMap D R μ) := by
  rw [weightQuotientOppositeTriangularMap_eq, LinearMap.coe_comp, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp
    ((weightQuotientTriangularMap_injective D R (-μ)).comp (LinearEquiv.injective _))

/-- `y ⊗ x ↦ y x 1_μ` is bijective when `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`. -/
theorem weightQuotientOppositeTriangularMap_bijective (μ : X) :
    Function.Bijective (weightQuotientOppositeTriangularMap D R μ) :=
  ⟨weightQuotientOppositeTriangularMap_injective D R μ,
    weightQuotientOppositeTriangularMap_surjective D R μ⟩

/-- **The triangular decomposition of `U_R 1_μ` in the opposite order.** When `U_A⁺` is flat over
`A = ℤ[v, v⁻¹]`, `y ⊗ x ↦ y x 1_μ` is an isomorphism `(R ⊗ U_A⁺) ⊗ (R ⊗ U_A⁻) ≃ U_R 1_μ` of
`R`-modules, for every commutative `A`-algebra `R` and every weight `μ`. -/
noncomputable def weightQuotientOppositeTriangularEquiv (μ : X) :
    PositiveBaseChange D R ⊗[R] NegativeBaseChange D R ≃ₗ[R] WeightQuotient D R μ :=
  .ofBijective _ (weightQuotientOppositeTriangularMap_bijective D R μ)

/-- The linear map underlying `weightQuotientOppositeTriangularEquiv` is `y ⊗ x ↦ y x 1_μ`. -/
@[simp]
theorem weightQuotientOppositeTriangularEquiv_toLinearMap (μ : X) :
    (weightQuotientOppositeTriangularEquiv D R μ).toLinearMap =
      weightQuotientOppositeTriangularMap D R μ :=
  LinearMap.ext fun z => by
    rw [LinearEquiv.coe_toLinearMap, weightQuotientOppositeTriangularEquiv,
      LinearEquiv.ofBijective_apply]

/-- The coordinates of `1_μ` are `1 ⊗ 1`. -/
@[simp]
theorem weightQuotientOppositeTriangularEquiv_symm_weightGenerator (μ : X) :
    (weightQuotientOppositeTriangularEquiv D R μ).symm (weightGenerator D R μ) = 1 ⊗ₜ 1 := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientOppositeTriangularEquiv,
    LinearEquiv.ofBijective_apply, weightQuotientOppositeTriangularMap_tmul, map_one, map_one,
    mul_one, weightGenerator_def]

variable {D R}

@[simp]
theorem weightQuotientOppositeTriangularEquiv_tmul (μ : X) (y : PositiveBaseChange D R)
    (x : NegativeBaseChange D R) : weightQuotientOppositeTriangularEquiv D R μ (y ⊗ₜ x) =
      Submodule.Quotient.mk (positiveToForm D R R y * negativeToForm D R R x) := by
  rw [weightQuotientOppositeTriangularEquiv, LinearEquiv.ofBijective_apply,
    weightQuotientOppositeTriangularMap_tmul]

/-- The coordinates of `y x 1_μ` in the opposite order are `y ⊗ x`. -/
@[simp]
theorem weightQuotientOppositeTriangularEquiv_symm_mk_mul (μ : X) (y : PositiveBaseChange D R)
    (x : NegativeBaseChange D R) : (weightQuotientOppositeTriangularEquiv D R μ).symm
      (Submodule.Quotient.mk (positiveToForm D R R y * negativeToForm D R R x)) = y ⊗ₜ x := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientOppositeTriangularEquiv_tmul]

end Flat

end TauCeti.QuantizedEnvelopingAlgebra
