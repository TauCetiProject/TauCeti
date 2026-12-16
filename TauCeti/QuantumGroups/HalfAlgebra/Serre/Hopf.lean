/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Antipode
public import TauCeti.QuantumGroups.HalfAlgebra.Braiding
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Coproduct

import TauCeti.Algebra.FreeAlgebra

/-!
# The underlying coalgebra and antipode of the Serre half

The Cartan-braided coproduct and the augmentation define an ordinary coalgebra on the
Serre half. The weighted reversal is its two-sided convolution inverse of the identity
with respect to multiplication of the Serre half. The calculation uses the primitive
generator coproduct and the twisted reversed-product rule.

See G. Lusztig, *Introduction to Quantum Groups*, §1.2, for the twisted coproduct.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

open BraidedTensorProduct

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
variable (D : CartanDatum I X Y) (q : K) (hq : q ≠ 0)
variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

local notation "H" => HalfSerre D q
local notation "G" => halfSerreGradedPiece D q
local notation "χ" => cartanBicharacter D.toSymmetrizableDatum (Units.mk0 q hq)
local notation "C" => halfSerreComul D q χ (cartanBicharacter_mk0_single_single D q hq) hfac
local notation "U" => ofLinearEquiv G G χ
local notation "Δ" =>
  LinearMap.comp (LinearEquiv.toLinearMap (LinearEquiv.symm U))
    (AlgHom.toLinearMap (GradedAlgHom.toAlgHom C))
local notation "ε" => halfSerreAugmentation D q
local notation "S" => halfSerreAntipode D q
local notation "θ" => halfSerreGenerator D q

private theorem halfSerreCoalgebra_coassoc (x : H) :
    TensorProduct.assoc K H H H ((Δ).rTensor H (Δ x)) = (Δ).lTensor H (Δ x) := by
  have h := DFunLike.congr_fun
    (halfSerreComul_coassoc D q χ (cartanBicharacter_mk0_single_single D q hq) hfac) x
  have h' := congrArg (fun z => z.toTensorProduct) h
  simp only [GradedAlgHom.comp_apply, toTensorProduct_assocGraded, toTensorProduct_mapGraded,
    GradedAlgHom.id_toAlgHom, AlgHom.toLinearMap_id] at h'
  rw [LinearMap.rTensor_comp_apply, LinearMap.lTensor_comp_apply]
  have h'' := (((U).lTensor H).symm_apply_eq.mpr h'.symm).symm
  rw [← LinearEquiv.coe_rTensor, ← LinearEquiv.coe_lTensor]
  rw [← ofLinearEquiv_symm_apply G G χ (C x)] at h''
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_lTensor,
    LinearMap.rTensor_def, LinearMap.lTensor_def, AlgHom.toLinearMap_apply,
    GradedAlgHom.coe_toAlgHom] using h''

private theorem halfSerreCoalgebra_counit_left (x : H) :
    (TensorProduct.lid K H) ((ε).toLinearMap.rTensor H (Δ x)) = x := by
  let f := augmentLeft G G χ ε (fun _ _ hν hx =>
    halfSerreAugmentation_eq_zero_of_mem D q hν hx)
  have he (z : BraidedTensorProduct K G G χ) :
      (TensorProduct.lid K H) ((ε).toLinearMap.rTensor H z.toTensorProduct) = f z := by
    induction z using BraidedTensorProduct.inductionOn with
    | tmul a b => simp [f]
    | add z w hz hw => simp [hz, hw]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ofLinearEquiv_symm_apply, he]
  exact DFunLike.congr_fun
    (augmentLeft_comp_halfSerreComul D q χ (cartanBicharacter_mk0_single_single D q hq) hfac) x

private theorem halfSerreCoalgebra_counit_right (x : H) :
    (TensorProduct.rid K H) ((ε).toLinearMap.lTensor H (Δ x)) = x := by
  let f := augmentRight G G χ ε (fun _ _ hν hx =>
    halfSerreAugmentation_eq_zero_of_mem D q hν hx)
  have he (z : BraidedTensorProduct K G G χ) :
      (TensorProduct.rid K H) ((ε).toLinearMap.lTensor H z.toTensorProduct) = f z := by
    induction z using BraidedTensorProduct.inductionOn with
    | tmul a b => simp [f]
    | add z w hz hw => simp [hz, hw]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ofLinearEquiv_symm_apply, he]
  exact DFunLike.congr_fun
    (augmentRight_comp_halfSerreComul D q χ (cartanBicharacter_mk0_single_single D q hq) hfac) x

/-- The coalgebra underlying the Cartan-braided Serre half, with counit the augmentation. -/
@[instance_reducible]
def halfSerreCoalgebra : Coalgebra K H where
  comul := Δ
  counit := (ε).toLinearMap
  coassoc := LinearMap.ext (halfSerreCoalgebra_coassoc D q hq hfac)
  rTensor_counit_comp_comul := LinearMap.ext fun x => (TensorProduct.lid K H).injective <| by
    simpa using halfSerreCoalgebra_counit_left D q hq hfac x
  lTensor_counit_comp_comul := LinearMap.ext fun x => (TensorProduct.rid K H).injective <| by
    simpa using halfSerreCoalgebra_counit_right D q hq hfac x

/-- The underlying comultiplication is obtained by forgetting the twist on the tensor square. -/
theorem halfSerreCoalgebra_comul (x : H) :
    let := halfSerreCoalgebra D q hq hfac
    Coalgebra.comul (R := K) x = (C x).toTensorProduct :=
  ofLinearEquiv_symm_apply G G χ (C x)

/-- The counit of the Serre coalgebra is the augmentation. -/
@[simp] theorem halfSerreCoalgebra_counit (x : H) :
    let := halfSerreCoalgebra D q hq hfac
    Coalgebra.counit (R := K) x = ε x := (rfl)

private theorem halfSerreAntipode_mul_generator_left (i : I)
    (z : BraidedTensorProduct K G G χ) :
    (TensorProduct.lift (LinearMap.mul K H) ∘ₗ (S).rTensor H)
      (((tmul G G χ (θ i) 1 + tmul G G χ 1 (θ i)) * z).toTensorProduct) = 0 := by
  simp only [LinearMap.comp_apply]
  induction z using BraidedTensorProduct.inductionOn with
  | tmul a b =>
    induction a using DirectSum.Decomposition.inductionOn G with
    | zero => simp
    | add a a' ha ha' => simp [add_tmul, mul_add, ha, ha']
    | @homogeneous μ a =>
      have hi := halfSerreGenerator_mem_halfSerreGradedPiece D q i
      rw [add_mul, tmul_mul_tmul_of_mem G G χ _ (SetLike.one_mem_graded G) a.property,
        tmul_mul_tmul_of_mem G G χ _ hi a.property]
      simp [halfSerreAntipode_mul_of_mem D q hq hi a.property, cartanBicharacter_apply,
        mul_assoc]
  | add z w hz hw => simp [mul_add, hz, hw]

/-- Multiplication after applying the braided antipode to the first coproduct factor
is the counit followed by the unit. -/
theorem halfSerreAntipode_rTensor_comul (x : H) :
    let := halfSerreCoalgebra D q hq hfac
    TensorProduct.lift (LinearMap.mul K H)
        ((S).rTensor H (Coalgebra.comul (R := K) x)) = ε x • (1 : H) := by
  obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q x
  simp only [halfSerreCoalgebra_comul]
  induction x using FreeAlgebra.induction_ι_mul with
  | one =>
    simp only [map_one, toTensorProduct_one_eq_tmul, LinearMap.rTensor_tmul,
      halfSerreAntipode_one, TensorProduct.lift.tmul, one_smul]
    exact one_mul (1 : H)
  | smul a x hx => simp only [map_smul, toTensorProduct_smul, hx, smul_smul, smul_eq_mul]
  | add x y hx hy => simp only [map_add, toTensorProduct_add, hx, hy, add_smul]
  | ι_mul i x _ =>
    simpa using halfSerreAntipode_mul_generator_left D q hq i (C (halfSerreMk D q x))

private theorem halfSerreAntipode_mul_generator_right (i : I)
    (z : BraidedTensorProduct K G G χ) :
    TensorProduct.lift (LinearMap.mul K H) ((S).lTensor H
      ((z * (tmul G G χ (θ i) 1 + tmul G G χ 1 (θ i))).toTensorProduct)) = 0 := by
  induction z using BraidedTensorProduct.inductionOn with
  | tmul a b =>
    induction b using DirectSum.Decomposition.inductionOn G with
    | zero => simp
    | add b b' hb hb' => simp [tmul_add, add_mul, hb, hb']
    | @homogeneous μ b =>
      have hi := halfSerreGenerator_mem_halfSerreGradedPiece D q i
      rw [mul_add, tmul_mul_tmul_of_mem G G χ _ b.property hi,
        tmul_mul_tmul_of_mem G G χ _ b.property (SetLike.one_mem_graded G)]
      simp [halfSerreAntipode_mul_of_mem D q hq b.property hi, cartanBicharacter_apply,
        mul_assoc]
  | add z w hz hw => simp [add_mul, hz, hw]

/-- Multiplication after applying the braided antipode to the second coproduct factor
is the counit followed by the unit. -/
theorem halfSerreAntipode_lTensor_comul (x : H) :
    let := halfSerreCoalgebra D q hq hfac
    TensorProduct.lift (LinearMap.mul K H)
        ((S).lTensor H (Coalgebra.comul (R := K) x)) = ε x • (1 : H) := by
  simp only [halfSerreCoalgebra_comul]
  have hword (w : List I) :
      TensorProduct.lift (LinearMap.mul K H)
        ((S).lTensor H ((C ((w.map θ).prod)).toTensorProduct)) = ε ((w.map θ).prod) • (1 : H) := by
    rcases w.eq_nil_or_concat' with rfl | ⟨w, i, rfl⟩
    · simp only [List.map_nil, List.prod_nil, map_one, toTensorProduct_one_eq_tmul,
        LinearMap.lTensor_tmul, halfSerreAntipode_one, TensorProduct.lift.tmul, one_smul]
      exact one_mul (1 : H)
    · simpa using halfSerreAntipode_mul_generator_right D q hq i (C ((w.map θ).prod))
  induction x using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | add x y hx hy => simp only [map_add, toTensorProduct_add, hx, hy, add_smul]
  | @homogeneous μ x =>
    obtain ⟨x, hx⟩ := x
    induction hx using GradedAlgebra.wordSpan_induction with
    | word w _ => exact hword w
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, toTensorProduct_add, hx, hy, add_smul]
    | smul a x _ hx => simp only [map_smul, toTensorProduct_smul, hx, smul_smul, smul_eq_mul]

end TauCeti
