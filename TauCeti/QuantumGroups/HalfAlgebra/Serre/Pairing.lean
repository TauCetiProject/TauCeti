/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Hopf
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Kernel

import TauCeti.Algebra.FreeAlgebra
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Coproduct adjointness of the pairing on the Serre half

The left skew derivative on the first tensor factor commutes with the braided coproduct.
Consequently multiplication is adjoint to the coproduct for the pullback of Lusztig's form,
and the coproduct sends the comparison kernel to zero after projection in both factors.

See G. Lusztig, *Introduction to Quantum Groups*, §1.2, for the tensor pairing identity.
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
local notation "T" => BraidedTensorProduct K G G χ
local notation "L" => fun i => SigmaDerivation.toLinearMap (halfSerreRemove D q hfac i)
local notation "θ" => halfSerreGenerator D q
local notation "p" => halfSerreToHalf D q hfac
local notation "B" => halfPairing (cartanBraiding D q) (cartanBraiding_symm D q)

private theorem halfSerreRemove_rTensor_mul_comul_generator (i j : I) (z : T) :
    (L i).rTensor H (((C) (θ j) * z).toTensorProduct) =
      (if i = j then 1 else 0 : K) • z.toTensorProduct +
        cartanBraiding D q i j •
          (((C) (θ j) * U ((L i).rTensor H z.toTensorProduct)).toTensorProduct) := by
  induction z using BraidedTensorProduct.inductionOn with
  | tmul a b =>
    have hψ : (GradedAlgebra.rescale G (χ (Finsupp.single j 1))).toAlgHom =
        halfSerreScale D q (cartanBraiding D q j) := by
      rw [rescale_halfSerreGradedPiece]
      congr
      funext k
      exact cartanBicharacter_mk0_single_single D q hq j k
    have hσ : halfSerreScale D q (cartanBraiding D q i) (θ j) =
        cartanBraiding D q i j • θ j := halfSerreScale_generator _ _
    have hi := halfSerreGenerator_mem_halfSerreGradedPiece D q j
    have hleft (a' b' : H) :
        (C) (θ j) * tmul G G χ a' b' =
          tmul G G χ (θ j * a') b' +
            tmul G G χ (halfSerreScale D q (cartanBraiding D q j) a') (θ j * b') := by
      rw [halfSerreComul_generator, add_mul, tmul_mul_tmul_of_mem_left G G χ _
        (SetLike.one_mem_graded G), tmul_mul_tmul_of_mem_left G G χ _ hi]
      simp only [AddChar.map_zero_eq_one, map_one, one_mul]
      rw [← GradedAlgHom.coe_toAlgHom, ← GradedAlgHom.coe_toAlgHom, hψ]
      simp
    simp only [toTensorProduct_tmul, LinearMap.rTensor_tmul, SigmaDerivation.coe_toLinearMap,
      ofLinearEquiv_apply, of_tmul, hleft, toTensorProduct_add, map_add]
    rw [SigmaDerivation.leibniz, halfSerreRemove_generator, hσ, smul_mul_assoc,
      halfSerreRemove_halfSerreScale, cartanBraiding_symm D q j i]
    simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', smul_add]
    by_cases hij : i = j
    · simp only [ite_eq_left hij, one_mul, one_smul]
      abel
    · simp [hij]
  | add z w hz hw =>
    simp only [toTensorProduct_add, map_add, mul_add, smul_add, hz, hw]
    abel

/-- The left skew derivative on the first factor of the Serre coproduct equals the coproduct
of the left skew derivative. -/
theorem halfSerreRemove_rTensor_comul (i : I) (x : H) :
    let := halfSerreCoalgebra D q hq hfac
    (L i).rTensor H (Coalgebra.comul (R := K) x) =
      Coalgebra.comul (R := K) (halfSerreRemove D q hfac i x) := by
  obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q x
  simp only [halfSerreCoalgebra_comul]
  induction x using FreeAlgebra.induction_ι_mul with
  | one =>
    simp only [map_one, toTensorProduct_one_eq_tmul, LinearMap.rTensor_tmul,
      SigmaDerivation.coe_toLinearMap, SigmaDerivation.map_one, TensorProduct.zero_tmul, map_zero,
      toTensorProduct_zero]
  | smul a x hx => simp only [map_smul, toTensorProduct_smul, hx]
  | add x y hx hy => simp only [map_add, toTensorProduct_add, hx, hy]
  | ι_mul j x hx =>
    simp only [map_mul, halfSerreMk_ι, halfSerreRemove_rTensor_mul_comul_generator, hx,
      SigmaDerivation.leibniz, halfSerreRemove_generator, halfSerreScale_generator,
      smul_mul_assoc, map_add, map_smul, toTensorProduct_add, toTensorProduct_smul]
    by_cases hij : i = j
    · simp only [ite_eq_left hij, one_smul, one_mul, map_one,
        ofLinearEquiv_apply, of_toTensorProduct]
      exact add_comm _ _
    · simp [hij]

private theorem halfPairing_tmul_one (y : H) (t : H ⊗[K] H) :
    (B).tmul B (1 ⊗ₜ[K] p y) (TensorProduct.map (p).toLinearMap (p).toLinearMap t) =
      B (p y) (p ((TensorProduct.lid K H)
        ((halfSerreAugmentation D q).toLinearMap.rTensor H t))) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [halfPairing_one_left, smul_eq_mul, mul_comm]
  | add s t hs ht => simp only [map_add, hs, ht]

private theorem halfPairing_tmul_generator_mul (i : I) (x y : H) (t : H ⊗[K] H) :
    (B).tmul B (p (θ i * x) ⊗ₜ[K] p y) (TensorProduct.map (p).toLinearMap (p).toLinearMap t) =
      (B).tmul B (p x ⊗ₜ[K] p y)
        (TensorProduct.map (p).toLinearMap (p).toLinearMap ((L i).rTensor H t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp [halfPairing_generator_mul_left, halfRemove_halfSerreToHalf]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Pulling Lusztig's form back to the Serre presentation makes multiplication adjoint to
the braided coproduct against the tensor product of the forms. -/
theorem halfPairing_halfSerreToHalf_mul (x y z : H) :
    let := halfSerreCoalgebra D q hq hfac
    B (p (x * y)) (p z) = (B).tmul B (p x ⊗ₜ[K] p y)
      (TensorProduct.map (p).toLinearMap (p).toLinearMap (Coalgebra.comul (R := K) z)) := by
  let := halfSerreCoalgebra D q hq hfac
  obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q x
  induction x using FreeAlgebra.induction_ι_mul generalizing z with
  | one =>
    simp only [map_one, one_mul, halfPairing_tmul_one]
    have h := Coalgebra.rTensor_counit_comul (R := K) z
    have hc : (Coalgebra.counit (R := K) : H →ₗ[K] K) =
        (halfSerreAugmentation D q).toLinearMap :=
      LinearMap.ext (halfSerreCoalgebra_counit D q hq hfac)
    rw [hc] at h
    rw [h, TensorProduct.lid_tmul, one_smul]
  | smul a x hx =>
    simp only [map_smul, smul_mul_assoc, ← TensorProduct.smul_tmul', LinearMap.smul_apply, hx]
  | add x x' hx hx' =>
    simp only [map_add, add_mul, TensorProduct.add_tmul, LinearMap.add_apply, hx, hx']
  | ι_mul i x hx =>
    simp only [map_mul (halfSerreMk D q), halfSerreMk_ι, mul_assoc]
    rw [halfPairing_tmul_generator_mul, halfSerreRemove_rTensor_comul, ← hx]
    simp [halfPairing_generator_mul_left, halfRemove_halfSerreToHalf]

/-- The Serre coproduct of a comparison-kernel vector vanishes after passing to Lusztig's
half in both tensor factors. -/
theorem map_halfSerreToHalf_comul_eq_zero (x : H) (hx : p x = 0) :
    let := halfSerreCoalgebra D q hq hfac
    TensorProduct.map (p).toLinearMap (p).toLinearMap (Coalgebra.comul (R := K) x) = 0 := by
  let := halfSerreCoalgebra D q hq hfac
  apply tensor_eq_zero_of_forall_lid_map_eq_zero B B (halfPairing_nondegenerate _ _).2
    (halfPairing_nondegenerate _ _).2
  intro u v
  obtain ⟨a, rfl⟩ := halfSerreToHalf_surjective D q hfac u
  obtain ⟨b, rfl⟩ := halfSerreToHalf_surjective D q hfac v
  have he (t : _ ⊗[K] _) :
      (TensorProduct.lid K K) (TensorProduct.map (B (p a)) (B (p b)) t) =
        (B).tmul B (p a ⊗ₜ[K] p b) t := by
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp [smul_eq_mul, mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [he, ← halfPairing_halfSerreToHalf_mul D q hq hfac, hx, map_zero]

end TauCeti
