/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.Algebra.FreeAlgebra
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Verma

/-!
# The coproduct action of the negative half on a vector

Let `f` be the half algebra of a Cartan datum, let `V` be a module over
`U = QuantizedEnvelopingAlgebra D q` and let `u ∈ V`. This file defines a linear map
`y = halfTensorMap hq u : f → f ⊗ V` by `y(1) = 1 ⊗ u` and

`y(θⱼ x) = (θⱼ ⊗ Kⱼ⁻¹ + 1 ⊗ Fⱼ) y(x)`.

It is the action of `U⁻` through the coproduct on the vector `1 ⊗ u`, where `f` is regarded as the
Verma module of highest weight `0`. The component of `y(x)` in `f₀ ⊗ V = V` is `x⁻ u`.

If `u` is a highest-weight vector, `y` compares Lusztig's form on `f` with a contravariant form on
`V`: it is an isometry from `f` to `f ⊗ V`. The components of `y(x)` in the other degrees of `f` are
the error terms in this comparison.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.halfTensorMap`: the map `y`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.halfTensorMap_one`,
  `TauCeti.QuantizedEnvelopingAlgebra.halfTensorMap_generator_mul`: the recursion.
* `TauCeti.QuantizedEnvelopingAlgebra.lid_halfAugmentation_halfTensorMap`: the component in degree
  zero.
* `TauCeti.QuantizedEnvelopingAlgebra.rTensor_halfRemoveRight_halfTensorMap`: the right skew
  derivatives act on the first factor by `(Rᵢ ⊗ 1) y(x) = q^(-(αᵢ, λ)) y(Rᵢ x)` if `u ∈ V_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.tmul_halfTensorMap_halfTensorMap`: the isometry.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 1 and 3.
-/

public section

open Module TauCeti.BialgebraModule
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {V : Type*} [AddCommGroup V] [Module K V] [Module (QuantizedEnvelopingAlgebra D q) V]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) V]

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "N" => VermaModule D q (0 : X)

/-! ### The definition -/

private theorem negativeHalfEquiv_symm_f_smul (hq : q ≠ 0) (j : ι) (n : N) :
    (VermaModule.negativeHalfEquiv hq 0).symm (f D q j • n) =
      θ j * (VermaModule.negativeHalfEquiv hq 0).symm n := by
  obtain ⟨x, rfl⟩ := (VermaModule.negativeHalfEquiv hq 0).surjective n
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_apply]
  simp [mul_smul]

/-- The map `y : f → f ⊗ V` with `y(1) = 1 ⊗ u` and `y(θⱼ x) = (θⱼ ⊗ Kⱼ⁻¹ + 1 ⊗ Fⱼ) y(x)`. -/
noncomputable def halfTensorMap (hq : q ≠ 0) (u : V) : H →ₗ[K] H ⊗[K] V :=
  (VermaModule.negativeHalfEquiv hq 0).symm.toLinearMap.rTensor V ∘ₗ
    (tensorEquiv K U N V).toLinearMap ∘ₗ negativeHalfSmul (tmul K U (vermaVector D q 0) u)

private theorem halfTensorMap_apply (hq : q ≠ 0) (u : V) (x : H) :
    halfTensorMap hq u x = (VermaModule.negativeHalfEquiv hq 0).symm.toLinearMap.rTensor V
      (tensorEquiv K U N V (negativeHalf D q x • tmul K U (vermaVector D q 0) u)) := by
  simp [halfTensorMap]

@[simp] theorem halfTensorMap_one (hq : q ≠ 0) (u : V) :
    halfTensorMap (D := D) hq u 1 = 1 ⊗ₜ u := by
  have h1 : (VermaModule.negativeHalfEquiv hq 0).symm (vermaVector D q 0) = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    simp
  simp [halfTensorMap_apply, h1]

/-- The operator `θⱼ ⊗ Kⱼ⁻¹ + 1 ⊗ Fⱼ` on `f ⊗ V`. -/
private noncomputable def lowering (j : ι) : H ⊗[K] V →ₗ[K] H ⊗[K] V :=
  TensorProduct.map (LinearMap.mulLeft K (θ j)) (Algebra.lsmul K K V (simpleKInv D q j)) +
    (Algebra.lsmul K K V (f D q j)).lTensor H

@[simp] private theorem lowering_tmul (j : ι) (x : H) (v : V) :
    lowering (D := D) (q := q) j (x ⊗ₜ[K] v) =
      (θ j * x) ⊗ₜ (simpleKInv D q j • v) + x ⊗ₜ (f D q j • v) := by
  simp [lowering]

private theorem halfTensorMap_generator_mul' (hq : q ≠ 0) (u : V) (j : ι) (x : H) :
    halfTensorMap hq u (θ j * x) = lowering j (halfTensorMap hq u x) := by
  rw [halfTensorMap_apply, halfTensorMap_apply, map_mul, negativeHalf_generator, mul_smul]
  induction negativeHalf D q x • tmul K U (vermaVector D q 0) u using
    Tensor.inductionOn with
  | htmul n v => simp [negativeHalfEquiv_symm_f_smul]
  | hadd s t hs ht => rw [smul_add, map_add, map_add, hs, ht, ← map_add, ← map_add, ← map_add]

/-- `y(θⱼ x) = (θⱼ ⊗ Kⱼ⁻¹ + 1 ⊗ Fⱼ) y(x)`. -/
theorem halfTensorMap_generator_mul (hq : q ≠ 0) (u : V) (j : ι) (x : H) :
    halfTensorMap hq u (θ j * x) =
      TensorProduct.map (LinearMap.mulLeft K (θ j)) (Algebra.lsmul K K V (simpleKInv D q j))
          (halfTensorMap hq u x) +
        (Algebra.lsmul K K V (f D q j)).lTensor H (halfTensorMap hq u x) := by
  rw [halfTensorMap_generator_mul', lowering, LinearMap.add_apply]

/-- Induction on the half algebra by left multiplication with generators. -/
private theorem half_induction {motive : H → Prop} (one : motive 1)
    (smul : ∀ (c : K) x, motive x → motive (c • x))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ j x, motive x → motive (θ j * x)) (x : H) : motive x := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simpa using one
  | smul c x hx => rw [map_smul]; exact smul c _ hx
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | ι_mul j x hx => rw [map_mul, halfMk_ι]; exact mul j _ hx

/-- The component of `y(x)` in `f₀ ⊗ V = V` is `x⁻ u`. -/
theorem lid_halfAugmentation_halfTensorMap (hq : q ≠ 0) (u : V) (x : H) :
    TensorProduct.lid K V ((halfAugmentation χ hχ).toLinearMap.rTensor V (halfTensorMap hq u x)) =
      negativeHalf D q x • u := by
  induction x using half_induction with
  | one => simp
  | smul c x hx => rw [map_smul, map_smul, map_smul, hx, map_smul, smul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | mul j x hx =>
    rw [halfTensorMap_generator_mul', map_mul, negativeHalf_generator, mul_smul, ← hx]
    induction halfTensorMap hq u x using TensorProduct.inductionOn with
    | tmul a v => simp [smul_comm (f D q j)]
    | add s t hs ht => simp only [map_add, hs, ht, smul_add]

/-! ### The right skew derivatives -/

section Weight

variable {lam : X} {u : V} (hu : u ∈ weightSpace D q V lam)
include hu

/-- The scaling of the first factor by the degree and `Kᵢ⁻¹` on the second factor act on `y(x)` by
the scaling of `x`, up to a constant. -/
private theorem map_halfScale_halfTensorMap (hq : q ≠ 0) (i : ι) (x : H) :
    TensorProduct.map (halfScale χ hχ (χ i)).toLinearMap (Algebra.lsmul K K V (simpleKInv D q i))
        (halfTensorMap hq u x) =
      q ^ (-D.pairing lam (D.simpleTorus i)) • halfTensorMap hq u (halfScale χ hχ (χ i) x) := by
  have hc (j : ι) : q ^ (-D.pairing (D.root j) (-D.simpleTorus i)) = χ i j := by
    rw [← torusScale_neg_simpleTorus, torusScale_apply]
  induction x using half_induction with
  | one =>
    simp only [halfTensorMap_one, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one,
      Algebra.lsmul_coe]
    rw [simpleKInv_def, mem_weightSpace.mp hu, map_neg, TensorProduct.tmul_smul]
  | smul c x hx => simp only [map_smul, hx, smul_comm c]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | mul j x hx =>
    rw [halfTensorMap_generator_mul', map_mul (halfScale χ hχ (χ i)), halfScale_generator,
      smul_mul_assoc, map_smul, halfTensorMap_generator_mul', smul_comm, ← map_smul (lowering j),
      ← hx]
    induction halfTensorMap hq u x using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [lowering_tmul, map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_mul,
        halfScale_generator, Algebra.lsmul_coe, smul_add, smul_mul_assoc, TensorProduct.smul_tmul',
        ← mul_smul]
      congr 1
      · rw [simpleKInv_def, simpleKInv_def, k_mul_k, k_mul_k, add_comm]
      · rw [simpleKInv_def, k_mul_f, hc, smul_assoc, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
    | add s t hs ht => simp only [map_add, hs, ht, smul_add]

/-- **The right skew derivatives on `y(x)`.** For `u ∈ V_λ`,
`(Rᵢ ⊗ 1) y(x) = q^(-(αᵢ, λ)) y(Rᵢ x)`. -/
theorem rTensor_halfRemoveRight_halfTensorMap (hq : q ≠ 0) (i : ι) (x : H) :
    (halfRemoveRight χ hχ i).rTensor V (halfTensorMap hq u x) =
      q ^ (-D.pairing lam (D.simpleTorus i)) • halfTensorMap hq u (halfRemoveRight χ hχ i x) := by
  induction x using half_induction with
  | one => simp
  | smul c x hx => simp only [map_smul, hx, smul_comm c]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | mul j x hx =>
    have key (s : H ⊗[K] V) : (halfRemoveRight χ hχ i).rTensor V (lowering j s) =
        lowering j ((halfRemoveRight χ hχ i).rTensor V s) + if i = j then
          TensorProduct.map (halfScale χ hχ (χ i)).toLinearMap
            (Algebra.lsmul K K V (simpleKInv D q i)) s else 0 := by
      induction s using TensorProduct.inductionOn with
      | tmul a v =>
        rcases eq_or_ne i j with rfl | hij
        · simp [halfRemoveRight_mul, TensorProduct.add_tmul]
          abel
        · simp [halfRemoveRight_mul, hij]
      | add s t hs ht =>
        simp only [map_add, hs, ht]
        split_ifs <;> abel
    rw [halfTensorMap_generator_mul', key, hx, halfRemoveRight_mul, halfRemoveRight_generator,
      map_add, halfTensorMap_generator_mul', map_smul, smul_add]
    split_ifs with hij
    · rw [map_halfScale_halfTensorMap hu, one_mul]
    · simp

end Weight

/-! ### The isometry -/

/-- The operator `cᵢ Lᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ qᵢ Kᵢ⁻¹ Eᵢ` on `f ⊗ V`, with `cᵢ = (1 - qᵢ⁻²)⁻¹`. -/
private noncomputable def raising (i : ι) : H ⊗[K] V →ₗ[K] H ⊗[K] V :=
  (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ • TensorProduct.map (halfRemove χ hχ i).toLinearMap
      (Algebra.lsmul K K V (simpleKInv D q i)) +
    (Algebra.lsmul K K V (q ^ D.symmetrizer i • (simpleKInv D q i * e D q i))).lTensor H

private theorem raising_tmul (i : ι) (a : H) (v : V) :
    raising (D := D) (q := q) i (a ⊗ₜ[K] v) =
      (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ •
          (halfRemove χ hχ i a ⊗ₜ (simpleKInv D q i • v)) +
        a ⊗ₜ (q ^ D.symmetrizer i • simpleKInv D q i • e D q i • v) := by
  simp [raising]

/-- `Kᵢ⁻¹ Eᵢ Fⱼ` in terms of `Fⱼ Kᵢ⁻¹ Eᵢ`. -/
private theorem smul_simpleKInv_mul_e_mul_f (hq : q ≠ 0) (i j : ι) :
    q ^ D.symmetrizer i • (simpleKInv D q i * e D q i * f D q j) =
      χ i j • q ^ D.symmetrizer i • (f D q j * (simpleKInv D q i * e D q i)) + if i = j then
        (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ • (1 - simpleKInv D q i * simpleKInv D q i)
      else 0 := by
  have hqi : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  have hc : q ^ D.symmetrizer i * (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ =
      (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ := by
    rw [show q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ =
      q ^ D.symmetrizer i * (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹) by field_simp, mul_inv,
      mul_inv_cancel_left₀ hqi]
  rw [mul_assoc, sub_eq_iff_eq_add'.mp (e_mul_f_sub_f_mul_e D q i j), mul_add, smul_add,
    ← mul_assoc (simpleKInv D q i), simpleKInv_mul_f, smul_mul_assoc, smul_comm (χ i j),
    cartanBraiding_apply, mul_assoc]
  congr 1
  split_ifs
  · rw [mul_smul_comm, smul_smul, hc, mul_sub, simpleKInv_mul_simpleK]
  · simp

/-- The commutation rule of `cᵢ Lᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ qᵢ Kᵢ⁻¹ Eᵢ` and `θⱼ ⊗ Kⱼ⁻¹ + 1 ⊗ Fⱼ`. -/
private theorem lowering_comm (hq : q ≠ 0) (i j : ι) (s : H ⊗[K] V) :
    raising i (lowering j s) = χ i j • lowering j (raising i s) +
      if i = j then (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ • s else 0 := by
  induction s using TensorProduct.inductionOn with
  | add s t hs ht =>
    simp only [map_add, hs, ht, smul_add]
    split_ifs <;> abel
  | tmul a v =>
    have h1 (v : V) : simpleKInv D q i • simpleKInv D q j • v =
        simpleKInv D q j • simpleKInv D q i • v := by
      rw [← mul_smul, ← mul_smul, (commute_simpleKInv_simpleKInv D q i j).eq]
    have h2 : simpleKInv D q i • e D q i • simpleKInv D q j • v =
        χ i j • simpleKInv D q j • simpleKInv D q i • e D q i • v := by
      rw [← mul_smul (e D q i), e_mul_simpleKInv, smul_assoc, smul_comm, mul_smul, h1,
        cartanBraiding_symm, cartanBraiding_apply]
    have h3 : simpleKInv D q i • f D q j • v = χ i j • f D q j • simpleKInv D q i • v := by
      rw [← mul_smul, simpleKInv_mul_f, smul_assoc, mul_smul, cartanBraiding_apply]
    have h4 := congrArg (· • v) (smul_simpleKInv_mul_e_mul_f (D := D) hq i j)
    simp only [add_smul, smul_assoc, mul_smul] at h4
    rw [lowering_tmul, map_add, raising_tmul, raising_tmul, raising_tmul, h1, h2, h3, h4]
    simp only [map_add, map_smul, lowering_tmul, SigmaDerivation.leibniz, halfScale_generator,
      halfRemove_generator, TensorProduct.add_tmul, TensorProduct.tmul_add, smul_mul_assoc,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add]
    split_ifs with hij
    · subst hij
      simp only [one_mul, smul_assoc, sub_smul, one_smul, mul_smul, TensorProduct.tmul_smul,
        TensorProduct.tmul_sub, smul_sub]
      module
    · simp only [zero_mul, zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero]
      module

/-- The operator `cᵢ Lᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ qᵢ Kᵢ⁻¹ Eᵢ` is adjoint to `θᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ Fᵢ`. -/
private theorem tmul_lowering_left {B : LinearMap.BilinForm K V}
    (hBF : ∀ i v w, B (f D q i • v) w =
      B v (q ^ D.symmetrizer i • simpleKInv D q i • e D q i • w))
    (hBK : ∀ i v w, B (simpleKInv D q i • v) w = B v (simpleKInv D q i • w))
    (i : ι) (s t : H ⊗[K] V) :
    (D.lusztigHalfPairing q).tmul B (lowering i s) t =
      (D.lusztigHalfPairing q).tmul B s (raising i t) := by
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul a v =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul b w =>
      rw [raising_tmul, lowering_tmul]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.BilinForm.tmul,
        LinearMap.BilinForm.tensorDistrib_tmul]
      rw [hBF, hBK, D.lusztigHalfPairing_def, halfPairingWithNorms_generator_mul_left]
      simp only [smul_eq_mul, map_smul]
      ring

/-- If every `Eᵢ` kills `u`, then `cᵢ Lᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ qᵢ Kᵢ⁻¹ Eᵢ` sends `y(z)` to `cᵢ y(Lᵢ z)`. -/
private theorem raising_halfTensorMap (hq : q ≠ 0) {u : V} (hu : ∀ i, e D q i • u = 0) (i : ι)
    (z : H) : raising i (halfTensorMap hq u z) =
      (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ • halfTensorMap hq u (halfRemove χ hχ i z) := by
  induction z using half_induction with
  | one => simp [raising_tmul, hu]
  | smul a z hz => simp only [map_smul, hz, smul_comm a]
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]
  | mul j z hz =>
    have hL : halfRemove χ hχ i (θ j * z) =
        (if i = j then z else 0) + χ i j • (θ j * halfRemove χ hχ i z) := by
      rw [SigmaDerivation.leibniz, halfScale_generator, halfRemove_generator, smul_mul_assoc,
        add_comm]
      split_ifs <;> simp
    rw [halfTensorMap_generator_mul', lowering_comm hq, hz, hL, map_add, map_smul, map_smul,
      halfTensorMap_generator_mul', smul_add, smul_comm (χ i j), add_comm]
    split_ifs <;> simp

/-- If every `Eᵢ` kills `u` and `B(u, u) = 1`, then `B(u, z⁻ u) = ε(z)`. -/
private theorem apply_negativeHalf_smul {u : V} (hu : ∀ i, e D q i • u = 0)
    {B : LinearMap.BilinForm K V} (hB : B.IsSymm) (hBu : B u u = 1)
    (hBF : ∀ i v w, B (f D q i • v) w =
      B v (q ^ D.symmetrizer i • simpleKInv D q i • e D q i • w)) (z : H) :
    B u (negativeHalf D q z • u) = halfAugmentation χ hχ z := by
  induction z using half_induction with
  | one => simp [hBu]
  | smul c z hz => simp only [map_smul, smul_assoc, hz]
  | add y z hy hz => simp only [map_add, add_smul, hy, hz]
  | mul j z _ =>
    rw [map_mul, negativeHalf_generator, mul_smul, hB.eq, hBF, hu]
    simp

omit [Module U V] [IsScalarTower K U V] in
/-- The product form pairs `1 ⊗ u` with `s` through the component of `s` in `f₀ ⊗ V = V`. -/
private theorem tmul_one_tmul_left (B : LinearMap.BilinForm K V) (u : V) (s : H ⊗[K] V) :
    (D.lusztigHalfPairing q).tmul B (1 ⊗ₜ u) s =
      B u (TensorProduct.lid K V ((halfAugmentation χ hχ).toLinearMap.rTensor V s)) := by
  induction s using TensorProduct.inductionOn with
  | tmul a v => simp [D.lusztigHalfPairing_def, mul_comm]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- **The isometry.** Let `u ∈ V` with `Eᵢ u = 0` for all `i`, and let `B` be a symmetric bilinear
form on `V` with `B(u, u) = 1` and `B(Fᵢ v, w) = B(v, qᵢ Kᵢ⁻¹ Eᵢ w)`, for which the `Kᵢ⁻¹` are
self-adjoint. Then `y` is an isometry from Lusztig's form on `f` to the product of Lusztig's form
and `B` on `f ⊗ V`. -/
theorem tmul_halfTensorMap_halfTensorMap (hq : q ≠ 0)
    {u : V} (hu : ∀ i, e D q i • u = 0)
    {B : LinearMap.BilinForm K V} (hB : B.IsSymm) (hBu : B u u = 1)
    (hBF : ∀ i v w, B (f D q i • v) w =
      B v (q ^ D.symmetrizer i • simpleKInv D q i • e D q i • w))
    (hBK : ∀ i v w, B (simpleKInv D q i • v) w = B v (simpleKInv D q i • w)) (x z : H) :
    (D.lusztigHalfPairing q).tmul B (halfTensorMap hq u x) (halfTensorMap hq u z) =
      D.lusztigHalfPairing q x z := by
  induction x using half_induction generalizing z with
  | one =>
    rw [halfTensorMap_one, tmul_one_tmul_left, lid_halfAugmentation_halfTensorMap,
      apply_negativeHalf_smul hu hB hBu hBF, D.lusztigHalfPairing_def,
      halfPairingWithNorms_one_left]
  | smul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul i x hx =>
    rw [halfTensorMap_generator_mul', tmul_lowering_left hBF hBK, raising_halfTensorMap hq hu,
      map_smul, hx, D.lusztigHalfPairing_def, halfPairingWithNorms_generator_mul_left, smul_eq_mul]

end TauCeti.QuantizedEnvelopingAlgebra
