/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.LinearAlgebra.TensorPower.ZPow.Basic
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.LinearAlgebra.TensorPower.Basic

/-!
# Integer tensor powers of a line as tensor powers of the line and of its dual

Let `L` be a free module of rank one over a commutative ring `R`. The integer tensor powers
`TauCeti.tensorZPow R L j` are defined by coordinates, uniformly in the weight `j : ℤ`. This file
identifies them, for a natural number `h`, with the tensor powers they stand for:

* `L^{⊗h}` is the `h`-th tensor power `⨂[R]^h L` (`TauCeti.tensorZPow.tensorPowerEquiv`), where
  `x₀ ⊗ ⋯ ⊗ x_{h-1}` has the coordinate `∏ i, e⁻¹ xᵢ` in the trivialization `e` of `L`;
* `L^{⊗(-h)}` is the `h`-th tensor power `⨂[R]^h L^∨` of the dual
  (`TauCeti.tensorZPow.dualTensorPowerEquiv`), where `φ₀ ⊗ ⋯ ⊗ φ_{h-1}` has the coordinate
  `∏ i, φᵢ (e 1)`.

Under these identifications the trivialization of `L^{⊗h}` induced by `e` sends `1` to the tensor
power `e 1 ⊗ ⋯ ⊗ e 1` of the basis vector, the trivialization of `L^{⊗(-h)}` sends `1` to the tensor
power of the dual basis vector, and the multiplication of `tensorZPow` is the concatenation of
tensors.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.tensorZPow

variable (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] [Nonempty (R ≃ₗ[R] L)] (h : ℕ)

/-- **The tensor power `⨂[R]^h L` is the integer tensor power `L^{⊗h}`** for a natural number `h`:
the pure tensor `x₀ ⊗ ⋯ ⊗ x_{h-1}` is the element with coordinate `∏ i, e⁻¹ xᵢ` in the
trivialization `e`. -/
def tensorPowerEquiv : ⨂[R]^h L ≃ₗ[R] tensorZPow R L h :=
  PiTensorProduct.congr (fun _ ↦ (Classical.arbitrary (R ≃ₗ[R] L)).symm) ≪≫ₗ
    (PiTensorProduct.constantBaseRingEquiv (Fin h) R).toLinearEquiv ≪≫ₗ
      trivialization (Classical.arbitrary _) h

/-- **The tensor power `⨂[R]^h L^∨` of the dual is the integer tensor power `L^{⊗(-h)}`** for a
natural number `h`: the pure tensor `φ₀ ⊗ ⋯ ⊗ φ_{h-1}` is the element with coordinate
`∏ i, φᵢ (e 1)` in the trivialization `e`. -/
def dualTensorPowerEquiv : ⨂[R]^h (Module.Dual R L) ≃ₗ[R] tensorZPow R L (-h) :=
  PiTensorProduct.congr (fun _ ↦ negOneEquiv R L ≪≫ₗ
      (trivialization (Classical.arbitrary (R ≃ₗ[R] L)) (-1)).symm) ≪≫ₗ
    (PiTensorProduct.constantBaseRingEquiv (Fin h) R).toLinearEquiv ≪≫ₗ
      trivialization (Classical.arbitrary _) (-h)

variable {R L h}

@[simp]
theorem val_tensorPowerEquiv_tprod (x : Fin h → L) (e : R ≃ₗ[R] L) :
    (tensorPowerEquiv R L h (PiTensorProduct.tprod R x)).val e = ∏ i, e.symm (x i) := by
  -- both sides are elements of `L^{⊗h}`, so it suffices to compare them at the chosen
  -- trivialization
  let f : tensorZPow R L h := ⟨fun e ↦ ∏ i, e.symm (x i), mem_tensorZPow_iff.2 fun u e ↦ by
    simp [Finset.prod_mul_distrib]⟩
  have hf : tensorPowerEquiv R L h (PiTensorProduct.tprod R x) = f :=
    ext_of_apply_eq (Classical.arbitrary _) (by simp [tensorPowerEquiv, f])
  rw [hf]

@[simp]
theorem val_dualTensorPowerEquiv_tprod (φ : Fin h → Module.Dual R L) (e : R ≃ₗ[R] L) :
    (dualTensorPowerEquiv R L h (PiTensorProduct.tprod R φ)).val e = ∏ i, φ i (e 1) := by
  -- both sides are elements of `L^{⊗(-h)}`, so it suffices to compare them at the chosen
  -- trivialization
  let f : tensorZPow R L (-h) := ⟨fun e ↦ ∏ i, φ i (e 1), mem_tensorZPow_iff.2 fun u e ↦ by
    simp [Finset.prod_mul_distrib]⟩
  have hf : dualTensorPowerEquiv R L h (PiTensorProduct.tprod R φ) = f :=
    ext_of_apply_eq (Classical.arbitrary _) (by simp [dualTensorPowerEquiv, f])
  rw [hf]

/-- **The trivialization of `L^{⊗h}` induced by `e` sends `1` to `e 1 ⊗ ⋯ ⊗ e 1`.** -/
theorem trivialization_natCast_apply_one (e : R ≃ₗ[R] L) :
    trivialization e h 1 = tensorPowerEquiv R L h (PiTensorProduct.tprod R fun _ ↦ e 1) :=
  (eq_trivialization_iff.2 (by simp)).symm

/-- **The trivialization of `L^{⊗(-h)}` induced by `e` sends `1` to the tensor power
`e⁻¹ ⊗ ⋯ ⊗ e⁻¹`** of the dual basis vector `e⁻¹ : L → R` of `e 1`. -/
theorem trivialization_neg_natCast_apply_one (e : R ≃ₗ[R] L) :
    trivialization e (-h) 1 =
      dualTensorPowerEquiv R L h (PiTensorProduct.tprod R fun _ ↦ e.symm.toLinearMap) :=
  (eq_trivialization_iff.2 (by simp)).symm

/-- **The multiplication of integer tensor powers is the concatenation of tensors**, read in every
trivialization `e` of `L`. -/
theorem val_tensorPowerEquiv_mulEquiv {k : ℕ} (s : ⨂[R]^h L) (t : ⨂[R]^k L) (e : R ≃ₗ[R] L) :
    (tensorPowerEquiv R L (h + k) (TensorPower.mulEquiv (s ⊗ₜ t))).val e =
      (tensorPowerEquiv R L h s).val e * (tensorPowerEquiv R L k t).val e := by
  simpa using TensorPower.apply_mulEquiv_eq_mul
    (F := (tensorPowerEquiv R L h ≪≫ₗ (trivialization e h).symm).toLinearMap)
    (G := (tensorPowerEquiv R L k ≪≫ₗ (trivialization e k).symm).toLinearMap)
    (H := (tensorPowerEquiv R L (h + k) ≪≫ₗ (trivialization e (h + k : ℕ)).symm).toLinearMap)
    (fun x y ↦ by simpa [Fin.prod_univ_add] using val_tensorPowerEquiv_tprod (Fin.append x y) e) s t

/-- **The multiplication in negative weights is the concatenation of tensors of functionals**, read
in every trivialization `e` of `L`. -/
theorem val_dualTensorPowerEquiv_mulEquiv {k : ℕ} (s : ⨂[R]^h (Module.Dual R L))
    (t : ⨂[R]^k (Module.Dual R L)) (e : R ≃ₗ[R] L) :
    (dualTensorPowerEquiv R L (h + k) (TensorPower.mulEquiv (s ⊗ₜ t))).val e =
      (dualTensorPowerEquiv R L h s).val e * (dualTensorPowerEquiv R L k t).val e := by
  simpa using TensorPower.apply_mulEquiv_eq_mul
    (F := (dualTensorPowerEquiv R L h ≪≫ₗ (trivialization e (-h)).symm).toLinearMap)
    (G := (dualTensorPowerEquiv R L k ≪≫ₗ (trivialization e (-k)).symm).toLinearMap)
    (H := (dualTensorPowerEquiv R L (h + k) ≪≫ₗ
      (trivialization e (-(h + k : ℕ))).symm).toLinearMap)
    (fun x y ↦ by
      simpa [Fin.prod_univ_add] using val_dualTensorPowerEquiv_tprod (Fin.append x y) e) s t

/-- The identification of `⨂[R]^h L` with `L^{⊗h}` is natural in linear equivalences. -/
theorem congr_tensorPowerEquiv {L' : Type*} [AddCommGroup L'] [Module R L']
    [Nonempty (R ≃ₗ[R] L')] (φ : L ≃ₗ[R] L') (t : ⨂[R]^h L) :
    congr h φ (tensorPowerEquiv R L h t) =
      tensorPowerEquiv R L' h (PiTensorProduct.map (fun _ ↦ φ.toLinearMap) t) := by
  have ht : (tensorPowerEquiv R L h ≪≫ₗ congr h φ).toLinearMap =
      (tensorPowerEquiv R L' h).toLinearMap ∘ₗ PiTensorProduct.map fun _ ↦ φ.toLinearMap :=
    PiTensorProduct.ext (MultilinearMap.ext fun x ↦ tensorZPow.ext fun e ↦ by simp)
  exact LinearMap.congr_fun ht t

/-- The identification of `⨂[R]^h L^∨` with `L^{⊗(-h)}` is natural in linear equivalences `φ`, which
act on functionals by composition with `φ⁻¹`. -/
theorem congr_dualTensorPowerEquiv {L' : Type*} [AddCommGroup L'] [Module R L']
    [Nonempty (R ≃ₗ[R] L')] (φ : L ≃ₗ[R] L') (t : ⨂[R]^h (Module.Dual R L)) :
    congr (-h) φ (dualTensorPowerEquiv R L h t) =
      dualTensorPowerEquiv R L' h
        (PiTensorProduct.map (fun _ ↦ φ.symm.toLinearMap.dualMap) t) := by
  have ht : (dualTensorPowerEquiv R L h ≪≫ₗ congr (-h) φ).toLinearMap =
      (dualTensorPowerEquiv R L' h).toLinearMap ∘ₗ
        PiTensorProduct.map fun _ ↦ φ.symm.toLinearMap.dualMap :=
    PiTensorProduct.ext (MultilinearMap.ext fun x ↦ tensorZPow.ext fun e ↦ by simp)
  exact LinearMap.congr_fun ht t

end TauCeti.tensorZPow
