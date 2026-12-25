/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.HopfAlgebra.RMatrix

import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# The Drinfeld element of an R-matrix

Let `H` be a Hopf algebra with antipode `S` and an R-matrix `R = ∑ aᵢ ⊗ bᵢ`. Its Drinfeld element
is `u = ∑ S(bᵢ) aᵢ`. It is a unit, with inverse `∑ bᵢ S²(aᵢ)`, and conjugation by it is the square
of the antipode. So the antipode of a quasitriangular Hopf algebra is bijective, over any
commutative semiring and with no finiteness assumption, and `S²` is an inner automorphism.

The Drinfeld element is usually not group-like. The failure is measured by the monodromy `R₂₁ R`:
the comultiplication sends `u` to `(u ⊗ u) (R₂₁ R)⁻¹`. So the action of `u` on modules is in
general not compatible with tensor products.

The element `S(u) u` is central, and equal to `u S(u)`. A ribbon element of `H` is a central square
root of it with a prescribed comultiplication.

## Main definitions

* `TauCeti.RMatrix.drinfeldElement`: the Drinfeld element `u`, as a unit of `H`.

## Main statements

* `TauCeti.RMatrix.antipode_antipode_eq`: `S²(h) = u h u⁻¹`.
* `TauCeti.RMatrix.antipodeSquareIsInner` and `TauCeti.RMatrix.antipode_bijective`: the antipode of
  a Hopf algebra with an R-matrix has inner square and is bijective.
* `TauCeti.RMatrix.comul_drinfeldElement`: `Δ(u) = (u ⊗ u) (R₂₁ R)⁻¹`.
* `TauCeti.RMatrix.commute_drinfeldElement_tmul_monodromy`: `u ⊗ u` commutes with `R₂₁ R`.
* `TauCeti.RMatrix.counit_drinfeldElement`: `ε(u) = 1`.
* `TauCeti.RMatrix.antipode_drinfeldElement_mul_self_mem_center`: `S(u) u` is central.
* `TauCeti.RMatrix.coe_map_drinfeldElement`: a surjective bialgebra morphism preserves Drinfeld
  elements.

## References

* V. G. Drinfeld, *On almost cocommutative Hopf algebras*, Leningrad Math. J. 1 (1990), 321-342.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995,
  Section VIII.4.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 8.9.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti.RMatrix

open _root_.Algebra.TensorProduct (includeLeft includeRight)
open _root_.HopfAlgebra

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-! ### The contraction `a ⊗ b ↦ S(b) a` -/

variable (k H) in
/-- The linear map `a ⊗ b ↦ S(b) a`, whose value at an R-matrix is its Drinfeld element. -/
private def antipodeMul : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ (antipode k).rTensor H ∘ₗ (TensorProduct.comm k H H).toLinearMap

@[simp]
private theorem antipodeMul_tmul (a b : H) :
    antipodeMul k H (a ⊗ₜ b) = antipode k b * a := by
  simp [antipodeMul]

private theorem antipodeMul_mul_tmul (z : H ⊗[k] H) (c d : H) :
    antipodeMul k H (z * c ⊗ₜ d) = antipode k d * antipodeMul k H z * c := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [antipode_mul_antidistrib, mul_assoc]
  | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]

/-- The contraction absorbs an opposite comultiplication on the left: `∑ S(h₁ b) h₂ a = ε(h) S(b) a`
summed over `Δ(h) = ∑ h₁ ⊗ h₂`. -/
private theorem antipodeMul_comm_comul_mul (h : H) (z : H ⊗[k] H) :
    antipodeMul k H (Algebra.TensorProduct.comm k H H (Bialgebra.comulAlgHom k H h) * z) =
      Coalgebra.counit (R := k) h • antipodeMul k H z := by
  have hw (w : H ⊗[k] H) (a b : H) :
      antipodeMul k H (Algebra.TensorProduct.comm k H H w * a ⊗ₜ b) =
        antipode k b * LinearMap.mul' k H ((antipode k).rTensor H w) * a := by
    induction w using TensorProduct.inductionOn with
    | tmul c d => simp [antipode_mul_antidistrib, mul_assoc]
    | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [hw, Bialgebra.comulAlgHom_apply, mul_antipode_rTensor_comul_apply, antipodeMul_tmul,
      Algebra.algebraMap_eq_smul_one]
    simp
  | add x y hx hy => simp only [mul_add, map_add, smul_add, hx, hy]

/-! ### The square of the antipode and invertibility -/

/-- `S²(h) u = u h`, before `u` is known to be invertible. -/
private theorem antipode_antipode_mul_antipodeMul (r : RMatrix k H) (h : H) :
    antipode k (antipode k h) * antipodeMul k H r.R = antipodeMul k H r.R * h := by
  let u := antipodeMul k H r.R
  -- `L ((x ⊗ y) ⊗ z) = S²(z) ∑ S(bᵢ y) aᵢ x`, evaluated on the iterated comultiplication of `h`.
  let L : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
      TensorProduct.map (antipodeMul k H ∘ₗ LinearMap.mulLeft k (r.R : H ⊗[k] H))
        (antipode k ∘ₗ antipode k)
  have hl (t : H ⊗[k] H) : L ((Coalgebra.comul (R := k)).rTensor H t) =
      antipode k (antipode k
        (TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H t))) * u := by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      have hx := antipodeMul_comm_comul_mul x (r.R : H ⊗[k] H)
      rw [r.comm_comul_mul, Bialgebra.comulAlgHom_apply] at hx
      simp [L, hx, u]
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  have hassoc (x : H) (w : H ⊗[k] H) : L ((TensorProduct.assoc k H H H).symm (x ⊗ₜ w)) =
      antipode k (LinearMap.mul' k H ((antipode k).lTensor H w)) * u * x := by
    induction w using TensorProduct.inductionOn with
    | tmul y z => simp [L, antipodeMul_mul_tmul, antipode_mul_antidistrib, mul_assoc, u]
    | add x y hx hy => simp only [map_add, add_mul, TensorProduct.tmul_add, hx, hy]
  have hr (t : H ⊗[k] H) :
      L ((TensorProduct.assoc k H H H).symm ((Coalgebra.comul (R := k)).lTensor H t)) =
        u * TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, hassoc, mul_antipode_lTensor_comul_apply]
      simp [Algebra.algebraMap_eq_smul_one]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  have key := hr (Coalgebra.comul h)
  rw [Coalgebra.coassoc_symm_apply, hl, Coalgebra.rTensor_counit_comul,
    Coalgebra.lTensor_counit_comul] at key
  simpa [u] using key

/-- `u (∑ bᵢ S²(aᵢ)) = 1`. -/
private theorem antipodeMul_mul_inv (r : RMatrix k H) :
    antipodeMul k H r.R * LinearMap.mul' k H ((antipode k ∘ₗ antipode k).lTensor H
      (TensorProduct.comm k H H (r.R : H ⊗[k] H))) = 1 := by
  let u := antipodeMul k H r.R
  let M : H ⊗[k] H →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ (LinearMap.mulRight k u).rTensor H ∘ₗ
      (TensorProduct.comm k H H).toLinearMap
  have h₁ (z : H ⊗[k] H) :
      u * LinearMap.mul' k H ((antipode k ∘ₗ antipode k).lTensor H (TensorProduct.comm k H H z)) =
        M (TensorProduct.map (antipode k) (antipode k)
          (TensorProduct.map (antipode k) (antipode k) z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [M, u, antipode_antipode_mul_antipodeMul, ← mul_assoc]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  have h₂ (z : H ⊗[k] H) : M ((antipode k).lTensor H z) = antipodeMul k H (r.R * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [M, u, antipodeMul_mul_tmul]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  rw [h₁, map_antipode_antipode_R, map_antipode_antipode_R, ← antipode_lTensor_R_inv, h₂,
    Units.mul_inv, Algebra.TensorProduct.one_def, antipodeMul_tmul, antipode_one, one_mul]

/-- `(∑ bᵢ S²(aᵢ)) u = 1`. -/
private theorem inv_mul_antipodeMul (r : RMatrix k H) :
    LinearMap.mul' k H ((antipode k ∘ₗ antipode k).lTensor H
      (TensorProduct.comm k H H (r.R : H ⊗[k] H))) * antipodeMul k H r.R = 1 := by
  -- The right inverse `v` of `u` satisfies `S²(v) u = u v = 1`, so `u` is also left invertible.
  have h := (antipode_antipode_mul_antipodeMul r _).trans (antipodeMul_mul_inv r)
  rwa [left_inv_eq_right_inv h (antipodeMul_mul_inv r)] at h

/-- The Drinfeld element `u = ∑ S(bᵢ) aᵢ` of an R-matrix `R = ∑ aᵢ ⊗ bᵢ` of a Hopf algebra, as a
unit. Its inverse is `∑ bᵢ S²(aᵢ)`. -/
def drinfeldElement (r : RMatrix k H) : Hˣ where
  val := antipodeMul k H r.R
  inv := LinearMap.mul' k H ((antipode k ∘ₗ antipode k).lTensor H
    (TensorProduct.comm k H H (r.R : H ⊗[k] H)))
  val_inv := antipodeMul_mul_inv r
  inv_val := inv_mul_antipodeMul r

/-- The Drinfeld element is the image of `R₂₁` under `b ⊗ a ↦ S(b) a`. -/
theorem coe_drinfeldElement (r : RMatrix k H) :
    (r.drinfeldElement : H) = LinearMap.mul' k H ((antipode k).rTensor H
      (TensorProduct.comm k H H (r.R : H ⊗[k] H))) :=
  (rfl)

/-- The inverse of the Drinfeld element is the image of `R₂₁` under `b ⊗ a ↦ b S²(a)`. -/
theorem coe_drinfeldElement_inv (r : RMatrix k H) :
    (↑r.drinfeldElement⁻¹ : H) = LinearMap.mul' k H ((antipode k ∘ₗ antipode k).lTensor H
      (TensorProduct.comm k H H (r.R : H ⊗[k] H))) :=
  (rfl)

private theorem antipodeMul_R (r : RMatrix k H) : antipodeMul k H r.R = r.drinfeldElement :=
  rfl

/-- `S²(h) u = u h` for the Drinfeld element `u`. -/
theorem antipode_antipode_mul_drinfeldElement (r : RMatrix k H) (h : H) :
    antipode k (antipode k h) * r.drinfeldElement = r.drinfeldElement * h :=
  antipode_antipode_mul_antipodeMul r h

/-- The square of the antipode is conjugation by the Drinfeld element. -/
theorem antipode_antipode_eq (r : RMatrix k H) (h : H) :
    antipode k (antipode k h) = r.drinfeldElement * h * ↑r.drinfeldElement⁻¹ :=
  (Units.eq_mul_inv_iff_mul_eq _).2 (r.antipode_antipode_mul_drinfeldElement h)

/-- The square of the antipode of a Hopf algebra with an R-matrix is inner. -/
theorem antipodeSquareIsInner (r : RMatrix k H) : HopfAlgebra.AntipodeSquareIsInner k H :=
  (HopfAlgebra.antipodeSquareIsInner_iff k H).2 ⟨r.drinfeldElement, r.antipode_antipode_eq⟩

/-- The antipode of a Hopf algebra with an R-matrix is bijective. -/
theorem antipode_bijective (r : RMatrix k H) :
    Function.Bijective (antipode k : H →ₗ[k] H) :=
  HopfAlgebra.antipode_bijective_of_antipode_antipode r.antipode_antipode_eq

/-- The square of the antipode fixes the Drinfeld element. -/
@[simp]
theorem antipode_antipode_drinfeldElement (r : RMatrix k H) :
    antipode k (antipode k (r.drinfeldElement : H)) = r.drinfeldElement := by
  rw [r.antipode_antipode_eq, Units.mul_inv_cancel_right]

/-! ### The central element `S(u) u` -/

/-- `S(u) S²(h) = h S(u)` for the Drinfeld element `u`. -/
theorem antipode_drinfeldElement_mul_antipode_antipode (r : RMatrix k H) (h : H) :
    antipode k (r.drinfeldElement : H) * antipode k (antipode k h) =
      h * antipode k (r.drinfeldElement : H) := by
  obtain ⟨h, rfl⟩ := r.antipode_bijective.2 h
  rw [← antipode_mul_antidistrib, r.antipode_antipode_mul_drinfeldElement,
    antipode_mul_antidistrib]

/-- The Drinfeld element commutes with its antipode. -/
theorem commute_antipode_drinfeldElement (r : RMatrix k H) :
    Commute (antipode k (r.drinfeldElement : H)) r.drinfeldElement := by
  simpa [commute_iff_eq] using
    r.antipode_drinfeldElement_mul_antipode_antipode r.drinfeldElement

/-- The element `S(u) u` is central, where `u` is the Drinfeld element. -/
theorem antipode_drinfeldElement_mul_self_mem_center (r : RMatrix k H) :
    antipode k (r.drinfeldElement : H) * r.drinfeldElement ∈ Set.center H := by
  refine Semigroup.mem_center_iff.2 fun h => ?_
  rw [mul_assoc, ← r.antipode_antipode_mul_drinfeldElement, ← mul_assoc, ← mul_assoc,
    r.antipode_drinfeldElement_mul_antipode_antipode]

/-! ### The comultiplication of the Drinfeld element -/

/-- `(id ⊗ S)(R) (1 ⊗ u) = (1 ⊗ u) R⁻¹`. -/
private theorem lTensor_antipode_R_mul (r : RMatrix k H) :
    (antipode k).lTensor H (r.R : H ⊗[k] H) * (1 ⊗ₜ (r.drinfeldElement : H)) =
      (1 ⊗ₜ (r.drinfeldElement : H)) * (↑r.R⁻¹ : H ⊗[k] H) := by
  have h (z : H ⊗[k] H) : (antipode k).lTensor H ((antipode k).lTensor H z) *
      (1 ⊗ₜ (r.drinfeldElement : H)) = (1 ⊗ₜ (r.drinfeldElement : H)) * z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [antipode_antipode_mul_drinfeldElement]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  rw [← h, antipode_lTensor_R_inv]

variable (k H) in
/-- The linear map `(x₁ ⊗ x₂) ⊗ (y₁ ⊗ y₂) ↦ S(y₂) x₁ ⊗ S(y₁) x₂`. -/
private def antipodeMulTwo : (H ⊗[k] H) ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
  TensorProduct.map (antipodeMul k H) (antipodeMul k H) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap ∘ₗ
      (TensorProduct.comm k H H).toLinearMap.lTensor (H ⊗[k] H)

@[simp]
private theorem antipodeMulTwo_tmul (x₁ x₂ y₁ y₂ : H) :
    antipodeMulTwo k H ((x₁ ⊗ₜ x₂) ⊗ₜ (y₁ ⊗ₜ y₂)) =
      (antipode k y₂ * x₁) ⊗ₜ (antipode k y₁ * x₂) := by
  simp [antipodeMulTwo]

private theorem comul_antipodeMul (z : H ⊗[k] H) :
    Coalgebra.comul (R := k) (antipodeMul k H z) =
      antipodeMulTwo k H (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H)
        (Bialgebra.comulAlgHom k H) z) := by
  have h (x y : H ⊗[k] H) : TensorProduct.map (antipode k) (antipode k)
      (TensorProduct.comm k H H y) * x = antipodeMulTwo k H (x ⊗ₜ y) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [mul_add, map_add, TensorProduct.add_tmul, hx, hy]
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [add_mul, map_add, TensorProduct.tmul_add, hx, hy]
      | tmul c d => simp
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [HopfAlgebra.antipode_comul_antidistrib_apply, h]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (k H) in
/-- The linear map `(x₁ ⊗ x₂) ⊗ x₃ ↦ x₁ ⊗ S(x₃) x₂`. -/
private def antipodeMulRight : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (antipodeMul k H).lTensor H ∘ₗ (TensorProduct.assoc k H H H).toLinearMap

@[simp]
private theorem antipodeMulRight_tmul (x₁ x₂ x₃ : H) :
    antipodeMulRight k H ((x₁ ⊗ₜ x₂) ⊗ₜ x₃) = x₁ ⊗ₜ (antipode k x₃ * x₂) := by
  simp [antipodeMulRight]

/-- The first of the two contractions in `antipodeMulTwo`, applied to `Z₁₄ Z'₁₃ Y₂₄ Y'₂₃`. -/
private theorem antipodeMulTwo_legs (z z' y y' : H ⊗[k] H) :
    antipodeMulTwo k H
      (Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k (H ⊗[k] H))
        (Algebra.TensorProduct.map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) z *
          Algebra.TensorProduct.map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) z') *
        Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k (H ⊗[k] H))
        (Algebra.TensorProduct.map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) y *
          Algebra.TensorProduct.map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) y')) =
      antipodeMulRight k H
        ((includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) (Algebra.TensorProduct.comm k H H
          ((antipode k).lTensor H y * (1 ⊗ₜ antipodeMul k H z))) *
          Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z' *
          Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) y') := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_mul, mul_add, TensorProduct.tmul_add, hx, hy]
  | tmul a₁ b₁ =>
    induction z' using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
    | tmul a₂ b₂ =>
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
      | tmul a₃ b₃ =>
        induction y' using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, mul_add, hx, hy]
        | tmul a₄ b₄ => simp [antipode_mul_antidistrib, mul_assoc]

/-- The second contraction in `antipodeMulTwo`, applied to `Y₂₃ Z₁₃ W₁₂`. -/
private theorem antipodeMulRight_legs (z y w : H ⊗[k] H) :
    antipodeMulRight k H
        (Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) y *
          Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z *
          (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) w) =
      (antipode k).lTensor H z * (1 ⊗ₜ antipodeMul k H y) * w := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  | tmul a₂ b₂ =>
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, add_mul, mul_add, TensorProduct.tmul_add, hx, hy]
    | tmul a₄ b₄ =>
      induction w using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul c d => simp [antipode_mul_antidistrib, mul_assoc]

private theorem antipodeMulRight_includeLeft_mul (c : H) (t : (H ⊗[k] H) ⊗[k] H) :
    antipodeMulRight k H ((includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) (c ⊗ₜ 1) * t) =
      (c ⊗ₜ 1) * antipodeMulRight k H t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul w z =>
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, mul_add, TensorProduct.add_tmul, hx, hy]
    | tmul a b => simp

/-- The Yang-Baxter equation with its first two legs exchanged, solved for `R₂₁⁻¹`:
`R₂₁⁻¹ R₁₃ R₂₃ = R₂₃ R₁₃ R₂₁⁻¹`. -/
private theorem yang_baxter_comm_inv (r : RMatrix k H) :
    (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
          (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) *
        Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) r.R *
        Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) r.R =
      Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) r.R *
        Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) r.R *
        (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
          (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) := by
  let C := Algebra.TensorProduct.map (Algebra.TensorProduct.comm k H H).toAlgHom (AlgHom.id k H)
  have h₁₂ (z : H ⊗[k] H) : C ((includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) z) =
      (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) (Algebra.TensorProduct.comm k H H z) := by
    simp [C]
  have h₁₃ (z : H ⊗[k] H) :
      C (Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) =
        Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [C]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂₃ (z : H ⊗[k] H) :
      C (Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) =
        Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [C]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg C r.yang_baxter
  simp only [map_mul, h₁₂, h₁₃, h₂₃] at h
  let U : ((H ⊗[k] H) ⊗[k] H)ˣ := Units.map
    (((includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).comp
      (Algebra.TensorProduct.comm k H H).toAlgHom : H ⊗[k] H →* (H ⊗[k] H) ⊗[k] H)) r.R
  have hU : SemiconjBy (U : (H ⊗[k] H) ⊗[k] H)
      (Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) r.R *
        Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) r.R)
      (Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) r.R *
        Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) r.R) :=
    (mul_assoc _ _ _).symm.trans h
  exact (mul_assoc _ _ _).trans hU.units_inv_symm_left

/-- `(Δ ⊗ Δ) R = R₁₄ R₁₃ R₂₄ R₂₃`, bracketed as in `antipodeMulTwo_legs`. -/
private theorem map_comul_comul_R (r : RMatrix k H) :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (Bialgebra.comulAlgHom k H) r.R =
      Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k (H ⊗[k] H))
        (Algebra.TensorProduct.map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) r.R *
          Algebra.TensorProduct.map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) r.R) *
      Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k (H ⊗[k] H))
        (Algebra.TensorProduct.map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) r.R *
          Algebra.TensorProduct.map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) r.R) := by
  have h (f : H →ₐ[k] H ⊗[k] H) (z : H ⊗[k] H) :
      Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) (Bialgebra.comulAlgHom k H)
        (Algebra.TensorProduct.map f (AlgHom.id k H) z) =
          Algebra.TensorProduct.map f (Bialgebra.comulAlgHom k H) z := by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  have h' (f : H →ₐ[k] H ⊗[k] H) (z : H ⊗[k] H) :
      Algebra.TensorProduct.map f (AlgHom.id k (H ⊗[k] H))
        (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) z) =
          Algebra.TensorProduct.map f (Bialgebra.comulAlgHom k H) z := by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  rw [← h, r.comul_left, map_mul, h, h, ← h', ← h', r.comul_right]

/-- The comultiplication of the Drinfeld element is `Δ(u) = (u ⊗ u) (R₂₁ R)⁻¹`. -/
theorem comul_drinfeldElement (r : RMatrix k H) :
    Coalgebra.comul (R := k) (r.drinfeldElement : H) =
      ((r.drinfeldElement : H) ⊗ₜ[k] (r.drinfeldElement : H)) * ↑r.monodromy⁻¹ := by
  have hcomm : Algebra.TensorProduct.comm k H H
      ((1 ⊗ₜ (r.drinfeldElement : H)) * (↑r.R⁻¹ : H ⊗[k] H)) =
        ((r.drinfeldElement : H) ⊗ₜ 1) * Algebra.TensorProduct.comm k H H ↑r.R⁻¹ := by
    simp
  rw [← antipodeMul_R, comul_antipodeMul, map_comul_comul_R, antipodeMulTwo_legs, antipodeMul_R,
    lTensor_antipode_R_mul, hcomm,
    map_mul (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H), mul_assoc, mul_assoc,
    antipodeMulRight_includeLeft_mul, ← mul_assoc (includeLeft _), yang_baxter_comm_inv,
    antipodeMulRight_legs, antipodeMul_R, lTensor_antipode_R_mul, coe_monodromy_inv,
    ← mul_assoc, ← mul_assoc, ← mul_assoc]
  simp

/-- `u ⊗ u` commutes with the R-matrix, where `u` is the Drinfeld element. -/
theorem commute_drinfeldElement_tmul_R (r : RMatrix k H) :
    Commute ((r.drinfeldElement : H) ⊗ₜ[k] (r.drinfeldElement : H)) (r.R : H ⊗[k] H) := by
  have h (z : H ⊗[k] H) : ((r.drinfeldElement : H) ⊗ₜ[k] (r.drinfeldElement : H)) * z =
      TensorProduct.map (antipode k) (antipode k) (TensorProduct.map (antipode k) (antipode k) z) *
        ((r.drinfeldElement : H) ⊗ₜ[k] (r.drinfeldElement : H)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [antipode_antipode_mul_drinfeldElement]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  simpa [commute_iff_eq] using h r.R

/-- `u ⊗ u` commutes with the monodromy `R₂₁ R`, where `u` is the Drinfeld element. So the two
factors in `comul_drinfeldElement` can be exchanged. -/
theorem commute_drinfeldElement_tmul_monodromy (r : RMatrix k H) :
    Commute ((r.drinfeldElement : H) ⊗ₜ[k] (r.drinfeldElement : H))
      (r.monodromy : H ⊗[k] H) := by
  have h := r.commute_drinfeldElement_tmul_R
  rw [coe_monodromy]
  refine Commute.mul_right ?_ h
  simpa using h.map (Algebra.TensorProduct.comm k H H)

/-- The counit sends the Drinfeld element to `1`. -/
@[simp]
theorem counit_drinfeldElement (r : RMatrix k H) :
    Coalgebra.counit (R := k) (r.drinfeldElement : H) = 1 := by
  have h (z : H ⊗[k] H) : Coalgebra.counit (R := k) (antipodeMul k H z) =
      Coalgebra.counit (R := k) (Bialgebra.TensorProduct.projectLeft z : H) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← antipodeMul_R, h, projectLeft_R, Bialgebra.counit_one]

/-! ### Examples and functoriality -/

/-- The R-matrix `1` of a cocommutative Hopf algebra has Drinfeld element `1`. -/
@[simp]
theorem drinfeldElement_ofIsCocomm [Coalgebra.IsCocomm k H] :
    (ofIsCocomm k H).drinfeldElement = 1 := by
  ext
  simp [← antipodeMul_R, Algebra.TensorProduct.one_def]

/-- A surjective bialgebra morphism preserves Drinfeld elements. -/
@[simp]
theorem coe_map_drinfeldElement {H' : Type*} [Semiring H'] [HopfAlgebra k H'] (r : RMatrix k H)
    (f : H →ₐc[k] H') (hf : Function.Surjective f) :
    ((r.map f hf).drinfeldElement : H') = f r.drinfeldElement := by
  have h (z : H ⊗[k] H) : antipodeMul k H'
      (Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') z) =
        f (antipodeMul k H z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [BialgHomClass.map_antipode]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← antipodeMul_R, coe_map_R, h, antipodeMul_R]

end TauCeti.RMatrix
