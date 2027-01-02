/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Tensor.Product

import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.RingTheory.TensorProduct.Comm
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# R-matrices of bialgebras

An R-matrix of a bialgebra `H` over a commutative semiring `k` is a unit `R` of `H ⊗[k] H` such
that `Δᵒᵖ(h) = R Δ(h) R⁻¹` for all `h : H`, `(Δ ⊗ id) R = R₁₃ R₂₃` and `(id ⊗ Δ) R = R₁₃ R₁₂`.
A bialgebra with an R-matrix is a quasitriangular bialgebra.

For `R = Σ aᵢ ⊗ bᵢ`, the legs of `R` in `(H ⊗[k] H) ⊗[k] H` are the images of `R` under three
algebra maps of Mathlib:

* `R₁₂ = Σ (aᵢ ⊗ bᵢ) ⊗ 1` is `Algebra.TensorProduct.includeLeft R`;
* `R₁₃ = Σ (aᵢ ⊗ 1) ⊗ bᵢ` is `Algebra.TensorProduct.map includeLeft (AlgHom.id k H) R`;
* `R₂₃ = Σ (1 ⊗ aᵢ) ⊗ bᵢ` is `Algebra.TensorProduct.map includeRight (AlgHom.id k H) R`.

The identity for `Δ ⊗ id` lives in `(H ⊗[k] H) ⊗[k] H` and uses these legs. The identity for
`id ⊗ Δ` lives in `H ⊗[k] (H ⊗[k] H)` and uses the legs `R₁₃ = Σ aᵢ ⊗ (1 ⊗ bᵢ)` and
`R₁₂ = Σ aᵢ ⊗ (bᵢ ⊗ 1)` of that bracketing. The Yang-Baxter equation is stated in
`(H ⊗[k] H) ⊗[k] H`.

## Main definitions

* `TauCeti.RMatrix k H`: the R-matrices of the bialgebra `H`.
* `TauCeti.RMatrix.map`: the image `(f ⊗ f) R` of an R-matrix under a surjective bialgebra
  morphism `f`, in particular under a bialgebra equivalence.
* `TauCeti.RMatrix.monodromy`: the unit `R₂₁ R` of `H ⊗[k] H`.
* `TauCeti.RMatrix.IsTriangular`: the R-matrix is triangular, `R₂₁ R = 1`.
* `TauCeti.RMatrix.reverse`: the reverse R-matrix `R₂₁⁻¹`.
* `TauCeti.RMatrix.ofIsCocomm`: the R-matrix `1` of a cocommutative bialgebra.

## Main statements

* `TauCeti.RMatrix.comm_comul_eq`: `Δᵒᵖ(h) = R Δ(h) R⁻¹`.
* `TauCeti.RMatrix.includeLeft_mul_map_comul`: `R₁₂ (Δ ⊗ id)(y) = (Δᵒᵖ ⊗ id)(y) R₁₂`.
* `TauCeti.RMatrix.projectRight_R` and `TauCeti.RMatrix.projectLeft_R`: the counit identities
  `(ε ⊗ id) R = 1` and `(id ⊗ ε) R = 1`. The same identities hold for `R⁻¹`.
* `TauCeti.RMatrix.comul_left_inv`: `(Δ ⊗ id) R⁻¹ = R₂₃⁻¹ R₁₃⁻¹`.
* `TauCeti.RMatrix.comul_right_inv`: `(id ⊗ Δ) R⁻¹ = R₁₂⁻¹ R₁₃⁻¹`.
* `TauCeti.RMatrix.map_comul_comul_R`: `(Δ ⊗ Δ) R = R₁₄ R₁₃ R₂₄ R₂₃`.
* `TauCeti.RMatrix.yang_baxter`: the Yang-Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`.
* `TauCeti.RMatrix.yang_baxter_comm_inv`: its form `R₂₁⁻¹ R₁₃ R₂₃ = R₂₃ R₁₃ R₂₁⁻¹`.
* `TauCeti.RMatrix.monodromy_mul_comul`: `R₂₁ R` commutes with every `Δ(h)`.
* `TauCeti.RMatrix.monodromy_reverse`: the monodromy of `R₂₁⁻¹` is the inverse of that of `R`.
* `TauCeti.RMatrix.reverse_eq_self_iff`: `R₂₁⁻¹ = R` if and only if `R` is triangular.
* `TauCeti.RMatrix.isTriangular_iff_comm_R_eq_inv`: `R` is triangular if and only if `R₂₁ = R⁻¹`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Definition 8.3.1.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

open _root_.Algebra.TensorProduct in
/-- An R-matrix of a bialgebra `H` over `k`: a unit `R` of `H ⊗[k] H` with
`Δᵒᵖ(h) R = R Δ(h)` for all `h`, `(Δ ⊗ id) R = R₁₃ R₂₃` in `(H ⊗[k] H) ⊗[k] H` and
`(id ⊗ Δ) R = R₁₃ R₁₂` in `H ⊗[k] (H ⊗[k] H)`. -/
@[ext]
structure RMatrix (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H] where
  /-- The R-matrix, a unit of `H ⊗[k] H`. -/
  R : (H ⊗[k] H)ˣ
  /-- The opposite comultiplication is the conjugate of the comultiplication by `R`. -/
  comm_comul_mul : ∀ h : H,
    Algebra.TensorProduct.comm k H H (Bialgebra.comulAlgHom k H h) * R =
      R * Bialgebra.comulAlgHom k H h
  /-- `(Δ ⊗ id) R = R₁₃ R₂₃` in `(H ⊗[k] H) ⊗[k] H`. -/
  comul_left :
    map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) (R : H ⊗[k] H) =
      map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (R : H ⊗[k] H) *
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (R : H ⊗[k] H)
  /-- `(id ⊗ Δ) R = R₁₃ R₁₂` in `H ⊗[k] (H ⊗[k] H)`. -/
  comul_right :
    map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) (R : H ⊗[k] H) =
      map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) (R : H ⊗[k] H) *
        map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) (R : H ⊗[k] H)

namespace RMatrix

open _root_.Algebra.TensorProduct

variable {k H H' : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring H']
  [Bialgebra k H']

/-- The opposite comultiplication is `h ↦ R Δ(h) R⁻¹`. -/
theorem comm_comul_eq (r : RMatrix k H) (h : H) :
    Algebra.TensorProduct.comm k H H (Bialgebra.comulAlgHom k H h) =
      r.R * Bialgebra.comulAlgHom k H h * ↑r.R⁻¹ := by
  rw [← r.comm_comul_mul, mul_assoc, Units.mul_inv, mul_one]

/-- The counit identity `(ε ⊗ id) R = 1`. -/
@[simp]
theorem projectRight_R (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectRight (r.R : H ⊗[k] H) = 1 := by
  let ψ : H ⊗[k] H →ₐ[k] H :=
    (Bialgebra.TensorProduct.projectRight : H ⊗[k] H →ₐc[k] H).toAlgHom
  -- Apply `ψ ⊗ id` to `(Δ ⊗ id) R = R₁₃ R₂₃`: the result is `R = (1 ⊗ (ε ⊗ id) R) R`.
  have hΔ (z : H ⊗[k] H) :
      map ψ (AlgHom.id k H) (map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁₃ (z : H ⊗[k] H) :
      map ψ (AlgHom.id k H) (map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) =
        includeRight (ψ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [ψ, TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂₃ (z : H ⊗[k] H) :
      map ψ (AlgHom.id k H) (map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (map ψ (AlgHom.id k H)) r.comul_left
  rw [hΔ, map_mul, h₁₃, h₂₃] at h
  have h₁ : includeRight (ψ r.R) = (1 : H ⊗[k] H) := r.R.isUnit.mul_eq_right.1 h.symm
  simpa [ψ] using congrArg ψ h₁

/-- The counit identity `(id ⊗ ε) R = 1`. -/
@[simp]
theorem projectLeft_R (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectLeft (r.R : H ⊗[k] H) = 1 := by
  let φ : H ⊗[k] H →ₐ[k] H :=
    (Bialgebra.TensorProduct.projectLeft : H ⊗[k] H →ₐc[k] H).toAlgHom
  -- Apply `id ⊗ φ` to `(id ⊗ Δ) R = R₁₃ R₁₂`: the result is `R = ((id ⊗ ε) R ⊗ 1) R`.
  have hΔ (z : H ⊗[k] H) :
      map (AlgHom.id k H) φ (map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁₃ (z : H ⊗[k] H) :
      map (AlgHom.id k H) φ (map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) z) =
        (includeLeft : H →ₐ[k] H ⊗[k] H) (φ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁₂ (z : H ⊗[k] H) :
      map (AlgHom.id k H) φ (map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (map (AlgHom.id k H) φ) r.comul_right
  rw [hΔ, map_mul, h₁₃, h₁₂] at h
  have h₁ : (includeLeft : H →ₐ[k] H ⊗[k] H) (φ r.R) = (1 : H ⊗[k] H) :=
    r.R.isUnit.mul_eq_right.1 h.symm
  simpa [φ] using congrArg φ h₁

/-- The counit identity `(ε ⊗ id) R⁻¹ = 1`. -/
@[simp]
theorem projectRight_R_inv (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectRight (↑r.R⁻¹ : H ⊗[k] H) = 1 := by
  have h := congrArg Bialgebra.TensorProduct.projectRight r.R.inv_mul
  rwa [map_mul, r.projectRight_R, mul_one, map_one] at h

/-- The counit identity `(id ⊗ ε) R⁻¹ = 1`. -/
@[simp]
theorem projectLeft_R_inv (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectLeft (↑r.R⁻¹ : H ⊗[k] H) = 1 := by
  have h := congrArg Bialgebra.TensorProduct.projectLeft r.R.inv_mul
  rwa [map_mul, r.projectLeft_R, mul_one, map_one] at h

/-- `(Δ ⊗ id) R⁻¹ = R₂₃⁻¹ R₁₃⁻¹` in `(H ⊗[k] H) ⊗[k] H`. -/
theorem comul_left_inv (r : RMatrix k H) :
    map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) (↑r.R⁻¹ : H ⊗[k] H) =
      map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (↑r.R⁻¹ : H ⊗[k] H) *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (↑r.R⁻¹ : H ⊗[k] H) :=
  Units.map_inv_eq_mul_of_map_eq_mul _ _ _ r.R r.comul_left

/-- `(id ⊗ Δ) R⁻¹ = R₁₂⁻¹ R₁₃⁻¹` in `H ⊗[k] (H ⊗[k] H)`. -/
theorem comul_right_inv (r : RMatrix k H) :
    map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) (↑r.R⁻¹ : H ⊗[k] H) =
      map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) (↑r.R⁻¹ : H ⊗[k] H) *
        map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) (↑r.R⁻¹ : H ⊗[k] H) :=
  Units.map_inv_eq_mul_of_map_eq_mul _ _ _ r.R r.comul_right

/-- `(Δ ⊗ Δ) R = R₁₄ R₁₃ R₂₄ R₂₃` in `(H ⊗[k] H) ⊗[k] (H ⊗[k] H)`. -/
theorem map_comul_comul_R (r : RMatrix k H) :
    map (Bialgebra.comulAlgHom k H) (Bialgebra.comulAlgHom k H) (r.R : H ⊗[k] H) =
      map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k (H ⊗[k] H))
          (map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) (r.R : H ⊗[k] H) *
            map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) (r.R : H ⊗[k] H)) *
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k (H ⊗[k] H))
          (map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) (r.R : H ⊗[k] H) *
            map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) (r.R : H ⊗[k] H)) := by
  have h (f : H →ₐ[k] H ⊗[k] H) (z : H ⊗[k] H) :
      map (AlgHom.id k (H ⊗[k] H)) (Bialgebra.comulAlgHom k H) (map f (AlgHom.id k H) z) =
        map f (Bialgebra.comulAlgHom k H) z := by
    rw [← AlgHom.comp_apply, ← map_comp, AlgHom.id_comp, AlgHom.comp_id]
  have h' (f : H →ₐ[k] H ⊗[k] H) (z : H ⊗[k] H) :
      map f (AlgHom.id k (H ⊗[k] H)) (map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) z) =
        map f (Bialgebra.comulAlgHom k H) z := by
    rw [← AlgHom.comp_apply, ← map_comp, AlgHom.id_comp, AlgHom.comp_id]
  rw [← h, r.comul_left, map_mul, h, h, ← h', ← h', r.comul_right]

/-- Conjugation by `R₁₂` turns `Δ ⊗ id` into `Δᵒᵖ ⊗ id` on `H ⊗[k] H`. -/
theorem includeLeft_mul_map_comul (r : RMatrix k H) (y : H ⊗[k] H) :
    (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R *
        map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) y =
      map (Algebra.TensorProduct.comm k H H).toAlgHom (AlgHom.id k H)
          (map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) y) *
        (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R := by
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [map_tmul, includeLeft_apply, tmul_mul_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
      r.comm_comul_mul, one_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, mul_add, add_mul, hx, hy]

/-- The Yang-Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` in `(H ⊗[k] H) ⊗[k] H`. -/
theorem yang_baxter (r : RMatrix k H) :
    (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) =
      map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R := by
  rw [mul_assoc, ← r.comul_left, r.includeLeft_mul_map_comul, r.comul_left, map_mul]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (AlgHom.congr_fun map_comm_comp_map_includeLeft _)
    (AlgHom.congr_fun map_comm_comp_map_includeRight _)) rfl

/-- The Yang-Baxter equation with its first two legs exchanged, solved for `R₂₁⁻¹`:
`R₂₁⁻¹ R₁₃ R₂₃ = R₂₃ R₁₃ R₂₁⁻¹` in `(H ⊗[k] H) ⊗[k] H`. -/
theorem yang_baxter_comm_inv (r : RMatrix k H) :
    (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
          (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) =
      map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
          (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) := by
  let C := map (Algebra.TensorProduct.comm k H H).toAlgHom (AlgHom.id k H)
  have h₁₂ (z : H ⊗[k] H) : C ((includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) z) =
      (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) (Algebra.TensorProduct.comm k H H z) := by
    simp [C]
  have h₁₃ (z : H ⊗[k] H) :
      C (map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) =
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z :=
    AlgHom.congr_fun map_comm_comp_map_includeLeft z
  have h₂₃ (z : H ⊗[k] H) :
      C (map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) =
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z :=
    AlgHom.congr_fun map_comm_comp_map_includeRight z
  have h := congrArg C r.yang_baxter
  simp only [map_mul, h₁₂, h₁₃, h₂₃] at h
  let U : ((H ⊗[k] H) ⊗[k] H)ˣ := Units.map
    (((includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).comp
      (Algebra.TensorProduct.comm k H H).toAlgHom : H ⊗[k] H →* (H ⊗[k] H) ⊗[k] H)) r.R
  have hUv : (U : (H ⊗[k] H) ⊗[k] H) = (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
      (Algebra.TensorProduct.comm k H H r.R) := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have hUi : (↑U⁻¹ : (H ⊗[k] H) ⊗[k] H) = (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
      (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) := by
    rw [Units.coe_map_inv, MonoidHom.coe_ofClass, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  -- The equation `h` says that `U = R₂₁` semiconjugates `R₂₃ R₁₃` to `R₁₃ R₂₃`; invert `U`.
  rw [← hUv, mul_assoc, ← SemiconjBy] at h
  rw [← hUi, mul_assoc]
  exact h.units_inv_symm_left

/-- The monodromy `R₂₁ R` of an R-matrix, where `R₂₁` is `R` with its two legs exchanged. It is `1`
exactly when `R` is triangular, and its action on a tensor product of modules is the double
braiding. -/
def monodromy (r : RMatrix k H) : (H ⊗[k] H)ˣ :=
  Units.map (Algebra.TensorProduct.comm k H H : H ⊗[k] H →* H ⊗[k] H) r.R * r.R

/-- The monodromy is the product `R₂₁ R` in `H ⊗[k] H`. -/
theorem coe_monodromy (r : RMatrix k H) :
    (r.monodromy : H ⊗[k] H) = Algebra.TensorProduct.comm k H H r.R * r.R :=
  (rfl)

/-- The inverse of the monodromy is `R⁻¹ R₂₁⁻¹`. -/
theorem coe_monodromy_inv (r : RMatrix k H) :
    (↑r.monodromy⁻¹ : H ⊗[k] H) = ↑r.R⁻¹ * Algebra.TensorProduct.comm k H H ↑r.R⁻¹ := by
  rw [monodromy, mul_inv_rev, Units.val_mul, Units.coe_map_inv,
    MonoidHom.coe_ofClass]

/-- The monodromy `R₂₁ R` commutes with the image of the comultiplication. -/
theorem monodromy_mul_comul (r : RMatrix k H) (h : H) :
    (r.monodromy : H ⊗[k] H) * Bialgebra.comulAlgHom k H h =
      Bialgebra.comulAlgHom k H h * r.monodromy := by
  have hc := congrArg (Algebra.TensorProduct.comm k H H).symm (r.comm_comul_mul h)
  rw [map_mul, map_mul, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.comm_symm] at hc
  rw [coe_monodromy, mul_assoc, ← r.comm_comul_mul, ← mul_assoc, ← hc, mul_assoc]

/-- An R-matrix is triangular if `R₂₁ R = 1`, that is, if its monodromy is trivial. Its braiding
is then symmetric. -/
def IsTriangular (r : RMatrix k H) : Prop :=
  r.monodromy = 1

/-- An R-matrix is triangular if and only if its monodromy `R₂₁ R` is `1`. -/
theorem isTriangular_iff_monodromy_eq_one (r : RMatrix k H) :
    r.IsTriangular ↔ r.monodromy = 1 :=
  Iff.rfl

/-- An R-matrix is triangular if and only if `R₂₁ R = 1` in `H ⊗[k] H`. -/
theorem isTriangular_iff (r : RMatrix k H) :
    r.IsTriangular ↔ Algebra.TensorProduct.comm k H H r.R * r.R = 1 := by
  rw [isTriangular_iff_monodromy_eq_one, Units.ext_iff, coe_monodromy, Units.val_one]

/-- An R-matrix `R` is triangular if and only if `R₂₁ = R⁻¹`. -/
theorem isTriangular_iff_comm_R_eq_inv (r : RMatrix k H) :
    r.IsTriangular ↔ Algebra.TensorProduct.comm k H H r.R = ↑r.R⁻¹ := by
  rw [isTriangular_iff, Units.mul_eq_one_iff_eq_inv]

/-- `R₂₁⁻¹` conjugates the comultiplication into the opposite comultiplication. -/
private theorem comm_comul_mul_reverse (r : RMatrix k H) (h : H) :
    Algebra.TensorProduct.comm k H H (Bialgebra.comulAlgHom k H h) *
        Algebra.TensorProduct.comm k H H ↑r.R⁻¹ =
      Algebra.TensorProduct.comm k H H ↑r.R⁻¹ * Bialgebra.comulAlgHom k H h := by
  have h₁ : Bialgebra.comulAlgHom k H h * ↑r.R⁻¹ =
      ↑r.R⁻¹ * Algebra.TensorProduct.comm k H H (Bialgebra.comulAlgHom k H h) :=
    (SemiconjBy.units_inv_symm_left (a := r.R) (r.comm_comul_mul h).symm).eq.symm
  rw [← map_mul, h₁, map_mul, comm_comm]

/-- `(Δ ⊗ id) R₂₁⁻¹ = (R₂₁⁻¹)₁₃ (R₂₁⁻¹)₂₃`, the flip of `(id ⊗ Δ) R⁻¹ = R₁₂⁻¹ R₁₃⁻¹`. -/
private theorem comul_left_reverse (r : RMatrix k H) :
    map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) =
      map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)
          (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) *
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)
          (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) := by
  rw [← comm_comp_map_apply, r.comul_right_inv, map_mul, comm_comp_map_apply,
    comm_comp_map_apply]

/-- `(id ⊗ Δ) R₂₁⁻¹ = (R₂₁⁻¹)₁₃ (R₂₁⁻¹)₁₂`, the flip of `(Δ ⊗ id) R⁻¹ = R₂₃⁻¹ R₁₃⁻¹`. -/
private theorem comul_right_reverse (r : RMatrix k H) :
    map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) =
      map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H)
          (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) *
        map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H)
          (Algebra.TensorProduct.comm k H H ↑r.R⁻¹) := by
  rw [← comm_comp_map_apply, r.comul_left_inv, map_mul, comm_comp_map_apply,
    comm_comp_map_apply]

/-- The reverse `R₂₁⁻¹` of an R-matrix `R`, where `R₂₁` is `R` with its two legs exchanged. Its
braiding `c'_{M,N}` is the inverse of the braiding `c_{N,M}` of `R`. -/
def reverse (r : RMatrix k H) : RMatrix k H where
  R := Units.map (Algebra.TensorProduct.comm k H H : H ⊗[k] H →* H ⊗[k] H) r.R⁻¹
  comm_comul_mul := comm_comul_mul_reverse r
  comul_left := comul_left_reverse r
  comul_right := comul_right_reverse r

/-- The reverse of `R` is `R₂₁⁻¹`. -/
@[simp]
theorem coe_reverse_R (r : RMatrix k H) :
    (r.reverse.R : H ⊗[k] H) = Algebra.TensorProduct.comm k H H ↑r.R⁻¹ :=
  (rfl)

/-- The inverse of the reverse of `R` is `R₂₁`. -/
@[simp]
theorem coe_reverse_R_inv (r : RMatrix k H) :
    (↑r.reverse.R⁻¹ : H ⊗[k] H) = Algebra.TensorProduct.comm k H H r.R := by
  rw [reverse, Units.coe_map_inv, inv_inv, MonoidHom.coe_ofClass]

/-- Reversing an R-matrix twice gives it back. -/
@[simp]
theorem reverse_reverse (r : RMatrix k H) : r.reverse.reverse = r := by
  ext1
  rw [Units.ext_iff, coe_reverse_R, coe_reverse_R_inv, comm_comm]

/-- Reversal is injective on R-matrices. -/
theorem reverse_injective : Function.Injective (reverse : RMatrix k H → RMatrix k H) :=
  Function.LeftInverse.injective reverse_reverse

/-- Two R-matrices are equal exactly when their reverses are. -/
@[simp]
theorem reverse_inj {r s : RMatrix k H} : r.reverse = s.reverse ↔ r = s :=
  reverse_injective.eq_iff

/-- The monodromy of the reverse of `R` is the inverse of the monodromy of `R`. -/
@[simp]
theorem monodromy_reverse (r : RMatrix k H) : r.reverse.monodromy = r.monodromy⁻¹ := by
  rw [Units.ext_iff, coe_monodromy, coe_monodromy_inv, coe_reverse_R, comm_comm]

/-- The reverse of `R` is triangular if and only if `R` is. -/
@[simp]
theorem isTriangular_reverse_iff (r : RMatrix k H) : r.reverse.IsTriangular ↔ r.IsTriangular := by
  rw [isTriangular_iff_monodromy_eq_one, isTriangular_iff_monodromy_eq_one, monodromy_reverse,
    inv_eq_one]

/-- An R-matrix is its own reverse, `R₂₁⁻¹ = R`, if and only if it is triangular. -/
theorem reverse_eq_self_iff (r : RMatrix k H) : r.reverse = r ↔ r.IsTriangular := by
  rw [RMatrix.ext_iff, ← inv_inj, Units.ext_iff, coe_reverse_R_inv, isTriangular_iff,
    Units.mul_eq_one_iff_eq_inv]

variable (k H) in
/-- For a cocommutative bialgebra, `1` is an R-matrix. -/
def ofIsCocomm [Coalgebra.IsCocomm k H] : RMatrix k H where
  R := 1
  comm_comul_mul h := by
    rw [← AlgEquiv.coe_toLinearEquiv (Algebra.TensorProduct.comm k H H),
      Algebra.TensorProduct.comm_toLinearEquiv]
    simp
  comul_left := by simp
  comul_right := by simp

@[simp]
theorem ofIsCocomm_R [Coalgebra.IsCocomm k H] : (ofIsCocomm k H).R = 1 :=
  (rfl)

/-- The R-matrix `1` of a cocommutative bialgebra has monodromy `1`. -/
@[simp]
theorem monodromy_ofIsCocomm [Coalgebra.IsCocomm k H] : (ofIsCocomm k H).monodromy = 1 := by
  simp [monodromy]

/-- The R-matrix `1` of a cocommutative bialgebra is triangular. -/
@[simp]
theorem isTriangular_ofIsCocomm [Coalgebra.IsCocomm k H] : (ofIsCocomm k H).IsTriangular :=
  (isTriangular_iff_monodromy_eq_one _).2 monodromy_ofIsCocomm

/-- The R-matrix `1` of a cocommutative bialgebra is its own reverse. -/
@[simp]
theorem reverse_ofIsCocomm [Coalgebra.IsCocomm k H] : (ofIsCocomm k H).reverse = ofIsCocomm k H :=
  (reverse_eq_self_iff _).2 isTriangular_ofIsCocomm

section Map

variable (r : RMatrix k H) (f : H →ₐc[k] H')

private theorem comm_comul_mul_map (hf : Function.Surjective f) (h' : H') :
    Algebra.TensorProduct.comm k H' H' (Bialgebra.comulAlgHom k H' h') *
        map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R =
      map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R * Bialgebra.comulAlgHom k H' h' := by
  obtain ⟨h, rfl⟩ := hf h'
  simp only [BialgHom.comulAlgHom_apply_map, comm_comp_map_apply, ← map_mul, r.comm_comul_mul]

private theorem comul_right_map :
    map (AlgHom.id k H') (Bialgebra.comulAlgHom k H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) =
      map (AlgHom.id k H') (includeRight : H' →ₐ[k] H' ⊗[k] H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) *
        map (AlgHom.id k H') (includeLeft : H' →ₐ[k] H' ⊗[k] H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) := by
  -- Each leg map commutes with `f ⊗ f` up to `f ⊗ (f ⊗ f)`.
  rw [← AlgHom.comp_apply,
    map_comp_map_of_comp_eq_right (f : H →ₐ[k] H') (BialgHom.map_comp_comulAlgHom f),
    AlgHom.comp_apply, r.comul_right, map_mul]
  exact congrArg₂ (· * ·)
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_right (f : H →ₐ[k] H') (map_comp_includeRight _ _)) _).symm
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_right (f : H →ₐ[k] H') (map_comp_includeLeft _ _)) _).symm

/-- The image `(f ⊗ f) R` of an R-matrix `R` of `H` under a surjective bialgebra morphism
`f : H →ₐc[k] H'`, as an R-matrix of `H'`. A bialgebra equivalence `e` gives
`r.map e.toBialgHom e.surjective`. -/
def map (hf : Function.Surjective f) : RMatrix k H' where
  R := Units.map
    (Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') : H ⊗[k] H →* H' ⊗[k] H') r.R
  comm_comul_mul := comm_comul_mul_map r f hf
  comul_left := Bialgebra.TensorProduct.comul_left_map r.comul_left f (f : H →ₐ[k] H')
  comul_right := comul_right_map r f

@[simp]
theorem coe_map_R (hf : Function.Surjective f) :
    ((r.map f hf).R : H' ⊗[k] H') =
      Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R :=
  (rfl)

@[simp]
theorem coe_map_R_inv (hf : Function.Surjective f) :
    (↑(r.map f hf).R⁻¹ : H' ⊗[k] H') =
      Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') ↑r.R⁻¹ :=
  (rfl)

/-- A surjective bialgebra morphism `f` sends the monodromy of `R` to that of `(f ⊗ f) R`. -/
@[simp]
theorem coe_map_monodromy (hf : Function.Surjective f) :
    ((r.map f hf).monodromy : H' ⊗[k] H') =
      Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.monodromy := by
  rw [coe_monodromy, coe_monodromy, coe_map_R, map_mul, comm_comp_map_apply]

/-- A surjective bialgebra morphism `f` sends the inverse of the monodromy of `R` to that of
`(f ⊗ f) R`. -/
@[simp]
theorem coe_map_monodromy_inv (hf : Function.Surjective f) :
    (↑(r.map f hf).monodromy⁻¹ : H' ⊗[k] H') =
      Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') ↑r.monodromy⁻¹ := by
  rw [coe_monodromy_inv, coe_monodromy_inv, coe_map_R_inv, map_mul, comm_comp_map_apply]

/-- The image of a triangular R-matrix under a surjective bialgebra morphism is triangular. -/
theorem IsTriangular.map {r : RMatrix k H} (hr : r.IsTriangular) (hf : Function.Surjective f) :
    (r.map f hf).IsTriangular := by
  rw [isTriangular_iff_monodromy_eq_one, Units.ext_iff, coe_map_monodromy,
    r.isTriangular_iff_monodromy_eq_one.1 hr, Units.val_one, map_one, Units.val_one]

/-- The image of the reverse of `R` under a surjective bialgebra morphism is the reverse of the
image of `R`. -/
@[simp]
theorem reverse_map (hf : Function.Surjective f) : (r.map f hf).reverse = r.reverse.map f hf := by
  ext1
  rw [Units.ext_iff, coe_reverse_R, coe_map_R_inv, coe_map_R, coe_reverse_R, comm_comp_map_apply]

end Map

end RMatrix

end TauCeti
