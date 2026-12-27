/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Inverse
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.Half

/-!
# The bar involution and the quasi-R-matrix

Let `ψ` be Lusztig's bar involution of `U = QuantizedEnvelopingAlgebra D q`, semilinear for an
involution `σ` of the field with `σ q = q⁻¹`. The semilinear map `ψ ⊗ ψ` of `U ⊗ U` exchanges the
components `Θ^L_ν` of Lusztig's quasi-R-matrix with the components `Θ_ν` of its inverse. Hence
`Θ^L` and its image under `ψ ⊗ ψ` are inverse to each other. The sums are stated degree by degree.

The twisted coproduct `Δ' = (ψ ⊗ ψ) Δ ψ` has on generators the values that are used in the
intertwining relations `Δ(u) Θ^L = Θ^L Δ'(u)`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.tensorBar`: the semilinear map `ψ ⊗ ψ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.tensorBar_comulAlgHom_lusztigBar_e`,
  `TauCeti.QuantizedEnvelopingAlgebra.tensorBar_comulAlgHom_lusztigBar_f`,
  `TauCeti.QuantizedEnvelopingAlgebra.tensorBar_comulAlgHom_lusztigBar_k`: `Δ'` on generators.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorBar_lusztigQuasiRComponent`,
  `TauCeti.QuantizedEnvelopingAlgebra.tensorBar_quasiRComponent`: `ψ ⊗ ψ` exchanges `Θ^L_ν` and
  `Θ_ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.sum_lusztigQuasiRComponent_mul_tensorBar`,
  `TauCeti.QuantizedEnvelopingAlgebra.sum_tensorBar_mul_lusztigQuasiRComponent`: the product of
  `Θ^L` and its image under `ψ ⊗ ψ` is `1`, in both orders.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Theorem 4.1.2 and Corollary 4.1.3.
-/

public section

open Finset TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {σ : K →+* K} (hq : q ≠ 0) (hσ : σ q = q⁻¹)
  (hσ₂ : Function.Involutive σ)

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### The map `ψ ⊗ ψ` -/

variable (D) in
/-- The semilinear map `ψ ⊗ ψ` of `U ⊗ U`, where `ψ` is Lusztig's bar involution of `U`, for
`q ≠ 0` and an involution `σ` of the field with `σ q = q⁻¹`. -/
noncomputable def tensorBar : U ⊗[K] U →ₛₗ[σ] U ⊗[K] U :=
  let ψ : U →ₛₗ[σ] U :=
    { toFun := lusztigBar D hq hσ hσ₂
      map_add' := map_add _
      map_smul' := lusztigBar_smul D hq hσ hσ₂ }
  TensorProduct.map ψ ψ

/-- `(ψ ⊗ ψ) (x ⊗ y) = ψ x ⊗ ψ y`. -/
@[simp]
theorem tensorBar_tmul (x y : U) : tensorBar D hq hσ hσ₂ (x ⊗ₜ[K] y) =
    lusztigBar D hq hσ hσ₂ x ⊗ₜ[K] lusztigBar D hq hσ hσ₂ y := (rfl)

/-- `ψ ⊗ ψ` preserves `1`. -/
@[simp]
theorem tensorBar_one : tensorBar D hq hσ hσ₂ 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, tensorBar_tmul, map_one]

/-- `ψ ⊗ ψ` is multiplicative. -/
@[simp]
theorem tensorBar_mul (x y : U ⊗[K] U) :
    tensorBar D hq hσ hσ₂ (x * y) = tensorBar D hq hσ hσ₂ x * tensorBar D hq hσ hσ₂ y := by
  induction x with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul a' b' => simp

/-- `ψ ⊗ ψ` is an involution. -/
@[simp]
theorem tensorBar_tensorBar (x : U ⊗[K] U) :
    tensorBar D hq hσ hσ₂ (tensorBar D hq hσ hσ₂ x) = x := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- `Δ'(Eᵢ) = Eᵢ ⊗ 1 + Kᵢ⁻¹ ⊗ Eᵢ`, for `Δ' = (ψ ⊗ ψ) Δ ψ`. -/
theorem tensorBar_comulAlgHom_lusztigBar_e (i : ι) :
    tensorBar D hq hσ hσ₂ (comulAlgHom D q (lusztigBar D hq hσ hσ₂ (e D q i))) =
      e D q i ⊗ₜ[K] 1 + simpleKInv D q i ⊗ₜ[K] e D q i := by
  simp

/-- `Δ'(Fᵢ) = Fᵢ ⊗ Kᵢ + 1 ⊗ Fᵢ`, for `Δ' = (ψ ⊗ ψ) Δ ψ`. -/
theorem tensorBar_comulAlgHom_lusztigBar_f (i : ι) :
    tensorBar D hq hσ hσ₂ (comulAlgHom D q (lusztigBar D hq hσ hσ₂ (f D q i))) =
      f D q i ⊗ₜ[K] simpleK D q i + 1 ⊗ₜ[K] f D q i := by
  simp

/-- `Δ'(K_y) = K_y ⊗ K_y`, for `Δ' = (ψ ⊗ ψ) Δ ψ`. -/
theorem tensorBar_comulAlgHom_lusztigBar_k (y : Y) :
    tensorBar D hq hσ hσ₂ (comulAlgHom D q (lusztigBar D hq hσ hσ₂ (k D q y))) =
      k D q y ⊗ₜ[K] k D q y := by
  simp

/-- `ψ ⊗ ψ` preserves `U ⊗ U⁺_ν`. -/
theorem tensorBar_mem_tensorPositivePiece {ν : ι →₀ ℕ} {x : U ⊗[K] U}
    (hx : x ∈ tensorPositivePiece D q ν) :
    tensorBar D hq hσ hσ₂ x ∈ tensorPositivePiece D q ν := by
  rw [tensorPositivePiece_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, y, hy, rfl⟩ := hx
    rw [tensorBar_tmul, lusztigBar_positiveHalf]
    exact tmul_positiveHalf_mem_tensorPositivePiece _ (halfBar_mem_halfGradedPiece _ _ _ _ hy)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-! ### The quasi-R-matrix -/

variable (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

/-- **`(ψ ⊗ ψ) Θ^L_ν = Θ_ν`**, for `q ≠ 0`, no `qᵢ² = 1`, and `ψ` semilinear for an involution `σ`
with `σ q = q⁻¹`. -/
@[simp]
theorem tensorBar_lusztigQuasiRComponent (ν : ι →₀ ℕ) :
    tensorBar D hq hσ hσ₂ (lusztigQuasiRComponent hq hq2 ν) = quasiRComponent hq hq2 ν := by
  refine eq_quasiRComponent hq hq2
    (Z := fun ν => tensorBar D hq hσ hσ₂ (lusztigQuasiRComponent hq hq2 ν))
    (fun ν => tensorBar_mem_tensorPositivePiece hq hσ hσ₂
      (lusztigQuasiRComponent_mem_tensorPositivePiece hq hq2 ν)) (by simp) (fun ν i => ?_) ν
  simpa using (congrArg (tensorBar D hq hσ hσ₂)
    (one_tmul_f_mul_lusztigQuasiRComponent_add_single_add hq hq2 ν i)).symm

/-- **`(ψ ⊗ ψ) Θ_ν = Θ^L_ν`**, for `q ≠ 0`, no `qᵢ² = 1`, and `ψ` semilinear for an involution `σ`
with `σ q = q⁻¹`. -/
@[simp]
theorem tensorBar_quasiRComponent (ν : ι →₀ ℕ) :
    tensorBar D hq hσ hσ₂ (quasiRComponent hq hq2 ν) = lusztigQuasiRComponent hq hq2 ν := by
  rw [← tensorBar_lusztigQuasiRComponent hq hσ hσ₂ hq2, tensorBar_tensorBar]

/-- **The inverse of Lusztig's quasi-R-matrix is its image under `ψ ⊗ ψ`**, in degree `ν` of the
second factor, for `q ≠ 0`, no `qᵢ² = 1`, and `ψ` semilinear for an involution `σ` with
`σ q = q⁻¹`. -/
theorem sum_lusztigQuasiRComponent_mul_tensorBar (ν : ι →₀ ℕ) :
    ∑ r ∈ antidiagonal ν, lusztigQuasiRComponent hq hq2 r.1 *
      tensorBar D hq hσ hσ₂ (lusztigQuasiRComponent hq hq2 r.2) = if ν = 0 then 1 else 0 := by
  simpa only [tensorBar_lusztigQuasiRComponent] using
    sum_lusztigQuasiRComponent_mul_quasiRComponent hq hq2 ν

/-- **The inverse of Lusztig's quasi-R-matrix is its image under `ψ ⊗ ψ`**, in the other order
and under the same hypotheses: `q ≠ 0`, no `qᵢ² = 1`, and `ψ` semilinear for an involution `σ` with
`σ q = q⁻¹`. -/
theorem sum_tensorBar_mul_lusztigQuasiRComponent (ν : ι →₀ ℕ) :
    ∑ r ∈ antidiagonal ν, tensorBar D hq hσ hσ₂ (lusztigQuasiRComponent hq hq2 r.1) *
      lusztigQuasiRComponent hq hq2 r.2 = if ν = 0 then 1 else 0 := by
  simpa only [tensorBar_lusztigQuasiRComponent] using
    sum_quasiRComponent_mul_lusztigQuasiRComponent hq hq2 ν

end TauCeti.QuantizedEnvelopingAlgebra
