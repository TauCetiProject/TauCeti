/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.TensorProduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Inverse
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.Half

/-!
# The bar involution and the quasi-R-matrix

Let `ψ` be Lusztig's bar involution of `U = QuantizedEnvelopingAlgebra D q`, semilinear for an
involution `σ` of the field with `σ q = q⁻¹`. The semilinear map `ψ ⊗ ψ` of `U ⊗ U` exchanges the
components `Θ^L_ν` of Lusztig's quasi-R-matrix with the components `Θ_ν` of its inverse. Hence
`Θ^L` and its image under `ψ ⊗ ψ` are inverse to each other. The sums are stated degree by degree.

## Main results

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

/-- `ψ ⊗ ψ` preserves `U ⊗ U⁺_ν`. -/
theorem tensorBar_mem_tensorPositivePiece {ν : ι →₀ ℕ} {x : U ⊗[K] U}
    (hx : x ∈ tensorPositivePiece D q ν) :
    tensorBar D hq hσ hσ₂ x ∈ tensorPositivePiece D q ν := by
  rw [tensorPositivePiece_eq_span] at hx ⊢
  refine Submodule.mapsTo_span ?_ hx
  rintro _ ⟨u, y, hy, rfl⟩
  rw [tensorBar_tmul, lusztigBar_positiveHalf]
  exact ⟨_, _, halfBar_mem_halfGradedPiece _ _ _ _ hy, rfl⟩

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
