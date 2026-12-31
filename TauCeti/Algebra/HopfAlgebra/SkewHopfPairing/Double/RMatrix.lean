/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.RMatrix
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.CanonicalElement
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.Double.Hopf
import TauCeti.Algebra.Bialgebra.Tensor.Legs
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# The R-matrix of the double of a skew-Hopf pairing

Let `φ` be a skew-Hopf pairing of Hopf algebras `A` and `B` with a canonical element
`c = Σ cᵢ ⊗ dᵢ` (`TauCeti.SkewHopfPairing.IsCanonicalElement`). Then
`R = Σ (cᵢ ⊗ 1) ⊗ (1 ⊗ dᵢ)` is an R-matrix of the double `D_φ(A, B)`, with inverse
`Σ (S cᵢ ⊗ 1) ⊗ (1 ⊗ dᵢ)`. The identity `R Δ(x) = Δᵒᵖ(x) R`, for `x` in `A` or in `B`, is the cross
rule of the double contracted with the canonical element.

## Main definitions

* `TauCeti.SkewHopfPairing.IsCanonicalElement.rMatrix`: the R-matrix of the double.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Theorem IX.4.4.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra

namespace TauCeti.SkewHopfPairing.IsCanonicalElement

open Double

section Bialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] {φ : SkewHopfPairing R A B} {c : A ⊗[R] B}

/-- The image of the canonical element in `D ⊗ D` conjugates the comultiplication of the double `D`
into its opposite on `A`. -/
private theorem comm_comul_includeA_mul (hc : φ.IsCanonicalElement c) (a : A) :
    Algebra.TensorProduct.comm R (Double φ) (Double φ)
        (Bialgebra.comulAlgHom R (Double φ) (includeA a)) *
          Algebra.TensorProduct.map includeA includeB c =
      Algebra.TensorProduct.map includeA includeB c *
        Bialgebra.comulAlgHom R (Double φ) (includeA a) := by
  -- Both sides are images of elements of `A ⊗ D`; contracting these with `b` gives the cross rule.
  have key : Algebra.TensorProduct.map (.id R A) (includeA (φ := φ))
        (Algebra.TensorProduct.comm R A A (comul a)) *
          Algebra.TensorProduct.map (.id R A) includeB c =
      Algebra.TensorProduct.map (.id R A) includeB c *
        Algebra.TensorProduct.map (.id R A) includeA (comul a) := by
    refine hc.tensor_ext_left fun b ↦ ?_
    have h (b : B) : LinearMap.tensorComponent (φ.toLinearMap.flip b) (TensorProduct.comm R A _
        (Algebra.TensorProduct.map (.id R A) (includeB (φ := φ)) c)) = includeB b := by
      rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
        hc.tensorComponent_comm_map_id, AlgHom.toLinearMap_apply]
    rw [φ.tensorComponent_flip_mul (ℛ R b), φ.tensorComponent_flip_mul (ℛ R b)]
    simp only [h, ← (ℛ R a).eq, map_sum]
    simpa [Finset.sum_mul, Finset.mul_sum, Finset.sum_comm (s := (ℛ R b).index)] using
      (cross_rule (φ := φ) (ℛ R a) (ℛ R b)).symm
  have hΔ : Bialgebra.comulAlgHom R (Double φ) (includeA a) =
      Algebra.TensorProduct.map includeA includeA (comul a) := by
    rw [Bialgebra.comulAlgHom_apply, comul_includeA, Algebra.TensorProduct.map_apply_eq_map]
  have := congrArg (Algebra.TensorProduct.map (includeA (φ := φ)) (.id R (Double φ))) key
  simpa only [map_mul, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
    AlgHom.id_comp, hΔ, Algebra.TensorProduct.comm_comp_map_apply] using this

/-- The image of the canonical element in `D ⊗ D` conjugates the comultiplication of the double `D`
into its opposite on `B`. -/
private theorem comm_comul_includeB_mul (hc : φ.IsCanonicalElement c) (b : B) :
    Algebra.TensorProduct.comm R (Double φ) (Double φ)
        (Bialgebra.comulAlgHom R (Double φ) (includeB b)) *
          Algebra.TensorProduct.map includeA includeB c =
      Algebra.TensorProduct.map includeA includeB c *
        Bialgebra.comulAlgHom R (Double φ) (includeB b) := by
  -- Both sides are images of elements of `D ⊗ B`; contracting these with `a` gives the cross rule.
  have key : Algebra.TensorProduct.map (includeB (φ := φ)) (.id R B)
        (Algebra.TensorProduct.comm R B B (comul b)) *
          Algebra.TensorProduct.map includeA (.id R B) c =
      Algebra.TensorProduct.map includeA (.id R B) c *
        Algebra.TensorProduct.map includeB (.id R B) (comul b) := by
    refine hc.tensor_ext fun a ↦ ?_
    have h (a : A) : LinearMap.tensorComponent (φ a)
        (Algebra.TensorProduct.map (includeA (φ := φ)) (.id R B) c) = includeA a := by
      rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id, hc.tensorComponent_map_id,
        AlgHom.toLinearMap_apply]
    rw [φ.tensorComponent_apply_mul (ℛ R a), φ.tensorComponent_apply_mul (ℛ R a)]
    simp only [h, ← (ℛ R b).eq, map_sum]
    simpa [Finset.sum_mul, Finset.mul_sum] using cross_rule (φ := φ) (ℛ R a) (ℛ R b)
  have hΔ : Bialgebra.comulAlgHom R (Double φ) (includeB b) =
      Algebra.TensorProduct.map includeB includeB (comul b) := by
    rw [Bialgebra.comulAlgHom_apply, comul_includeB, Algebra.TensorProduct.map_apply_eq_map]
  have := congrArg (Algebra.TensorProduct.map (.id R (Double φ)) (includeB (φ := φ))) key
  simpa only [map_mul, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
    AlgHom.id_comp, hΔ, Algebra.TensorProduct.comm_comp_map_apply] using this

/-- The image of the canonical element in `D ⊗ D` conjugates the comultiplication of the double `D`
into its opposite. -/
private theorem comm_comul_mul (hc : φ.IsCanonicalElement c) (x : Double φ) :
    Algebra.TensorProduct.comm R (Double φ) (Double φ) (Bialgebra.comulAlgHom R (Double φ) x) *
        Algebra.TensorProduct.map includeA includeB c =
      Algebra.TensorProduct.map includeA includeB c * Bialgebra.comulAlgHom R (Double φ) x := by
  induction x using inductionOn with
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  | pure a b =>
    rw [← includeA_mul_includeB, map_mul, map_mul]
    -- By the two previous lemmas the image of `c` semiconjugates `Δ` into `Δᵒᵖ` on each factor.
    exact (SemiconjBy.mul_right (hc.comm_comul_includeA_mul a).symm
      (hc.comm_comul_includeB_mul b).symm).eq.symm

end Bialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [Semiring B]
  [HopfAlgebra R B] {φ : SkewHopfPairing R A B} {c : A ⊗[R] B}

/-- The R-matrix `Σ (cᵢ ⊗ 1) ⊗ (1 ⊗ dᵢ)` of the double of a skew-Hopf pairing with canonical element
`c = Σ cᵢ ⊗ dᵢ`. -/
noncomputable def rMatrix (hc : φ.IsCanonicalElement c) : RMatrix R (Double φ) where
  R := Units.map (Algebra.TensorProduct.map (includeA (φ := φ)) (includeB (φ := φ)) :
      A ⊗[R] B →* Double φ ⊗[R] Double φ)
    ⟨c, TensorProduct.map (HopfAlgebra.antipode R) .id c, hc.mul_map_antipode, hc.map_antipode_mul⟩
  comm_comul_mul := by
    simpa only [Units.coe_map, MonoidHom.coe_ofClass] using hc.comm_comul_mul
  comul_left := by
    simpa only [coe_includeABialgHom, Units.coe_map, MonoidHom.coe_ofClass] using
      Bialgebra.TensorProduct.comul_left_map hc.comul_left (includeABialgHom (φ := φ))
        (includeB (φ := φ))
  comul_right := by
    simpa only [coe_includeBBialgHom, Units.coe_map, MonoidHom.coe_ofClass] using
      Bialgebra.TensorProduct.comul_right_map_reverse hc.comul_right (includeA (φ := φ))
        (includeBBialgHom (φ := φ))

/-- The R-matrix of the double is the image of the canonical element. -/
@[simp]
theorem coe_rMatrix_R (hc : φ.IsCanonicalElement c) :
    (hc.rMatrix.R : Double φ ⊗[R] Double φ) =
      Algebra.TensorProduct.map includeA includeB c :=
  (rfl)

/-- The inverse of the R-matrix of the double is `Σ (S cᵢ ⊗ 1) ⊗ (1 ⊗ dᵢ)`. -/
@[simp]
theorem coe_rMatrix_R_inv (hc : φ.IsCanonicalElement c) :
    (↑hc.rMatrix.R⁻¹ : Double φ ⊗[R] Double φ) =
      Algebra.TensorProduct.map includeA includeB
        (TensorProduct.map (HopfAlgebra.antipode R) .id c) :=
  (rfl)

end TauCeti.SkewHopfPairing.IsCanonicalElement
