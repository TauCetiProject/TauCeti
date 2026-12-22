/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Map
public import TauCeti.Analysis.CStarAlgebra.Stinespring.Commutant
import TauCeti.Analysis.CStarAlgebra.MaxTensor.Comparison

/-!
# Tensoring completely positive maps for the maximal norm

Let `φ : A → A'` be a completely positive map of C*-algebras and `B` a C*-algebra. Then
`φ ⊗ id : A ⊗[ℂ] B → A' ⊗[ℂ] B` is bounded for the maximal C*-norms, with
`‖(φ ⊗ id) x‖_max ≤ ‖φ‖ ‖x‖_max` (`TauCeti.maxTensorNorm_rTensor_le`). The same holds for `id ⊗ ψ`
(`TauCeti.maxTensorNorm_lTensor_le`) and for `φ ⊗ ψ`, with the product bound
`‖(φ ⊗ ψ) x‖_max ≤ ‖φ‖ ‖ψ‖ ‖x‖_max` (`TauCeti.maxTensorNorm_map_le`). The algebras may be nonunital
and lie in unrelated universes.

**Proof.** Let `(π, ρ)` be a commuting pair of representations of `A'` and `B` on `H`. The range of
the completely positive map `π ∘ φ : A → B(H)` commutes with that of `ρ`, so `ρ` lifts to a
representation `ρ'` on the Stinespring space of `π ∘ φ` commuting with the Stinespring
representation `σ` (`CompletelyPositiveMap.stinespringCommutantHom`), and
`π (φ a) ρ b = V† σ a ρ' b V` with `‖V‖² = ‖π ∘ φ‖ ≤ ‖φ‖`. So the operator of `(φ ⊗ id) x` for
`(π, ρ)` is the compression by `V` of the operator of `x` for the commuting pair `(σ, ρ')`.

**Universes.** `TauCeti.maxTensorNorm A B` is a supremum over Hilbert spaces in the universe
`max u v` of `A : Type u` and `B : Type v`, whereas the Stinespring space above also depends on the
universe of `A'`. The universal bound `TauCeti.norm_liftNonUnitalStarAlgHom_le_maxTensorNorm`
holds for star homomorphisms into a C*-algebra in any universe, so it applies to `(σ, ρ')`.

## Main declarations

* `TauCeti.maxTensorNorm_rTensor_le`, `TauCeti.maxTensorNorm_lTensor_le`,
  `TauCeti.maxTensorNorm_map_le`: completely positive maps tensor boundedly on the maximal norm.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.7.2–II.9.7.3.
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra InnerProductSpace

namespace TauCeti

/-! ### The norm bounds -/

section Norm

variable {A A' B B' : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B'] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder A'] [StarOrderedRing A'] [PartialOrder B] [StarOrderedRing B] [PartialOrder B']
  [StarOrderedRing B']

omit [PartialOrder B] [StarOrderedRing B] in
/-- If the range of a completely positive map `φ : A → B(H)` commutes with that of a
representation `ρ : B → B(H)`, then `‖Σ φ aᵢ * ρ bᵢ‖ ≤ ‖φ‖ ‖Σ aᵢ ⊗ bᵢ‖_max`. -/
theorem norm_mul'_map_le_mul_maxTensorNorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (φ : A →CP (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (h : ∀ a b, Commute (φ a) (ρ b)) (x : A ⊗[ℂ] B) :
    ‖LinearMap.mul' ℂ (H →L[ℂ] H)
        (TensorProduct.map φ.toLinearMap (ρ : B →ₗ[ℂ] H →L[ℂ] H) x)‖ ≤
      ‖φ.toContinuousLinearMap‖ * maxTensorNorm A B x := by
  let V := φ.stinespringOp
  let Φ := Algebra.TensorProduct.liftNonUnitalStarAlgHom φ.stinespringHom
    (φ.stinespringCommutantHom ρ h) (φ.commute_stinespringHom_stinespringCommutantHom ρ h)
  have hx : LinearMap.mul' ℂ (H →L[ℂ] H)
      (TensorProduct.map φ.toLinearMap (ρ : B →ₗ[ℂ] H →L[ℂ] H) x) = V.adjoint ∘L Φ x ∘L V := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, hx, hy, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    | tmul a b =>
      simpa [Φ, V] using
        (φ.adjoint_stinespringOp_comp_stinespringHom_mul_stinespringCommutantHom ρ h a b).symm
  have hΦ : ‖Φ x‖ ≤ maxTensorNorm A B x :=
    norm_liftNonUnitalStarAlgHom_le_maxTensorNorm _ _ _ x
  have := maxTensorNorm_nonneg x
  calc _ ≤ ‖V.adjoint‖ * (‖Φ x‖ * ‖V‖) := by
        rw [hx]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖V‖ * (maxTensorNorm A B x * ‖V‖) := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
    _ = ‖φ.toContinuousLinearMap‖ * maxTensorNorm A B x := by
        rw [← φ.norm_stinespringOp_sq]
        ring

omit [PartialOrder B] [StarOrderedRing B] in
/-- **Completely positive maps tensor boundedly on the maximal norm**: for a completely positive
`φ : A → A'`, `‖(φ ⊗ id) x‖_max ≤ ‖φ‖ ‖x‖_max`. -/
theorem maxTensorNorm_rTensor_le (φ : A →CP A') (x : A ⊗[ℂ] B) :
    maxTensorNorm A' B (φ.toLinearMap.rTensor B x) ≤
      ‖φ.toContinuousLinearMap‖ * maxTensorNorm A B x := by
  refine maxTensorNorm_le_of_forall fun p ↦ ?_
  let ψ : A →CP (p.H →L[ℂ] p.H) := (CompletelyPositiveMap.ofClass p.left).comp φ
  have hψ : ‖ψ.toContinuousLinearMap‖ ≤ ‖φ.toContinuousLinearMap‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ by
      rw [CompletelyPositiveMap.toContinuousLinearMap_apply, CompletelyPositiveMap.comp_apply]
      exact (NonUnitalStarAlgHom.norm_apply_le p.left (φ a)).trans
        (by simpa using φ.toContinuousLinearMap.le_opNorm a)
  have hx : p.tensorHom (φ.toLinearMap.rTensor B x) = LinearMap.mul' ℂ (p.H →L[ℂ] p.H)
      (TensorProduct.map ψ.toLinearMap (p.right : B →ₗ[ℂ] p.H →L[ℂ] p.H) x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [ψ]
  have hψc (a : A) (b : B) : Commute (ψ a) (p.right b) := by simpa [ψ] using p.commute (φ a) b
  rw [hx]
  exact (norm_mul'_map_le_mul_maxTensorNorm ψ p.right hψc x).trans
    (mul_le_mul_of_nonneg_right hψ (maxTensorNorm_nonneg x))

omit [PartialOrder A] [StarOrderedRing A] in
/-- For a completely positive `ψ : B → B'`, `‖(id ⊗ ψ) x‖_max ≤ ‖ψ‖ ‖x‖_max`. -/
theorem maxTensorNorm_lTensor_le (ψ : B →CP B') (x : A ⊗[ℂ] B) :
    maxTensorNorm A B' (ψ.toLinearMap.lTensor A x) ≤
      ‖ψ.toContinuousLinearMap‖ * maxTensorNorm A B x := by
  rw [← maxTensorNorm_comm, ← maxTensorNorm_comm x, ← LinearMap.rTensor_comm]
  exact maxTensorNorm_rTensor_le ψ _

/-- **Product bound**: for completely positive `φ : A → A'` and `ψ : B → B'`,
`‖(φ ⊗ ψ) x‖_max ≤ ‖φ‖ ‖ψ‖ ‖x‖_max`. -/
theorem maxTensorNorm_map_le (φ : A →CP A') (ψ : B →CP B') (x : A ⊗[ℂ] B) :
    maxTensorNorm A' B' (TensorProduct.map φ.toLinearMap ψ.toLinearMap x) ≤
      ‖φ.toContinuousLinearMap‖ * ‖ψ.toContinuousLinearMap‖ * maxTensorNorm A B x := by
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, mul_assoc]
  exact (maxTensorNorm_rTensor_le φ _).trans
    (mul_le_mul_of_nonneg_left (maxTensorNorm_lTensor_le ψ x) (norm_nonneg _))

end Norm

end TauCeti
