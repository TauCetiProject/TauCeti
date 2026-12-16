/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Congr
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Grading
import TauCeti.Algebra.DirectSum.Internal

/-!
# Tensor length under ring maps

For an injective additive and multiplicative map from a relative quadratic algebra,
the degrees of the base and generators suffice to identify length with degree. In particular
a change of bimodule generators identifying the relations preserves length.
The homogeneous projections commute with the map by `TauCeti.DirectSum.map_decompose_restrict`.
-/

public section

open MulOpposite

namespace TauCeti.RelativeQuadraticAlgebra

variable {k S V : Type*} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  (R : Relations k S V)

/-- An injective additive and multiplicative map identifies length with degree if it
sends the base and generators to degrees zero and one, respectively. -/
theorem map_mem_iff_of_injective {C σ : Type*} [NonUnitalNonAssocSemiring C] [SetLike σ C]
    [AddSubmonoidClass σ C] (𝒞 : ℕ → σ) [SetLike.GradedMul 𝒞] [DirectSum.Decomposition 𝒞]
    {F : Type*} [FunLike F (RelativeQuadraticAlgebra R) C]
    [NonUnitalRingHomClass F (RelativeQuadraticAlgebra R) C]
    (f : F) (hf : Function.Injective f)
    (hb : ∀ s, f (base R s) ∈ 𝒞 0) (hg : ∀ v, f (ι R v) ∈ 𝒞 1)
    {n : ℕ} {x : RelativeQuadraticAlgebra R} : f x ∈ 𝒞 n ↔ x ∈ lengthPiece R n := by
  have he {i : ℕ} {y : RelativeQuadraticAlgebra R} (hy : y ∈ lengthPiece R i) : f y ∈ 𝒞 i := by
    rw [mem_lengthPiece] at hy
    induction hy with
    | base s => exact hb s
    | gen v => exact hg v
    | zero i => rw [map_zero]; exact zero_mem _
    | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c _ ha =>
      -- Ground scalars come from the base, so the target needs no algebra structure.
      rw [Algebra.smul_def, ← (base R).commutes c, map_mul]
      simpa only [zero_add] using SetLike.mul_mem_graded (hb (algebraMap k S c)) ha
    | mul _ _ ha hb => rw [map_mul]; exact SetLike.mul_mem_graded ha hb
  refine ⟨fun h ↦ ?_, he⟩
  -- The map commutes with homogeneous projections, even without a target algebra structure.
  rw [← hf ((TauCeti.DirectSum.map_decompose_restrict 𝒞 (lengthPiece R) f
    (fun _ _ ↦ he) n x).trans (DirectSum.decompose_of_mem_same 𝒞 h))]
  exact SetLike.coe_mem _

variable {W : Type*} [AddCommGroup W] [Module k W] [Module S W] [Module Sᵐᵒᵖ W]
  [IsScalarTower k S W] [IsScalarTower k Sᵐᵒᵖ W] [SMulCommClass S Sᵐᵒᵖ W]

/-- An invertible change of bimodule generators preserves and reflects tensor length. -/
@[simp]
theorem congrGenerators_mem_lengthPiece_iff (Q : Relations k S W) (e : V ≃ₗ[k] W)
    (hl : ∀ (s : S) v, e (s • v) = s • e v) (hr : ∀ (s : S) v, e (op s • v) = op s • e v)
    (h : ∀ z, BalancedTensorProduct.congr e e hr hl z ∈ Q ↔ z ∈ R)
    {n : ℕ} {x : RelativeQuadraticAlgebra R} :
    congrGenerators R Q e hl hr h x ∈ lengthPiece Q n ↔ x ∈ lengthPiece R n := by
  refine map_mem_iff_of_injective R _ (congrGenerators R Q e hl hr h)
    (congrGenerators R Q e hl hr h).injective ?_ ?_
  · intro s
    rw [congrGenerators_base]
    exact base_mem_lengthPiece_zero Q s
  · intro v
    rw [congrGenerators_ι]
    exact ι_mem_lengthPiece_one Q (e v)

end TauCeti.RelativeQuadraticAlgebra
