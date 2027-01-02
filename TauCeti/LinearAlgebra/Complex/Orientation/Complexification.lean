/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import TauCeti.LinearAlgebra.Complex.Orientation.Basic
import TauCeti.LinearAlgebra.Orientation.Shuffle

/-!
# The orientation of the complexification

Let `W` be a real vector space of dimension `n` with an orientation `o`. The complexification
`ℂ ⊗[ℝ] W` has two natural real orientations: the canonical orientation of a complex vector space,
that of `(v₁, i v₁, …, vₙ, i vₙ)`, and the orientation `o ⊕ o` of `W ⊕ W`, that of
`(v₁, …, vₙ, i v₁, …, i vₙ)`, under the real and imaginary parts. They differ by the sign
`(-1) ^ (n choose 2)` of the perfect shuffle
(`Orientation.map_complexOrientation_complexification`).

The sign appears in the comparison of the top Pontryagin class of an oriented vector bundle of even
rank with the square of its Euler class.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §15 (the orientation of the complexification of an oriented bundle).
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {n : ℕ}

/-- The comparison for the orientation of a basis. -/
private theorem map_complexOrientation_complexification_basis (b : Basis (Fin n) ℝ W)
    (hn : finrank ℝ W = n) :
    Orientation.map (Fin (n + n)) (complexificationLinearEquivProd W)
        (Orientation.reindex ℝ (ℂ ⊗[ℝ] W)
          (finCongr (by rw [finrank_baseChange, hn, two_mul]))
          (complexOrientation (ℂ ⊗[ℝ] W))) =
      (-1 : ℝˣ) ^ n.choose 2 • Orientation.prod b.orientation b.orientation hn hn := by
  have hc : n = finrank ℂ (ℂ ⊗[ℝ] W) := by rw [finrank_baseChange, hn]
  have h := (Algebra.TensorProduct.basis ℂ b).complexOrientation_eq_reindex hc
  let B : Basis (Fin n × Fin 2) ℝ (W × W) :=
    (Algebra.TensorProduct.basis ℂ b).complexToReal.map (complexificationLinearEquivProd W)
  -- `b ⊕ b` lists the pairs `(bᵢ, i bᵢ)` of `B` in block order, the complex orientation in
  -- interleaved order.
  have key := B.orientation_eq_neg_one_pow_choose_two_smul_orientation_reindex
    ((b.prod b).reindex finSumFinEquiv)
    (fun i ↦ by simp [B, Basis.prod_apply, complexificationLinearEquivProd_apply])
    fun i ↦ by
      rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd]
      simp [B, Basis.prod_apply, complexificationLinearEquivProd_apply]
  have hB : (B.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_two n)))).orientation =
      Orientation.map (Fin (n + n)) (complexificationLinearEquivProd W)
        (Orientation.reindex ℝ (ℂ ⊗[ℝ] W) (finCongr (by rw [finrank_baseChange, hn, two_mul]))
          (complexOrientation (ℂ ⊗[ℝ] W))) := by
    have he : finProdFinEquiv.trans (finCongr (Nat.mul_two n)) =
        (complexRealIndexEquiv n).trans (finCongr (Nat.two_mul n)) :=
      Equiv.ext fun ⟨i, k⟩ ↦ Fin.ext (by simp [Nat.add_comm])
    rw [he, Basis.orientation_reindex, Orientation.reindex_trans, Basis.orientation_map,
      ← Orientation.map_reindex, ← Orientation.map_reindex, h,
      Orientation.reindex_finCongr_reindex_finCongr]
  rw [← hB, Orientation.prod_basis_orientation b b hn hn, key, smul_smul, ← mul_pow]
  simp

/-- **The canonical orientation of `ℂ ⊗ W` and the orientation `o ⊕ o` of `W ⊕ W`** differ by the
sign `(-1) ^ (n choose 2)`, for a real vector space `W` of dimension `n` with orientation `o`. -/
theorem _root_.Orientation.map_complexOrientation_complexification (o : Orientation ℝ W (Fin n))
    (hn : finrank ℝ W = n) :
    Orientation.map (Fin (n + n)) (complexificationLinearEquivProd W)
        (Orientation.reindex ℝ (ℂ ⊗[ℝ] W)
          (finCongr (by rw [finrank_baseChange, hn, two_mul]))
          (complexOrientation (ℂ ⊗[ℝ] W))) =
      (-1 : ℝˣ) ^ n.choose 2 • Orientation.prod o o hn hn := by
  let b := finBasisOfFinrankEq ℝ W hn
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · exact map_complexOrientation_complexification_basis b hn
  · rw [Orientation.prod_neg_neg]
    exact map_complexOrientation_complexification_basis b hn

end TauCeti
