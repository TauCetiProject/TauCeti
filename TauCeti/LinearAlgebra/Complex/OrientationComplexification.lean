/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.LinearAlgebra.Orientation.Prod
import TauCeti.Data.Fin.Sum
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The orientation of the complexification

Let `W` be a real vector space of dimension `n` with an orientation `o`. The complexification
`ℂ ⊗[ℝ] W` has two natural real orientations: the canonical orientation of a complex vector space,
that of `(v₁, i v₁, …, vₙ, i vₙ)`, and the orientation `o ⊕ o` of `W ⊕ W`, that of
`(v₁, …, vₙ, i v₁, …, i vₙ)`, under the real and imaginary parts. They differ by the sign
`(-1) ^ (n choose 2)` of the perfect shuffle (`TauCeti.map_complexOrientation_complexification`).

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

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {n : ℕ}

/-- The real basis `(1 ⊗ bᵢ, i ⊗ bᵢ)` of `ℂ ⊗ W`, read in `W × W`, is the basis `b ⊕ b` with its two
halves interleaved. -/
private theorem reindex_complexToReal_map_complexification (b : Basis (Fin n) ℝ W) :
    ((Algebra.TensorProduct.basis ℂ b).complexToReal.map
        (complexificationLinearEquivProd W)).reindex (complexRealIndexEquiv n) =
      (b.prod b).reindex (finSumFinInterleaveEquiv n) := by
  refine Basis.eq_of_apply_eq fun j ↦ ?_
  obtain ⟨i | i, rfl⟩ := (finSumFinInterleaveEquiv n).surjective j
  · have h : (complexRealIndexEquiv n).symm (finSumFinInterleaveEquiv n (.inl i)) = (i, 0) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))
    simp [h, Basis.prod_apply, complexificationLinearEquivProd_apply]
  · have h : (complexRealIndexEquiv n).symm (finSumFinInterleaveEquiv n (.inr i)) = (i, 1) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))
    simp [h, Basis.prod_apply, complexificationLinearEquivProd_apply]

variable [FiniteDimensional ℝ W]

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
  -- `τ` is the perfect shuffle of `Fin (n + n)`, of sign `(-1) ^ (n choose 2)`.
  let τ : Equiv.Perm (Fin (n + n)) := finSumFinEquiv.symm.trans
    ((finSumFinInterleaveEquiv n).trans (finCongr (Nat.two_mul n)))
  have hτ : ((b.prod b).reindex (finSumFinInterleaveEquiv n)).reindex (finCongr (Nat.two_mul n)) =
      ((b.prod b).reindex finSumFinEquiv).reindex τ :=
    Basis.eq_of_apply_eq fun j ↦ by simp [τ]
  calc
    _ = (((Algebra.TensorProduct.basis ℂ b).complexToReal.map
          (complexificationLinearEquivProd W)).reindex (complexRealIndexEquiv n)
            |>.reindex (finCongr (Nat.two_mul n))).orientation := by
      rw [Basis.orientation_reindex, Basis.orientation_reindex, Basis.orientation_map,
        ← Orientation.map_reindex, h, ← Orientation.map_reindex, ← Orientation.reindex_trans]
      rfl
    _ = _ := by
      rw [reindex_complexToReal_map_complexification, hτ, Basis.orientation_reindex,
        ← Orientation.prod_basis_orientation b b hn hn, Orientation.reindex_perm,
        sign_finSumFinInterleaveEquiv]
      simp

/-- **The canonical orientation of `ℂ ⊗ W` and the orientation `o ⊕ o` of `W ⊕ W`** differ by the
sign `(-1) ^ (n choose 2)`, for a real vector space `W` of dimension `n` with orientation `o`. -/
theorem map_complexOrientation_complexification (o : Orientation ℝ W (Fin n))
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
