/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic

/-!
# The intrinsic quadratic Fock state of a Gram form

The bilinear dual basis expresses the finite quadratic Heisenberg state for a
nondegenerate form. Its value is independent of the finite creation basis, without
an orthogonal Gram presentation or a symmetry assumption. For a symmetric form
with two nonzero in the coefficient field, the two dual contractions supply the
identity contraction required by the conformal Fock construction.

This is a prerequisite for the canonical Heisenberg/Fock conformal comparison in
VertexOperatorAlgebrasAndTensorCategories 0.3 and 0.3b, and its lattice application
in 0.3c. It does not supply lattice fields or a conformal structure by itself.

Contribution by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/

public section
noncomputable section
open scoped BigOperators
open Module SymmetricAlgebra
namespace TauCeti.HeisenbergFockSpace

variable {R H I J : Type*} [Field R] [AddCommGroup H] [Module R H]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The canonical bilinear dual basis reconstructs every state direction. -/
private theorem dual_contraction (B : LinearMap.BilinForm R H) (hn : B.Nondegenerate)
    (b : Basis I R H) (h : H) :
    ∑ i, B h (b i) • B.dualBasis hn b i = h := by
  simpa only [LinearMap.BilinForm.dualBasis_repr_apply] using
    (B.dualBasis hn b).sum_repr h

/-- Symmetry and the existing dual-basis involution give the reverse contraction. -/
private theorem primal_contraction (B : LinearMap.BilinForm R H) (hn : B.Nondegenerate)
    (hs : B.IsSymm) (b : Basis I R H) (h : H) :
    ∑ i, B h (B.dualBasis hn b i) • b i = h := by
  simpa only [LinearMap.BilinForm.dualBasis_dualBasis hn hs b] using
    dual_contraction B hn (B.dualBasis hn b) h

/-- Half the two dual contractions is precisely the finite quadratic identity. -/
theorem quadraticState_contraction [NeZero (2 : R)]
    (B : LinearMap.BilinForm R H) (hn : B.Nondegenerate)
    (hs : B.IsSymm) (b : Basis I R H) (h : H) :
    ∑ i, (2 : R)⁻¹ •
      (B h (b i) • B.dualBasis hn b i + B h (B.dualBasis hn b i) • b i) = h := by
  rw [← Finset.smul_sum, Finset.sum_add_distrib,
    dual_contraction B hn b h, primal_contraction B hn hs b h,
    ← two_smul R h, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : R)), one_smul]

/-- Half the sum of a creation basis paired with its canonical bilinear dual basis. -/
@[expose] def quadraticState (B : LinearMap.BilinForm R H) (hn : B.Nondegenerate)
    (b : Basis I R H) : HeisenbergFockSpace R H :=
  (2 : R)⁻¹ • ∑ i, ι R (ℕ →₀ H) (Finsupp.single 0 (b i)) *
    ι R (ℕ →₀ H) (Finsupp.single 0 (B.dualBasis hn b i))

/-- The actual Fock state is independent of the finite creation basis. -/
theorem quadraticState_basis_independent (B : LinearMap.BilinForm R H)
    (hn : B.Nondegenerate) (b : Basis I R H) (c : Basis J R H) :
    quadraticState B hn b = quadraticState B hn c := by
  let g : H →ₗ[R] HeisenbergFockSpace R H :=
    ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0
  have hg (x : H) : ∑ j, c.repr x j • g (c j) = g x := by
    simpa only [map_sum, map_smul] using congrArg g (c.sum_repr x)
  have coord (x : H) (j : J) : c.repr x j = B (B.dualBasis hn c j) x := by
    conv_rhs => rw [← c.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, B.apply_dualBasis_left,
      mul_ite, mul_one, mul_zero]
    simp
  have hd (j : J) : ∑ i, c.repr (b i) j • g (B.dualBasis hn b i) =
      g (B.dualBasis hn c j) := by
    simpa only [map_sum, map_smul, coord] using
      congrArg g (dual_contraction B hn b
        (B.dualBasis hn c j))
  have hsum : ∑ i, g (b i) * g (B.dualBasis hn b i) =
      ∑ j, g (c j) * g (B.dualBasis hn c j) := by
    calc
      _ = ∑ i, (∑ j, c.repr (b i) j • g (c j)) * g (B.dualBasis hn b i) := by
        simp only [hg]
      _ = ∑ j, g (c j) * (∑ i, c.repr (b i) j • g (B.dualBasis hn b i)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
        rw [Finset.sum_comm]
      _ = _ := by simp only [hd]
  exact congrArg ((2 : R)⁻¹ • ·) hsum

end TauCeti.HeisenbergFockSpace
