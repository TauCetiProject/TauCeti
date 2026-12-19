/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic

/-!
# The intrinsic quadratic Fock state of a Gram form

The bilinear dual basis expresses the finite quadratic Heisenberg state for a
nondegenerate form. Its value is independent of the finite creation basis, without
an orthogonal Gram presentation or a symmetry assumption. For a symmetric form
with two nonzero in the coefficient field, the two dual contractions supply the
identity contraction required by the conformal Fock construction.

Contribution by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/

public section
noncomputable section
open scoped BigOperators
open Module SymmetricAlgebra
namespace TauCeti.HeisenbergFockSpace

variable {R H I J : Type*} [Field R] [AddCommGroup H] [Module R H]
variable [Fintype I] [Fintype J]

open Classical in
/-- Half the two dual contractions is precisely the finite quadratic identity. -/
theorem quadraticState_contraction [NeZero (2 : R)]
    (B : LinearMap.BilinForm R H) (hn : B.Nondegenerate)
    (hs : B.IsSymm) (b : Basis I R H) (h : H) :
    ∑ i, (2 : R)⁻¹ •
      (B h (b i) • B.dualBasis hn b i + B h (B.dualBasis hn b i) • b i) = h := by
  have hd := B.sum_apply_smul_dualBasis hn b h
  have hp : ∑ i, B h (B.dualBasis hn b i) • b i = h := by
    simpa only [hs.eq] using B.sum_apply_dualBasis_smul hn b h
  rw [← Finset.smul_sum, Finset.sum_add_distrib, hd, hp,
    ← two_smul R h, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : R)), one_smul]

open Classical in
/-- Half the sum of a creation basis paired with its canonical bilinear dual basis. -/
@[expose] def quadraticState (B : LinearMap.BilinForm R H) (hn : B.Nondegenerate)
    (b : Basis I R H) : HeisenbergFockSpace R H :=
  (2 : R)⁻¹ • ∑ i, ι R (ℕ →₀ H) (Finsupp.single 0 (b i)) *
    ι R (ℕ →₀ H) (Finsupp.single 0 (B.dualBasis hn b i))

open Classical in
/-- The actual Fock state is independent of the finite creation basis. -/
theorem quadraticState_basis_independent (B : LinearMap.BilinForm R H)
    (hn : B.Nondegenerate) (b : Basis I R H) (c : Basis J R H) :
    quadraticState B hn b = quadraticState B hn c := by
  let g : H →ₗ[R] HeisenbergFockSpace R H :=
    ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0
  let f := (LinearMap.mul R (HeisenbergFockSpace R H)).compl₁₂ g g
  have h := f.sum_apply_dualBasis_eq hn b c
  exact congrArg ((2 : R)⁻¹ • ·) h

open Classical in
/-- A scalar Gram matrix gives the normalized sum of squares, including an empty basis. -/
theorem quadraticState_eq_scalarGram (B : LinearMap.BilinForm R H)
    (hn : B.Nondegenerate) (b : Basis I R H) (k : R)
    (hGram : ∀ i j, B (b i) (b j) = if j = i then k else 0) :
    quadraticState B hn b = (2 * k)⁻¹ •
      ∑ i, ι R (ℕ →₀ H) (Finsupp.single 0 (b i)) *
        ι R (ℕ →₀ H) (Finsupp.single 0 (b i)) := by
  have hk (i : I) : k ≠ 0 := by
    intro hk
    apply b.ne_zero i
    apply hn.1
    intro y
    rw [← b.sum_repr y]
    simp only [map_sum, map_smul, hGram, hk, ite_self, smul_zero,
      Finset.sum_const_zero]
  have hd : (B.dualBasis hn b : I → H) = fun i ↦ k⁻¹ • b i := by
    apply (B.dualBasis_eq_iff hn b _).2
    intro i j
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hGram]
    split_ifs with hij
    · simp only [inv_mul_cancel₀ (hk i)]
    · simp only [mul_zero]
  unfold quadraticState
  simp only [hd, ← Finsupp.smul_single, map_smul, mul_smul_comm,
    ← Finset.smul_sum, smul_smul, mul_inv_rev, mul_comm]

end TauCeti.HeisenbergFockSpace
