/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Quadratic.Defs
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Gram
public import TauCeti.LinearAlgebra.BilinearForm.Contraction

/-!
# Finite quadratic states and the intrinsic Gram state

For a symmetric form over a field with two nonzero, a finite identity contraction
identifies its weighted quadratic Fock state with the existing basis-independent
Gram state. The caller supplies `[Module.Finite R H]`, while the contraction
supplies nondegeneracy. The proof reuses the existing quadratic-state sum over
a basis and its dual basis.
No orthogonal basis or scalar Gram matrix is required.
-/

public section
noncomputable section
open LinearMap.BilinForm
open scoped BigOperators
namespace TauCeti.HeisenbergFockSpace
open Module _root_.SymmetricAlgebra TauCeti TauCeti.HeisenbergFockSpace
open TauCeti.HeisenbergFockSpace
variable {R H I : Type*} [Field R] [AddCommGroup H] [Module R H]

/-- The finite quadratic state is the existing intrinsic Gram state whenever two is invertible. -/
theorem finiteQuadraticState_eq_quadraticState [Module.Finite R H]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (h2 : (2 : R) ≠ 0) :
    finiteQuadraticState s c a b =
      quadraticState B (LinearMap.BilinForm.nondegenerate_of_contraction B hB s c a b hc) := by
  classical
  let basis := Module.finBasis R H
  let hn := LinearMap.BilinForm.nondegenerate_of_contraction B hB s c a b hc
  let g : H →ₗ[R] HeisenbergFockSpace R H := ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0
  let f := (LinearMap.mul R (HeisenbergFockSpace R H)).compl₁₂ g g
  have hf : ∀ x y, f x y = f y x := by
    intro x y
    exact mul_comm (g x) (g y)
  have ht := sum_apply_dualBasis_eq_two_smul_sum_of_contraction B hn basis f hf s c a b hc
  simp only [f, g, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, Finsupp.lsingle_apply] at ht
  rw [← finiteQuadraticState_def] at ht
  rw [quadraticState_eq_sum B hn basis, ht, smul_smul, inv_mul_cancel₀ h2, one_smul]
end TauCeti.HeisenbergFockSpace

