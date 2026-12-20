/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Actual integral-weight vector-valued modular forms

`IsVectorValuedForm rho k F` is the vector-valued form condition of Calegari–Dimitrov–Tang,
Definition 7.3.1 (pp. 688–689): the two representation conditions `rho (-1) = 1` and
semisimplicity of `rho T`, together with componentwise holomorphy, the full representation law
and at-most exponential growth after every modular translate.  `vectorComponent F j` is the
`j`-th coordinate function, with the rewrite lemmas that make the closure proofs and their
consumers free of `change` and `show ... by rfl` steps.

The vector-valued Sturm comparison in
`TauCeti.NumberTheory.ModularForms.VectorValued.SturmBound` takes the same conditions as
hypotheses rather than as a predicate; this module supplies the predicate and its zero,
addition and scalar-multiplication closure.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), 627–702, doi:10.1090/jams/1053, arXiv:2109.09040.
-/

public noncomputable section

open Complex Filter Function Matrix ModularGroup NumberField Set Topology UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold

namespace TauCeti

/-! ## Actual integral-weight vector-valued modular forms -/

/-- A function `F : ℍ → ℂⁿ` is an actual integral-weight vector-valued modular form for
`rho`, following Calegari–Dimitrov–Tang, Definition 7.3.1 (pp. 688–689). Besides the analytic
conditions, the representation is trivial on `-I` and its translation matrix has an eigenbasis,
i.e. is semisimple over `ℂ`. -/
structure IsVectorValuedForm {n : ℕ} (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ)
    (k : ℤ) (F : ℍ → Fin n → ℂ) : Prop where
  /-- The representation factors through `PSL₂(ℤ)`. -/
  neg_one : rho (-1) = 1
  /-- The translation matrix is semisimple over `ℂ`, expressed by an eigenbasis. -/
  semisimple_T : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
    ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i
  /-- Every component is holomorphic on the upper half-plane. -/
  holo : ∀ j, MDiff fun tau ↦ F tau j
  /-- The full-group weight-`k` covariance law for `rho`. -/
  slash_eq : ∀ (gamma : SL(2, ℤ)) (j),
    (fun tau ↦ F tau j) ∣[k] gamma = fun tau ↦ (rho gamma *ᵥ F tau) j
  /-- Every component of every modular translate grows at most exponentially at `i∞`. -/
  growth : ∀ (gamma : SL(2, ℤ)) (j), ∃ C : ℝ,
    (fun tau ↦ ((fun z ↦ F z j) ∣[k] gamma) tau) =O[atImInfty]
      fun tau ↦ Real.exp (C * tau.im)

/-- The zero function is an actual vector-valued modular form for every admissible carrier. -/
theorem isVectorValuedForm_zero {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (k : ℤ)
    (hneg : rho (-1) = 1)
    (hsemi : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i) :
    IsVectorValuedForm rho k (fun _ _ ↦ 0) where
  neg_one := hneg
  semisimple_T := hsemi
  holo _ := mdifferentiable_const
  slash_eq gamma _ := by
    rw [← Pi.zero_def, SlashAction.zero_slash]
    funext tau
    simp [Matrix.mulVec]
  growth gamma _ := ⟨0, by
    change ((fun _ : ℍ ↦ (0 : ℂ)) ∣[k] gamma) =O[atImInfty] _
    rw [show (fun _ : ℍ ↦ (0 : ℂ)) = 0 by rfl]
    rw [SlashAction.zero_slash]
    exact Asymptotics.isBigO_zero _ _⟩

/-- Addition preserves every defining condition of an actual vector-valued modular form. -/
theorem IsVectorValuedForm.add {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {k : ℤ}
    {F G : ℍ → Fin n → ℂ} (hF : IsVectorValuedForm rho k F)
    (hG : IsVectorValuedForm rho k G) :
    IsVectorValuedForm rho k (fun tau j ↦ F tau j + G tau j) where
  neg_one := hF.neg_one
  semisimple_T := hF.semisimple_T
  holo j := (hF.holo j).add (hG.holo j)
  slash_eq gamma j := by
    rw [← Pi.add_def, SlashAction.add_slash, hF.slash_eq, hG.slash_eq]
    funext tau
    exact congrFun (Matrix.mulVec_add (rho gamma) (F tau) (G tau)).symm j
  growth gamma j := by
    obtain ⟨C, hC⟩ := hF.growth gamma j
    obtain ⟨D, hD⟩ := hG.growth gamma j
    refine ⟨max C D, ?_⟩
    rw [show (fun tau ↦ F tau j + G tau j) =
      (fun tau ↦ F tau j) + (fun tau ↦ G tau j) by rfl, SlashAction.add_slash]
    exact (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left C D) hC).add
      (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right C D) hD)

/-- Scalar multiplication preserves every defining condition of an actual vector-valued modular
form. -/
theorem IsVectorValuedForm.smul {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {k : ℤ} {F : ℍ → Fin n → ℂ}
    (hF : IsVectorValuedForm rho k F) (c : ℂ) :
    IsVectorValuedForm rho k (fun tau j ↦ c • F tau j) where
  neg_one := hF.neg_one
  semisimple_T := hF.semisimple_T
  holo j := (hF.holo j).const_smul c
  slash_eq gamma j := by
    rw [← Pi.smul_def, ModularForm.SL_smul_slash, hF.slash_eq]
    funext tau
    exact congrFun (Matrix.mulVec_smul (rho gamma) c (F tau)).symm j
  growth gamma j := by
    obtain ⟨C, hC⟩ := hF.growth gamma j
    refine ⟨C, ?_⟩
    rw [show (fun tau ↦ c • F tau j) = c • (fun tau ↦ F tau j) by rfl,
      ModularForm.SL_smul_slash]
    exact hC.const_smul_left c

/-- The `j`-th scalar component of a vector-valued function. -/
abbrev vectorComponent {n : ℕ} (F : ℍ → Fin n → ℂ) (j : Fin n) : ℍ → ℂ :=
  fun tau ↦ F tau j

/-- Every component of the zero vector-valued function is the zero function. -/
theorem vectorComponent_zero {n : ℕ} (j : Fin n) :
    vectorComponent (0 : ℍ → Fin n → ℂ) j = 0 := rfl

/-- Components of a pointwise sum are the sums of the components. -/
theorem vectorComponent_add {n : ℕ} (F G : ℍ → Fin n → ℂ) (j : Fin n) :
    vectorComponent (fun tau i ↦ F tau i + G tau i) j =
      vectorComponent F j + vectorComponent G j := rfl

/-- Components of a pointwise scalar multiple are the scalar multiples of the components. -/
theorem vectorComponent_smul {n : ℕ} (c : ℂ) (F : ℍ → Fin n → ℂ) (j : Fin n) :
    vectorComponent (fun tau i ↦ c • F tau i) j = c • vectorComponent F j := rfl

/-- The single component of a one-dimensional carrier built from a scalar function is that
scalar function. -/
theorem vectorComponent_fin_one_const (f : ℍ → ℂ) (j : Fin 1) :
    vectorComponent (fun tau (_ : Fin 1) ↦ f tau) j = f := rfl

end TauCeti

end
