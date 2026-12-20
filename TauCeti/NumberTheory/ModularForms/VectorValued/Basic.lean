/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# Actual integral-weight vector-valued modular forms

`IsVectorValuedForm rho k F` is the vector-valued form condition of Calegari–Dimitrov–Tang,
Definition 7.3.1 (pp. 688–689): the two representation conditions `rho (-1) = 1` and
semisimplicity of `rho T`, together with componentwise holomorphy, the full representation law
and strip-local exponential growth, with constants depending on the strip.  The growth bound is
deliberately not uniform in `Re τ`: a component with a non-unitary `rho T` eigenvalue grows in
the real direction at fixed imaginary part.  `vectorComponent F j` is the `j`-th coordinate
function, with its zero, addition, scalar-multiplication and constant rewrite lemmas.

The vector-valued Sturm comparison in
`TauCeti.NumberTheory.ModularForms.VectorValued.SturmBound` takes holomorphy, covariance for a
representation of a subgroup `Γ` and exponential growth as hypotheses, without the `rho (-1) = 1`
and semisimplicity conditions; this module supplies the full predicate and its zero, addition
and scalar-multiplication closure.

## Main declarations

* `TauCeti.IsVectorValuedForm`: the CDT Definition 7.3.1 condition on `F : ℍ → ℂⁿ`.
* `TauCeti.isVectorValuedForm_zero`, `TauCeti.IsVectorValuedForm.add` and
  `TauCeti.IsVectorValuedForm.smul`: the zero form and closure under addition and scalars.
* `TauCeti.vectorComponent`: the `j`-th coordinate of a vector-valued function, with its
  rewrite lemmas, including `TauCeti.vectorComponent_const` for a constant carrier.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), 627–702, doi:10.1090/jams/1053, arXiv:2109.09040.
-/

public noncomputable section

open Complex Function Matrix ModularGroup Set Topology UpperHalfPlane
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
  /-- Strip-local exponential growth: on every vertical strip and above every positive height,
  each component is bounded by an exponential in `Im τ`, with constants that may depend on the
  strip and on the height.  The bound is deliberately not uniform in `Re τ`, since
  `F (τ + 1) = rho T *ᵥ F τ` makes a component with a non-unitary `rho T` eigenvalue grow in the
  real direction at fixed imaginary part. -/
  growth : ∀ (j : Fin n) (a b C : ℝ), 0 < C → ∃ A B : ℝ, ∀ tau : ℍ,
    a ≤ tau.re → tau.re ≤ b → C ≤ tau.im → ‖F tau j‖ ≤ A * Real.exp (B * tau.im)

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
  growth _ _ _ _ _ := ⟨0, 0, by simp⟩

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
  growth j a b C hC := by
    obtain ⟨A₁, B₁, h₁⟩ := hF.growth j a b C hC
    obtain ⟨A₂, B₂, h₂⟩ := hG.growth j a b C hC
    refine ⟨|A₁| + |A₂|, max B₁ B₂, fun tau ha hb hCim ↦ ?_⟩
    have him : (0 : ℝ) ≤ tau.im := tau.im_pos.le
    have hb₁ : A₁ * Real.exp (B₁ * tau.im) ≤ |A₁| * Real.exp (max B₁ B₂ * tau.im) :=
      mul_le_mul (le_abs_self A₁)
        (Real.exp_le_exp.mpr (by nlinarith [le_max_left B₁ B₂, him])) (Real.exp_pos _).le
        (abs_nonneg A₁)
    have hb₂ : A₂ * Real.exp (B₂ * tau.im) ≤ |A₂| * Real.exp (max B₁ B₂ * tau.im) :=
      mul_le_mul (le_abs_self A₂)
        (Real.exp_le_exp.mpr (by nlinarith [le_max_right B₁ B₂, him])) (Real.exp_pos _).le
        (abs_nonneg A₂)
    calc ‖F tau j + G tau j‖ ≤ ‖F tau j‖ + ‖G tau j‖ := norm_add_le _ _
      _ ≤ A₁ * Real.exp (B₁ * tau.im) + A₂ * Real.exp (B₂ * tau.im) :=
          add_le_add (h₁ tau ha hb hCim) (h₂ tau ha hb hCim)
      _ ≤ |A₁| * Real.exp (max B₁ B₂ * tau.im) + |A₂| * Real.exp (max B₁ B₂ * tau.im) :=
          add_le_add hb₁ hb₂
      _ = (|A₁| + |A₂|) * Real.exp (max B₁ B₂ * tau.im) := by ring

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
  growth j a b C hC := by
    obtain ⟨A, B, h⟩ := hF.growth j a b C hC
    refine ⟨‖c‖ * A, B, fun tau ha hb hCim ↦ ?_⟩
    calc ‖c • F tau j‖ = ‖c‖ * ‖F tau j‖ := by rw [norm_smul]
      _ ≤ ‖c‖ * (A * Real.exp (B * tau.im)) :=
          mul_le_mul_of_nonneg_left (h tau ha hb hCim) (norm_nonneg c)
      _ = ‖c‖ * A * Real.exp (B * tau.im) := by ring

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

/-- Every component of a carrier built from a single scalar function is that scalar function. -/
theorem vectorComponent_const {n : ℕ} (f : ℍ → ℂ) (j : Fin n) :
    vectorComponent (fun tau (_ : Fin n) ↦ f tau) j = f := rfl

end TauCeti

end
