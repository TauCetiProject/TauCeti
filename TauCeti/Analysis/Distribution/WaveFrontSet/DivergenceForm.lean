/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.EllipticRegularity
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Hypoellipticity of divergence-form operators

Let `b` be an orthonormal basis of a Euclidean space `E` and let `a i j` and `V` be smooth real
functions. This file specializes elliptic regularity for differential operators to the operator

`L φ = -∑ i, ∂_{b i} (∑ j, a i j • ∂_{b j} φ) + V • φ`

(`TestFunction.divergenceForm`), tested weakly: if `a` is elliptic on `Ω` and `T (L φ) = ∫ φ f` for
all test functions `φ` on `Ω`, with `f` smooth on `Ω`, then the distribution `T` is a function
smooth on `Ω`. The distribution is not assumed to have weak derivatives, so the result applies to
the merely square-integrable elements of the domain of the adjoint of such an operator.

## Main definitions

* `TestFunction.divergenceForm b a V`: the operator `L` on test functions.

## Main results

* `TestFunction.integral_divergenceForm_zero_mul`: integration by parts for `L` with `V = 0`.
* `Distribution.apply_lineDerivOp_smulLeftCLM_lineDerivOp`: the transpose of `φ ↦ ∂_w (a ∂_v φ)` is
  `T ↦ a ∂_v ∂_w T + (∂_v a) ∂_w T`.
* `Distribution.exists_contDiffOn_eq_ofFun_of_divergenceForm`: hypoellipticity for distributions.
* `MeasureTheory.LocallyIntegrableOn.exists_contDiffOn_ae_eq_of_divergenceForm`: hypoellipticity
  for locally integrable functions.
-/

public section

open LineDeriv MeasureTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}
  {ι : Type*} [Fintype ι]

/-- The divergence-form operator `L φ = -∑ i, ∂_{b i} (∑ j, a i j • ∂_{b j} φ) + V • φ` on the test
functions on `Ω`, for smooth coefficients `a i j` and `V`. -/
noncomputable def divergenceForm (b : OrthonormalBasis ι ℝ E) (a : ι → ι → E → ℝ) (V : E → ℝ)
    (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  -∑ i, ∂_{b i} (∑ j, smulLeftCLM Ω ℝ ⊤ (a i j) (∂_{b j} φ)) + smulLeftCLM Ω ℝ ⊤ V φ

/-- The defining formula of `divergenceForm`. -/
theorem divergenceForm_def (b : OrthonormalBasis ι ℝ E) (a : ι → ι → E → ℝ) (V : E → ℝ)
    (φ : 𝓓(Ω, ℝ)) :
    divergenceForm b a V φ =
      -∑ i, ∂_{b i} (∑ j, smulLeftCLM Ω ℝ ⊤ (a i j) (∂_{b j} φ)) + smulLeftCLM Ω ℝ ⊤ V φ :=
  (rfl)

/-- The zeroth-order term of `divergenceForm b a V` is multiplication by `V`. -/
theorem divergenceForm_apply_eq_add (b : OrthonormalBasis ι ℝ E) (a : ι → ι → E → ℝ) {V : E → ℝ}
    (hV : ContDiff ℝ ∞ V) (φ : 𝓓(Ω, ℝ)) (x : E) :
    divergenceForm b a V φ x = divergenceForm b a 0 φ x + V x * φ x := by
  simp [divergenceForm_def, smulLeftCLM_apply_apply (n := ⊤) (g := V) (by simpa using hV),
    smulLeftCLM_apply_apply (n := ⊤) (g := (0 : E → ℝ)) contDiff_const]

/-- **Integration by parts for a divergence-form operator**: with `L = divergenceForm b a 0`,
`∫ (L φ) η = ∫ ∑ i, ∑ j, a i j ∂_{b j} φ ∂_{b i} η`. -/
theorem integral_divergenceForm_zero_mul [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) {a : ι → ι → E → ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (φ η : 𝓓(Ω, ℝ)) :
    ∫ x, divergenceForm b a 0 φ x * η x =
      ∫ x, ∑ i, (∑ j, a i j x * fderiv ℝ φ x (b j)) * fderiv ℝ η x (b i) := by
  have hint (f g : 𝓓(Ω, ℝ)) : Integrable fun x ↦ f x * g x :=
    (f.continuous.mul g.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hdiff (f : 𝓓(Ω, ℝ)) : Differentiable ℝ f := f.contDiff.differentiable (by simp)
  let F (i : ι) : 𝓓(Ω, ℝ) := ∑ j, smulLeftCLM Ω ℝ ⊤ (a i j) (∂_{b j} φ)
  have hF (i : ι) (x : E) : F i x = ∑ j, a i j x * fderiv ℝ φ x (b j) := by
    simp only [F, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smulLeftCLM_apply_apply (by simpa using ha i j), lineDerivOp_apply_eq_fderiv, smul_eq_mul]
  have hparts (i : ι) : -∫ x, ∂_{b i} (F i) x * η x = ∫ x, F i x * fderiv ℝ η x (b i) := by
    simp only [lineDerivOp_apply_eq_fderiv]
    refine (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ (hint _ _)
      (fun x _ ↦ hdiff _ x) (fun x _ ↦ hdiff _ x)).symm
    · simpa only [lineDerivOp_apply_eq_fderiv] using hint (∂_{b i} (F i)) η
    · simpa only [lineDerivOp_apply_eq_fderiv] using hint (F i) (∂_{b i} η)
  have hdiv (x : E) : divergenceForm b a 0 φ x * η x = -∑ i, ∂_{b i} (F i) x * η x := by
    have h0 : smulLeftCLM Ω ℝ ⊤ (0 : E → ℝ) φ = 0 := by
      ext y
      simp [smulLeftCLM_apply_apply (n := ⊤) (g := (0 : E → ℝ)) contDiff_const]
    rw [divergenceForm_def, h0, add_zero, FunLike.coe_neg, Pi.neg_apply, neg_mul,
      FunLike.coe_sum,
      Finset.sum_apply, Finset.sum_mul]
  simp only [hdiv, ← hF]
  rw [integral_neg, integral_finsetSum _ fun i _ ↦ hint _ _, integral_finsetSum _ fun i _ ↦ by
      simpa only [lineDerivOp_apply_eq_fderiv] using hint (F i) (∂_{b i} η),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hparts i

end TestFunction

namespace Distribution

section Transpose

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- For smooth `a`, the transpose of the operator `φ ↦ ∂_w (a ∂_v φ)` on test functions is
`T ↦ a ∂_v ∂_w T + (∂_v a) ∂_w T`. -/
theorem apply_lineDerivOp_smulLeftCLM_lineDerivOp {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (v w : E)
    (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)) :
    T (∂_{w} (TestFunction.smulLeftCLM Ω ℝ ⊤ a (∂_{v} φ))) =
      smulLeftCLM Ω F ⊤ a (∂_{v} (∂_{w} T)) φ +
        smulLeftCLM Ω F ⊤ (fun x ↦ fderiv ℝ a x v) (∂_{w} T) φ := by
  have hda : ContDiff ℝ ∞ fun x ↦ fderiv ℝ a x v :=
    (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have key : ∂_{v} (TestFunction.smulLeftCLM Ω ℝ ⊤ a φ) =
      TestFunction.smulLeftCLM Ω ℝ ⊤ a (∂_{v} φ) +
        TestFunction.smulLeftCLM Ω ℝ ⊤ (fun x ↦ fderiv ℝ a x v) φ := by
    ext x
    simp [TestFunction.lineDerivOp_smulLeftCLM_apply ha,
      TestFunction.smulLeftCLM_apply_apply (n := ⊤) (g := a) (by simpa using ha),
      TestFunction.smulLeftCLM_apply_apply (n := ⊤) (g := fun x ↦ fderiv ℝ a x v)
        (by simpa using hda)]
  simp [smulLeftCLM_apply_apply, lineDerivOp_apply_apply, key, lineDerivOp_add]

end Transpose

section Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {ι : Type*} [Fintype ι]

/-- **Elliptic divergence-form operators are hypoelliptic.** Let `a i j` and `V` be smooth, with
`∑ i, ∑ j, a i j x ⟪b i, ξ⟫ ⟪b j, ξ⟫ ≠ 0` for `x ∈ Ω` and `ξ ≠ 0`. If a distribution `T` on `Ω`
satisfies `T (L φ) = ∫ φ f` for all test functions `φ`, where
`L φ = -∑ i, ∂_{b i} (∑ j, a i j ∂_{b j} φ) + V φ` and `f` is smooth on `Ω`, then `T` is a function
smooth on `Ω`. -/
theorem exists_contDiffOn_eq_ofFun_of_divergenceForm (b : OrthonormalBasis ι ℝ E)
    {a : ι → ι → E → ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hell : ∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 → ∑ i, ∑ j, a i j x * (⟪b i, ξ⟫_ℝ * ⟪b j, ξ⟫_ℝ) ≠ 0)
    {T : 𝓓'(Ω, ℂ)} {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hT : ∀ φ : 𝓓(Ω, ℝ), T (TestFunction.divergenceForm b a V φ) = ofFun Ω f volume ⊤ φ) :
    ∃ g : E → ℂ, ContDiffOn ℝ ∞ g Ω ∧ T = ofFun Ω g volume ⊤ := by
  classical
  -- The transpose of `L` is a differential operator indexed by `(ι × ι) ⊕ (ι × ι) ⊕ Unit`, with
  -- terms of orders two, one and zero.
  let c : (ι × ι) ⊕ (ι × ι) ⊕ Unit → ℂ := Sum.elim (fun _ ↦ -1) (Sum.elim (fun _ ↦ -1) fun _ ↦ 1)
  let A : (ι × ι) ⊕ (ι × ι) ⊕ Unit → E → ℝ :=
    Sum.elim (fun p ↦ a p.1 p.2) (Sum.elim (fun p x ↦ fderiv ℝ (a p.1 p.2) x (b p.2)) fun _ ↦ V)
  let k : (ι × ι) ⊕ (ι × ι) ⊕ Unit → ℕ := Sum.elim (fun _ ↦ 2) (Sum.elim (fun _ ↦ 1) fun _ ↦ 0)
  let m : ∀ l, Fin (k l) → E := fun l ↦ match l with
    | .inl p => ![b p.2, b p.1]
    | .inr (.inl p) => ![b p.1]
    | .inr (.inr _) => ![]
  have hA : ∀ l, ContDiff ℝ ∞ (A l) := by
    rintro (p | p | -)
    · exact ha _ _
    · exact ((ha _ _).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · exact hV
  refine exists_contDiffOn_eq_ofFun_of_sum_smul_smulLeftCLM_iteratedLineDerivOp_eq_ofFun
    Finset.univ c hA m (M := 2) (by rintro (p | p | -) - <;> simp [k]) (fun x hx ξ hξ ↦ ?_) hf ?_
  · have hsym : principalSymbol Finset.univ (fun l y ↦ c l * A l y) m 2 x ξ =
        ((-∑ i, ∑ j, a i j x * (⟪b i, ξ⟫_ℝ * ⟪b j, ξ⟫_ℝ) : ℝ) : ℂ) := by
      rw [principalSymbol_def, constCoeffPrincipalSymbol_def, Finset.sum_filter]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [k, c, A, m, Sum.elim_inl, Sum.elim_inr]
      simp only [↓reduceIte, neg_mul, one_mul, Finset.sum_neg_distrib, OfNat.one_ne_ofNat,
        Finset.sum_const_zero, OfNat.zero_ne_ofNat, add_zero, Complex.ofReal_neg,
        Complex.ofReal_sum, Complex.ofReal_mul, neg_inj]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg _ ((Fin.prod_univ_two _).trans (mul_comm _ _))
    rw [hsym]
    exact_mod_cast neg_ne_zero.2 (hell x hx ξ hξ)
  · ext φ
    rw [← hT φ, TestFunction.divergenceForm_def]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, lineDerivOp_sum, map_add, map_neg,
      map_sum, apply_lineDerivOp_smulLeftCLM_lineDerivOp (ha _ _), Finset.sum_add_distrib]
    simp [k, c, A, m, iteratedLineDerivOp_succ_left, smulLeftCLM_apply_apply]
    abel

/-- **Weak solutions of elliptic divergence-form equations are smooth.** Let `a i j` and `V` be
smooth, with `∑ i, ∑ j, a i j x ⟪b i, ξ⟫ ⟪b j, ξ⟫ ≠ 0` for `x ∈ Ω` and `ξ ≠ 0`. If `u` is locally
integrable on `Ω` and `∫ (L φ) u = ∫ φ f` for all test functions `φ` on `Ω`, where
`L φ = -∑ i, ∂_{b i} (∑ j, a i j ∂_{b j} φ) + V φ` and `f` is smooth on `Ω`, then `u` agrees almost
everywhere on `Ω` with a function smooth on `Ω`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.exists_contDiffOn_ae_eq_of_divergenceForm
    (b : OrthonormalBasis ι ℝ E)
    {a : ι → ι → E → ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hell : ∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 → ∑ i, ∑ j, a i j x * (⟪b i, ξ⟫_ℝ * ⟪b j, ξ⟫_ℝ) ≠ 0)
    {u f : E → ℂ} (hu : LocallyIntegrableOn u Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, TestFunction.divergenceForm b a V φ x • u x = ∫ x, φ x • f x) :
    ∃ g : E → ℂ, ContDiffOn ℝ ∞ g Ω ∧ u =ᵐ[volume.restrict Ω] g := by
  have hloc {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) : LocallyIntegrableOn g Ω :=
    hg.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  obtain ⟨g, hg, hgu⟩ := exists_contDiffOn_eq_ofFun_of_divergenceForm b ha hV hell hf
    (T := ofFun Ω u volume ⊤) fun φ ↦ by rw [ofFun_apply hu, ofFun_apply (hloc hf), h φ]
  exact ⟨g, hg, ofFun_injective hu (hloc hg) hgu⟩

end Elliptic

end Distribution
