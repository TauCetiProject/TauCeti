/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.Morse.GradientFlow
import TauCeti.Analysis.Calculus.Morse.OneDimensional
import TauCeti.Topology.Order.Sublevel

/-!
# Nondegenerate critical points of separated sums

A *separated sum* `φ ∘ Prod.fst + ψ ∘ Prod.snd` on a product `E × F` has block-diagonal second
derivative, so its Hessian quadratic form at `(a, b)` is the orthogonal product of the Hessians of
`φ` at `a` and of `ψ` at `b`. Consequently `(a, b)` is a nondegenerate critical point of the sum
exactly when `a` and `b` are nondegenerate critical points of the summands, and the Morse index
is additive. This is the calculus behind the product of two Morse functions on a product manifold,
whose critical points are the pairs of critical points, graded by the sum of the indices.

For real functions `f` and `g` on inner product spaces, `TauCeti.separatedSum f g` is the separated
sum on the `L²` product `WithLp 2 (E × F)`, whose inner product makes the gradient of the sum the
pair of gradients. The results above transfer to it through
`WithLp.prodContinuousLinearEquiv`.

## Main declarations

* `TauCeti.hessianQuadraticForm_comp_fst_add_comp_snd`: the Hessian of a separated sum is the
  product of the Hessians of the summands.
* `TauCeti.isNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff` and
  `TauCeti.IsNondegenerateCriticalPoint.comp_fst_add_comp_snd`: nondegenerate critical points of
  a separated sum are the pairs of nondegenerate critical points of the summands.
* `TauCeti.morseIndex_comp_fst_add_comp_snd`: the Morse index of a separated sum is the sum of
  the Morse indices of the summands.
* `TauCeti.hessianQuadraticForm_comp_snd` and `TauCeti.morseIndex_comp_snd`: a function of the
  second variable alone has the Hessian and the Morse index of the function, with no regularity
  assumption.
* `TauCeti.separatedSum`: the separated sum on the `L²` product.
* `TauCeti.isCompact_sublevel_separatedSum`: if `f` and `g` on Hausdorff spaces have compact
  sublevels, so has `separatedSum f g`.
* `TauCeti.gradient_separatedSum` and `TauCeti.lipschitzWith_gradient_separatedSum`: its gradient is
  the pair of gradients, and is Lipschitz when both gradients are.
* `TauCeti.hessianOperator_separatedSum_apply`: its Hessian operator acts on each factor by the
  Hessian operator of the corresponding summand.
* `IsIntegralCurve.separatedSum` and `TauCeti.isIntegralCurve_separatedSum_iff`: the negative
  gradient trajectories of the separated sum are the pairs of negative gradient trajectories of
  the summands. `IsIntegralCurve.fst_of_separatedSum` and `IsIntegralCurve.snd_of_separatedSum`
  project a trajectory of the separated sum to one factor when only the other summand is
  differentiable along the curve, and
  `IsIntegralCurve.exists_eq_toLp_comp_add_of_separatedSum` finds the trajectories between two
  points with the same second component.
* `TauCeti.isNondegenerateCriticalPoint_separatedSum_iff` and `TauCeti.morseIndex_separatedSum`:
  its nondegenerate critical points are the pairs of nondegenerate critical points, with additive
  Morse index.
* `TauCeti.morseIndex_separatedSum_toLp_of_neg` and `TauCeti.morseIndex_separatedSum_toLp_of_pos`:
  adding a real variable at a local maximum of a nondegenerate one-variable function raises the
  Morse index by one, and adding it at a local minimum leaves it unchanged.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1 (sums of Morse functions on products).
-/

public section

open ContinuousLinearMap

namespace TauCeti

section CompFstAddCompSnd

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → ℝ} {ψ : F → ℝ} {a : E} {b : F}

/-- The Hessian quadratic form of a separated sum at `(a, b)` is the orthogonal product of the
Hessians of the summands at `a` and `b`. -/
@[simp]
theorem hessianQuadraticForm_comp_fst_add_comp_snd (hφ : ContDiffAt ℝ 2 φ a)
    (hψ : ContDiffAt ℝ 2 ψ b) :
    hessianQuadraticForm (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b) =
      (hessianQuadraticForm φ a).prod (hessianQuadraticForm ψ b) := by
  ext ⟨v, w⟩
  rw [hessianQuadraticForm_apply, fderiv_fderiv_comp_fst_add_comp_snd hφ hψ,
    QuadraticMap.prod_apply, hessianQuadraticForm_apply, hessianQuadraticForm_apply]
  simp [coprodEquivL_apply_apply]

/-- **Nondegenerate critical points of a separated sum.** The separated sum
`φ ∘ Prod.fst + ψ ∘ Prod.snd` has a nondegenerate critical point at `(a, b)` exactly when `φ` has
one at `a` and `ψ` has one at `b`. -/
@[simp]
theorem isNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff :
    IsNondegenerateCriticalPoint (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b) ↔
      IsNondegenerateCriticalPoint φ a ∧ IsNondegenerateCriticalPoint ψ b := by
  by_cases hc : ContDiffAt ℝ 2 φ a ∧ ContDiffAt ℝ 2 ψ b
  · obtain ⟨hφ, hψ⟩ := hc
    have hcrit := fderiv_comp_fst_add_comp_snd_eq_zero_iff (hφ.differentiableAt two_ne_zero)
      (hψ.differentiableAt two_ne_zero)
    have hsnd := fderiv_fderiv_comp_fst_add_comp_snd hφ hψ
    constructor
    · intro h
      have hinv := h.isInvertible
      rw [hsnd, isInvertible_equiv_comp, isInvertible_prodMap_iff] at hinv
      exact ⟨⟨hφ, (hcrit.1 h.fderiv_eq_zero).1, hinv.1⟩,
        ⟨hψ, (hcrit.1 h.fderiv_eq_zero).2, hinv.2⟩⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨(hφ.comp _ contDiffAt_fst).add (hψ.comp _ contDiffAt_snd),
        hcrit.2 ⟨h₁.fderiv_eq_zero, h₂.fderiv_eq_zero⟩, ?_⟩
      rw [hsnd, isInvertible_equiv_comp, isInvertible_prodMap_iff]
      exact ⟨h₁.isInvertible, h₂.isInvertible⟩
  · exact iff_of_false (fun h ↦ hc ⟨h.contDiffAt.of_comp_fst_add_comp_snd_left,
      h.contDiffAt.of_comp_fst_add_comp_snd_right⟩) fun h ↦ hc ⟨h.1.contDiffAt, h.2.contDiffAt⟩

/-- A pair of nondegenerate critical points of `φ` and `ψ` is a nondegenerate critical point of
the separated sum `φ ∘ Prod.fst + ψ ∘ Prod.snd`. -/
theorem IsNondegenerateCriticalPoint.comp_fst_add_comp_snd (hφ : IsNondegenerateCriticalPoint φ a)
    (hψ : IsNondegenerateCriticalPoint ψ b) :
    IsNondegenerateCriticalPoint (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b) :=
  isNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff.2 ⟨hφ, hψ⟩

/-- **The Morse index of a separated sum is additive**: for `φ` twice continuously differentiable
at `a` and `ψ` twice continuously differentiable at `b`, the index of `φ ∘ Prod.fst + ψ ∘ Prod.snd`
at `(a, b)` is the sum of the indices of `φ` at `a` and of `ψ` at `b`. -/
@[simp]
theorem morseIndex_comp_fst_add_comp_snd [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hφ : ContDiffAt ℝ 2 φ a) (hψ : ContDiffAt ℝ 2 ψ b) :
    morseIndex (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b) = morseIndex φ a + morseIndex ψ b := by
  simp only [morseIndex_def, hessianQuadraticForm_comp_fst_add_comp_snd hφ hψ,
    QuadraticForm.sigNeg_prod]

/-- The Hessian quadratic form of a function `ψ` of the second variable alone is the Hessian of
`ψ`, read on the second component. No regularity is needed: both sides use the totalized
derivative. -/
theorem hessianQuadraticForm_comp_snd (ψ : F → ℝ) (z : E × F) :
    hessianQuadraticForm (ψ ∘ Prod.snd) z =
      (hessianQuadraticForm ψ z.2).comp (LinearMap.snd ℝ E F) := by
  -- Precomposition with the second projection, and its left inverse, restriction to `F`.
  let P : (F →L[ℝ] ℝ) →L[ℝ] E × F →L[ℝ] ℝ := (compL ℝ (E × F) F ℝ).flip (snd ℝ E F)
  let R : (E × F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ := (compL ℝ F (E × F) ℝ).flip (inr ℝ E F)
  have hP : fderiv ℝ (P ∘ fderiv ℝ ψ) z.2 = P.comp (fderiv ℝ (fderiv ℝ ψ) z.2) :=
    P.fderiv_comp_left_of_leftInverse R (fun L ↦ by ext; simp [R, P]) (fderiv ℝ ψ) z.2
  have h1 : fderiv ℝ (ψ ∘ Prod.snd) = (P ∘ fderiv ℝ ψ) ∘ Prod.snd :=
    funext fun w ↦ fderiv_comp_snd ψ w
  ext v
  rw [hessianQuadraticForm_apply, h1, fderiv_comp_snd, hP, QuadraticMap.comp_apply,
    hessianQuadraticForm_apply]
  simp [P]

/-- **The Morse index of a function of the second variable alone** at `z` is the Morse index of
the function at `z.2`: the first factor contributes nothing to the Hessian. -/
@[simp]
theorem morseIndex_comp_snd [FiniteDimensional ℝ E] (ψ : F → ℝ) (z : E × F) :
    morseIndex (ψ ∘ Prod.snd) z = morseIndex ψ z.2 := by
  by_cases hF : FiniteDimensional ℝ F
  · have hH : hessianQuadraticForm (ψ ∘ Prod.snd) z =
        (0 : QuadraticForm ℝ E).prod (hessianQuadraticForm ψ z.2) := by
      ext v
      simp [hessianQuadraticForm_comp_snd]
    rw [morseIndex_def, morseIndex_def, hH, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_zero,
      zero_add]
  · rw [morseIndex_eq_zero_of_not_finiteDimensional hF,
      morseIndex_eq_zero_of_not_finiteDimensional fun _ ↦
        hF (Module.Finite.of_surjective (LinearMap.snd ℝ E F) LinearMap.snd_surjective)]

end CompFstAddCompSnd

section SeparatedSum

open Set
open scoped Gradient NNReal Topology

section Defs

variable {E F : Type*} {f : E → ℝ} {g : F → ℝ}

/-- The **separated sum** `(x, y) ↦ f x + g y` of two real functions, on the `L²` product of their
domains. -/
def separatedSum (f : E → ℝ) (g : F → ℝ) (z : WithLp 2 (E × F)) : ℝ :=
  f z.fst + g z.snd

@[simp]
theorem separatedSum_apply (z : WithLp 2 (E × F)) : separatedSum f g z = f z.fst + g z.snd :=
  (rfl)

end Defs

section Sublevel

variable {E F : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace F] [T2Space F]
  {f : E → ℝ} {g : F → ℝ}

/-- **A separated sum of functions with compact sublevels has compact sublevels.** -/
theorem isCompact_sublevel_separatedSum (hcf : ∀ c, IsCompact {x | f x ≤ c})
    (hcg : ∀ c, IsCompact {y | g y ≤ c}) (c : ℝ) :
    IsCompact {z : WithLp 2 (E × F) | separatedSum f g z ≤ c} := by
  -- Compact sublevels are closed, so `f` and `g` are lower semicontinuous, hence bounded below.
  have hfc : LowerSemicontinuous f := lowerSemicontinuous_iff_isClosed_preimage.2
    fun c ↦ (hcf c).isClosed
  have hgc : LowerSemicontinuous g := lowerSemicontinuous_iff_isClosed_preimage.2
    fun c ↦ (hcg c).isClosed
  obtain ⟨mf, -, hxf⟩ := (hcf 0).exists_lt_forall_lt_of_sublevel (hfc.lowerSemicontinuousOn _)
  obtain ⟨mg, -, hxg⟩ := (hcg 0).exists_lt_forall_lt_of_sublevel (hgc.lowerSemicontinuousOn _)
  let e := WithLp.homeomorphProd 2 E F
  have hsum : separatedSum f g = (f ∘ Prod.fst + g ∘ Prod.snd) ∘ e :=
    funext fun z ↦ separatedSum_apply z
  have hcont : LowerSemicontinuous (separatedSum f g) := by
    rw [hsum]
    exact ((hfc.comp continuous_fst).add (hgc.comp continuous_snd)).comp e.continuous
  refine (((hcf (c - mg)).prod (hcg (c - mf))).image e.symm.continuous).of_isClosed_subset
    (hcont.isClosed_preimage c) fun z hz ↦ ?_
  rw [mem_ofPred_eq, separatedSum_apply] at hz
  refine ⟨(z.fst, z.snd), mk_mem_prod ?_ ?_, ?_⟩
  · rw [mem_ofPred_eq]
    linarith [hxg z.snd]
  · rw [mem_ofPred_eq]
    linarith [hxf z.fst]
  · exact e.symm_apply_apply z

end Sublevel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → ℝ} {g : F → ℝ}

/-- The separated sum is the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` on the plain product, read
through the identification of the `L²` product with it. -/
theorem separatedSum_eq_comp :
    separatedSum f g =
      (f ∘ Prod.fst + g ∘ Prod.snd) ∘ WithLp.prodContinuousLinearEquiv 2 ℝ E F :=
  (rfl)

/-- A separated sum of `Cⁿ` functions is `Cⁿ`. -/
theorem _root_.ContDiff.separatedSum {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (separatedSum f g) := by
  rw [separatedSum_eq_comp]
  exact ((hf.comp contDiff_fst).add (hg.comp contDiff_snd)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).contDiff

section Gradient

variable [CompleteSpace E] [CompleteSpace F]

/-- **The gradient of a separated sum is the pair of gradients.** -/
theorem hasGradientAt_separatedSum {z : WithLp 2 (E × F)} (hf : DifferentiableAt ℝ f z.fst)
    (hg : DifferentiableAt ℝ g z.snd) :
    HasGradientAt (separatedSum f g) (WithLp.toLp 2 (∇ f z.fst, ∇ g z.snd)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hF := hf.hasGradientAt.hasFDerivAt.comp z (WithLp.fstL 2 ℝ E F).hasFDerivAt
  have hG := hg.hasGradientAt.hasFDerivAt.comp z (WithLp.sndL 2 ℝ E F).hasFDerivAt
  refine (hF.add hG).congr_fderiv ?_
  ext w
  simp [WithLp.prod_inner_apply]

/-- **The gradient of a separated sum is the pair of gradients.** -/
theorem gradient_separatedSum {z : WithLp 2 (E × F)} (hf : DifferentiableAt ℝ f z.fst)
    (hg : DifferentiableAt ℝ g z.snd) :
    ∇ (separatedSum f g) z = WithLp.toLp 2 (∇ f z.fst, ∇ g z.snd) :=
  (hasGradientAt_separatedSum hf hg).gradient

/-- The gradient of a separated sum is Lipschitz, with the larger of the two constants, when both
gradients are. -/
theorem lipschitzWith_gradient_separatedSum {K K' : ℝ≥0} (hfd : Differentiable ℝ f)
    (hgd : Differentiable ℝ g) (hf : LipschitzWith K (∇ f)) (hg : LipschitzWith K' (∇ g)) :
    LipschitzWith (max K K') (∇ (separatedSum f g)) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [gradient_separatedSum (hfd _) (hgd _), gradient_separatedSum (hfd _) (hgd _),
    WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have h₁ : dist (∇ f z.fst) (∇ f w.fst) ≤ max K K' * dist z.fst w.fst :=
    (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
  have h₂ : dist (∇ g z.snd) (∇ g w.snd) ≤ max K K' * dist z.snd w.snd :=
    (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
  rw [show ((max K K' : ℝ≥0) : ℝ) * √(dist z.fst w.fst ^ 2 + dist z.snd w.snd ^ 2) =
      √(((max K K' : ℝ≥0) : ℝ) ^ 2 * (dist z.fst w.fst ^ 2 + dist z.snd w.snd ^ 2)) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [pow_le_pow_left₀ dist_nonneg h₁ 2, pow_le_pow_left₀ dist_nonneg h₂ 2]

/-- **Negative gradient trajectories of a separated sum.** If `γ₁` and `γ₂` are negative gradient
trajectories of `f` and `g`, then the pair `s ↦ (γ₁ s, γ₂ s)` is a negative gradient trajectory of
`separatedSum f g`. -/
theorem _root_.IsIntegralCurve.separatedSum {γ₁ : ℝ → E} {γ₂ : ℝ → F}
    (h₁ : IsIntegralCurve γ₁ fun _ x ↦ -∇ f x) (h₂ : IsIntegralCurve γ₂ fun _ y ↦ -∇ g y)
    (hf : ∀ s, DifferentiableAt ℝ f (γ₁ s)) (hg : ∀ s, DifferentiableAt ℝ g (γ₂ s)) :
    IsIntegralCurve (fun s ↦ WithLp.toLp 2 (γ₁ s, γ₂ s)) fun _ z ↦ -∇ (separatedSum f g) z := by
  intro s
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.hasFDerivAt.comp_hasDerivAt s
    ((h₁ s).prodMk (h₂ s))
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply] at h
  refine h.congr_deriv ?_
  dsimp only
  rw [gradient_separatedSum (z := WithLp.toLp 2 (γ₁ s, γ₂ s)) (hf s) (hg s), WithLp.toLp_fst,
    WithLp.toLp_snd, ← Prod.neg_mk, WithLp.toLp_neg]

/-- **The first component of a negative gradient trajectory of a separated sum** is a negative
gradient trajectory of `f`, as soon as `g` is differentiable along the second component. No
differentiability of `f` is needed: where `f` is not differentiable, neither is the separated sum,
and both gradients vanish. -/
theorem _root_.IsIntegralCurve.fst_of_separatedSum {z : ℝ → WithLp 2 (E × F)}
    (hg : ∀ s, DifferentiableAt ℝ g (z s).snd)
    (hz : IsIntegralCurve z fun _ w ↦ -∇ (separatedSum f g) w) :
    IsIntegralCurve (fun s ↦ (z s).fst) fun _ x ↦ -∇ f x := by
  intro s
  by_cases hf : DifferentiableAt ℝ f (z s).fst
  · simpa [Function.comp_def, gradient_separatedSum hf (hg s)] using
      (WithLp.fstL 2 ℝ E F).hasFDerivAt.comp_hasDerivAt s (hz s)
  -- `f` is the separated sum along the slice through `z s`, up to a constant.
  have hS : ¬DifferentiableAt ℝ (separatedSum f g) (z s) := fun h ↦ hf <| by
    have hslice : DifferentiableAt ℝ (fun a ↦ WithLp.toLp 2 (a, (z s).snd)) (z s).fst :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.differentiable.comp
        (differentiable_id.prodMk (differentiable_const _))) _
    simpa using (DifferentiableAt.comp (z s).fst h hslice).sub_const (g (z s).snd)
  simpa [Function.comp_def, gradient_eq_zero_of_not_differentiableAt hS,
    gradient_eq_zero_of_not_differentiableAt hf] using
    (WithLp.fstL 2 ℝ E F).hasFDerivAt.comp_hasDerivAt s (hz s)

/-- **The second component of a negative gradient trajectory of a separated sum** is a negative
gradient trajectory of `g`, as soon as `f` is differentiable along the first component. -/
theorem _root_.IsIntegralCurve.snd_of_separatedSum {z : ℝ → WithLp 2 (E × F)}
    (hf : ∀ s, DifferentiableAt ℝ f (z s).fst)
    (hz : IsIntegralCurve z fun _ w ↦ -∇ (separatedSum f g) w) :
    IsIntegralCurve (fun s ↦ (z s).snd) fun _ y ↦ -∇ g y := by
  intro s
  by_cases hg : DifferentiableAt ℝ g (z s).snd
  · simpa [Function.comp_def, gradient_separatedSum (hf s) hg] using
      (WithLp.sndL 2 ℝ E F).hasFDerivAt.comp_hasDerivAt s (hz s)
  -- `g` is the separated sum along the slice through `z s`, up to a constant.
  have hS : ¬DifferentiableAt ℝ (separatedSum f g) (z s) := fun h ↦ hg <| by
    have hslice : DifferentiableAt ℝ (fun b ↦ WithLp.toLp 2 ((z s).fst, b)) (z s).snd :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.differentiable.comp
        ((differentiable_const _).prodMk differentiable_id)) _
    simpa using (DifferentiableAt.comp (z s).snd h hslice).sub_const (f (z s).fst)
  simpa [Function.comp_def, gradient_eq_zero_of_not_differentiableAt hS,
    gradient_eq_zero_of_not_differentiableAt hg] using
    (WithLp.sndL 2 ℝ E F).hasFDerivAt.comp_hasDerivAt s (hz s)

/-- **Negative gradient trajectories of a separated sum are pairs of trajectories.** A curve in the
`L²` product, along which both summands are differentiable, is a negative gradient trajectory of
`separatedSum f g` exactly when its two components are negative gradient trajectories of `f` and of
`g`. -/
theorem isIntegralCurve_separatedSum_iff {z : ℝ → WithLp 2 (E × F)}
    (hf : ∀ s, DifferentiableAt ℝ f (z s).fst) (hg : ∀ s, DifferentiableAt ℝ g (z s).snd) :
    IsIntegralCurve z (fun _ w ↦ -∇ (separatedSum f g) w) ↔
      IsIntegralCurve (fun s ↦ (z s).fst) (fun _ x ↦ -∇ f x) ∧
        IsIntegralCurve (fun s ↦ (z s).snd) (fun _ y ↦ -∇ g y) :=
  -- Conversely, `WithLp.toLp 2 ((z s).fst, (z s).snd)` is `z s` by structure eta for `WithLp` and
  -- `Prod`, so the pair of trajectories is `z` itself.
  ⟨fun hz ↦ ⟨hz.fst_of_separatedSum hg, hz.snd_of_separatedSum hf⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.separatedSum h₂ hf hg⟩

open Filter in
/-- **Trajectories of a separated sum with the same second component at both ends.** Suppose that
every negative gradient trajectory of `f` from `p` to `q` is a time translate of `γ`, that `f` is
differentiable along `γ`, and that `g` is differentiable. Then every negative gradient trajectory of
the separated sum from `(p, b)` to `(q, b)` is a time translate of `σ ↦ (γ σ, b)`: its first
component is a trajectory of `f` from `p` to `q`, and its second component is a trajectory of `g`
with the same limit `b` at both ends, hence constant. -/
theorem _root_.IsIntegralCurve.exists_eq_toLp_comp_add_of_separatedSum (hg : Differentiable ℝ g)
    {γ : ℝ → E} {p q : E} {b : F} (hγ : ∀ σ, DifferentiableAt ℝ f (γ σ))
    (huniq : ∀ δ : ℝ → E, IsIntegralCurve δ (fun _ x ↦ -∇ f x) → Tendsto δ atBot (𝓝 p) →
      Tendsto δ atTop (𝓝 q) → ∃ τ, δ = fun σ ↦ γ (σ + τ))
    {z : ℝ → WithLp 2 (E × F)} (hz : IsIntegralCurve z fun _ w ↦ -∇ (separatedSum f g) w)
    (hbot : Tendsto z atBot (𝓝 (WithLp.toLp 2 (p, b))))
    (htop : Tendsto z atTop (𝓝 (WithLp.toLp 2 (q, b)))) :
    ∃ τ, z = fun σ ↦ WithLp.toLp 2 (γ (σ + τ), b) := by
  have hfst := (WithLp.fstL 2 ℝ E F).continuous.tendsto
  have hsnd := (WithLp.sndL 2 ℝ E F).continuous.tendsto
  obtain ⟨τ, hτ⟩ := huniq _ (hz.fst_of_separatedSum fun _ ↦ hg _)
    (by simpa [Function.comp_def] using (hfst _).comp hbot)
    (by simpa [Function.comp_def] using (hfst _).comp htop)
  have hzd (σ : ℝ) : DifferentiableAt ℝ f (z σ).fst := by
    rw [show (z σ).fst = γ (σ + τ) from congrFun hτ σ]
    exact hγ _
  have hb := (hz.snd_of_separatedSum hzd).eq_const_of_tendsto
    (fun _ ↦ hg _) (hg b).continuousAt
    (by simpa [Function.comp_def] using (hsnd _).comp hbot)
    (by simpa [Function.comp_def] using (hsnd _).comp htop)
  refine ⟨τ, funext fun σ ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · simpa using congrFun hτ σ
  · simpa using congrFun hb σ

/-- **The Hessian operator of a separated sum** acts on each factor by the Hessian operator of the
corresponding summand. -/
theorem hessianOperator_separatedSum_apply {z : WithLp 2 (E × F)} (hf : ContDiffAt ℝ 2 f z.fst)
    (hg : ContDiffAt ℝ 2 g z.snd) (w : WithLp 2 (E × F)) :
    hessianOperator (separatedSum f g) z w =
      WithLp.toLp 2 (hessianOperator f z.fst w.fst, hessianOperator g z.snd w.snd) := by
  -- Near `z` the gradient of the sum is the pair of gradients.
  have hgrad : ∇ (separatedSum f g) =ᶠ[𝓝 z] fun y ↦ WithLp.toLp 2 (∇ f y.fst, ∇ g y.snd) := by
    filter_upwards [(WithLp.fstL 2 ℝ E F).continuous.continuousAt.eventually
        (hf.eventually (by simp)),
      (WithLp.sndL 2 ℝ E F).continuous.continuousAt.eventually (hg.eventually (by simp))]
      with y hy₁ hy₂
    exact gradient_separatedSum (hy₁.differentiableAt two_ne_zero)
      (hy₂.differentiableAt two_ne_zero)
  have hd := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.hasFDerivAt.comp z
    ((hf.hasFDerivAt_gradient.comp z (WithLp.fstL 2 ℝ E F).hasFDerivAt).prodMk
      (hg.hasFDerivAt_gradient.comp z (WithLp.sndL 2 ℝ E F).hasFDerivAt))
  simp only [Function.comp_def, WithLp.prodContinuousLinearEquiv_symm_apply] at hd
  rw [← fderiv_gradient, hgrad.fderiv_eq, hd.fderiv]
  simp

end Gradient

section Critical

/-- **Nondegenerate critical points of a separated sum** are the pairs of nondegenerate critical
points of the summands. -/
@[simp]
theorem isNondegenerateCriticalPoint_separatedSum_iff {z : WithLp 2 (E × F)} :
    IsNondegenerateCriticalPoint (separatedSum f g) z ↔
      IsNondegenerateCriticalPoint f z.fst ∧ IsNondegenerateCriticalPoint g z.snd := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  rw [← isNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff, separatedSum_eq_comp]
  by_cases hsum : ContDiffAt ℝ 2 (f ∘ Prod.fst + g ∘ Prod.snd) (e z)
  · exact isNondegenerateCriticalPoint_comp_iff hsum e.contDiff.contDiffAt
      (by rw [e.fderiv]; exact ⟨e, rfl⟩)
  · -- Either side makes the separated sum `C²` at `e z`, since `e` is a linear equivalence.
    refine iff_of_false (fun h ↦ hsum ?_) fun h ↦ hsum h.contDiffAt
    rw [← e.contDiffAt_comp_iff, e.symm_apply_apply]
    exact h.contDiffAt

/-- A pair of nondegenerate critical points is a nondegenerate critical point of the separated
sum. -/
theorem IsNondegenerateCriticalPoint.separatedSum {x : E} {y : F}
    (hx : IsNondegenerateCriticalPoint f x) (hy : IsNondegenerateCriticalPoint g y) :
    IsNondegenerateCriticalPoint (separatedSum f g) (WithLp.toLp 2 (x, y)) :=
  isNondegenerateCriticalPoint_separatedSum_iff.2 ⟨hx, hy⟩

/-- **Critical points of a separated sum** are the pairs of critical points of the summands. -/
theorem fderiv_separatedSum_eq_zero_iff {z : WithLp 2 (E × F)} (hf : DifferentiableAt ℝ f z.fst)
    (hg : DifferentiableAt ℝ g z.snd) :
    fderiv ℝ (separatedSum f g) z = 0 ↔ fderiv ℝ f z.fst = 0 ∧ fderiv ℝ g z.snd = 0 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  rw [separatedSum_eq_comp, fderiv_comp_eq_zero_iff_of_isInvertible
    ((DifferentiableAt.comp (e z) hf differentiableAt_fst).add
      (DifferentiableAt.comp (e z) hg differentiableAt_snd))
    (by rw [e.fderiv]; exact ⟨e, rfl⟩)]
  exact fderiv_comp_fst_add_comp_snd_eq_zero_iff hf hg

/-- A separated sum of functions with nondegenerate critical points has nondegenerate critical
points. -/
theorem HasNondegenerateCriticalPointsOn.separatedSum
    (hf : HasNondegenerateCriticalPointsOn f univ)
    (hg : HasNondegenerateCriticalPointsOn g univ) :
    HasNondegenerateCriticalPointsOn (separatedSum f g) univ := by
  refine hasNondegenerateCriticalPointsOn_iff.2 fun z _ hz ↦ ?_
  have hdf := hf.differentiableAt (mem_univ z.fst)
  have hdg := hg.differentiableAt (mem_univ z.snd)
  obtain ⟨h₁, h₂⟩ := (fderiv_separatedSum_eq_zero_iff hdf hdg).1 hz
  have hf' := hasNondegenerateCriticalPointsOn_iff.1 hf (mem_univ _) h₁
  have hg' := hasNondegenerateCriticalPointsOn_iff.1 hg (mem_univ _) h₂
  exact isNondegenerateCriticalPoint_separatedSum_iff.2 ⟨hf', hg'⟩

/-- **The Morse index of a separated sum is additive.** -/
theorem morseIndex_separatedSum [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {z : WithLp 2 (E × F)} (hf : ContDiffAt ℝ 2 f z.fst) (hg : ContDiffAt ℝ 2 g z.snd) :
    morseIndex (separatedSum f g) z = morseIndex f z.fst + morseIndex g z.snd := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  have hsum : ContDiffAt ℝ 2 (f ∘ Prod.fst + g ∘ Prod.snd) (e z) :=
    (ContDiffAt.comp (e z) hf contDiffAt_fst).add (ContDiffAt.comp (e z) hg contDiffAt_snd)
  -- The change of coordinates is linear, so the Hessian pulls back without a criticality
  -- hypothesis.
  have hH := (e : WithLp 2 (E × F) →L[ℝ] E × F).hessianQuadraticForm_comp hsum
  simp only [ContinuousLinearEquiv.coe_coe] at hH
  rw [separatedSum_eq_comp, morseIndex_def, hH, ← morseIndex_comp_fst_add_comp_snd hf hg,
    morseIndex_def]
  exact (QuadraticMap.Equivalent.sigNeg_eq
    ⟨QuadraticMap.isometryEquivOfCompLinearEquiv _ e.toLinearEquiv⟩).symm

/-- **Adding a real variable at a nondegenerate maximum raises the Morse index by one.** If
`φ : ℝ → ℝ` is `C²` at `p` with `φ''(p) < 0`, then the Morse index of the separated sum
`(a, b) ↦ φ a + g b` at `(p, b)` is `ind_g(b) + 1`. -/
theorem morseIndex_separatedSum_toLp_of_neg [FiniteDimensional ℝ F] {φ : ℝ → ℝ} {p : ℝ} {b : F}
    (hp : ContDiffAt ℝ 2 φ p) (hdp : deriv (deriv φ) p < 0) (hb : ContDiffAt ℝ 2 g b) :
    morseIndex (separatedSum φ g) (WithLp.toLp 2 (p, b)) = morseIndex g b + 1 := by
  rw [morseIndex_separatedSum hp hb, morseIndex_real_of_neg (by
    rwa [iteratedDeriv_succ, iteratedDeriv_one]), add_comm, WithLp.toLp_snd]

/-- **Adding a real variable at a nondegenerate minimum preserves the Morse index.** If
`φ : ℝ → ℝ` is `C²` at `q` with `0 < φ''(q)`, then the Morse index of the separated sum
`(a, b) ↦ φ a + g b` at `(q, b)` is `ind_g(b)`. -/
theorem morseIndex_separatedSum_toLp_of_pos [FiniteDimensional ℝ F] {φ : ℝ → ℝ} {q : ℝ} {b : F}
    (hq : ContDiffAt ℝ 2 φ q) (hdq : 0 < deriv (deriv φ) q) (hb : ContDiffAt ℝ 2 g b) :
    morseIndex (separatedSum φ g) (WithLp.toLp 2 (q, b)) = morseIndex g b := by
  rw [morseIndex_separatedSum hq hb, morseIndex_real_of_pos (by
    rwa [iteratedDeriv_succ, iteratedDeriv_one]), zero_add, WithLp.toLp_snd]

end Critical

end SeparatedSum

end TauCeti

end
