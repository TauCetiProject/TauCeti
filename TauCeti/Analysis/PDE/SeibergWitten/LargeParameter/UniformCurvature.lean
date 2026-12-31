/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.AntiSelfDual
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
import TauCeti.Analysis.InnerProductSpace.HodgeStar.SkewEndomorphism

/-!
# The Hermitian part of the curvature from its anti-self-dual part

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex
structure `j` and the metric they define, and consider the Seiberg–Witten equations perturbed by
`r ω`. In terms of the normalized spinor `χ = α + β`, with `α = P χ` the component on the canonical
line, and the connection `∇' = ∇ + θ ⊗ J` on the spinor bundle, where `∇` is a fixed reference
connection and `J` is the multiplication by `i`, the curvature equation is

`F + ⋆F = (r / 4) σ_χ - (r / 4) ω + η`, `F = dθ`,

with the Clifford two-form `σ_χ(u, w) = ⟪χ, c(u) c(w) J χ⟫` (`TauCeti.cliffordTwoForm`) and a
forcing `η`. The real curvature form is `Φ = -F`, up to the fixed curvature of `∇`. This file
proves the pointwise step of Taubes's Hermitian curvature theorem `B ≥ -C g`, where
`B(v, w) = (Φ(v, j w) + Φ(w, j v)) / 2` is the Hermitian part of the curvature.

At each point, Taubes's refined bound `|F⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C`, which is taken here as
a hypothesis, gives `F(v, j v) ≤ C' |v|²` with `C'` independent of `r` and `χ`. In
`F(v, j v) = F⁺(v, j v) + F⁻(v, j v)` the curvature equation and `|σ_χ(v, j v)| ≤ |χ|² |v|²` give
`F⁺(v, j v) ≤ -(r / 8) (1 - |χ|²) |v|² + O(1)`, while an anti-self-dual form in dimension four has
`|F⁻(v, j v)| ≤ (|F⁻| / √2) |v|² ≤ (r / 8) (1 - |χ|²) |v|² + O(1)`. The terms of size `r` cancel.
This uses the exact coefficient `1 / (4 √2)` of the refined bound.

The refined bound is proved for solutions by
`TauCeti.SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le`, under its own
hypotheses: `|χ|² ≤ 2`, the vector equation, and a lower and an upper density bound for a measure
`μ`. On a closed symplectic four-manifold,
`TauCeti.SeibergWitten.`
`exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_isClosed_kahlerTwoForm` replaces
the density bounds by the bound `r ∫ |1 - |χ|²| ≤ A`, the coarse estimates that do not involve `F⁻`
(on `|χ|²`, `|χ - Pχ|²`, `F⁺` and the `ω`-component of `F`) and the growth bound for `|Pχ|`. It
derives the coarse bound on `|F⁻|` from the first of these, and the density bounds for the defect
energy from Taubes's monotonicity inequality. The Hermitian curvature theorem for solutions, under
no hypotheses beyond the equations and bounds on the forcing, is
`TauCeti.SeibergWitten.exists_forall_apply_vecCons_self_apply_le_of_isLargeParameterSolution`.

## Main results

* `TauCeti.SeibergWitten.`
  `apply_vecCons_self_apply_le_of_sqrt_alternatingFormInner_antiSelfDualPart_le`: the bound on
  `F(v, j v)` at a point from the refined bound on `|F⁻|`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Proposition 3.4).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SeibergWitten

/-! ### The Hermitian part of the curvature at a point -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J : Π y : M, V y →L[ℝ] V y}
  {χ : Π y : M, V y} {o : Manifold.Orientation I M (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure I M}

/-- **The Hermitian part of the curvature from its anti-self-dual part.** Let `c` be a skew-adjoint
Clifford multiplication, `c(v)² = -⟪v, v⟫`, and `J` a skew-adjoint complex structure on the fibre
of `V` at `x`, and let `r ≥ 0`. Let `ω` be the Kähler form of an orthogonal almost complex
structure `j`, which need not be compatible with the orientation, and let the two-form `G` satisfy
`G + ⋆G = (r / 4) σ_χ - (r / 4) ω + η` at `x`, with `|η(u, w)| ≤ Z |u| |w|`. If
`|G⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C` at `x`, then `G(v, j v) ≤ (C / √2 + Z / 2) |v|²` for every
tangent vector `v` at `x`. The bound does not involve `r` or `χ`: the contributions of size `r` of
`G⁺` and `G⁻` cancel. -/
theorem apply_vecCons_self_apply_le_of_sqrt_alternatingFormInner_antiSelfDualPart_le
    (hj : ∀ (x : M) (u w : TangentSpace I x), ⟪j x u, j x w⟫ = ⟪u, w⟫)
    {G η : SmoothForm I M ℝ 2} {x : M}
    (hskew : ∀ (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ s t : V x, ⟪J x s, t⟫ = -⟪s, J x t⟫) (hJJ : ∀ s : V x, J x (J x s) = -s)
    {r C Z : ℝ} (hr : 0 ≤ r)
    (hF : ∀ u w : TangentSpace I x, (G + SmoothForm.hodgeStar o rfl G).val x ![u, w] =
      r / 4 * cliffordTwoForm c J χ x u w -
        r / 4 * (j.kahlerTwoForm hj).val x ![u, w] + η.val x ![u, w])
    (hη : ∀ u w : TangentSpace I x, |η.val x ![u, w]| ≤ Z * ‖u‖ * ‖w‖)
    (hG : √(alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.antiSelfDualPart o G).val x) ((SmoothForm.antiSelfDualPart o G).val x)) ≤
      r / (4 * √2) * (1 - ‖χ x‖ ^ 2) + C) (v : TangentSpace I x) :
    G.val x ![v, j x v] ≤ (C / √2 + Z / 2) * ‖v‖ ^ 2 := by
  have hdim : finrank ℝ (TangentSpace I x) = 4 := (o.fact_finrank_tangentSpace x).out
  have : Fact (finrank ℝ (TangentSpace I x) = 4) := ⟨hdim⟩
  have hjv := j.norm_apply hj x v
  have hω : (j.kahlerTwoForm hj).val x ![v, j x v] = ‖v‖ ^ 2 := by
    rw [SmoothAlmostComplexStructure.kahlerTwoForm_apply_two, real_inner_self_eq_norm_sq, hjv]
  have hψ := congrFun (RoughForm.hodgeStar_antiSelfDualPart o even_two G.val) x
  rw [← SmoothForm.coe_antiSelfDualPart, RoughForm.hodgeStar_apply, Pi.neg_apply] at hψ
  -- `|F⁻(v, j v)| ≤ (|F⁻| / √2) |v|²`.
  have hminus := (le_abs_self _).trans
    (ContinuousAlternatingMap.abs_apply_vecCons_le_of_formHodgeStar_eq_or_eq_neg
      (o.orientationAt x) hdim.symm (Or.inr hψ) v (j x v))
  have hσ := (le_abs_self _).trans
    (abs_cliffordTwoForm_apply_le (ψ := χ) hskew hcl hJskew hJJ v (j x v))
  have hη' := (le_abs_self _).trans (hη v (j x v))
  have hsplit : G.val x ![v, j x v] =
      2⁻¹ * (G + SmoothForm.hodgeStar o rfl G).val x ![v, j x v] +
        (SmoothForm.antiSelfDualPart o G).val x ![v, j x v] := by
    simp only [SmoothForm.coe_antiSelfDualPart, RoughForm.antiSelfDualPart_apply,
      Submodule.coe_add, SmoothForm.coe_hodgeStar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul]
    ring
  rw [hjv] at hminus hσ hη'
  rw [hsplit, hF, hω]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h1 : √(alternatingFormInner (TangentSpace I x) 2 ((SmoothForm.antiSelfDualPart o G).val x)
      ((SmoothForm.antiSelfDualPart o G).val x)) / √2 ≤ r / 8 * (1 - ‖χ x‖ ^ 2) + C / √2 := by
    refine (div_le_div_of_nonneg_right hG (Real.sqrt_nonneg 2)).trans_eq ?_
    rw [add_div, div_mul_eq_mul_div, div_div, mul_assoc 4, h2]
    ring
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
  have h4 := mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ r / 8)
  linarith

end Pointwise

end TauCeti.SeibergWitten
