/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.AntiSelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DefectBound
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Analysis.InnerProductSpace.HodgeStar.SkewEndomorphism
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic

/-!
# Toward uniform curvature bounds for solutions of the large-parameter Seiberg–Witten equations

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex
structure `j` and the metric they define, and consider the Seiberg–Witten equations perturbed by
`r ω`. In terms of the normalized spinor `χ = α + β`, with `α = P χ` the component on the canonical
line, and the connection `∇' = ∇ + θ ⊗ J` on the spinor bundle, where `∇` is a fixed reference
connection and `J` is the multiplication by `i`, they are

`D' χ = 0` and `F + ⋆F = (r / 4) σ_χ - (r / 4) ω + η`, `F = dθ`,

with the Clifford two-form `σ_χ(u, w) = ⟪χ, c(u) c(w) J χ⟫` (`TauCeti.cliffordTwoForm`) and a
forcing `η`. The real curvature form is `Φ = -F`, up to the fixed curvature of `∇`. This file
proves two unconditional steps toward Taubes's Hermitian curvature theorem `B ≥ -C g`, where
`B(v, w) = (Φ(v, j w) + Φ(w, j v)) / 2` is the Hermitian part of the curvature.

* **The pointwise cancellation.** At each point, Taubes's refined bound
  `|F⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C` gives `F(v, j v) ≤ C' |v|²` with `C'` independent of `r`
  and `χ`. In `F(v, j v) = F⁺(v, j v) + F⁻(v, j v)` the curvature equation and
  `|σ_χ(v, j v)| ≤ |χ|² |v|²` give `F⁺(v, j v) ≤ -(r / 8) (1 - |χ|²) |v|² + O(1)`, while an
  anti-self-dual form in dimension four has
  `|F⁻(v, j v)| ≤ (|F⁻| / √2) |v|² ≤ (r / 8) (1 - |χ|²) |v|² + O(1)`. The terms of size `r` cancel.
  This uses the exact coefficient `1 / (4 √2)` of the refined bound.
* **The coarse bounds of a solution** for the curvature equation written with forms on `M`:
  `|χ|² ≤ 2`, the vector equation, the bounds on `|F⁺|` and on `β`, and the `L¹` bound on the
  defect `1 - |χ|²`. They are proved in
  `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds` and
  `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DefectBound` with two-vectors in Clifford
  frames; here the two forms of the equation are compared through `σ_χ(u, w) = 4 ⟪q(χ), u ∧ w⟫`.
  The first two are the hypotheses on `χ` of
  `TauCeti.SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le`.

The Clifford module is described by isometric frames `τ x : T_x M ≃ U` and `κ x : V x ≃ W` onto a
fixed Clifford module `W` of a Euclidean four-space `U`. They need not depend continuously on `x`.

## Main results

* `TauCeti.SeibergWitten.`
  `apply_vecCons_self_apply_le_of_sqrt_alternatingFormInner_antiSelfDualPart_le`: the bound on
  `F(v, j v)` at a point from the bound on `|F⁻|`.
* `TauCeti.SeibergWitten.coarse_bounds_of_diracOperator_eq_zero`: the coarse bounds of a solution.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Proposition 3.4).
-/

public section

noncomputable section

open Bundle CliffordAlgebra CovariantDerivative Module MeasureTheory Metric
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace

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

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- An almost complex structure compatible with the metric preserves norms. -/
private theorem norm_apply_of_isCompatibleOrientation (hjo : j.IsCompatibleOrientation o) (x : M)
    (v : TangentSpace I x) : ‖j x v‖ = ‖v‖ := by
  let _ := o.fact_finrank_tangentSpace x
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    AlmostComplexStructure.norm_apply
      (SmoothAlmostComplexStructure.inner_almostComplexStructureAt_almostComplexStructureAt
        hjo.inner_apply_apply x) v

/-- **The Hermitian part of the curvature from its anti-self-dual part.** Let the two-form `G`
satisfy `G + ⋆G = (r / 4) σ_χ - (r / 4) ω + η` at `x`, with `|η(u, w)| ≤ Z |u| |w|`. If
`|G⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C` at `x`, then `G(v, j v) ≤ (C / √2 + Z / 2) |v|²` for every
tangent vector `v` at `x`. The bound does not involve `r` or `χ`: the contributions of size `r` of
`G⁺` and `G⁻` cancel. -/
theorem apply_vecCons_self_apply_le_of_sqrt_alternatingFormInner_antiSelfDualPart_le
    (hjo : j.IsCompatibleOrientation o) {G η : SmoothForm I M ℝ 2} {x : M}
    (hskew : ∀ (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ s t : V x, ⟪J x s, t⟫ = -⟪s, J x t⟫) (hJJ : ∀ s : V x, J x (J x s) = -s)
    {r C Z : ℝ} (hr : 0 ≤ r)
    (hF : ∀ u w : TangentSpace I x, (G + SmoothForm.hodgeStar o rfl G).val x ![u, w] =
      r / 4 * cliffordTwoForm c J χ x u w -
        r / 4 * (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w] + η.val x ![u, w])
    (hη : ∀ u w : TangentSpace I x, |η.val x ![u, w]| ≤ Z * ‖u‖ * ‖w‖)
    (hG : √(alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.antiSelfDualPart o G).val x) ((SmoothForm.antiSelfDualPart o G).val x)) ≤
      r / (4 * √2) * (1 - ‖χ x‖ ^ 2) + C) (v : TangentSpace I x) :
    G.val x ![v, j x v] ≤ (C / √2 + Z / 2) * ‖v‖ ^ 2 := by
  have hdim : finrank ℝ (TangentSpace I x) = 4 := (o.fact_finrank_tangentSpace x).out
  have : Fact (finrank ℝ (TangentSpace I x) = 4) := ⟨hdim⟩
  have hjv := norm_apply_of_isCompatibleOrientation hjo x v
  have hω : (j.kahlerTwoForm hjo.inner_apply_apply).val x ![v, j x v] = ‖v‖ ^ 2 := by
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

/-! ### Two-forms in isometric frames -/

section Frame

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] (e : T ≃ₗᵢ[ℝ] U)

/-- The two-vector on `U` representing a two-form on `T` in the isometric frame `e : T ≃ U`. -/
private def frameTwoVector (α : T [⋀^Fin 2]→L[ℝ] ℝ) : ⋀[ℝ]^2 U :=
  (alternatingFormEquiv U 2).symm (α.compContinuousLinearMap e.symm.toContinuousLinearMap)

/-- The two-vector of `α` pairs with the images of the frame to the values of `α`. -/
private theorem inner_frameTwoVector (α : T [⋀^Fin 2]→L[ℝ] ℝ) (u w : T) :
    ⟪frameTwoVector e α, exteriorPower.ιMulti ℝ 2 ![e u, e w]⟫ = α ![u, w] := by
  rw [frameTwoVector, inner_alternatingFormEquiv_symm_ιMulti,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> simp

/-- A two-vector is determined by its pairings with the images of the frame. -/
private theorem ext_frame {a b : ⋀[ℝ]^2 U}
    (h : ∀ u w, ⟪a, exteriorPower.ιMulti ℝ 2 ![e u, e w]⟫ =
      ⟪b, exteriorPower.ιMulti ℝ 2 ![e u, e w]⟫) : a = b :=
  exteriorPower.ext_inner_ιMulti_two fun u w ↦ by simpa using h (e.symm u) (e.symm w)

/-- In an oriented frame the Hodge star of the two-vector of `α` represents `⋆α`. -/
private theorem inner_hodgeStar_of_frame [FiniteDimensional ℝ T] [Fact (finrank ℝ T = 4)]
    (oT : Orientation ℝ T (Fin 4))
    {o : Orientation ℝ U (Fin 4)} (ho : Orientation.map (Fin 4) e.toLinearEquiv oT = o)
    (hT : 2 + 2 = finrank ℝ T) (hU : 2 + 2 = finrank ℝ U) (α : T [⋀^Fin 2]→L[ℝ] ℝ) (u w : T) :
    ⟪o.hodgeStar hU (frameTwoVector e α), exteriorPower.ιMulti ℝ 2 ![e u, e w]⟫ =
      oT.formHodgeStar hT α ![u, w] := by
  have hα := e.toContinuousLinearMap.eq_compContinuousLinearMap_alternatingFormEquiv _ α
    (inner_frameTwoVector e α)
  have h := oT.formHodgeStar_compContinuousLinearMap e hT hU
    (alternatingFormEquiv U 2 (frameTwoVector e α))
  rw [ho, Orientation.formHodgeStar_alternatingFormEquiv] at h
  conv_rhs => rw [hα]
  refine Eq.trans ?_ (congrArg (fun β : T [⋀^Fin 2]→L[ℝ] ℝ ↦ β ![u, w]) h)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← inner_alternatingFormEquiv_symm_ιMulti, LinearEquiv.symm_apply_apply]
  congr 2
  ext i
  fin_cases i <;> simp

/-- A two-vector representing `α` in an isometric frame has the norm of `α`. -/
private theorem norm_sq_eq_alternatingFormInner_of_frame [FiniteDimensional ℝ T] {a : ⋀[ℝ]^2 U}
    {α : T [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ u w, ⟪a, exteriorPower.ιMulti ℝ 2 ![e u, e w]⟫ = α ![u, w]) :
    ‖a‖ ^ 2 = alternatingFormInner T 2 α α := by
  rw [e.toContinuousLinearMap.eq_compContinuousLinearMap_alternatingFormEquiv _ _ h,
    LinearIsometryEquiv.alternatingFormInner_compContinuousLinearMap,
    alternatingFormInner_alternatingFormEquiv, real_inner_self_eq_norm_sq]

/-- A two-form bounded by `K` on pairs of vectors is represented by a two-vector of norm at most
`√6 K`, with `6 = 4.choose 2`. -/
private theorem norm_frameTwoVector_le [FiniteDimensional ℝ T] [Fact (finrank ℝ T = 4)]
    {α : T [⋀^Fin 2]→L[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ u w, |α ![u, w]| ≤ K * ‖u‖ * ‖w‖) :
    ‖frameTwoVector e α‖ ≤ √6 * K := by
  have h := ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le hK h
  rwa [Fact.out (p := finrank ℝ T = 4), show Nat.choose 4 2 = 6 by decide, Nat.cast_ofNat,
    ← norm_sq_eq_alternatingFormInner_of_frame e (inner_frameTwoVector e _),
    Real.sqrt_sq (norm_nonneg _)] at h

end Frame

/-! ### A Clifford module in a frame -/

section Fibre

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {Q : QuadraticForm ℝ U}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {T S : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] {c : T →L[ℝ] S →L[ℝ] S} {J : S →L[ℝ] S} (τ : T ≃ₗᵢ[ℝ] U)
  (κ : S ≃ₗᵢ[ℝ] W) (hκc : ∀ v s, κ (c v s) = ρ (ι Q (τ v)) (κ s))
  (hκJ : ∀ s, κ (J s) = Complex.I • κ s)

/-- A real isometric frame of the spinor bundle reads the real inner product as the real part of
the Hermitian one. -/
private theorem inner_eq_re_inner_of_frame (s t : S) : ⟪s, t⟫ = (⟪κ s, κ t⟫_ℂ).re := by
  let := InnerProductSpace.complexToReal (G := W)
  exact (κ.inner_map_map s t).symm

include hκc hκJ in
/-- Clifford multiplication is complex linear, so it commutes with `J`. -/
private theorem apply_clifford_of_frame (v : T) (s : S) :
    J (c v s) = c v (J s) := by
  apply κ.injective
  rw [hκJ, hκc, hκc, hκJ, map_smul]

include hκc in
/-- The Clifford relation `c(v)² = -|v|²`, read in a frame. -/
private theorem clifford_clifford_of_frame (hQ : ∀ v, Q v = -‖v‖ ^ 2) (v : T)
    (s : S) : c v (c v s) = -⟪v, v⟫ • s := by
  apply κ.injective
  rw [hκc, hκc, map_ι_apply_map_ι_apply, hQ, τ.norm_map, map_smul, real_inner_self_eq_norm_sq,
    Complex.coe_smul]

include hκc in
/-- Clifford multiplication by a tangent vector is skew-adjoint, read in a frame. -/
private theorem inner_clifford_left_of_frame [FiniteDimensional ℂ W]
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (v : T) (s t : S) :
    ⟪c v s, t⟫ = -⟪s, c v t⟫ := by
  rw [inner_eq_re_inner_of_frame κ, inner_eq_re_inner_of_frame κ, hκc, hκc,
    ← LinearMap.adjoint_inner_right, hρ, LinearMap.neg_apply, inner_neg_right, Complex.neg_re]

end Fibre

/-! ### Solutions of the large-parameter equations -/

section Solutions

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- The values of the quadratic two-form of a positive spinor through Clifford multiplication,
`⟪q(φ), a ∧ b⟫ = Re (⟪φ, c(a) c(b) i φ⟫ - ⟪φ, c(b) c(a) i φ⟫) / 8`. -/
private theorem inner_quadraticTwoForm_ιMulti (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hkl : 2 + 2 = finrank ℝ U) (φ : positiveHalfSpinors o ρ) (a b : U) :
    ⟪(quadraticTwoForm o ρ hkl φ : ⋀[ℝ]^2 U), exteriorPower.ιMulti ℝ 2 ![a, b]⟫ =
      ((⟪(φ : W), ρ (ι Q a) (ρ (ι Q b) (Complex.I • (φ : W)))⟫_ℂ).re -
        (⟪(φ : W), ρ (ι Q b) (ρ (ι Q a) (Complex.I • (φ : W)))⟫_ℂ).re) / 8 := by
  rw [inner_quadraticTwoForm_eq_re_inner o ρ hQ, Submodule.coe_inner,
    coe_cliffordRestriction_apply, bivectorExterior_apply_ιMulti, bivector_def]
  simp only [map_smul, map_sub, map_mul, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, invOf_eq_inv, inner_smul_right]
  rw [← Complex.coe_smul, inner_smul_right, inner_sub_right, mul_left_comm, Complex.re_ofReal_mul,
    mul_sub, Complex.sub_re]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J P : Π y : M, V y →L[ℝ] V y}
  {j : SmoothAlmostComplexStructure I M}

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleUniformCurvature :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **The curvature equation in frames.** If `G + ⋆G = (r / 4) σ_χ - (r / 4) ω₀ + η` at `x` and the
spinor frame carries `χ x` to the positive spinor `φ`, then the two-vectors of the forms satisfy
`G + ⋆G = r q(φ) - (r / 4) ω₀ + η`. -/
private theorem frameTwoVector_add_hodgeStar_eq {x : M}
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hkl : 2 + 2 = finrank ℝ U)
    {oM : Manifold.Orientation I M (Fin (2 + 2))}
    (hτo : Orientation.map (Fin (2 + 2)) τ.toLinearEquiv (oM.orientationAt x) = o)
    {G ω₀ η : SmoothForm I M ℝ 2} {χ : Π y : M, V y} {φ : positiveHalfSpinors o ρ}
    (hφ : κ (χ x) = φ) {r : ℝ}
    (hF : ∀ u w : TangentSpace I x, (G + SmoothForm.hodgeStar oM rfl G).val x ![u, w] =
      r / 4 * cliffordTwoForm c J χ x u w - r / 4 * ω₀.val x ![u, w] + η.val x ![u, w]) :
    frameTwoVector τ (G.val x) + o.hodgeStar hkl (frameTwoVector τ (G.val x)) =
      r • (quadraticTwoForm o ρ hkl φ : ⋀[ℝ]^2 U) - (r / 4) • frameTwoVector τ (ω₀.val x) +
        frameTwoVector τ (η.val x) := by
  have : Fact (finrank ℝ (TangentSpace I x) = 4) := oM.fact_finrank_tangentSpace x
  refine ext_frame τ fun u w ↦ ?_
  have hσ (u w : TangentSpace I x) : cliffordTwoForm c J χ x u w =
      (⟪(φ : W), ρ (ι Q (τ u)) (ρ (ι Q (τ w)) (Complex.I • (φ : W)))⟫_ℂ).re := by
    rw [cliffordTwoForm_apply, inner_eq_re_inner_of_frame κ, hκc, hκc, hκJ, hφ]
  have hswap := cliffordTwoForm_apply_swap (ψ := χ) (clifford_clifford_of_frame τ κ hκc hQ)
    (inner_apply_eq_neg_inner_apply_of_isometry κ.toLinearIsometry hκJ) u w
  have h := hF u w
  simp only [Submodule.coe_add, SmoothForm.coe_hodgeStar, Pi.add_apply, _root_.add_apply,
    RoughForm.hodgeStar_apply] at h
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_frameTwoVector,
    inner_hodgeStar_of_frame τ (oM.orientationAt x) hτo
      (oM.fact_finrank_tangentSpace x).out.symm hkl, inner_quadraticTwoForm_ιMulti o hQ, ← hσ,
    hswap]
  linear_combination h

/-- In an oriented frame the two-vector `Ω` of the Kähler form is self-dual with `|Ω|² = 2`. -/
private theorem hodgeStar_eq_self_and_norm_sq_eq_two (hkl : 2 + 2 = finrank ℝ U)
    {oM : Manifold.Orientation I M (Fin (2 + 2))} (hjo : j.IsCompatibleOrientation oM) {x : M}
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U)
    (hτo : Orientation.map (Fin (2 + 2)) τ.toLinearEquiv (oM.orientationAt x) = o) {Ω : ⋀[ℝ]^2 U}
    (hΩ : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫ =
      (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w]) :
    o.hodgeStar hkl Ω = Ω ∧ ‖Ω‖ ^ 2 = 2 := by
  have := oM.fact_finrank_tangentSpace x
  have hΩ' : Ω = frameTwoVector τ ((j.kahlerTwoForm hjo.inner_apply_apply).val x) :=
    ext_frame τ fun u w ↦ by rw [hΩ, inner_frameTwoVector]
  constructor
  · refine ext_frame τ fun u w ↦ ?_
    rw [hΩ', inner_hodgeStar_of_frame τ (oM.orientationAt x) hτo this.out.symm hkl,
      inner_frameTwoVector, ← RoughForm.hodgeStar_apply oM rfl, ← SmoothForm.coe_hodgeStar,
      hjo.hodgeStar_kahlerTwoForm]
  · rw [norm_sq_eq_alternatingFormInner_of_frame τ hΩ,
      SmoothAlmostComplexStructure.kahlerTwoForm_apply, alternatingFormInner_alternatingFormEquiv,
      real_inner_self_eq_norm_sq, AlmostComplexStructure.norm_kahlerForm_sq_eq_two fun u w ↦
        SmoothAlmostComplexStructure.inner_almostComplexStructureAt_almostComplexStructureAt
          hjo.inner_apply_apply x u w]

omit [Fact (finrank ℝ U = 4)] [IsContMDiffRiemannianBundle I ∞ F V]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The Clifford contraction of the curvature.** If the curvature of the reference connection is
bounded by `Cᵥ`, its Clifford contraction is bounded by `n² Cᵥ / 2`, with `n` the dimension. -/
private theorem norm_sum_clifford_curvatureTensor_le (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {x : M}
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) {Cᵥ : ℝ}
    (hR : ∀ (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s‖ ≤ Cᵥ * ‖u‖ * ‖w‖ * ‖s‖) (s : V x) :
    ‖(2 : ℝ)⁻¹ • ∑ i, ∑ k, c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (c x (stdOrthonormalBasis ℝ (TangentSpace I x) k)
        (cov.curvatureTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) k) s))‖ ≤
      (finrank ℝ E ^ 2 * Cᵥ / 2) * ‖s‖ := by
  have hcn (v : TangentSpace I x) (s : V x) : ‖c x v s‖ = ‖v‖ * ‖s‖ := by
    rw [← κ.norm_map, hκc, norm_map_ι_apply hQ hρ, τ.norm_map, κ.norm_map]
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hterm (i k : Fin (finrank ℝ (TangentSpace I x))) :
      ‖c x (b i) (c x (b k) (cov.curvatureTensor x (b i) (b k) s))‖ ≤ Cᵥ * ‖s‖ := by
    simpa [hcn, b.norm_eq_one] using hR (b i) (b k) s
  have hsum := norm_sum_le_of_le Finset.univ fun i _ ↦
    norm_sum_le_of_le Finset.univ fun k _ ↦ hterm i k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hE : (finrank ℝ (TangentSpace I x) : ℝ) = finrank ℝ E := rfl
  rw [← hE]
  linarith

variable [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

variable
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {oM : Manifold.Orientation I M (Fin (2 + 2))}
  (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  (hJp : ∀ x, cov.hom cov J x = 0)
  (hjo : j.IsCompatibleOrientation oM)
  (hω : mextDerivₗ I 2 (j.kahlerTwoForm hjo.inner_apply_apply) = 0)
  (τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U)
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  (κ : Π x : M, V x ≃ₗᵢ[ℝ] W)
  (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s) {Ω : M → ⋀[ℝ]^2 U}
  (hΩ : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x s t, ⟪P x s, t⟫ = ⟪s, P x t⟫) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  (hPκ : ∀ x s (φ : positiveHalfSpinors o ρ), κ x s = φ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) φ)
  {c₁ c₂ Cᵥ Kη : ℝ} (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
  (hKη : 0 ≤ Kη)
  (hR : ∀ x (u w : TangentSpace I x) (s : V x),
    ‖cov.curvatureTensor x u w s‖ ≤ Cᵥ * ‖u‖ * ‖w‖ * ‖s‖)
include hQ hkl hρ h₂ hcov hcomp hcd hJs hJp hjo hω τ hτo κ hκc hκJ hΩ hP hPadj hPP hPJ hPκ hP₁ hP₂
  hKη hR

/-- **The coarse bounds of a solution, with the curvature equation written with forms on `M`.**
Let `M` be a closed oriented Riemannian four-manifold with a compatible almost complex structure `j`
whose Kähler form `ω` is closed, and let `V` be a bundle of Clifford modules over `M` with a
reference connection `∇` and a field `P` of orthogonal projections, which on positive spinors is the
Clifford projection of `ω`. Let `∇' = ∇ + θ ⊗ J`, with `F = dθ`, and let the positive spinor `χ`
solve `D' χ = 0` and `F + ⋆F = (r / 4) σ_χ - (r / 4) ω + η` with `|η(u, w)| ≤ K_η |u| |w|`. If `A`
is at least the explicit geometric constant below and `r` is large compared with `A`, then

* `|χ|² ≤ 2`;
* `|∇'*∇' χ + (r / 4) (|χ|² - 1) χ + (r / 2) β| ≤ A |χ|`, with `β = χ - P χ`;
* `|F⁺| ≤ (r / (4 √2)) max(1 - |P χ|², 0) + K₁` for an explicit `K₁` depending only on `A` and
  `K_η`;
* `|β|² ≤ (B / r) max(1 - |P χ|², 0) + B / r²`, with `B = 64 (A + 1)⁶`;
* `r ∫ |1 - |χ|²| ≤ (2 (A² + 8 A) + 2 √2 √6 K_η) vol(M)`.

These are the bounds of `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds` and
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DefectBound`, which write the curvature equation
with two-vectors in the Clifford frames `τ`, `κ`; the two forms of the equation are compared through
`σ_χ(u, w) = 4 ⟪q(χ), u ∧ w⟫`. -/
theorem coarse_bounds_of_diracOperator_eq_zero {A r : ℝ}
    (hA : 2 * finrank ℝ E * c₁ + c₂ + (finrank ℝ E ^ 2 * Cᵥ / 2 + √2 / 2 * (√6 * Kη)) ≤ A)
    (hr1 : 1 ≤ r) (hr32 : 32 * A ≤ r) (hrA : A ^ 2 + 8 * A ≤ r)
    {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ))
    (hχp : ∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ)
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (hF : ∀ x (u w : TangentSpace I x),
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
        r / 4 * cliffordTwoForm c J χ x u w -
          r / 4 * (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w] + η.val x ![u, w])
    (hη : ∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Kη * ‖u‖ * ‖w‖) :
    (∀ x, ‖χ x‖ ^ 2 ≤ 2) ∧
    (haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
     ∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) χ x +
        (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ A * ‖χ x‖) ∧
    (∀ x, √(alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.selfDualPart oM (mextDerivₗ I 1 θ)).val x)
        ((SmoothForm.selfDualPart oM (mextDerivₗ I 1 θ)).val x)) ≤
      r / (4 * √2) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + (64 * (A + 1) ^ 6 + 1) / (2 * √2) +
        √6 * Kη / 2) ∧
    (∀ x, ‖χ x - P x (χ x)‖ ^ 2 ≤ 64 * (A + 1) ^ 6 / r * max (1 - ‖P x (χ x)‖ ^ 2) 0 +
      64 * (A + 1) ^ 6 / r ^ 2) ∧
    r * ∫ x, |1 - ‖χ x‖ ^ 2| ∂riemannianVolume I M ≤
      (2 * (A ^ 2 + 8 * A) + 2 * √2 * (√6 * Kη)) * riemannianTotalVolume I M := by
  set G : M → ⋀[ℝ]^2 U := fun x ↦ frameTwoVector (τ x) ((mextDerivₗ I 1 θ).val x)
  set N : M → ⋀[ℝ]^2 U := fun x ↦ frameTwoVector (τ x) (η.val x)
  set χ₀ : M → positiveHalfSpinors o ρ := fun x ↦ ⟨κ x (χ x), hχp x⟩
  have hG (x : M) (u w : TangentSpace I x) :
      ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫ = mextDeriv θ.val x ![u, w] := by
    rw [inner_frameTwoVector, mextDerivₗ_apply]
  have hF' (x : M) : G x + o.hodgeStar hkl (G x) =
      r • (quadraticTwoForm o ρ hkl (χ₀ x) : ⋀[ℝ]^2 U) - (r / 4) • Ω x + N x := by
    rw [ext_frame (τ x) fun u w ↦ (hΩ x u w).trans (inner_frameTwoVector (τ x) _ u w).symm]
    exact frameTwoVector_add_hodgeStar_eq o (τ x) (κ x) (hκc x) (hκJ x) hQ hkl (hτo x) rfl (hF x)
  have hN (x : M) : ‖N x‖ ≤ √6 * Kη := by
    have := oM.fact_finrank_tangentSpace x
    exact norm_frameTwoVector_le (τ x) hKη (hη x)
  have hΩ₂ (x : M) := hodgeStar_eq_self_and_norm_sq_eq_two o hkl hjo (τ x) (hτo x) (hΩ x)
  have hcomp' {v : Π y : M, TangentSpace I y} {s : Π y : M, V y} (hv : CMDiff ∞ (T% v))
      (hs : CMDiff ∞ (T% s)) (x : M) (w : TangentSpace I x) :
      cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w) :=
    (isCliffordCompatibleAt_iff _ _ _).1 (hcomp x) ((hv x).mdifferentiableAt (by simp))
      ((hs x).mdifferentiableAt (by simp)) w
  have hcd' {v : Π y : M, TangentSpace I y} {s : Π y : M, V y} (hv : CMDiff ∞ (T% v))
      (hs : CMDiff ∞ (T% s)) : MDiff (T% (fun y ↦ c y (v y) (s y))) := fun x ↦
    hcd ((hv x).mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp))
  have hcl (x : M) := clifford_clifford_of_frame (τ x) (κ x) (hκc x) hQ
  have hJc (x : M) := apply_clifford_of_frame (τ x) (κ x) (hκc x) (hκJ x)
  have hK (x : M) := norm_sum_clifford_curvatureTensor_le (cov := cov) hQ hρ (τ x) (κ x) (hκc x)
    (hR x)
  have hPκ' (x : M) := hPκ x (χ x) (χ₀ x) rfl
  refine ⟨norm_sq_le_two_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd' hJc
    hcomp' τ κ hκc hκJ hG hχ (χ₀ := χ₀) (fun _ ↦ rfl) hF' hP hPadj hPP hPJ hPκ' hP₁ hP₂ hK hN hD hA
    (one_pos.trans_le hr1) hrA, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · refine (norm_roughLaplacian_add_smul_add_smul_le_mul_norm_of_diracOperator_eq_zero o hQ hkl hρ
      h₂ θ hJs hJp hcl hcd' hJc hcomp' τ κ hκc hκJ hG hχ (χ₀ := χ₀) (fun _ ↦ rfl) hF' hPκ' hK hN hD
      x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hc₁ := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₁ x)
    have hc₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₂ x)
    have := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (finrank ℝ E))) hc₁
    linarith
  · rw [alternatingFormInner_selfDualPart_mextDerivₗ o τ θ hkl oM hτo hG, Real.sqrt_sq (by simp)]
    exact norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
      hcd' hJc hcomp' τ κ hκc hκJ hG hχ (χ₀ := χ₀) (fun _ ↦ rfl) hF' hP hPadj hPP hPJ hPκ' hP₁ hP₂
      hK hN hD (fun x ↦ (hΩ₂ x).1) (fun x ↦ (hΩ₂ x).2) hA hr1 hr32 hrA x
  · exact norm_sub_sq_le_div_mul_max_add_div_sq_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
      hJp hcl hcd' hJc hcomp' τ κ hκc hκJ hG hχ (χ₀ := χ₀) (fun _ ↦ rfl) hF' hP hPadj hPP hPJ hPκ'
      hP₁ hP₂ hK hN hD hA hr1 hr32 hrA
  · exact mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
      hJp hcl hcd' hJc hcomp' τ κ hκc hκJ hG hχ (χ₀ := χ₀) (fun _ ↦ rfl) hF' hP hPadj hPP hPJ hPκ'
      hP₁ hP₂ hK hN hD (fun x ↦ (hΩ₂ x).1) (fun x ↦ (hΩ₂ x).2) oM
      (hjo.codifferential_kahlerTwoForm hω) hΩ hA (one_pos.trans_le hr1)

end Solutions

end TauCeti.SeibergWitten
