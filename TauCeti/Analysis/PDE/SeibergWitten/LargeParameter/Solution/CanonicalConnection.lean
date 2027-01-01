/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.GradientDecay

/-!
# Comparison of a large-parameter solution with its canonical connection

On a closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure, take a
solution `(χ, θ)` of the Seiberg–Witten equations perturbed by `r ω`, with bounded forcing
(`TauCeti.SeibergWitten.IsLargeParameterSolution`), whose component `P χ` on the canonical line is a
section `α` of a Hermitian line `(L, J_L, ∇^L)`
(`TauCeti.SeibergWitten.IsCanonicalLineInclusion`). The solution defines the unitary connection
`∇ᵃ = ∇^L + θ ⊗ J_L` on `L`.

Away from the zeros of `α` there is a second unitary connection on `L`, the **canonical connection**
`∇^α`: the connection adapted to the unit section `α / |α|`
(`CovariantDerivative.unitSectionConnection`), which is the one for which `α / |α|` is parallel
(`CovariantDerivative.IsHermitianLine.unitSectionConnection_apply_self_eq_zero`). It does not depend
on `θ`, nor on the reference connection `∇^L`
(`CovariantDerivative.unitSectionConnection_addOneForm_smulRightOneForm_apply`). On the square of
the line `L` it induces the connection for which the unit section `α² / |α|²` is parallel, which is
how Taubes describes it.

This file proves Taubes's comparison of the two connections. Given `c₀ > 0`, at distance at least
`R ≥ c₀ / √r` from the zeros of `α`,

`|∇ᵃ - ∇^α| ≤ C (1 / r + √r exp (-c √r R))`,

and `|∇ᵃ - ∇^α| ≤ C / r` everywhere if `α` has no zeros. The difference of the two connections is
`i` times the phase `⟪J_L α, ∇ᵃα⟫ / |α|²`, which is at most `|∇ᵃα| / |α|`. The estimate follows from
the decay of `∇ᵃα`
(`TauCeti.SeibergWitten.exists_forall_innerCovariantDerivative_add_le_of_forall_le_dist`) and the
lower bound for `|α|` away from the zeros
(`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_lt_of_isLargeParameterSolution`).

## Main results

* `TauCeti.SeibergWitten.`
  `exists_forall_norm_sub_unitSectionConnection_apply_le_of_forall_le_dist`: the comparison with the
  canonical connection away from the zeros.
* `TauCeti.SeibergWitten.`
  `exists_forall_norm_sub_unitSectionConnection_apply_le_of_forall_ne_zero`: the comparison for
  solutions without zeros.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Proposition 4.4).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Filter Module Metric TauCeti.Manifold CovariantDerivative
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

/-- The square root of the decay estimate: `s² ≤ C (1 / r² + r E²)` gives
`s ≤ √C (1 / r + √r E)`. -/
private theorem le_sqrt_mul_add_of_sq_le {s C r E : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hE : 0 ≤ E)
    (h : s ^ 2 ≤ C * (1 / r ^ 2 + r * E ^ 2)) : s ≤ √C * (1 / r + √r * E) := by
  refine le_of_sq_le_sq (h.trans ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt hC]
  gcongr
  calc 1 / r ^ 2 + r * E ^ 2 = (1 / r) ^ 2 + (√r * E) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr.le, one_div_pow]
    _ ≤ (1 / r + √r * E) ^ 2 := by
        have : 0 ≤ 1 / r * (√r * E) := by positivity
        linarith [add_sq (1 / r) (√r * E)]

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : M → Type*} [TopologicalSpace (TotalSpace F L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F L] [VectorBundle ℝ F L] [ContMDiffVectorBundle ∞ F L I]
  [IsContMDiffRiemannianBundle I ∞ F L]
  {covL : _root_.CovariantDerivative I F L} {JL : Π x : M, L x →L[ℝ] L x}

/-- The distance from `∇^L + θ ⊗ J_L` to the connection adapted to `α / |α|` at a point where
`|α| ≥ δ` and `|(∇^L + θ ⊗ J_L) α| ≤ B`. -/
private theorem norm_sub_unitSectionConnection_apply_le (hL : covL.IsHermitianLine JL)
    (θ : SmoothForm I M ℝ 1) {α : Π x : M, L x} {x : M} (hα : MDiffAt (T% α) x) {δ B : ℝ}
    (hδ : 0 < δ) (hδα : δ ≤ ‖α x‖) (hB : ‖covL.addOneForm (smulRightOneForm θ JL) α x‖ ≤ B)
    (σ : Π x : M, L x) (v : TangentSpace I x) :
    ‖covL.addOneForm (smulRightOneForm θ JL) σ x v -
        covL.unitSectionConnection JL (fun y ↦ ‖α y‖⁻¹ • α y) σ x v‖ ≤
      B / δ * ‖v‖ * ‖σ x‖ := by
  have hx : α x ≠ 0 := norm_pos_iff.1 (hδ.trans_le hδα)
  have hB₀ : 0 ≤ B := (norm_nonneg (covL.addOneForm (smulRightOneForm θ JL) α x)).trans hB
  rw [← unitSectionConnection_addOneForm_smulRightOneForm_apply covL JL _ θ
    (by rw [hL.norm_apply]; exact norm_smul_inv_norm (𝕜 := ℝ) hx) σ]
  refine ((hL.addOneForm_smulRightOneForm θ).norm_sub_unitSectionConnection_inv_norm_smul_apply_le
    hα hx σ v).trans ?_
  have h₁ := ContinuousLinearMap.le_of_opNorm_le _ hB v
  calc _ ≤ B * ‖v‖ / δ * ‖σ x‖ := by gcongr
    _ = _ := by ring

end Line

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {L : M → Type*} [TopologicalSpace (TotalSpace F' L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F' L] [VectorBundle ℝ F' L] [ContMDiffVectorBundle ∞ F' L I]
  [IsContMDiffRiemannianBundle I ∞ F' L]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {JL : Π x : M, L x →L[ℝ] L x} {ν : Π x : M, L x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V} {covL : _root_.CovariantDerivative I F' L}
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}

variable [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M]
  [ContMDiffCovariantDerivative cov ∞]
  -- The reference connection, and the frames in which the Clifford module is read.
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  -- The projection to the canonical line.
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, read in the frames.
  (hjo : j.IsCompatibleOrientation oM) (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
  {Ω : M → ⋀[ℝ]^2 U}
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)
  -- The Hermitian line whose tensor product with the canonical line is `P V`.
  (hL : covL.IsHermitianLine JL) (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hω hΩω hPκ hL hν

variable [ContMDiffCovariantDerivative covL ∞]

/-- **Comparison of a solution with the canonical connection away from the zeros** (Taubes). On a
closed symplectic four-manifold with a compatible metric, for every `Λ ≥ 0` and `c₀ > 0` there are
constants `C, c > 0` and `r₀` such that for `r ≥ r₀`, for every solution `(χ, θ)` with forcing
bounded by `Λ` and the section `α` of the Hermitian line `L` with `ν α = P χ`, the connection
`∇ᵃ = ∇^L + θ ⊗ J_L` of the solution and the connection `∇^α` adapted to `α / |α|` satisfy

`|∇ᵃ_v σ - ∇^α_v σ| ≤ C (1 / r + √r exp (-c √r R)) |v| |σ|`

for every section `σ`, at every point `z` at distance at least `R` from the zeros of `α`, for every
`R ≥ c₀ / √r`. The constants do not depend on `r`, on the solution, on `z` or on `R`. -/
theorem exists_forall_norm_sub_unitSectionConnection_apply_le_of_forall_le_dist {Λ c₀ : ℝ}
    (hΛ : 0 ≤ Λ) (hc₀ : 0 < c₀) :
    ∃ C > 0, ∃ c' > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1}
      {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      ∀ z R, c₀ / √r ≤ R → (∀ y, α y = 0 → R ≤ dist z y) →
      ∀ (σ : Π y : M, L y) (v : TangentSpace I z),
        ‖covL.addOneForm (smulRightOneForm θ JL) σ z v -
            covL.unitSectionConnection JL (fun y ↦ ‖α y‖⁻¹ • α y) σ z v‖ ≤
          C * (1 / r + √r * Real.exp (-(c' * √r * R))) * ‖v‖ * ‖σ z‖ := by
  obtain ⟨C, hC, c', hc', r₁, hr₁, hdec⟩ :=
    exists_forall_innerCovariantDerivative_add_le_of_forall_le_dist o hQ hρ h₂ hcov hcomp hcd hJs
      hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨δ, hδ, r₂, -, hloc⟩ := exists_forall_exists_eq_zero_dist_lt_of_isLargeParameterSolution o
    hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hPadj hjo hω hΩω hPκ hL hν hΛ hc₀
  refine ⟨√C / δ, by positivity, c' / 2, by positivity, max r₁ r₂, le_max_of_le_left hr₁,
    fun r hr θ η χ h α hα hαχ z R hR₀ hR σ v ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  have hδα : δ ≤ ‖α z‖ := by
    by_contra! hlt
    obtain ⟨y, hy, hyz⟩ := hloc r hr₂' h hαχ z hlt.le
    exact absurd (hR y hy) (not_le.2 (by rw [dist_comm]; exact hyz.trans_le hR₀))
  have hB : ‖covL.addOneForm (smulRightOneForm θ JL) α z‖ ≤
      √C * (1 / r + √r * Real.exp (-(c' / 2 * √r * R))) := by
    refine le_sqrt_mul_add_of_sq_le hC.le (by linarith) (Real.exp_pos _).le ?_
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * -(c' / 2 * √r * R) = -(c' * √r * R) by
      push_cast; ring]
    exact (norm_sq_le_innerCovariantDerivative _ α z).trans ((le_add_of_nonneg_right
      (innerCovariantDerivative_self_nonneg _ _ z)).trans (hdec r hr₁' h hα hαχ z R hR))
  refine (norm_sub_unitSectionConnection_apply_le hL θ (hα.mdifferentiableAt (by simp)) hδ hδα hB σ
    v).trans_eq ?_
  ring

/-- **Comparison of a solution without zeros with the canonical connection.** On a closed symplectic
four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `C` and `r₀` such that
for `r ≥ r₀`, for every solution `(χ, θ)` with forcing bounded by `Λ` whose canonical component `α`
vanishes nowhere, the connection `∇ᵃ = ∇^L + θ ⊗ J_L` and the connection `∇^α` adapted to `α / |α|`
satisfy `|∇ᵃ_v σ - ∇^α_v σ| ≤ (C / r) |v| |σ|` everywhere, for every section `σ`. -/
theorem exists_forall_norm_sub_unitSectionConnection_apply_le_of_forall_ne_zero {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) → (∀ y, α y ≠ 0) →
      ∀ (σ : Π y : M, L y) (z : M) (v : TangentSpace I z),
        ‖covL.addOneForm (smulRightOneForm θ JL) σ z v -
            covL.unitSectionConnection JL (fun y ↦ ‖α y‖⁻¹ • α y) σ z v‖ ≤
          C / r * ‖v‖ * ‖σ z‖ := by
  obtain ⟨C, hC, r₁, hr₁, hdec⟩ :=
    exists_forall_innerCovariantDerivative_add_le_of_forall_ne_zero o hQ hρ h₂ hcov hcomp hcd hJs
      hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨δ, hδ, r₂, -, hloc⟩ := exists_forall_exists_eq_zero_dist_lt_of_isLargeParameterSolution o
    hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hPadj hjo hω hΩω hPκ hL hν hΛ one_pos
  refine ⟨√C / δ, by positivity, max r₁ r₂, le_max_of_le_left hr₁,
    fun r hr θ η χ h α hα hαχ hne σ z v ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  have hδα : δ ≤ ‖α z‖ := by
    by_contra! hlt
    obtain ⟨y, hy, -⟩ := hloc r hr₂' h hαχ z hlt.le
    exact hne y hy
  have hB : ‖covL.addOneForm (smulRightOneForm θ JL) α z‖ ≤ √C / r := by
    refine le_of_sq_le_sq ?_ (div_nonneg (Real.sqrt_nonneg _) (by linarith))
    rw [div_pow, Real.sq_sqrt hC.le]
    exact (norm_sq_le_innerCovariantDerivative _ α z).trans ((le_add_of_nonneg_right
      (innerCovariantDerivative_self_nonneg _ _ z)).trans (hdec r hr₁' h hα hαχ hne z))
  refine (norm_sub_unitSectionConnection_apply_le hL θ (hα.mdifferentiableAt (by simp)) hδ hδα hB σ
    v).trans_eq ?_
  ring

end TauCeti.SeibergWitten
