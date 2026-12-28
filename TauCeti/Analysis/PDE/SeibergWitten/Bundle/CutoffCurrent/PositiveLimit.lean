/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent.CurvatureComparison
public import TauCeti.Geometry.Manifold.Current.Positive.ConeDefect
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffArea

/-!
# Positive weak limits of cutoff currents on a closed four-manifold

Let `(V, J)` be a Hermitian line over a closed oriented Riemannian four-manifold `M` with an almost
complex structure `j`, let `∇ₙ` be unitary connections on it with curvature `i F_∇ₙ = -fₙ`, and let
`αₙ` be smooth sections. Taubes's cutoff current is the closed two-form `Θₙ = d(χ(s) τ) - fₙ`, with
`s = |αₙ|²`, `τ = ⟪J αₙ, ∇ₙ αₙ⟫ / s` the phase form and `χ` a cutoff vanishing near `0`
(`CovariantDerivative.cutoffCurrent`). This file passes to weak limits of the currents
`ζ ↦ (2 π)⁻¹ ∫ Θₙ ∧ ζ`.

**The pointwise estimate.** Since `Θ = (1 - χ(s)) i F_∇ + 2 χ'(s) ⟪J ∇α, ∇α⟫`, and the last term is
a positive `(1,1)`-form when `∂bar_∇ α = 0`,

`dist(Θ, positiveCone) ≤ (1 - χ(s)) dist(i F_∇, positiveCone) + 4 χ'(s) |∂bar_∇ α| |∇α|`

(`CovariantDerivative.IsHermitianLine.infDist_positiveCone_cutoffCurrent_le`). The version for a
trivial line over a vector space is `TauCeti.SeibergWitten.infDist_positiveCone_cutoffCurrent_le`.

**Closed positive limits.** Let a closed two-form `σ` tame `j`. The pairing `∫ Θₙ ∧ σ` is the
topological number `-∫ f' ∧ σ`, for the curvature form `f'` of any unitary connection on `V`. So if
the right side of the pointwise estimate tends to zero in `L¹`, the currents have bounded mass and a
weak cluster point which is closed, positive and has that pairing with `σ`
(`CovariantDerivative.exists_mapClusterPt_formCurrent_cutoffCurrent_isPositive`).

**Curvature currents.** If `∫ |1 - |αₙ|²|` and `∫ |∂bar αₙ|` tend to zero, then the currents of `Θₙ`
and of `i F_∇ₙ` have the same weak cluster points
(`CovariantDerivative.IsHermitianLine.mapClusterPt_formCurrent_cutoffCurrent_iff`).

## Main results

* `CovariantDerivative.IsHermitianLine.infDist_positiveCone_cutoffCurrent_le`: the distance of the
  cutoff current to the cone of positive `(1,1)`-forms.
* `CovariantDerivative.IsHermitianLine.mapClusterPt_formCurrent_cutoffCurrent_iff`: the cutoff and
  curvature currents have the same weak limits.
* `CovariantDerivative.exists_mapClusterPt_formCurrent_cutoffCurrent_isPositive`: existence of a
  closed positive weak limit of the normalized cutoff currents.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti exteriorPower
open scoped Real ComplexConjugate ContDiff ENNReal NNReal Manifold RealInnerProductSpace Topology

namespace CovariantDerivative

/-! ### The pointwise cone estimate -/

/-- A two-dimensional inner product space with a skew-adjoint complex structure `J` is isometric
to `ℂ`, with `J` read as multiplication by `i`. -/
private theorem exists_clm_complex {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (hW : finrank ℝ W = 2) {J : W →L[ℝ] W} (hJ : ∀ a b, ⟪J a, b⟫ = -⟪a, J b⟫)
    (hJJ : ∀ a, J (J a) = -a) :
    ∃ L : W →L[ℝ] ℂ, (∀ a, ‖L a‖ = ‖a‖) ∧ (∀ a, L (J a) = Complex.I * L a) ∧
      ∀ a b, (conj (L a) * L b).im = ⟪J a, b⟫ := by
  have : Nontrivial W := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq W zero_le_one
  have hon := orthonormal_self_apply_of_skew_of_sq_neg_id hJ hJJ he
  let L : W →L[ℝ] ℂ := Complex.ofRealCLM ∘L innerSL ℝ e +
    Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (J e))
  have hL (a : W) : L a = ⟪e, a⟫ + Complex.I * ⟪J e, a⟫ := by simp [L]
  have hJe (a : W) : ⟪J e, J a⟫ = ⟪e, a⟫ := by rw [hJ, hJJ, inner_neg_right, neg_neg]
  refine ⟨L, fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩
  · have h := hon.inner_sq_add_inner_sq_eq_norm_sq hW a
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← h, hL, Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  · rw [hL, hL, hJe, ← neg_neg ⟪e, J a⟫, ← hJ]
    push_cast
    linear_combination (-(⟪J e, a⟫ : ℂ)) * Complex.I_mul_I
  · have h := hon.eq_inner_smul_add_inner_smul hW (J a)
    rw [h, hJe, ← neg_neg ⟪e, J a⟫, ← hJ, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hL, hL]
    simp
    ring

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x} {j : SmoothAlmostComplexStructure I M}

/-- **The distance of the cutoff current to the positive cone.** Let `α` be a smooth section of a
Hermitian line `(V, J, ∇)` with curvature `i F_∇ = -f` over a Riemannian manifold with an almost
complex structure `j` that is orthogonal at `x`, and `χ` a cutoff vanishing near `0` with
`χ(s) ≤ 1` and `χ'(s) ≥ 0` at `s = |α(x)|²`. Then, at `x`, the cutoff current `Θ` satisfies

`dist(Θ, positiveCone) ≤ (1 - χ(s)) dist(-f, positiveCone) + 4 χ'(s) |∂bar_∇ α| |∇α|`.

Two-forms are identified with two-vectors through the metric
(`TauCeti.alternatingFormEquiv`). -/
theorem IsHermitianLine.infDist_positiveCone_cutoffCurrent_le (hL : cov.IsHermitianLine J)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {x : M}
    (hj : ∀ v w : TangentSpace I x, ⟪j x v, j x w⟫ = ⟪v, w⟫)
    (hχ : DifferentiableAt ℝ χ (‖α x‖ ^ 2)) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : χ (‖α x‖ ^ 2) ≤ 1)
    (hχ' : 0 ≤ deriv χ (‖α x‖ ^ 2)) :
    infDist ((alternatingFormEquiv (TangentSpace I x) 2).symm (cov.cutoffCurrent J χ α x))
        ((j.almostComplexStructureAt x).positiveCone : Set (⋀[ℝ]^2 (TangentSpace I x))) ≤
      (1 - χ (‖α x‖ ^ 2)) *
          infDist ((alternatingFormEquiv (TangentSpace I x) 2).symm (-cov.lineCurvatureForm J x))
            ((j.almostComplexStructureAt x).positiveCone : Set (⋀[ℝ]^2 (TangentSpace I x))) +
        4 * deriv χ (‖α x‖ ^ 2) * (‖cov.covariantDBar J j α x‖ * ‖cov α x‖) := by
  obtain ⟨L, hLn, hLJ, hLi⟩ := exists_clm_complex (hL.finrank_fiber x) (hL.inner_apply_left x)
    (hL.apply_apply x)
  set P : TangentSpace I x →L[ℝ] ℂ := L ∘L cov α x
  set Q : TangentSpace I x →L[ℝ] ℂ := L ∘L cov.covariantDBar J j α x
  have hPQ : P - Q = L ∘L (cov α x - cov.covariantDBar J j α x) := (L.comp_sub _ _).symm
  have hjn (v : TangentSpace I x) : ‖j x v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, hj,
      real_inner_self_eq_norm_sq]
  have hnorm (S : TangentSpace I x →L[ℝ] V x) : ‖L ∘L S‖ ≤ ‖S‖ :=
    (L ∘L S).opNorm_le_bound S.opNorm_nonneg fun v ↦ (hLn _).trans_le (S.le_opNorm v)
  have hlin : IsComplexLinear (j.almostComplexStructureAt x).toLinearMap
      (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((P - Q : TangentSpace I x →L[ℝ] ℂ) : TangentSpace I x →ₗ[ℝ] ℂ) := by
    rw [hPQ, j.almostComplexStructureAt_toLinearMap]
    exact IsComplexLinear.comp (G := L.toLinearMap) (isComplexLinear_of_apply hLJ)
      (cov.isComplexLinear_covariantDerivative_sub_covariantDBar J j α (hL.apply_apply x))
  have hs := sub_nonneg.2 hχ₁
  have hbase := AlmostComplexStructure.infDist_positiveCone_le_of_inner_ιMulti_eq
    (J := j.almostComplexStructureAt x)
    (fun v w ↦ by simpa only [j.almostComplexStructureAt_apply] using hj v w)
    hs (mul_nonneg zero_le_two hχ') hlin
    (Θ := (alternatingFormEquiv (TangentSpace I x) 2).symm (cov.cutoffCurrent J χ α x))
    (F := (alternatingFormEquiv (TangentSpace I x) 2).symm (-cov.lineCurvatureForm J x))
    fun u w ↦ by
      rw [inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti,
        hL.cutoffCurrent_apply_pair hα hχ hχ₀, neg_apply]
      simp only [P, ContinuousLinearMap.comp_apply]
      rw [hLi]
      ring
  refine hbase.trans (add_le_add le_rfl ?_)
  have hPQn : ‖P - Q‖ ≤ ‖cov α x‖ := hPQ ▸ (hnorm _).trans
    (cov.norm_covariantDerivative_sub_covariantDBar_le J j α hjn (hL.norm_apply x))
  calc 2 * deriv χ (‖α x‖ ^ 2) * (‖Q‖ * (‖P‖ + ‖P - Q‖))
      ≤ 2 * deriv χ (‖α x‖ ^ 2) *
          (‖cov.covariantDBar J j α x‖ * (‖cov α x‖ + ‖cov α x‖)) := by
        gcongr
        exacts [hnorm _, hnorm _]
    _ = _ := by ring

end Pointwise

/-! ### Weak limits -/

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {J : Π x : M, V x →L[ℝ] V x} {j : SmoothAlmostComplexStructure I M}

/-- **The cutoff and curvature currents have the same weak limits.** On a closed oriented
Riemannian four-manifold with an almost complex structure `j`, let `∇ₙ` be unitary connections on a
Hermitian line with curvature forms `fₙ`, `αₙ` smooth sections and `χ` a smooth cutoff with
`|χ| ≤ 1` vanishing on `[0, c)`. If `∫ |1 - |αₙ|²|` and `∫ Dₙ` tend to zero, for continuous bounds
`Dₙ` of `|∂bar αₙ|`, then the currents of the cutoff currents `Θₙ` and those of `i F_∇ₙ = -fₙ`
have the same weak cluster points. -/
theorem IsHermitianLine.mapClusterPt_formCurrent_cutoffCurrent_iff {ι : Type*} {l : Filter ι}
    {cov : ι → CovariantDerivative I F V} [∀ n, ContMDiffCovariantDerivative (cov n) ∞]
    (hL : ∀ n, (cov n).IsHermitianLine J) {α : ι → Π x : M, V x} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : 0 < c)
    (hχc : ∀ t, 0 ≤ t → t < c → χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (o : Manifold.Orientation I M (Fin (2 + 2))) {D : ι → M → ℝ} (hD : ∀ n, Continuous (D n))
    (hDα : ∀ n x, ‖(cov n).covariantDBar J j (α n) x‖ ≤ D n x)
    (hα₁ : Tendsto (fun n ↦ integralTopForm o
      (fun x ↦ |1 - ‖α n x‖ ^ 2| • riemannianVolumeForm o x)) l (𝓝 0))
    (hD₀ : Tendsto (fun n ↦ integralTopForm o (fun x ↦ D n x • riemannianVolumeForm o x)) l (𝓝 0))
    {S : TestForm I M 2 → ℝ} :
    MapClusterPt S l (fun n ↦ ⇑(o.formCurrent ((cov n).cutoffCurrent J χ (α n)))) ↔
      MapClusterPt S l (fun n ↦ ⇑(o.formCurrent (-(cov n).lineCurvatureForm J))) := by
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  -- Along an ultrafilter, both families converge on each test form to the same limit, or neither.
  simp only [mapClusterPt_iff_ultrafilter, tendsto_pi_nhds]
  refine exists_congr fun U ↦ and_congr_right fun hU ↦ forall_congr' fun ζ ↦ ?_
  let ζ' : SmoothForm I M ℝ 2 := ⟨_, (TestForm.isSmoothForm_formEquiv ζ).mem_smoothBundleForms⟩
  have h := IsHermitianLine.tendsto_integralTopForm_cutoffCurrent_wedge_iff j hL hα hχ hχ₀ hc hχc
    hχ₁ o ζ' hD hDα (hα₁.mono_left hU) (hD₀.mono_left hU) (a := S ζ)
  have h₁ (n : ι) : o.formCurrent ((cov n).cutoffCurrent J χ (α n)) ζ =
      integralTopForm o (((cov n).cutoffCurrent J χ (α n)).wedge ζ'.val) :=
    Manifold.Orientation.formCurrent_apply o ((isSmoothForm_def ∞ _).1
      ((hL n).isSmoothForm_cutoffCurrent (hα n) hχ hχ₀)).continuous ζ
  have h₂ (n : ι) : o.formCurrent (-(cov n).lineCurvatureForm J) ζ =
      -integralTopForm o (((cov n).lineCurvatureForm J).wedge ζ'.val) := by
    rw [Manifold.Orientation.formCurrent_neg]
    exact congrArg Neg.neg (Manifold.Orientation.formCurrent_apply o ((isSmoothForm_def ∞ _).1
      (hL n).isSmoothForm_lineCurvatureForm).continuous ζ)
  simpa only [h₁, h₂] using h

variable [MeasurableSpace M] [BorelSpace M] {σ : SmoothTwoForm I M}

/-- **Closed positive weak limits of cutoff currents.** On a closed oriented Riemannian
four-manifold let `j` be an almost complex structure with positively oriented unitary frames,
tamed by a closed two-form `σ`. There is a constant `C`, independent of the line, with the
following property. Let `∇ₙ` be unitary connections on a Hermitian line `V` with curvature forms
`fₙ`, indexed along a nontrivial filter, `αₙ` smooth sections, and `χ` a smooth nondecreasing
cutoff with `χ ≤ 1` vanishing near `0`. If the integrals of

`(1 - χ(|αₙ|²)) dist(-fₙ, positiveCone) + 4 χ'(|αₙ|²) |∂bar αₙ| |∇ₙ αₙ|`

tend to zero, then the normalized cutoff currents `Θₙ / (2 π)` have a weak cluster point `T` which
is a closed current, positive for `j`, whose pairing with `σ` is the topological number
`a = -(2 π)⁻¹ ∫ f' ∧ σ`, for the curvature form `f'` of any unitary connection on `V`, and whose
mass is at most `C a`. -/
theorem exists_mapClusterPt_formCurrent_cutoffCurrent_isPositive (hσ : σ.Tames j)
    (hdσ : σ.IsClosed) (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hj : ∀ x, ∃ e : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x),
      j x (e 0) = e 1 ∧ j x (e 2) = e 3 ∧ e.toBasis.orientation = o.orientationAt x) :
    ∃ C : ℝ≥0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {cov : ι → CovariantDerivative I F V}
      [∀ n, ContMDiffCovariantDerivative (cov n) ∞] {cov' : CovariantDerivative I F V}
      [ContMDiffCovariantDerivative cov' ∞] {α : ι → Π x : M, V x} {χ : ℝ → ℝ},
      (∀ n, (cov n).IsHermitianLine J) → cov'.IsHermitianLine J → (∀ n, CMDiff ∞ (T% (α n))) →
      ContDiff ℝ ∞ χ → χ =ᶠ[𝓝 0] 0 → Monotone χ → (∀ s, χ s ≤ 1) →
      Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal ((1 - χ (‖α n x‖ ^ 2)) *
          infDist ((alternatingFormEquiv (TangentSpace I x) 2).symm
            (-(cov n).lineCurvatureForm J x))
            ((j.almostComplexStructureAt x).positiveCone : Set (⋀[ℝ]^2 (TangentSpace I x))) +
        4 * deriv χ (‖α n x‖ ^ 2) * (‖(cov n).covariantDBar J j (α n) x‖ * ‖cov n (α n) x‖))
          ∂riemannianVolume I M) l (𝓝 0) →
      ∃ T : Current I M 2,
        MapClusterPt (⇑T) l
          (fun n ↦ ⇑((2 * π)⁻¹ • o.formCurrent ((cov n).cutoffCurrent J χ (α n)))) ∧
        Current.boundaryCLM T = 0 ∧ Current.IsPositive j T ∧
        T (TestForm.ofSmoothForm σ (isClosed_tsupport _).isCompact) =
          -((2 * π)⁻¹ * integralTopForm o ((cov'.lineCurvatureForm J).wedge σ.val)) ∧
        Current.mass T ≤ C * ENNReal.ofReal
          (-((2 * π)⁻¹ * integralTopForm o ((cov'.lineCurvatureForm J).wedge σ.val))) := by
  obtain ⟨C, hC⟩ := hσ.exists_mass_le
  obtain ⟨_, hlim⟩ := hσ.exists_mapClusterPt_formCurrent_isPositive o
  refine ⟨C, fun {ι l} _ {cov} _ {cov'} _ {α χ} hL hL' hα hχ hχ₀ hχm hχ₁ hdef ↦ ?_⟩
  set σ' := TestForm.ofSmoothForm σ (isClosed_tsupport _).isCompact
  have hsm (n : ι) := (hL n).isSmoothForm_cutoffCurrent (hα n) hχ hχ₀
  have hσc : σ ∈ compactlySupportedClosedForms I M 2 :=
    (mem_compactlySupportedClosedForms I).2 ⟨by simp,
      (mem_closedForms I σ).2 ((SmoothForm.isClosed_def σ).1 hdσ)⟩
  -- The pairing with `σ` is topological.
  have hpair (n : ι) : o.formCurrent ((cov n).cutoffCurrent J χ (α n)) σ' =
      -integralTopForm o ((cov'.lineCurvatureForm J).wedge σ.val) := by
    rw [Manifold.Orientation.formCurrent_apply o
      ((isSmoothForm_def ∞ _).1 (hsm n)).continuous, TestForm.coe_formEquiv_ofSmoothForm]
    exact (hL n).integralTopForm_cutoffCurrent_wedge_eq_neg hL' (hα n) hχ hχ₀ o hσc
  -- The cone defects tend to zero, by the pointwise estimate.
  have hD : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal
      (RoughForm.coneDefect j o ((cov n).cutoffCurrent J χ (α n)) x) ∂riemannianVolume I M)
      l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdef
      (fun _ ↦ zero_le) fun n ↦ lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨e, h₀, h₂, he⟩ := hj x
    rw [RoughForm.coneDefect_eq_infDist_positiveCone h₀ h₂ he]
    refine (hL n).infDist_positiveCone_cutoffCurrent_le (hα n) (fun v w ↦ ?_)
      (hχ.differentiable (by simp) _) hχ₀ (hχ₁ _) hχm.deriv_nonneg
    rw [← j.almostComplexStructureAt_apply] at h₀ h₂
    simpa only [j.almostComplexStructureAt_apply] using
      AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂ v w
  obtain ⟨T, hT, hdT, hpos, -⟩ := hlim (Eventually.of_forall fun n ↦ (hsm n).of_le (by simp))
    (Eventually.of_forall fun n ↦ (hL n).mextDeriv_cutoffCurrent (hα n) hχ hχ₀)
    (Eventually.of_forall fun n ↦ (hpair n).le) hD
  have hTσ : T σ' = -integralTopForm o ((cov'.lineCurvatureForm J).wedge σ.val) :=
    (isClosed_eq (continuous_apply σ') continuous_const).mem_of_mapClusterPt hT
      (Eventually.of_forall hpair)
  -- Normalize by `(2 π)⁻¹`.
  have hpos' : Current.IsPositive j ((2 * π)⁻¹ • T) := hpos.smul (by positivity)
  have hval : ((2 * π)⁻¹ • T) σ' =
      -((2 * π)⁻¹ * integralTopForm o ((cov'.lineCurvatureForm J).wedge σ.val)) := by
    rw [smul_apply, hTσ, smul_eq_mul, mul_neg]
  refine ⟨(2 * π)⁻¹ • T, ?_, by rw [map_smul, hdT, smul_zero], hpos', hval, ?_⟩
  · exact hT.continuousAt_comp (f := fun t : TestForm I M 2 → ℝ ↦ (2 * π)⁻¹ • t)
      (continuous_const_smul _).continuousAt
  · rw [← hval]
    exact hC _ hpos'

end Limit

end CovariantDerivative
