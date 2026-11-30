/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Meyers.Cylinder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.DirichletProblem.Duality
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# The lower range of Meyers' theorem degenerates with the ellipticity ratio

Meyers' theorem has two ranges. Above `2`, weak solutions of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with
measurable, uniformly elliptic coefficients have gradients in `L^{2+ε}`
(`TauCeti.PDE.exists_memLp_gradient_ball_divergence`). Below `2`, on a bounded domain such as a
Lipschitz domain, the Dirichlet problem is well posed in `W^{1,p}_0` with
`‖∇u‖_{Lᵖ} ≤ C ‖F‖_{Lᵖ}` for `2 - ε < p < 2`
(`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence`). The upper range degenerates as
the ellipticity ratio `Λ / λ` tends to infinity
(`TauCeti.PDE.mul_sqrt_sub_one_lt_two_of_forall_memLp_gradient_ball`). This file shows that the
lower range degenerates too, in every dimension: if the `Lᵖ` estimate holds on a bounded open set
`Ω ⊆ ℝ^{n+2}` containing the origin for every coefficient field with constants `λ, Λ`, then

`2 < p (1 + √(λ / Λ))`,

so `p > 2 / (1 + √(λ / Λ))`, a bound tending to `2` as `Λ / λ → ∞`. In terms of the gain, an
estimate at the exponent `2 - ε` for every field with ratio at most `K` forces
`ε (√K + 1) < 2`.

## Main declarations

* `TauCeti.PDE.two_lt_toReal_mul_one_add_sqrt_of_forall_eLpNorm_gradient_le`: the bound
  `2 < p (1 + √(λ / Λ))`.
* `TauCeti.PDE.mul_sqrt_add_one_lt_two_of_forall_eLpNorm_gradient_le`: the gain `ε` of an
  estimate at `2 - ε` for the ratio bound `K` satisfies `ε (√K + 1) < 2`.
* `TauCeti.PDE.tendsto_atTop_nhds_zero_of_forall_eLpNorm_gradient_le`: such gains tend to `0` as
  `K → ∞`.

## The argument

By duality, an estimate below `2` for `aᵀ` is an estimate above `2` for `a`, at the conjugate
exponent `q` (`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`).

The witness is the cylindrical Meyers solution `u` (`TauCeti.PDE.cylindricalMeyersSolution`), a
solution for the field `Λ a₀` with `a₀ = TauCeti.PDE.cylindricalMeyersCoefficient (√(λ / Λ))`,
singular along the subspace `x₀ = x₁ = 0`, whose gradient is `q`-integrable near the origin only for
`q (1 - √(λ / Λ)) < 2`. Its product with a cutoff `η` solves the equation with data
`f = -⟪∇η, a ∇u⟫` and `G = u aᵀ ∇η`. The cutoff is chosen so that `f` is bounded: it is a product
of a cutoff in `x₀² + x₁²` and a cutoff in `‖x‖² - x₀² - x₁²`, so near the singular subspace its
gradient is orthogonal to the plane of the first two coordinates, which contains `∇u` and `a ∇u`.
Duality then puts `∇(η u)` in `L^q(Ω)`, and `η = 1` near the origin. The bound
`q (1 - √(λ / Λ)) < 2` is `2 < p (1 + √(λ / Λ))`.

## References

* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 189–206, Theorem 1 and §5.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology InnerProductSpace Gradient Matrix

namespace TauCeti

namespace PDE

section Cutoff

variable {n : ℕ}

/-- A smooth cutoff adapted to the subspace `x₀ = x₁ = 0`: the product of a cutoff in
`x₀² + x₁²` and a cutoff in the squared length `‖x‖² - x₀² - x₁²` of the other coordinates. It
equals `1` where both are at most `ρ`, vanishes where either is at least `2ρ`, and near the
subspace it does not depend on `(x₀, x₁)`. -/
private def cylCutoff (ρ : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  Real.smoothTransition (2 - (x 0 ^ 2 + x 1 ^ 2) / ρ) *
    Real.smoothTransition (2 - (‖x‖ ^ 2 - x 0 ^ 2 - x 1 ^ 2) / ρ)

private theorem contDiff_cylCutoff (ρ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (cylCutoff (n := n) ρ) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) fun x : EuclideanSpace ℝ (Fin (n + 2)) => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : EuclideanSpace ℝ (Fin (n + 2)) => x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (n + 2))).contDiff
  unfold cylCutoff
  exact (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((h0.pow 2).add (h1.pow 2)).div_const ρ))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (((contDiff_norm_sq ℝ).sub (h0.pow 2)).sub (h1.pow 2) |>.div_const ρ)))

private theorem smoothTransition_two_sub_div_eq_one {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ≤ ρ) :
    Real.smoothTransition (2 - s / ρ) = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_sub_comm, div_le_iff₀ hρ]; linarith)

/-- The cutoff equals `1` near the origin. -/
private theorem cylCutoff_eq_one {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin (n + 2))}
    (h1 : x 0 ^ 2 + x 1 ^ 2 ≤ ρ) (h2 : ‖x‖ ^ 2 - x 0 ^ 2 - x 1 ^ 2 ≤ ρ) : cylCutoff ρ x = 1 := by
  rw [cylCutoff, smoothTransition_two_sub_div_eq_one hρ h1,
    smoothTransition_two_sub_div_eq_one hρ h2, mul_one]

/-- The cutoff vanishes outside the closed ball of radius `2 √ρ`. -/
private theorem cylCutoff_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∉ closedBall 0 (2 * √ρ)) : cylCutoff ρ x = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hx
  have hx2 : 4 * ρ < ‖x‖ ^ 2 := by
    have h := pow_lt_pow_left₀ hx (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hρ.le] at h
    linarith
  unfold cylCutoff
  by_cases h : 2 * ρ ≤ x 0 ^ 2 + x 1 ^ 2
  · rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hρ]; linarith),
      zero_mul]
  · exact mul_eq_zero_of_right _
      (Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hρ]; linarith))

private theorem tsupport_cylCutoff_subset {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (cylCutoff (n := n) ρ) ⊆ closedBall 0 (2 * √ρ) :=
  closure_minimal (fun _ hx => by_contra fun h => hx (cylCutoff_eq_zero hρ h)) isClosed_closedBall

private theorem hasCompactSupport_cylCutoff {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (cylCutoff (n := n) ρ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (2 * √ρ)) fun _ hx => cylCutoff_eq_zero hρ hx

/-- Near the subspace `x₀ = x₁ = 0` the cutoff does not depend on `x₀` and `x₁`: the first two
coordinates of its gradient vanish. -/
private theorem gradient_cylCutoff_apply_eq_zero {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : x 0 ^ 2 + x 1 ^ 2 < ρ) {i : Fin (n + 2)}
    (hi : i = 0 ∨ i = 1) : ∇ (cylCutoff ρ) x i = 0 := by
  set T : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun y => ‖y‖ ^ 2 - y 0 ^ 2 - y 1 ^ 2
  set π₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 2))) := EuclideanSpace.proj 0
  set π₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 2))) := EuclideanSpace.proj 1
  -- Near `x` the first factor of the cutoff is `1`.
  have hev : cylCutoff ρ =ᶠ[𝓝 x] fun y => Real.smoothTransition (2 - ρ⁻¹ * T y) := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (n + 2)) | y 0 ^ 2 + y 1 ^ 2 < ρ} :=
      isOpen_lt ((π₀.continuous.pow 2).add (π₁.continuous.pow 2)) continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [cylCutoff, smoothTransition_two_sub_div_eq_one hρ hy.le, one_mul, div_eq_inv_mul]
  have hT : HasFDerivAt T (2 • innerSL ℝ x - (2 * x 0) • π₀ - (2 * x 1) • π₁) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub (π₀.hasFDerivAt.pow 2)).sub
      (π₁.hasFDerivAt.pow 2) using 1
    · funext y
      simp [T, π₀, π₁]
    · simp [nsmul_eq_mul, π₀, π₁]
  have hd : DifferentiableAt ℝ Real.smoothTransition (2 - ρ⁻¹ * T x) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _
  have hg := hd.hasDerivAt.comp_hasFDerivAt x ((hT.const_mul ρ⁻¹).const_sub 2)
  rw [Function.comp_def] at hg
  rw [gradient_apply_eq_fderiv_apply_single, hev.fderiv_eq, hg.fderiv]
  rcases hi with rfl | rfl <;>
    simp [EuclideanSpace.inner_single_right, π₀, π₁]

/-- **The cutoff does not see the singularity of Meyers' solution.** Off the subspace
`x₀ = x₁ = 0`, the flux `⟪∇η, a ∇u⟫` of the cylindrical Meyers solution `u` across the cutoff `η`
is bounded: where `x₀² + x₁² < ρ` it vanishes, since there `∇η` is orthogonal to the plane of the
first two coordinates, which contains `∇u` and `a ∇u`; elsewhere `‖∇u‖` is bounded by a multiple of
`ρ ^ ((μ - 1) / 2)`. -/
private theorem abs_matrixBilinearForm_gradient_cylCutoff_le {μ ρ Lam N : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hρ : 0 < ρ) (hLam : 0 ≤ Lam)
    (hN : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), ‖∇ (cylCutoff ρ) x‖ ≤ N)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    |matrixBilinearForm ((Lam • cylindricalMeyersCoefficient μ) x) (∇ (cylCutoff ρ) x)
      (∇ (cylindricalMeyersSolution μ) x)| ≤ Lam * (N * ((1 + |μ - 1|) * √ρ ^ (μ - 1))) := by
  rw [Pi.smul_apply, matrixBilinearForm_smul_apply, abs_mul, abs_of_nonneg hLam]
  refine mul_le_mul_of_nonneg_left ?_ hLam
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN x)
  rcases lt_or_ge (x 0 ^ 2 + x 1 ^ 2) ρ with hlt | hge
  · -- Near the subspace the first two coordinates of `∇η` vanish.
    have h0 := gradient_cylCutoff_apply_eq_zero hρ hlt (i := 0) (Or.inl rfl)
    have h1 := gradient_cylCutoff_apply_eq_zero hρ hlt (i := 1) (Or.inr rfl)
    rw [matrixBilinearForm_apply, dotProduct_cylindricalMeyersCoefficient_mulVec,
      gradient_cylindricalMeyersSolution hx]
    simp only [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right, h0, h1]
    simp only [conj_trivial, mul_zero, zero_mul, add_zero, abs_zero]
    positivity
  · -- Away from the subspace, the crude bound.
    have hnorm : √ρ ≤ ‖!₂[x 0, x 1]‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simpa [Real.norm_eq_abs, sq_abs] using Real.sqrt_le_sqrt hge
    have hB : ‖matrixBilinearForm (cylindricalMeyersCoefficient μ x)‖ ≤ 1 :=
      (uniformlyEllipticOn_cylindricalMeyersCoefficient hμ0 hμ1 univ).opNorm_matrixBilinearForm_le
        (mem_univ x)
    calc _ ≤ ‖matrixBilinearForm (cylindricalMeyersCoefficient μ x)‖ * ‖∇ (cylCutoff ρ) x‖ *
          ‖∇ (cylindricalMeyersSolution μ) x‖ := by
          rw [← Real.norm_eq_abs]
          exact (matrixBilinearForm (cylindricalMeyersCoefficient μ x)).le_opNorm₂
            (∇ (cylCutoff ρ) x) (∇ (cylindricalMeyersSolution μ) x)
      _ ≤ 1 * N * ((1 + |μ - 1|) * ‖!₂[x 0, x 1]‖ ^ (μ - 1)) := by
          gcongr
          · exact hN x
          · exact norm_gradient_cylindricalMeyersSolution_le hx
      _ ≤ _ := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hN0
          exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 hρ) hnorm (by linarith)

/-- The region near the origin where the cutoff equals `1` is open. -/
private theorem isOpen_cylCutoff_core (ρ : ℝ) : IsOpen {y : EuclideanSpace ℝ (Fin (n + 2)) |
    y 0 ^ 2 + y 1 ^ 2 < ρ ∧ ‖y‖ ^ 2 - y 0 ^ 2 - y 1 ^ 2 < ρ} := by
  set π₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 2))) := EuclideanSpace.proj 0
  set π₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 2))) := EuclideanSpace.proj 1
  exact (isOpen_lt ((π₀.continuous.pow 2).add (π₁.continuous.pow 2)) continuous_const).inter
    (isOpen_lt (((continuous_norm.pow 2).sub (π₀.continuous.pow 2)).sub (π₁.continuous.pow 2))
      continuous_const)

/-- Near the origin the cutoff is `1` and its gradient vanishes. -/
private theorem cylCutoff_eq_one_and_gradient_eq_zero {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin (n + 2)) |
      y 0 ^ 2 + y 1 ^ 2 < ρ ∧ ‖y‖ ^ 2 - y 0 ^ 2 - y 1 ^ 2 < ρ}) :
    cylCutoff ρ x = 1 ∧ ∇ (cylCutoff ρ) x = 0 := by
  have hev : cylCutoff ρ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_cylCutoff_core ρ).mem_nhds hx] with y hy
    exact cylCutoff_eq_one hρ hy.1.le hy.2.le
  refine ⟨hev.eq_of_nhds, ?_⟩
  rw [gradient_eq_zero_iff, hev.fderiv_eq]
  exact fderiv_const_apply _

end Cutoff

section Localization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- **A cutoff of a weak solution.** If `w ∈ H¹(Ω)` solves `-∂ᵢ(aⁱʲ ∂ⱼw) = 0` weakly and `η` is
smooth with `η` and `∇η` bounded on `Ω`, then `η w` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(η w)) = -⟪∇η, a ∇w⟫ - ∂ⱼ(w aⁱʲ ∂ᵢη)` against `H¹₀(Ω)`. -/
private theorem energyFormH1_contDiffSMul_eq_setIntegral {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {w : W1p mu Omega 2}
    (hw : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w (v : W1p mu Omega 2) = 0)
    {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) {N : ℝ} (hN : 0 ≤ N)
    (hηN : ∀ x ∈ Omega, |η x| ≤ N) (hgradN : ∀ x ∈ Omega, ‖∇ η x‖ ≤ N)
    (φ : W1p0 mu Omega 2) :
    energyFormH1 a 0 0 (W1p.contDiffSMul η hη hN hηN hgradN w) (φ : W1p mu Omega 2) =
      ∫ x in Omega, (-matrixBilinearForm (a x) (∇ η x) (W1p.gradient w x) *
          W1p.value (φ : W1p mu Omega 2) x +
        W1p.value w x *
          matrixBilinearForm (a x) (W1p.gradient (φ : W1p mu Omega 2) x) (∇ η x)) ∂mu := by
  -- Test the equation of `w` with `η φ ∈ H¹₀(Ω)` and subtract.
  have hψ := W1p.contDiffSMul_mem_w1p0Submodule hη hN hηN hgradN φ.property
  have h0 := hw ⟨_, hψ⟩
  rw [energyFormH1_zero_zero_eq_setIntegral] at h0 ⊢
  rw [← sub_zero (∫ x in Omega, _ ∂mu), ← h0, ← integral_sub
    (h.integrable_matrixBilinearForm_gradient ha _ _)
    (h.integrable_matrixBilinearForm_gradient ha _ _)]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_contDiffSMul_ae hη hN hηN hgradN w,
    W1p.gradient_contDiffSMul_ae hη hN hηN hgradN (φ : W1p mu Omega 2)] with x h1 h2
  rw [h1, h2]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- The data of the equation of a cutoff of a weak solution are measurable. -/
private theorem aestronglyMeasurable_cutoffData {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (w : W1p mu Omega 2) {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    AEStronglyMeasurable (fun x => matrixBilinearForm (a x) (∇ η x) (W1p.gradient w x))
        (mu.restrict Omega) ∧
      AEStronglyMeasurable (fun x => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
        (W1p.value w x • matrixBilinearForm (a x)ᵀ (∇ η x))) (mu.restrict Omega) := by
  have hgradη := (hη.continuous_gradient (by simp)).aestronglyMeasurable (μ := mu.restrict Omega)
  have hcomp : Continuous fun q : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) ×
      EuclideanSpace ℝ ι => q.1 q.2 := by fun_prop
  have hflux : AEStronglyMeasurable (fun x => matrixBilinearForm (a x)ᵀ (∇ η x))
      (mu.restrict Omega) :=
    hcomp.comp_aestronglyMeasurable ((continuous_matrixBilinearForm.comp_aestronglyMeasurable
      (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha)).prodMk hgradη)
  exact ⟨aestronglyMeasurable_matrixBilinearForm_apply
      (continuous_matrixBilinearForm.comp_aestronglyMeasurable ha) hgradη
      (Lp.aestronglyMeasurable _),
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (W1p.value w)).smul hflux)⟩

/-- **A cutoff of a weak solution, with bounded data.** In the setting of
`energyFormH1_contDiffSMul_eq_setIntegral`, on a set of finite measure, if the flux
`⟪∇η, a ∇w⟫` and the field `w aᵀ ∇η` are essentially bounded, then `η w` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(η w)) = f - div G` against `H¹₀(Ω)` with `f = -⟪∇η, a ∇w⟫` and `G = w aᵀ ∇η`. -/
private theorem energyFormH1_contDiffSMul_eq_add {Omega : Opens (EuclideanSpace ℝ ι)}
    (hfin : mu Omega ≠ ∞) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {w : W1p mu Omega 2}
    (hw : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w (v : W1p mu Omega 2) = 0)
    {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) {N : ℝ} (hN : 0 ≤ N)
    (hηN : ∀ x ∈ Omega, |η x| ≤ N) (hgradN : ∀ x ∈ Omega, ‖∇ η x‖ ≤ N) {c : ℝ}
    (hfb : ∀ᵐ x ∂mu.restrict Omega,
      ‖-matrixBilinearForm (a x) (∇ η x) (W1p.gradient w x)‖ ≤ c)
    (hGb : ∀ᵐ x ∂mu.restrict Omega, ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
      (W1p.value w x • matrixBilinearForm (a x)ᵀ (∇ η x))‖ ≤ c)
    (φ : W1p0 mu Omega 2) :
    energyFormH1 a 0 0 (W1p.contDiffSMul η hη hN hηN hgradN w) (φ : W1p mu Omega 2) =
      ∫ x in Omega, -matrixBilinearForm (a x) (∇ η x) (W1p.gradient w x) *
          W1p.value (φ : W1p mu Omega 2) x ∂mu +
        ∫ x in Omega, ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
          (W1p.value w x • matrixBilinearForm (a x)ᵀ (∇ η x)),
            W1p.gradient (φ : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  obtain ⟨hfm, hGm⟩ := aestronglyMeasurable_cutoffData ha w hη
  have hfm' : AEStronglyMeasurable (fun x => -matrixBilinearForm (a x) (∇ η x)
      (W1p.gradient w x)) (mu.restrict Omega) := hfm.neg
  rw [energyFormH1_contDiffSMul_eq_setIntegral h ha hw hη hN hηN hgradN φ, ← integral_add
    (((Lp.memLp (W1p.value (φ : W1p mu Omega 2))).integrable one_le_two).bdd_mul hfm' hfb)
    ((((Lp.memLp (W1p.gradient (φ : W1p mu Omega 2))).integrable one_le_two).norm.const_mul
      c).mono' (hGm.inner (Lp.aestronglyMeasurable _)) ?_)]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul,
      matrixBilinearForm_transpose_apply]
  · filter_upwards [hGb] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end Localization

section Witness

variable {n : ℕ}

/-- The subspace `x₀ = x₁ = 0` is a null set. -/
private theorem ae_sq_add_sq_ne_zero :
    ∀ᵐ x : EuclideanSpace ℝ (Fin (n + 2)), x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
  set π₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 2))) := EuclideanSpace.proj 0
  have hker : LinearMap.ker (π₀ : EuclideanSpace ℝ (Fin (n + 2)) →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro h
    have h1 : EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) ∈
        LinearMap.ker (π₀ : EuclideanSpace ℝ (Fin (n + 2)) →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
    simp [π₀] at h1
  refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_submodule volume _ hker)
  have hx' : x 0 ^ 2 + x 1 ^ 2 = 0 := by simpa using hx
  have h0 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  simpa [π₀] using h0

/-- **The cutoff of Meyers' solution solves an equation with bounded data.** Let `Ω ⊆ ℝ^{n+2}` be
bounded and open, let `u ∈ H¹(Ω)` be equal to the cylindrical Meyers solution, and let `η` be the
cutoff of radius parameter `ρ` adapted to the subspace `x₀ = x₁ = 0`. For the field `a = Λ a₀`,
`a₀` the cylindrical Meyers coefficient, the product `η u` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(η u)) = f - div G` against `H¹₀(Ω)`, with `f` and `G` essentially bounded on `Ω`. -/
private theorem exists_forall_energyFormH1_contDiffSMul_cylCutoff_eq {μ Lam ρ N : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hLam : 0 < Lam) (hρ : 0 < ρ)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))
    {w : W1p volume Ω 2}
    (hw : W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))]
      cylindricalMeyersSolution μ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) (cylCutoff (n := n) ρ)) (hN : 0 ≤ N)
    (hηN : ∀ x ∈ Ω, |cylCutoff ρ x| ≤ N)
    (hgradN : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), ‖∇ (cylCutoff ρ) x‖ ≤ N) :
    ∃ (f : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
      (G : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))) (c : ℝ),
      AEStronglyMeasurable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) ∧
      AEStronglyMeasurable G (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))), ‖f x‖ ≤ c) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))), ‖G x‖ ≤ c) ∧
      ∀ φ : W1p0 volume Ω 2, energyFormH1 (Lam • cylindricalMeyersCoefficient μ) 0 0
        (W1p.contDiffSMul (cylCutoff ρ) hη hN hηN (fun x _ => hgradN x) w)
          (φ : W1p volume Ω 2) =
        ∫ x in Ω, f x * W1p.value (φ : W1p volume Ω 2) x ∂volume +
          ∫ x in Ω, ⟪G x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ ∂volume := by
  set a := Lam • cylindricalMeyersCoefficient (n := n) μ
  have ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))) a (Lam * μ ^ 2)
      (Lam * 1) := (uniformlyEllipticOn_cylindricalMeyersCoefficient hμ0 hμ1 _).const_smul hLam
  have ham : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) :=
    (stronglyMeasurable_cylindricalMeyersCoefficient.const_smul Lam).aestronglyMeasurable
  -- A bound for the solution on `Ω`.
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  obtain ⟨W, hW⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) R).exists_bound_of_continuousOn
    (continuous_cylindricalMeyersSolution hμ0).continuousOn
  set c := max (Lam * (N * ((1 + |μ - 1|) * √ρ ^ (μ - 1)))) (|W| * (Lam * 1 * N))
  -- The flux is bounded since the cutoff does not see the singularity of the solution.
  have hfb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))),
      ‖-matrixBilinearForm (a x) (∇ (cylCutoff ρ) x) (W1p.gradient w x)‖ ≤ c := by
    filter_upwards [gradient_ae_eq_gradient_cylindricalMeyersSolution hμ0 w hw,
      ae_restrict_of_ae ae_sq_add_sq_ne_zero] with x hx1 hx2
    rw [Real.norm_eq_abs, abs_neg, hx1]
    exact (abs_matrixBilinearForm_gradient_cylCutoff_le hμ0 hμ1 hρ hLam.le hgradN hx2).trans
      (le_max_left _ _)
  have hGb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))),
      ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 2)))).symm
        (W1p.value w x • matrixBilinearForm (a x)ᵀ (∇ (cylCutoff ρ) x))‖ ≤ c := by
    filter_upwards [hw, ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2
    rw [LinearIsometryEquiv.norm_map, norm_smul, hx1]
    refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul ((hW x (hR hx2)).trans (le_abs_self W)) ?_ (norm_nonneg _) (abs_nonneg _)
    exact ((matrixBilinearForm _).le_opNorm _).trans (mul_le_mul
      (ha.transpose.opNorm_matrixBilinearForm_le hx2) (hgradN x) (norm_nonneg _) (by positivity))
  obtain ⟨hfm, hGm⟩ := aestronglyMeasurable_cutoffData ham w hη
  exact ⟨_, _, c, hfm.neg, hGm, hfb, hGb, energyFormH1_contDiffSMul_eq_add
    hb.measure_lt_top.ne ha ham (energyFormH1_smul_cylindricalMeyersCoefficient_eq_zero hμ0 Lam w
      hw) hη hN hηN (fun x _ => hgradN x) hfb hGb⟩

/-- The arithmetic of conjugate exponents behind the lower range: if `1/p + 1/q = 1` and
`q (1 - μ) < 2`, then `2 < p (1 + μ)`. -/
private theorem two_lt_mul_one_add_of_mul_one_sub_lt_two {p q μ : ℝ} (hpq : p.HolderConjugate q)
    (h : q * (1 - μ) < 2) : 2 < p * (1 + μ) := by
  have hp : 1 < p := hpq.lt
  rw [hpq.conjugate_eq, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)] at h
  linarith

/-- **The witness for the lower range.** Let `0 < μ ≤ 1`, `Λ > 0`, let `Ω ⊆ ℝ^{n+2}` be bounded and
open with `0 ∈ Ω`, and let `p ≤ 2` and `q` be conjugate exponents. If the `H¹₀(Ω)` solutions of the
Dirichlet problem for the transpose of `Λ a₀`, `a₀` the cylindrical Meyers coefficient, satisfy
`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}` with `C < ∞`, then `q (1 - μ) < 2`. By duality the cutoff `η u` of
Meyers' solution `u` has gradient in `L^q(Ω)`, and near the origin it agrees with `∇u`. -/
private theorem toReal_mul_one_sub_lt_two_of_forall_eLpNorm_gradient_le {μ Lam : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hLam : 0 < Lam) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ Ω) {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (hp2 : p ≤ 2) {C : ℝ≥0}
    (hC : ∀ (F : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
      (u : W1p0 volume Ω 2),
      MemLp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) →
      (∀ v : W1p0 volume Ω 2, energyFormH1 (fun x => ((Lam • cylindricalMeyersCoefficient μ) x)ᵀ)
        0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Ω 2)) p
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) ≤
        C * eLpNorm F p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))) :
    q.toReal * (1 - μ) < 2 := by
  have ha := (uniformlyEllipticOn_cylindricalMeyersCoefficient (n := n) hμ0 hμ1
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))).const_smul hLam
  have ham : AEStronglyMeasurable (Lam • cylindricalMeyersCoefficient (n := n) μ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) :=
    (stronglyMeasurable_cylindricalMeyersCoefficient.const_smul Lam).aestronglyMeasurable
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))) ≠ ∞ := hb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) :=
    isFiniteMeasure_restrict.2 hfin
  obtain ⟨P, hP⟩ := exists_eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose
    (mu := volume) (q := q) (Omega := Ω) hp2 hfin
  -- The cutoff `η u` of Meyers' solution `u`, supported in `B(0, ε) ⊆ Ω`.
  obtain ⟨w, hw⟩ := exists_w1p_value_ae_eq_cylindricalMeyersSolution hμ0 (p := 2) (by norm_num)
    hb (by simp only [ENNReal.toReal_ofNat]; linarith)
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen 0 h0
  have hρ : 0 < (ε / 3) ^ 2 := by positivity
  have hts : tsupport (cylCutoff (n := n) ((ε / 3) ^ 2)) ⊆ Ω :=
    (tsupport_cylCutoff_subset hρ).trans ((closedBall_subset_ball
      (by rw [Real.sqrt_sq (by positivity)]; linarith)).trans hεΩ)
  have hη := contDiff_cylCutoff (n := n) ((ε / 3) ^ 2)
  obtain ⟨N, hN, hηN, hgradN⟩ :=
    (hη.of_le (by simp)).exists_abs_le_and_norm_gradient_le (hasCompactSupport_cylCutoff hρ)
  obtain ⟨f, G, c, hfm, hGm, hfb, hGb, heq⟩ := exists_forall_energyFormH1_contDiffSMul_cylCutoff_eq
    hμ0 hμ1 hLam hρ hb hw hη hN (fun x _ => hηN x) hgradN
  have hv0 := W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by norm_num) hη hN
    (fun x _ => hηN x) (fun x _ => hgradN x) (hasCompactSupport_cylCutoff hρ) hts w
  -- By duality, `∇(η u) ∈ L^q(Ω)`.
  have hvq : MemLp (W1p.gradient (W1p.contDiffSMul (cylCutoff ((ε / 3) ^ 2)) hη hN
      (fun x _ => hηN x) (fun x _ => hgradN x) w)) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) :=
    (hP (v := ⟨_, hv0⟩) ha ham hC heq).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top
        (MemLp.of_bound hfm c hfb).eLpNorm_lt_top, (MemLp.of_bound hGm c hGb).eLpNorm_lt_top⟩))
  -- Near the origin `η = 1`, so `∇(η u) = ∇u` there, and Meyers' solution bounds the exponent.
  set U := {y : EuclideanSpace ℝ (Fin (n + 2)) |
    y 0 ^ 2 + y 1 ^ 2 < (ε / 3) ^ 2 ∧ ‖y‖ ^ 2 - y 0 ^ 2 - y 1 ^ 2 < (ε / 3) ^ 2}
  have hU0 : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ U := by simp [U, hρ]
  have hgrad : W1p.gradient (W1p.contDiffSMul (cylCutoff ((ε / 3) ^ 2)) hη hN
      (fun x _ => hηN x) (fun x _ => hgradN x) w) =ᵐ[volume.restrict (U ∩ Ω)]
        W1p.gradient w := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (W1p.gradient_contDiffSMul_ae hη hN (fun x _ => hηN x) (fun x _ => hgradN x) w),
      ae_restrict_mem ((isOpen_cylCutoff_core _).inter Ω.isOpen).measurableSet] with x hx hxU
    obtain ⟨h1, h2⟩ := cylCutoff_eq_one_and_gradient_eq_zero hρ hxU.1
    rw [hx, h1, h2, one_smul, smul_zero, add_zero]
  exact toReal_mul_one_sub_lt_two_of_memLp_gradient_cylindricalMeyersSolution hμ0 w hw h0
    (inter_mem ((isOpen_cylCutoff_core _).mem_nhds hU0) (Ω.isOpen.mem_nhds h0))
    ((hvq.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).ae_eq hgrad)

/-- **The lower range of Meyers' theorem degenerates with the ellipticity ratio.** Let
`0 < λ`, `0 < Λ`, let `Ω ⊆ ℝ^{n+2}` be a bounded open set containing the origin, and let
`1 < p < ∞`. Suppose that for every measurable coefficient field `a`, uniformly elliptic on `Ω`
with constants `λ, Λ`, there is `C` such that the `H¹₀(Ω)` solutions of the Dirichlet problem
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with `F ∈ L²(Ω)` satisfy `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`; by Meyers'
Theorem 1 this holds for `p` near `2` on Lipschitz domains
(`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence`). Then

`2 < p (1 + √(λ / Λ))`,

that is `p > 2 / (1 + √(λ / Λ))`, a bound tending to `2` as `Λ / λ` tends to infinity, in every
dimension. For `p ≥ 2` the conclusion is automatic.

The witness is the cylindrical Meyers solution for the field `Λ a₀`,
`a₀ = TauCeti.PDE.cylindricalMeyersCoefficient (√(λ / Λ))`: by duality its product with a cutoff
would have gradient in `L^q` for the conjugate exponent `q`, which forces
`q (1 - √(λ / Λ)) < 2`. -/
theorem two_lt_toReal_mul_one_add_sqrt_of_forall_eLpNorm_gradient_le {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ Ω) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞)
    (h : ∀ a : EuclideanSpace ℝ (Fin (n + 2)) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ,
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) →
      ∃ C : ℝ≥0, ∀ (F : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
        (u : W1p0 volume Ω 2),
        MemLp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) →
        (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
        eLpNorm (W1p.gradient (u : W1p volume Ω 2)) p
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) ≤
          C * eLpNorm F p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))) :
    2 < p.toReal * (1 + √(lam / Lam)) := by
  have hpr : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hκ : 0 < lam / Lam := div_pos hlam hLam
  set μ := √(lam / Lam)
  have hμ0 : 0 < μ := Real.sqrt_pos.2 hκ
  -- For `μ ≥ 1` or `p ≥ 2` there is nothing to prove.
  rcases le_or_gt 1 μ with hμ1 | hμ1
  · nlinarith
  rcases le_or_gt 2 p.toReal with hp2r | hp2r
  · nlinarith
  have hp2 : p ≤ 2 := by
    rw [← ENNReal.ofReal_toReal hp]
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using hp2r.le)
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have : p.HolderConjugate (1 - p⁻¹)⁻¹ := by
    rw [ENNReal.holderConjugate_iff, inv_inv]
    exact add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hp1.le)
  have hq : (1 - p⁻¹)⁻¹ ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one _ p).2 hp1.ne'
  refine two_lt_mul_one_add_of_mul_one_sub_lt_two
    (ENNReal.HolderConjugate.toReal_of_ne_top hp hq) ?_
  -- The cylindrical Meyers field `Λ a₀` has constants `Λ μ² = λ` and `Λ`.
  have hμ2 : μ ^ 2 = lam / Lam := Real.sq_sqrt hκ.le
  have hLam' : lam ≤ Lam := by
    have : lam / Lam ≤ 1 := by rw [← hμ2]; nlinarith
    rwa [div_le_one hLam] at this
  have ha := uniformlyEllipticOn_smul_cylindricalMeyersCoefficient (n := n) hμ0 hlam hLam' hμ2
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))
  obtain ⟨C, hC⟩ := h _ ha.transpose (continuous_id.matrix_transpose.comp_aestronglyMeasurable
    (stronglyMeasurable_cylindricalMeyersCoefficient.const_smul Lam).aestronglyMeasurable)
  exact toReal_mul_one_sub_lt_two_of_forall_eLpNorm_gradient_le hμ0 hμ1.le hLam hb h0 hp2 hC

/-- **The gain of the lower range degenerates with the ellipticity ratio.** Let `Ω ⊆ ℝ^{n+2}` be
a bounded open set containing the origin and let `ε < 1`. Suppose that for every measurable
coefficient field `a`, uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ K λ`, the `H¹₀(Ω)`
solutions of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` satisfy `‖∇u‖_{L^{2-ε}(Ω)} ≤ C ‖F‖_{L^{2-ε}(Ω)}` for some `C`.
Then `ε (√K + 1) < 2`, that is `ε < 2 / (√K + 1)`, in every dimension. This mirrors the bound
`ε (√K - 1) < 2` for the upper range
(`TauCeti.PDE.mul_sqrt_sub_one_lt_two_of_forall_memLp_gradient_ball`). -/
theorem mul_sqrt_add_one_lt_two_of_forall_eLpNorm_gradient_le {K ε : ℝ} (hε : ε < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ Ω)
    (h : ∀ (a : EuclideanSpace ℝ (Fin (n + 2)) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
      {lam Lam : ℝ}, UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))) a lam Lam →
      Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) →
      ∃ C : ℝ≥0, ∀ (F : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
        (u : W1p0 volume Ω 2),
        MemLp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) →
        (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
        eLpNorm (W1p.gradient (u : W1p volume Ω 2)) (ENNReal.ofReal (2 - ε))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) ≤
          C * eLpNorm F (ENNReal.ofReal (2 - ε))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))) :
    ε * (√K + 1) < 2 := by
  rcases le_or_gt K 1 with hK | hK
  · nlinarith [Real.sqrt_le_one.2 hK, Real.sqrt_nonneg K]
  -- Apply the exponent bound with `λ = 1`, `Λ = K` and `p = 2 - ε > 1`.
  have hp1 : 1 < ENNReal.ofReal (2 - ε) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have := two_lt_toReal_mul_one_add_sqrt_of_forall_eLpNorm_gradient_le one_pos
    (one_pos.trans hK) hb h0 hp1 ENNReal.ofReal_ne_top fun a ha ham =>
      h a ha (by rw [mul_one]) ham
  rw [ENNReal.toReal_ofReal (by linarith), one_div, Real.sqrt_inv] at this
  -- Multiply `2 < (2 - ε) (1 + 1/√K)` by `√K > 0`.
  have ht : 0 < √K := Real.sqrt_pos.2 (one_pos.trans hK)
  have h1 : (2 - ε) * (1 + (√K)⁻¹) * √K = (2 - ε) * (√K + 1) := by
    field_simp
  nlinarith [mul_lt_mul_of_pos_right this ht]

/-- **The gain of the lower range tends to zero as the ellipticity ratio tends to infinity.** Let
`Ω ⊆ ℝ^{n+2}` be a bounded open set containing the origin, and let `0 ≤ ε(K) < 1` have, for every
`K`, the property of `TauCeti.PDE.mul_sqrt_add_one_lt_two_of_forall_eLpNorm_gradient_le`: the
`H¹₀(Ω)` solutions for every field with ellipticity ratio at most `K` satisfy an estimate in
`L^{2-ε(K)}`. Then `ε(K) → 0` as `K → ∞`, in every dimension. -/
theorem tendsto_atTop_nhds_zero_of_forall_eLpNorm_gradient_le {ε : ℝ → ℝ}
    (hε0 : ∀ K, 0 ≤ ε K) (hε1 : ∀ K, ε K < 1) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ Ω)
    (h : ∀ K (a : EuclideanSpace ℝ (Fin (n + 2)) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
      {lam Lam : ℝ}, UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))) a lam Lam →
      Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) →
      ∃ C : ℝ≥0, ∀ (F : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
        (u : W1p0 volume Ω 2),
        MemLp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) →
        (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
        eLpNorm (W1p.gradient (u : W1p volume Ω 2)) (ENNReal.ofReal (2 - ε K))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) ≤
          C * eLpNorm F (ENNReal.ofReal (2 - ε K))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))) :
    Tendsto ε atTop (𝓝 0) := by
  -- `0 ≤ ε(K) < 2 / (√K + 1)`, and the bound tends to `0`.
  have hbound : Tendsto (fun K : ℝ => 2 * (√K + 1)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_atTop_add_const_right _ 1 Real.tendsto_sqrt_atTop).inv_tendsto_atTop
      ).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound hε0 fun K => ?_
  have ht : 0 < √K + 1 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ ht]
  exact (mul_sqrt_add_one_lt_two_of_forall_eLpNorm_gradient_le (hε1 K) hb h0 (h K)).le

end Witness

end PDE

end TauCeti
