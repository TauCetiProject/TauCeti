/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.W1p
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# The interior `W^{1,p}` estimate for coefficients of vanishing mean oscillation, `1 < p < ∞`

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`0 < λ ≤ Λ`, not necessarily symmetric, whose VMO modulus `η_a(r₀)` (`TauCeti.vmoModulus`) at a
radius `r₀` is at most a threshold `δ`. Let `1 < p < ∞` and let `u ∈ W^{1,p}(Ω)` be a local weak
solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`,

that is `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ + ∫_Ω ⟪G, ∇φ⟫` for every test function `φ` on `Ω`. This file
proves the interior estimate: if `B(x₀, R) ⊆ Ω` with `R ≤ r₀` and `f, G ∈ Lᵖ(B(x₀, R))`, then

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u‖_{Lᵖ(B(x₀, R))})`,

with `C` and `δ` depending only on `n`, `p`, `λ` and `Λ`
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p`). For coefficients of
vanishing mean oscillation the threshold is reached below some radius depending on `a`
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_memVMO_of_w1p`).

The interior estimates of `TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic` and
`TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic` are for exponents
`p > 2` and solutions in `H¹(Ω)`. Here the solution is only in `W^{1,p}(Ω)`, so that for
`1 < p < 2` it need not have locally finite energy, and the energy method is not available. This
is the interior estimate for coefficients of vanishing mean oscillation in the full range
`1 < p < ∞`, as in Di Fazio's and in Auscher and Qafsaoui's theorem.

## The argument

The interior estimate is Krylov's whole-space theorem with a zero-order shift
(`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le`), localized.

* **Cutoff.** For `R/2 ≤ s < t ≤ R`, a cutoff `ζ`, equal to one on `B(x₀, s)` and supported in
  `B(x₀, t)` with `‖∇ζ‖ ≤ c / (t - s)`, gives `w = ζ u`, extended by zero, in `W^{1,p}(ℝ^{n+1})`.
  Testing the equation of `u` with `ζ φ` shows that for every `κ` it solves on the whole space
  `-∂ᵢ(aⁱʲ ∂ⱼw) + κ w = F - div H`, with the data, both supported in `B(x₀, t)`,

  `F = ζ f + κ ζ u + ⟪G, ∇ζ⟫ - ⟨∇ζ, a ∇u⟩` and `H = ζ G + u a ∇ζ`

  (`TauCeti.PDE.integral_matrixBilinearForm_add_mul_cutoff_eq`).
* **The shift.** Krylov's estimate bounds `‖∇w‖_{Lᵖ}` by `‖H‖_{Lᵖ} + κ^{-1/2} ‖F‖_{Lᵖ}`. The
  datum `F` contains `∇u` with the factor `‖∇ζ‖ ≲ (t - s)⁻¹`, and the choice
  `√κ = M / (t - s)` for a large constant `M` makes it at most half of `‖∇u‖_{Lᵖ(B(x₀, t))}`,
  while `κ ζ u` costs `κ^{1/2} ‖u‖_{Lᵖ} = M (t - s)⁻¹ ‖u‖_{Lᵖ}`. Since `t - s ≤ r₀`, this `κ` is
  above Krylov's threshold `16 / r₀²`.
* **Absorption.** So `X(s) ≤ X(t) / 2 + A (t - s)⁻¹ + B` for `X(σ) = ‖∇u‖_{Lᵖ(B(x₀, σ))}`, which
  is finite since `u ∈ W^{1,p}(Ω)`, and the absorption lemma
  `TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add` bounds `X(R/2)`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.8.
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Un. Mat. Ital. B (8) **5** (2002), 487–509.
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic Systems*,
  Princeton University Press, 1983, Chapter V, Lemma 3.1 (the absorption lemma).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

section Cutoff

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Lam : ℝ}
  {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {V : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {u : W1p volume Ω p}
  {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {f ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

/-- The data of the equation of a cutoff `ζ u` lie in `Lᵖ(V)`: the scalar datum
`ζ f + κ ζ u + ⟪G, ∇ζ⟫ - ⟨∇ζ, a ∇u⟫` and the divergence datum `ζ G + u a ∇ζ`, on a set `V ⊆ Ω`
where `f` and `G` are `Lᵖ`. -/
private theorem memLp_cutoff_data (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (hVΩ : V ⊆ Ω)
    (hG : MemLp G p (volume.restrict V)) (hf : MemLp f p (volume.restrict V))
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (κ : ℝ) :
    MemLp (fun y => ζ y * f y + κ * (ζ y * W1p.value u y) +
      (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y))) p
        (volume.restrict V) ∧
    MemLp (fun y => ζ y • G y + W1p.value u y • toEuclideanCLM (𝕜 := ℝ) (a y) (∇ ζ y)) p
      (volume.restrict V) := by
  have hLam : 0 ≤ Lam := (ContinuousLinearMap.opNorm_nonneg _).trans (hbd 0)
  have hle : volume.restrict V ≤ volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Measure.restrict_mono hVΩ le_rfl
  obtain ⟨N, -, hζN, hgradN⟩ := (hζ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hζc
  have hgu : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → _) p (volume.restrict V) :=
    (Lp.memLp (W1p.gradient u)).mono_measure hle
  have hvu : MemLp (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p (volume.restrict V) :=
    (Lp.memLp (W1p.value u)).mono_measure hle
  have hgζ := ContDiff.continuous_gradient hζ (by simp)
  have hζm := hζ.continuous.aestronglyMeasurable (μ := volume.restrict V)
  have hBm : AEStronglyMeasurable (fun x => matrixBilinearForm (a x)) (volume.restrict V) :=
    (continuous_matrixBilinearForm.comp_aestronglyMeasurable ha).restrict
  have hAm : AEStronglyMeasurable (fun y => toEuclideanCLM (𝕜 := ℝ) (a y) (∇ ζ y))
      (volume.restrict V) :=
    (continuous_uncurry_toEuclideanCLM (𝕜 := ℝ)).comp_aestronglyMeasurable
      (f := fun y => (a y, ∇ ζ y)) (ha.restrict.prodMk hgζ.aestronglyMeasurable)
  refine ⟨MemLp.add (MemLp.add ?_ ?_) ?_, MemLp.add ?_ ?_⟩
  · refine hf.of_le_mul (c := N) (hζm.mul hf.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    gcongr
    exact hζN y
  · refine hvu.of_le_mul (c := |κ| * N)
      (aestronglyMeasurable_const.mul (hζm.mul hvu.aestronglyMeasurable))
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
    gcongr
    exact hζN y
  · refine (MemLp.of_le_mul (c := N) hG (hG.aestronglyMeasurable.inner
      hgζ.aestronglyMeasurable) (ae_of_all _ fun y => ?_)).sub
      (hgu.of_le_mul (c := Lam * N) (aestronglyMeasurable_matrixBilinearForm_apply hBm
        hgζ.aestronglyMeasurable hgu.aestronglyMeasurable) (ae_of_all _ fun y => ?_))
    · exact (norm_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hgradN y)
    · exact ((matrixBilinearForm (a y)).le_opNorm₂ _ _).trans
        (by gcongr; exacts [hbd y, hgradN y])
  · refine hG.of_le_mul (c := N) (hζm.smul hG.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact hζN y
  · refine hvu.of_le_mul (c := Lam * N) (hvu.aestronglyMeasurable.smul hAm)
      (ae_of_all _ fun y => ?_)
    rw [norm_smul, mul_comm]
    gcongr
    exact (norm_toEuclideanCLM_apply_le _ _).trans (by gcongr; exacts [hbd y, hgradN y])

/-- The terms of the weak equation of `u` tested against `ζ φ`, and the data of the equation of
`ζ u` tested against `φ`, are integrable on a set `V ⊆ Ω` of finite measure where `f` and `G` are
`Lᵖ`. -/
private theorem integrable_cutoff_terms (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (hVΩ : V ⊆ Ω)
    [IsFiniteMeasure (volume.restrict V)] (hG : MemLp G p (volume.restrict V))
    (hf : MemLp f p (volume.restrict V)) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (κ : ℝ) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    Integrable (fun x => matrixBilinearForm (a x) (ζ x • ∇ φ x + φ x • ∇ ζ x)
      (W1p.gradient u x)) (volume.restrict V) ∧
    Integrable (fun x => f x * (ζ x * φ x)) (volume.restrict V) ∧
    Integrable (fun x => ⟪G x, ζ x • ∇ φ x + φ x • ∇ ζ x⟫_ℝ) (volume.restrict V) ∧
    Integrable (fun x => (ζ x * f x + κ * (ζ x * W1p.value u x) +
      (⟪G x, ∇ ζ x⟫_ℝ - matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x))) * φ x)
        (volume.restrict V) ∧
    Integrable (fun x => ⟪ζ x • G x + W1p.value u x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ζ x),
      ∇ φ x⟫_ℝ) (volume.restrict V) := by
  have hle : volume.restrict V ≤ volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Measure.restrict_mono hVΩ le_rfl
  obtain ⟨N, -, hζN, hgradN⟩ := (hζ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hζc
  obtain ⟨P, -, hφP, hgradP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  have hBm : AEStronglyMeasurable (fun x => matrixBilinearForm (a x)) (volume.restrict V) :=
    (continuous_matrixBilinearForm.comp_aestronglyMeasurable ha).restrict
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hgu : Integrable (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → _)
      (volume.restrict V) :=
    ((Lp.memLp (W1p.gradient u)).mono_measure hle).integrable hp1
  have hgζ := ContDiff.continuous_gradient hζ (by simp)
  have hgφ := ContDiff.continuous_gradient φ.contDiff (by simp)
  have hφc : Continuous (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := φ.continuous
  have hψb := norm_smul_gradient_add_smul_gradient_le hζN hgradN hφP hgradP
  obtain ⟨hF, hH⟩ := memLp_cutoff_data (u := u) ha hbd hVΩ hG hf hζ hζc κ
  refine ⟨?_, ?_, ?_, (hF.integrable hp1).mul_bdd hφc.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hφP x)),
    ((hH.integrable hp1).norm.mul_const P).mono' (hH.aestronglyMeasurable.inner
      hgφ.aestronglyMeasurable)
      (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans (by gcongr; exact hgradP x))⟩
  · refine (hgu.norm.const_mul (Lam * (2 * N * P))).mono'
      (aestronglyMeasurable_matrixBilinearForm_apply hBm (Continuous.aestronglyMeasurable
        (by fun_prop)) hgu.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have h1 := hbd x
    have h2 := hψb x
    have hLam : 0 ≤ Lam := (ContinuousLinearMap.opNorm_nonneg _).trans h1
    exact ((matrixBilinearForm (a x)).le_opNorm₂ _ _).trans (by gcongr)
  · refine (hf.integrable hp1).mul_bdd (c := N * P)
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hζN x) (hφP x) (abs_nonneg _) ((abs_nonneg _).trans (hζN x))
  · exact ((hG.integrable hp1).norm.mul_const (2 * N * P)).mono'
      ((hG.aestronglyMeasurable).inner (Continuous.aestronglyMeasurable (by fun_prop)))
      (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans (by gcongr; exact hψb x))

/-- The weak equation of `u` tested against `ζ φ`, for a cutoff `ζ` supported in `V ⊆ Ω` and a test
function `φ` on the whole space, as integrals over `V`. -/
private theorem setIntegral_cutoff_test_eq (hVΩ : V ⊆ Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hts : tsupport ζ ⊆ V)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    ∫ x in V, matrixBilinearForm (a x) (ζ x • ∇ φ x + φ x • ∇ ζ x) (W1p.gradient u x) =
      (∫ x in V, f x * (ζ x * φ x)) + ∫ x in V, ⟪G x, ζ x • ∇ φ x + φ x • ∇ ζ x⟫_ℝ := by
  obtain ⟨ψ, hψ, hgradψ⟩ := exists_testFunction_mul (Ω := Ω) le_top hζ.contDiffOn φ
    (inter_subset_left.trans (hts.trans hVΩ))
  have hψV : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ V, ζ x = 0 ∧ ∇ ζ x = 0 :=
    fun x hx => ⟨image_eq_zero_of_notMem_tsupport fun h => hx.2 (hts h),
      gradient_of_notMem_tsupport fun h => hx.2 (hts h)⟩
  have h := hu ψ
  simp only [hgradψ] at h
  simp only [hψ] at h
  have hΩm := Ω.isOpen.measurableSet
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩm hVΩ
    (fun x hx => by simp [(hψV x hx).1, (hψV x hx).2])).symm.trans (h.trans ?_)
  congr 1 <;> refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩm hVΩ fun x hx => ?_
  · simp [(hψV x hx).1]
  · simp [(hψV x hx).1, (hψV x hx).2]

/-- **A cutoff of a local `W^{1,p}` solution solves a shifted problem on the whole space.** Let `a`
be measurable and bounded by `Λ`, and let `u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly
in `Ω`, with `f, G ∈ Lᵖ(V)` on an open set `V ⊆ Ω` of finite measure. If `w ∈ W^{1,p}(ℝ^{n+1})`
is `ζ u` on `V` and zero outside, for a cutoff `ζ` supported in `V`, then for every `κ` it solves on
the whole space

`-∂ᵢ(aⁱʲ ∂ⱼw) + κ w = F - div H`, `F = ζ f + κ ζ u + ⟪G, ∇ζ⟫ - ⟨∇ζ, a ∇u⟩`, `H = ζ G + u a ∇ζ`,

both data being cut off to `V`. -/
theorem integral_matrixBilinearForm_add_mul_cutoff_eq (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    [IsFiniteMeasure (volume.restrict V)] (hG : MemLp G p (volume.restrict V))
    (hf : MemLp f p (volume.restrict V))
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hts : tsupport ζ ⊆ V) (κ : ℝ)
    {w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) p}
    (hwv : ∀ᵐ x, W1p.value w x = V.indicator (fun y => ζ y * W1p.value u y) x)
    (hwg : ∀ᵐ x, W1p.gradient w x =
      V.indicator (fun y => ζ y • W1p.gradient u y + W1p.value u y • ∇ ζ y) x)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    ∫ x, (matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) + κ * W1p.value w x * φ x) =
      (∫ x, V.indicator (fun y => ζ y * f y + κ * (ζ y * W1p.value u y) +
          (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y))) x * φ x) +
        ∫ x, ⟪V.indicator (fun y => ζ y • G y +
          W1p.value u y • toEuclideanCLM (𝕜 := ℝ) (a y) (∇ ζ y)) x, ∇ φ x⟫_ℝ := by
  have hVm : MeasurableSet V := hV.measurableSet
  obtain ⟨T1, T2, T3, hFφ, hHφ⟩ := integrable_cutoff_terms (u := u) ha hbd hVΩ hG hf hζ hζc κ φ
  set F := fun y => ζ y * f y + κ * (ζ y * W1p.value u y) +
    (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y))
  set H := fun y => ζ y • G y + W1p.value u y • toEuclideanCLM (𝕜 := ℝ) (a y) (∇ ζ y)
  have heq := setIntegral_cutoff_test_eq hVΩ hu hζ hts φ
  -- Both sides are integrals over `V`.
  have hlhs : ∫ x, (matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) +
      κ * W1p.value w x * φ x) =
      ∫ x in V, ((matrixBilinearForm (a x) (ζ x • ∇ φ x + φ x • ∇ ζ x) (W1p.gradient u x) -
        (f x * (ζ x * φ x) + ⟪G x, ζ x • ∇ φ x + φ x • ∇ ζ x⟫_ℝ)) +
          (F x * φ x + ⟪H x, ∇ φ x⟫_ℝ)) := by
    rw [← integral_indicator hVm]
    refine integral_congr_ae ?_
    filter_upwards [hwv, hwg] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx, F, H, map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, inner_toEuclideanCLM,
        ← matrixBilinearForm_apply, real_inner_comm (∇ φ x)]
      ring
    · simp [indicator_of_notMem hx]
  have e1 : ∫ x, V.indicator F x * φ x = ∫ x in V, F x * φ x := by
    rw [← integral_indicator hVm]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ V <;> simp [hx]
  have e2 : ∫ x, ⟪V.indicator H x, ∇ φ x⟫_ℝ = ∫ x in V, ⟪H x, ∇ φ x⟫_ℝ := by
    rw [← integral_indicator hVm]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ V <;> simp [hx]
  have T23 : Integrable (fun x => f x * (ζ x * φ x) + ⟪G x, ζ x • ∇ φ x + φ x • ∇ ζ x⟫_ℝ)
      (volume.restrict V) := T2.add T3
  have T123 : Integrable (fun x => matrixBilinearForm (a x) (ζ x • ∇ φ x + φ x • ∇ ζ x)
      (W1p.gradient u x) - (f x * (ζ x * φ x) + ⟪G x, ζ x • ∇ φ x + φ x • ∇ ζ x⟫_ℝ))
      (volume.restrict V) := T1.sub T23
  have TFH : Integrable (fun x => F x * φ x + ⟪H x, ∇ φ x⟫_ℝ) (volume.restrict V) :=
    hFφ.add hHφ
  rw [hlhs, integral_add T123 TFH, integral_sub T1 T23, integral_add T2 T3, heq, sub_self,
    zero_add, integral_add hFφ hHφ]
  exact (congrArg₂ (· + ·) e1 e2).symm

end Cutoff

section Estimate

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Lam : ℝ}
  {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
  {u : W1p volume Ω p}
  {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

/-- The scalar datum `ζ f + κ ζ v + ⟪G, ∇ζ⟫ - ⟨∇ζ, a g⟫` of the equation of a cutoff, cut off to
a measurable set `V`, has `Lᵖ` norm at most
`‖f‖_{Lᵖ(V)} + κ ‖v‖_{Lᵖ(V)} + L ‖G‖_{Lᵖ(V)} + Λ L ‖g‖_{Lᵖ(V)}`, for a cutoff `ζ` with `|ζ| ≤ 1`
and `‖∇ζ‖ ≤ L`, `κ ≥ 0`, and a coefficient field `a` whose bilinear forms have norm at most
`Λ`. -/
private theorem eLpNorm_indicator_cutoff_scalar_datum_le (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {V : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hV : MeasurableSet V) {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζ1 : ∀ x, |ζ x| ≤ 1) {L : ℝ} (hgrad : ∀ x, ‖∇ ζ x‖ ≤ L) {κ : ℝ} (hκ : 0 ≤ κ)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AEStronglyMeasurable f (volume.restrict V))
    (hv : AEStronglyMeasurable v (volume.restrict V))
    (hG : AEStronglyMeasurable G (volume.restrict V))
    (hg : AEStronglyMeasurable g (volume.restrict V)) :
    eLpNorm (V.indicator (fun y => ζ y * f y + κ * (ζ y * v y) +
      (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (g y)))) p volume ≤
      (eLpNorm f p (volume.restrict V) + ENNReal.ofReal κ * eLpNorm v p (volume.restrict V)) +
      (ENNReal.ofReal L * eLpNorm G p (volume.restrict V) +
        ENNReal.ofReal (Lam * L) * eLpNorm g p (volume.restrict V)) := by
  have hζm := hζ.continuous.aestronglyMeasurable (μ := volume.restrict V)
  have hsplit : V.indicator (fun y => ζ y * f y + κ * (ζ y * v y) +
      (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (g y))) =
      fun x => (V.indicator (fun y => ζ y * f y) x + V.indicator (fun y => κ * (ζ y * v y)) x) +
        V.indicator (fun y => ⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (g y)) x := by
    funext x
    by_cases hx : x ∈ V <;> simp [hx]
  have h1 : eLpNorm (V.indicator fun y => ζ y * f y) p volume ≤
      eLpNorm f p (volume.restrict V) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hV.nullMeasurableSet]
    refine eLpNorm_mono (hζm.mul hf) fun x => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζ1 x)
  have h2 : eLpNorm (V.indicator fun y => κ * (ζ y * v y)) p volume ≤
      ENNReal.ofReal κ * eLpNorm v p (volume.restrict V) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hV.nullMeasurableSet]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_const.mul (hζm.mul hv))
      (ae_of_all _ fun x => ?_) p
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (abs_of_nonneg hκ).le (mul_le_of_le_one_left (abs_nonneg _) (hζ1 x))
      (by positivity) hκ
  rw [hsplit]
  exact (eLpNorm_add_le Fact.out).trans (add_le_add ((eLpNorm_add_le Fact.out).trans
    (add_le_add h1 h2)) (eLpNorm_indicator_inner_sub_matrixBilinearForm_le ha hbd hV
      (ContDiff.continuous_gradient hζ (by simp)) hgrad hG hg))

/-- **The step between concentric balls.** Let `u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G`
weakly in `Ω ⊇ B(x₀, R)`, let `0 ≤ s < t ≤ R`, and let `C` bound Krylov's whole-space estimate for
the shift `κ = (M / (t - s))²`. Then, with `L = c / (t - s)` the gradient bound of the cutoffs
`hcut`, `‖∇u‖_{Lᵖ(B(x₀, s))}` is at most `C` times

`‖G‖ + Λ L ‖u‖ + ((t - s) / M) (‖f‖ + κ ‖u‖ + L ‖G‖ + Λ L ‖∇u‖_{Lᵖ(B(x₀, t))})`,

the norms of `G`, `f` and `u` being taken on `B(x₀, R)`. -/
private theorem eLpNorm_gradient_ball_le_step (hp_top : p ≠ ⊤) (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hball : ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hG : MemLp G p (volume.restrict (ball x₀ R))) (hf : MemLp f p (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ)
    {c : ℝ} (hcut : ∀ (y : EuclideanSpace ℝ (Fin (n + 1))) {r r' : ℝ}, 0 ≤ r → r < r' →
      ∃ ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        range ψ ⊆ Icc 0 1 ∧ EqOn ψ 1 (closedBall y r) ∧ tsupport ψ ⊆ ball y r' ∧
          ∀ x, ‖∇ ψ x‖ ≤ c / (r' - r))
    {s t M : ℝ} (hs : 0 ≤ s) (hst : s < t) (htR : t ≤ R) {C : ℝ≥0}
    (hest : ∀ (w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) p)
      (H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), MemLp H p volume → MemLp F p volume →
      (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
        ∫ x, (matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) +
          (M / (t - s)) ^ 2 * W1p.value w x * φ x) =
          (∫ x, F x * φ x) + ∫ x, ⟪H x, ∇ φ x⟫_ℝ) →
      eLpNorm (W1p.gradient w : EuclideanSpace ℝ (Fin (n + 1)) → _) p volume ≤
        C * (eLpNorm H p volume + ENNReal.ofReal ((t - s) / M) * eLpNorm F p volume)) :
    eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ s)) ≤
      C * ((eLpNorm G p (volume.restrict (ball x₀ R)) + ENNReal.ofReal (Lam * (c / (t - s))) *
          eLpNorm (W1p.value u) p (volume.restrict (ball x₀ R))) +
        ENNReal.ofReal ((t - s) / M) *
          ((eLpNorm f p (volume.restrict (ball x₀ R)) + ENNReal.ofReal ((M / (t - s)) ^ 2) *
              eLpNorm (W1p.value u) p (volume.restrict (ball x₀ R))) +
            (ENNReal.ofReal (c / (t - s)) * eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal (Lam * (c / (t - s))) *
                eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ t))))) := by
  set V := ball x₀ t
  set κ := (M / (t - s)) ^ 2
  set L := c / (t - s)
  have hVm : MeasurableSet V := measurableSet_ball
  have hVR : volume.restrict V ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono (ball_subset_ball htR) le_rfl
  have hVΩ : V ⊆ Ω := (ball_subset_ball htR).trans hball
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hGV := hG.mono_measure hVR
  have hfV := hf.mono_measure hVR
  have hvu : MemLp (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p (volume.restrict V) :=
    (Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hVΩ le_rfl)
  have hgu : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → _) p (volume.restrict V) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hVΩ le_rfl)
  -- The cutoff between `B(x₀, s)` and `B(x₀, t)`, and the extension `w` of `ζ u` by zero.
  obtain ⟨ζ, hζ, hζc, hζr, hζ1, hts, hgrad⟩ := hcut x₀ hs hst
  have hζabs (x : EuclideanSpace ℝ (Fin (n + 1))) : |ζ x| ≤ 1 := by
    obtain ⟨h0, h1⟩ := hζr (mem_range_self x)
    rw [abs_of_nonneg h0]
    exact h1
  have hgζ := ContDiff.continuous_gradient hζ (by simp)
  obtain ⟨w, hwv, hwg⟩ := exists_extendByZero_cutoff hp_top (U := ⟨V, isOpen_ball⟩) hVΩ u hζ hζc
    hts 0
  simp only [sub_zero] at hwv hwg
  -- Krylov's estimate for `w`.
  obtain ⟨hF, hH⟩ := memLp_cutoff_data (u := u) ha hbd hVΩ hGV hfV hζ hζc κ
  have hKw := hest w _ _ ((memLp_indicator_iff_restrict hVm.nullMeasurableSet).2 hH)
    ((memLp_indicator_iff_restrict hVm.nullMeasurableSet).2 hF)
    (integral_matrixBilinearForm_add_mul_cutoff_eq ha hbd isOpen_ball hVΩ hGV hfV hu hζ hζc hts κ
      hwv hwg)
  -- Where `ζ = 1` the gradient of `w` is that of `u`.
  have hlow := eLpNorm_indicator_le_of_ae_eq_indicator_cutoff (p := p) (S := univ) (V := V)
    (by rw [univ_inter, inter_eq_right.2 (ball_subset_ball hst.le)]) u hζ1 0
    (g := (W1p.gradient w : EuclideanSpace ℝ (Fin (n + 1)) → _))
    (hwg.mono fun x hx => hx.trans (by simp))
  rw [indicator_univ] at hlow
  -- The two data.
  have hHle := eLpNorm_indicator_smul_add_smul_toEuclideanCLM_le (p := p) ha hbd hVm
    hζ.continuous hζabs hgζ hgrad hGV.aestronglyMeasurable hvu.aestronglyMeasurable
  have hFle := eLpNorm_indicator_cutoff_scalar_datum_le (p := p) ha hbd hVm hζ hζabs hgrad
    (sq_nonneg (M / (t - s))) hfV.aestronglyMeasurable hvu.aestronglyMeasurable
    hGV.aestronglyMeasurable hgu.aestronglyMeasurable
  -- Assembly: the norms on `V` are at most those on `B(x₀, R)`, except for `∇u`.
  refine hlow.trans (hKw.trans ?_)
  gcongr
  · exact hHle.trans (by gcongr)
  · exact hFle.trans (by gcongr)

/-- The arithmetic of the step between concentric balls: with `e = t - s ≤ R` and
`M = 4 + 2 C Λ c`, the bound of `TauCeti.PDE.eLpNorm_gradient_ball_le_step` is at most
`X / 2 + C (Λ c + M) U e⁻¹ + C ((1 + c) G + R F)`, where `X` is the norm of `∇u` on the larger
ball. -/
private theorem mul_add_le_half_add {C Lam c M e R Gn Fn Un X : ℝ} (hC : 0 ≤ C) (hLam : 0 ≤ Lam)
    (hc : 0 ≤ c) (hM : M = 4 + 2 * C * Lam * c) (he : 0 < e) (heR : e ≤ R) (hGn : 0 ≤ Gn)
    (hFn : 0 ≤ Fn) (hX : 0 ≤ X) :
    C * ((Gn + Lam * (c / e) * Un) + e / M * ((Fn + (M / e) ^ 2 * Un) +
      (c / e * Gn + Lam * (c / e) * X))) ≤
      1 / 2 * X + C * (Lam * c + M) * Un * e ^ (-(1 : ℝ)) + C * ((1 + c) * Gn + R * Fn) := by
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith [mul_nonneg (mul_nonneg hC hLam) hc]
  have h1 : C * (Lam * c / M) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hM0, hM]
    nlinarith [mul_nonneg (mul_nonneg hC hLam) hc]
  have h2 : e / M ≤ R := (div_le_self he.le hM1).trans heR
  have h3 : c / M ≤ c := div_le_self hc hM1
  have hexp : C * ((Gn + Lam * (c / e) * Un) + e / M * ((Fn + (M / e) ^ 2 * Un) +
      (c / e * Gn + Lam * (c / e) * X))) =
      C * (Lam * c / M) * X + C * (Lam * c + M) * Un * e ^ (-(1 : ℝ)) +
        C * ((1 + c / M) * Gn + e / M * Fn) := by
    rw [Real.rpow_neg_one]
    field_simp
    ring
  rw [hexp]
  have h4 : C * (Lam * c / M) * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right h1 hX
  have h5 : C * ((1 + c / M) * Gn + e / M * Fn) ≤ C * ((1 + c) * Gn + R * Fn) := by
    gcongr
  linarith

/-- **The step between concentric balls, for the real norms.** Let `C` bound Krylov's whole-space
estimate for every shift `κ ≥ 16 / r₀²`, and let `0 < s < t ≤ R ≤ r₀`. With the shift
`κ = (M / (t - s))²` for `M = 4 + 2 C Λ c`, `X(σ) = ‖∇u‖_{Lᵖ(B(x₀, σ))}` satisfies

`X(s) ≤ X(t) / 2 + C (Λ c + M) ‖u‖ (t - s)⁻¹ + C ((1 + c) ‖G‖ + R ‖f‖)`,

the norms of `G`, `f` and `u` being taken on `B(x₀, R)`. -/
private theorem toReal_eLpNorm_gradient_ball_le_step (hp_top : p ≠ ⊤)
    (ha : AEStronglyMeasurable a volume) (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hLam : 0 ≤ Lam) (hball : ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hG : MemLp G p (volume.restrict (ball x₀ R))) (hf : MemLp f p (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hcut : ∀ (y : EuclideanSpace ℝ (Fin (n + 1))) {r r' : ℝ}, 0 ≤ r → r < r' →
      ∃ ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        range ψ ⊆ Icc 0 1 ∧ EqOn ψ 1 (closedBall y r) ∧ tsupport ψ ⊆ ball y r' ∧
          ∀ x, ‖∇ ψ x‖ ≤ c / (r' - r))
    {C : ℝ≥0} {r₀ : ℝ} (hRr : R ≤ r₀)
    (hK : ∀ {κ : ℝ}, 16 / r₀ ^ 2 ≤ κ →
      ∀ (w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) p)
        (H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), MemLp H p volume → MemLp F p volume →
        (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
          ∫ x, (matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) +
            κ * W1p.value w x * φ x) = (∫ x, F x * φ x) + ∫ x, ⟪H x, ∇ φ x⟫_ℝ) →
        eLpNorm (W1p.gradient w : EuclideanSpace ℝ (Fin (n + 1)) → _) p volume +
            ENNReal.ofReal √κ * eLpNorm (W1p.value w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p
              volume ≤
          C * (eLpNorm H p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm F p volume))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (htR : t ≤ R) :
    (eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ s))).toReal ≤
      1 / 2 * (eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ t))).toReal +
        C * (Lam * c + (4 + 2 * C * Lam * c)) *
          (eLpNorm (W1p.value u) p (volume.restrict (ball x₀ R))).toReal * (t - s) ^ (-(1 : ℝ)) +
        C * ((1 + c) * (eLpNorm G p (volume.restrict (ball x₀ R))).toReal +
          R * (eLpNorm f p (volume.restrict (ball x₀ R))).toReal) := by
  set M : ℝ := 4 + 2 * C * Lam * c
  have hM4 : 4 ≤ M := le_add_of_nonneg_right (by positivity)
  have he : 0 < t - s := sub_pos.2 hst
  have hr₀ : 0 < r₀ := by linarith
  have hκ : 16 / r₀ ^ 2 ≤ (M / (t - s)) ^ 2 := by
    rw [show (16 : ℝ) / r₀ ^ 2 = (4 / r₀) ^ 2 by ring]
    gcongr
    linarith
  have h := eLpNorm_gradient_ball_le_step hp_top ha hbd hball hG hf hu hcut hs hst htR
    (M := M) fun w H F hH hF heq => by
      have h := hK hκ w H F hH hF heq
      rw [Real.sqrt_sq (by positivity), inv_div] at h
      exact le_self_add.trans h
  have hΩR : volume.restrict (ball x₀ R) ≤ volume.restrict (Ω : Set _) :=
    Measure.restrict_mono hball le_rfl
  have hGf := hG.eLpNorm_ne_top
  have hff := hf.eLpNorm_ne_top
  have hUf := ((Lp.memLp (W1p.value u)).mono_measure hΩR).eLpNorm_ne_top
  have hXt := ((Lp.memLp (W1p.gradient u)).mono_measure
    ((Measure.restrict_mono (ball_subset_ball htR) le_rfl).trans hΩR)).eLpNorm_ne_top
  have hL : 0 ≤ c / (t - s) := by positivity
  have hΛL : 0 ≤ Lam * (c / (t - s)) := by positivity
  have hdM : 0 ≤ (t - s) / M := by positivity
  have h' := ENNReal.toReal_mono (by finiteness) h
  simp (disch := first | assumption | positivity | finiteness) only [ENNReal.toReal_mul,
    ENNReal.toReal_add, ENNReal.toReal_ofReal, ENNReal.coe_toReal] at h'
  exact h'.trans (mul_add_le_half_add C.coe_nonneg hLam hc rfl he (by linarith)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- The arithmetic of the conclusion: `Ca (C α U (2 / R) + C (β G + R F))` is at most
`Ca C (2 α + β + 1) (G + R F + R⁻¹ U)` for nonnegative quantities. -/
private theorem mul_add_le_mul_add_add {Ca C α β R Gn Fn Un : ℝ} (hCa : 0 ≤ Ca) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : 0 < R) (hGn : 0 ≤ Gn) (hFn : 0 ≤ Fn) (hUn : 0 ≤ Un) :
    Ca * (C * α * Un * (2 / R) + C * (β * Gn + R * Fn)) ≤
      Ca * C * (2 * α + β + 1) * (Gn + R * Fn + R⁻¹ * Un) := by
  have hU : 0 ≤ R⁻¹ * Un := mul_nonneg (inv_nonneg.2 hR.le) hUn
  have hF : 0 ≤ R * Fn := mul_nonneg hR.le hFn
  calc Ca * (C * α * Un * (2 / R) + C * (β * Gn + R * Fn))
      = Ca * C * (2 * α * (R⁻¹ * Un) + β * Gn + R * Fn) := by
        field_simp
        ring
    _ ≤ Ca * C * (2 * α + β + 1) * (Gn + R * Fn + R⁻¹ * Un) := by
        rw [mul_assoc (Ca * C)]
        gcongr
        nlinarith [mul_nonneg hα hGn, mul_nonneg hα hF, mul_nonneg hβ hU, mul_nonneg hβ hF]

end Estimate

/-- **The interior `W^{1,p}` estimate for coefficients of small mean oscillation, `1 < p < ∞`.**
Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`,
`λ` and `Λ`, with the following property. Let `a` be a measurable coefficient matrix on
`ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose VMO modulus
at the radius `r₀` is at most `δ`. Let `u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly
in `Ω`, and let `B(x₀, R) ⊆ Ω` with `R ≤ r₀`, and `f, G ∈ Lᵖ(B(x₀, R))`. Then

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u‖_{Lᵖ(B(x₀, R))})`.

Only `u ∈ W^{1,p}(Ω)` is assumed, so for `1 < p < 2` the solution need not have locally finite
energy. -/
theorem exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ}, 0 < r₀ →
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G p (volume.restrict (ball x₀ R)) → MemLp f p (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R⁻¹ * eLpNorm (W1p.value u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨CK, δ, hδ, hK⟩ :=
    existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  obtain ⟨c, hc, hcut⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ (y : E) {r r' : ℝ}, 0 ≤ r → r < r' →
      ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (closedBall y r) ∧ tsupport ψ ⊆ ball y r' ∧ ∀ x, ‖∇ ψ x‖ ≤ c / (r' - r) :=
    exists_forall_contDiff_cutoff_ball
  obtain ⟨Ca, hCa, habs⟩ :=
    exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2) (by norm_num) (by norm_num) 1
  set Λ := max Lam 0
  set α : ℝ := Λ * c + (4 + 2 * CK * Λ * c)
  refine ⟨(Ca * CK * (2 * α + (1 + c) + 1)).toNNReal, δ, hδ,
    fun {a r₀} hr₀ ham hell hη {Ω x₀ R} hRr hball u G f hG hf hu => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (by linarith), Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  have hbd (x : E) : ‖matrixBilinearForm (a x)‖ ≤ Λ :=
    (hell.opNorm_matrixBilinearForm_le (mem_univ x)).trans (le_max_left _ _)
  -- The step between concentric balls, and absorption.
  have hstep (s t : ℝ) (hs : R / 2 ≤ s) (hst : s < t) (htR : t ≤ R) :=
    toReal_eLpNorm_gradient_ball_le_step hp_top ham hbd (le_max_right _ _) hball hG hf hu hc hcut
      hRr (fun hκ w H F hH hF heq => (hK hr₀ hκ ham hell hη H F hH hF).2 w heq) (by linarith)
      hst htR
  have hΩR : volume.restrict (ball x₀ R) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hball le_rfl
  have hXf (σ : ℝ) (hσ : σ ≤ R) :
      eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ σ)) ≠ ⊤ :=
    ((Lp.memLp (W1p.gradient u)).mono_measure
      ((Measure.restrict_mono (ball_subset_ball hσ) le_rfl).trans hΩR)).eLpNorm_ne_top
  have hbdd : BddAbove ((fun σ => (eLpNorm (W1p.gradient u) p
      (volume.restrict (ball x₀ σ))).toReal) '' Icc (R / 2) R) := by
    refine ⟨(eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R))).toReal, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact ENNReal.toReal_mono (hXf R le_rfl)
      (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball hσ.2) le_rfl))
  have hX := habs (by linarith) (by positivity) (by positivity) hbdd hstep
  rw [show R - R / 2 = R / 2 by ring, Real.rpow_neg_one, inv_div] at hX
  -- Back to `ℝ≥0∞`.
  have hK0 : 0 ≤ Ca * CK * (2 * α + (1 + c) + 1) := by positivity
  have hGf := hG.eLpNorm_ne_top
  have hff := hf.eLpNorm_ne_top
  have hUf := ((Lp.memLp (W1p.value u)).mono_measure hΩR).eLpNorm_ne_top
  refine (ENNReal.toReal_le_toReal (hXf _ (by linarith)) (by finiteness)).1 ?_
  simp (disch := first | assumption | positivity | finiteness) only [ENNReal.toReal_mul,
    ENNReal.toReal_add, ENNReal.toReal_ofReal, ENNReal.coe_toReal, Real.coe_toNNReal _ hK0]
  exact hX.trans (mul_add_le_mul_add_add hCa.le CK.coe_nonneg (by positivity) (by positivity) hR
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- **The interior `W^{1,p}` estimate for coefficients of vanishing mean oscillation,
`1 < p < ∞`.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`, depending only on `n`,
`p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`,
uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose operators `a(x)` have
vanishing mean oscillation. Then there is a radius `r₀ > 0` such that every `u ∈ W^{1,p}(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω` satisfies, on every ball `B(x₀, R) ⊆ Ω` with `R ≤ r₀`
and `f, G ∈ Lᵖ(B(x₀, R))`,

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u‖_{Lᵖ(B(x₀, R))})`.

The radius depends on `a` only through its VMO modulus; see
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p`. -/
theorem exists_eLpNorm_gradient_ball_le_of_memVMO_of_w1p {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G p (volume.restrict (ball x₀ R)) → MemLp f p (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R⁻¹ * eLpNorm (W1p.value u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨hbmo, hlim⟩ := memVMO_iff_tendsto.1 hvmo
  -- The VMO modulus is below `δ` on `(0, r₁)`.
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  have hr₁' : 0 < r₁ := hr₁
  exact ⟨r₁ / 2, by positivity, hmain (by positivity)
    (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hbmo.locallyIntegrable.aestronglyMeasurable)
    hell (hsub ⟨by positivity, by linarith⟩).le⟩

end PDE

end TauCeti
