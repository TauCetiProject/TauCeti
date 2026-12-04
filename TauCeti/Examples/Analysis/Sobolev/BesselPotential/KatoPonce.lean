/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.W1p.Product
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Checks for the product and commutator estimates at integer orders

The tame product estimate and the Kato–Ponce commutator estimate on the Bessel-potential spaces
`Hˢ = J^{-s} L²`, for `s > 0`,

`‖f g‖_{Hˢ} ≤ C (‖f‖_∞ ‖g‖_{Hˢ} + ‖f‖_{Hˢ} ‖g‖_∞)`,
`‖J^s (f g) - f J^s g‖₂ ≤ C (‖∇f‖_∞ ‖J^{s-1} g‖₂ + ‖J^s f‖₂ ‖g‖_∞)`

(`TemperedDistribution.exists_norm_toBesselPotentialSpace_smul_le`,
`TemperedDistribution.exists_besselPotential_smul_eq_and_norm_sub_smul_le`), are proved by
paraproducts and come with unspecified constants. At the integer orders `s = 1` and `s = 2` the
same shapes follow from the Leibniz rule alone, with explicit constants, when the Bessel potentials
are replaced by derivatives.

* **`s = 1`: the product estimate.** For `u, v ∈ H¹(E) = W^{1,2}(E)` with `|u| ≤ R` and `|v| ≤ S`,
  the product `u v` lies in `H¹(E)` with `∇(u v) = u ∇v + v ∇u` and
  `‖u v‖_{W^{1,2}} ≤ R ‖v‖_{W^{1,2}} + ‖u‖_{W^{1,2}} S`, so `C = 1` for the norm
  `(‖u‖₂² + ‖∇u‖₂²)^{1/2}`, which is equivalent to the norm of `H¹`. This is
  `TauCeti.W1p.exists_value_gradient_ae_eq_mul_and_norm_le_of_ae_bound` at `p = 2` on the whole
  space.
* **`s = 2`: the commutator with the Laplacian.** With `J²` replaced by `Δ`, the commutator of `Δ`
  with multiplication by a scalar function `f` is a first-order operator,

  `Δ (f g) - f Δg = (Δf) g + 2 ∂_{∇f} g`,

  which for scalar `g` is `g Δf + 2 ⟪∇f, ∇g⟫`. Hence
  `‖Δ (f g) - f Δg‖_p ≤ 2 ‖∇f‖_∞ ‖∇g‖_p + ‖Δf‖_p ‖g‖_∞`
  (`TauCeti.eLpNorm_laplacian_smul_sub_smul_laplacian_le`): no more than one derivative falls on
  `g`, and no more than two on `f`, as on the right-hand side of the Kato–Ponce estimate.
* **`s = 2` on `H²`.** The same identity holds in the weak sense for locally square-integrable
  functions whose weak gradients have locally square-integrable weak derivatives
  (`TauCeti.HasWeakFDerivOn.integral_laplacian_smul_mul_eq`): the distributional Laplacian of
  `f g` is `f tr D²g + g tr D²f + 2 ⟪∇f, ∇g⟫`. For `f, g ∈ H²(E) = W^{2,2}(E)` with `∇f` and `g`
  essentially bounded, the commutator `g Δf + 2 ⟪∇f, ∇g⟫` therefore satisfies
  `‖g Δf + 2 ⟪∇f, ∇g⟫‖₂ ≤ ‖g‖_∞ ‖Δf‖₂ + 2 ‖∇f‖_∞ ‖∇g‖₂`, where `Δ` is the trace of the weak Hessian.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* L. Grafakos and S. Oh, *The Kato–Ponce inequality*, Comm. Partial Differential Equations **39**
  (2014), 1128–1157.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Gradient Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### `s = 1`: the product estimate in `H¹` with constant `1` -/

/-- The `s = 1` product estimate in `H¹(E) = W^{1,2}(E)`: the product of two bounded elements is
in `H¹(E)`, with constant `1` for the graph norm. -/
example (u v : W1p (volume : Measure E) ⊤ 2) {R S : ℝ}
    (hu : ∀ᵐ x ∂volume, ‖W1p.value u x‖ ≤ R) (hv : ∀ᵐ x ∂volume, ‖W1p.value v x‖ ≤ S) :
    ∃ w : W1p (volume : Measure E) ⊤ 2,
      (W1p.value w : E → ℝ) =ᵐ[volume] (fun x ↦ W1p.value u x * W1p.value v x) ∧
      ‖w‖ ≤ R * ‖v‖ + ‖u‖ * S := by
  obtain ⟨w, hw, -, hwn⟩ := W1p.exists_value_gradient_ae_eq_mul_and_norm_le_of_ae_bound
    (by norm_num) u v (by simpa using hu) (by simpa using hv)
  exact ⟨w, by simpa using hw, hwn⟩

/-! ### `s = 2`: the commutator of the Laplacian with a multiplication -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The commutator of `Δ` with multiplication by a scalar `C²` function `f`, applied to a scalar
`C²` function `g`: `Δ (f g) - f Δg = g Δf + 2 ⟪∇f, ∇g⟫`. -/
example {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x - f x * Δ g x = g x * Δ f x + 2 * inner ℝ (∇ f x) (∇ g x) := by
  rw [hf.laplacian_fun_mul hg]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- An `Lᵖ` bound from the pointwise bound `‖c‖ ≤ M ‖u‖ + L ‖v‖` almost everywhere. -/
private theorem eLpNorm_le_of_ae_norm_le {G H₁ H₂ : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] {μ : Measure E} {c : E → G} {u : E → H₁}
    {v : E → H₂} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hc : AEStronglyMeasurable c μ) (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) (h : ∀ᵐ x ∂μ, ‖c x‖ ≤ M * ‖u x‖ + L * ‖v x‖) :
    eLpNorm c p μ ≤ ENNReal.ofReal M * eLpNorm u p μ + ENNReal.ofReal L * eLpNorm v p μ := by
  calc eLpNorm c p μ ≤ eLpNorm (fun x ↦ M * ‖u x‖ + L * ‖v x‖) p μ := eLpNorm_mono_ae_real hc h
    _ ≤ eLpNorm (fun x ↦ M * ‖u x‖) p μ + eLpNorm (fun x ↦ L * ‖v x‖) p μ :=
        eLpNorm_add_le (f := fun x ↦ M * ‖u x‖) (g := fun x ↦ L * ‖v x‖) hp
    _ = ENNReal.ofReal M * eLpNorm u p μ + ENNReal.ofReal L * eLpNorm v p μ := by
      have e₁ : (fun x ↦ M * ‖u x‖) = M • fun x ↦ ‖u x‖ := by
        ext
        rw [Pi.smul_apply, smul_eq_mul]
      have e₂ : (fun x ↦ L * ‖v x‖) = L • fun x ↦ ‖v x‖ := by
        ext
        rw [Pi.smul_apply, smul_eq_mul]
      rw [e₁, e₂, eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm _ hu, eLpNorm_norm _ hv,
        Real.eNorm_of_nonneg hM, Real.eNorm_of_nonneg hL]

/-- **The commutator of the Laplacian with a multiplication.** Let `f : E → ℝ` and `g : E → F`
be of class `C²`, with `‖∇f‖ ≤ K` and `‖g‖ ≤ M` everywhere. For every measure `μ` and `1 ≤ p`,
the commutator `Δ (f g) - f Δg = (Δf) g + 2 ∂_{∇f} g` satisfies

`‖Δ (f g) - f Δg‖_p ≤ M ‖Δf‖_p + 2 K ‖∇g‖_p`,

the Kato–Ponce estimate at `s = 2` with `J²` replaced by `Δ`. -/
theorem eLpNorm_laplacian_smul_sub_smul_laplacian_le {f : E → ℝ} {g : E → F}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {K M : ℝ} (hfK : ∀ x, ‖∇ f x‖ ≤ K)
    (hgM : ∀ x, ‖g x‖ ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure E) :
    eLpNorm (fun x ↦ Δ (fun y ↦ f y • g y) x - f x • Δ g x) p μ ≤
      ENNReal.ofReal M * eLpNorm (Δ f) p μ + ENNReal.ofReal (2 * K) * eLpNorm (fderiv ℝ g) p μ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgM 0)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hfK 0)
  have hΔf : AEStronglyMeasurable (Δ f) μ := hf.continuous_laplacian.aestronglyMeasurable
  have hDg : AEStronglyMeasurable (fderiv ℝ g) μ :=
    (hg.continuous_fderiv (by norm_num)).aestronglyMeasurable
  -- The pointwise bound `‖(Δf) g + 2 ∂_{∇f} g‖ ≤ M |Δf| + 2 K ‖∇g‖`.
  have hpt : ∀ x, ‖Δ (fun y ↦ f y • g y) x - f x • Δ g x‖ ≤
      M * ‖Δ f x‖ + 2 * K * ‖fderiv ℝ g x‖ := fun x ↦ by
    rw [hf.contDiffAt.laplacian_fun_smul hg.contDiffAt,
      show ∀ a b c : F, a + b + c - a = c + b from fun a b c ↦ by abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _)
    · have h := ((fderiv ℝ g x).le_opNorm (∇ f x)).trans
        (mul_le_mul_of_nonneg_left (hfK x) (norm_nonneg _))
      rw [norm_smul, Real.norm_two]
      linarith
  exact eLpNorm_le_of_ae_norm_le hM (by positivity) hp ((hf.smul hg).continuous_laplacian.sub
    (hf.continuous.smul hg.continuous_laplacian)).aestronglyMeasurable hΔf hDg
    (Filter.Eventually.of_forall hpt)

/-! ### `s = 2` on `H²`: the commutator in the weak sense -/

/-- **The weak Leibniz rule for the Laplacian.** Let `f` and `g` have weak gradients `a` and `b`
on `Ω`, and let `a` and `b` have weak derivatives `A` and `B` there, with `f`, `g`, `a`, `b`, `A`
and `B` locally square-integrable on `Ω`, as for elements of `H²(Ω) = W^{2,2}(Ω)`. Then the
distributional Laplacian of `f g` is `f tr B + g tr A + 2 ⟪a, b⟫`: for every test function `φ`
on `Ω`, `∫ Δφ • (f g) = ∫ φ • (f tr B + (g tr A + 2 ⟪a, b⟫))`. -/
theorem HasWeakFDerivOn.integral_laplacian_smul_mul_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {f g : E → ℝ} {a b : E → E} {A B : E → E →L[ℝ] E}
    (hf : HasWeakFDerivOn μ Ω f fun x ↦ innerSL ℝ (a x)) (ha : HasWeakFDerivOn μ Ω a A)
    (hg : HasWeakFDerivOn μ Ω g fun x ↦ innerSL ℝ (b x)) (hb : HasWeakFDerivOn μ Ω b B)
    (hf₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp f 2 (μ.restrict K))
    (ha₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp a 2 (μ.restrict K))
    (hA₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp A 2 (μ.restrict K))
    (hg₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp g 2 (μ.restrict K))
    (hb₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp b 2 (μ.restrict K))
    (hB₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp B 2 (μ.restrict K)) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • (f x * g x) ∂μ =
      ∫ x, (φ : E → ℝ) x • (f x * LinearMap.trace ℝ E (B x) +
        (g x * LinearMap.trace ℝ E (A x) + 2 * ⟪a x, b x⟫_ℝ)) ∂μ := by
  have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 1 := ENNReal.inv_two_add_inv_two.le
  have hinner : ∀ c : E → E, (∀ K, IsCompact K → K ⊆ Ω → MemLp c 2 (μ.restrict K)) →
      ∀ K, IsCompact K → K ⊆ Ω → MemLp (fun x ↦ innerSL ℝ (c x)) 2 (μ.restrict K) :=
    fun c hc K hK hKΩ ↦ (innerSL ℝ).comp_memLp' (hc K hK hKΩ)
  -- The weak gradient of `f g` is `f b + g a`.
  have hfg : HasWeakFDerivOn μ Ω (fun x ↦ f x * g x)
      fun x ↦ innerSL ℝ (f x • b x + g x • a x) := by
    have h := hf.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top h2 h2 h2 hg hf₂
      (hinner a ha₂) hg₂ (hinner b hb₂)
    simp only [ContinuousLinearMap.mul_apply'] at h
    refine h.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
    ext y
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply, add_apply,
      ContinuousLinearMap.precompL_apply, coe_innerSL_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.comp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  -- The weak derivative of `f b + g a` is `b ⊗ a + f B + a ⊗ b + g A`.
  have hgrad : HasWeakFDerivOn μ Ω (fun x ↦ f x • b x + g x • a x) fun x ↦
      rankOne ℝ (b x) (a x) + f x • B x + (rankOne ℝ (a x) (b x) + g x • A x) := by
    have h₁ := hf.bilin_of_memLp (ContinuousLinearMap.lsmul ℝ ℝ) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top h2 h2 h2 hb hf₂
      (hinner a ha₂) hb₂ hB₂
    have h₂ := hg.bilin_of_memLp (ContinuousLinearMap.lsmul ℝ ℝ) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top h2 h2 h2 ha hg₂
      (hinner b hb₂) ha₂ hA₂
    simp only [ContinuousLinearMap.lsmul_apply] at h₁ h₂
    refine (h₁.add h₂).congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
    ext y
    simp [rankOne_apply]
  rw [hfg.integral_laplacian_smul_eq_integral_smul_trace hgrad φ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, InnerProductSpace.trace_rankOne, smul_eq_mul, real_inner_comm (a x)]
  ring

/-- The commutator at `s = 2` on `H²(E) = W^{2,2}(E)`, with `J²` replaced by the weak Laplacian
`Δ = tr D²`: for `f, g ∈ H²(E)`, `Δ (f g) - f Δg = g Δf + 2 ⟪∇f, ∇g⟫` in the sense of
distributions, and if `‖∇f‖ ≤ K` and `|g| ≤ M` almost everywhere, then
`‖g Δf + 2 ⟪∇f, ∇g⟫‖₂ ≤ M ‖Δf‖₂ + 2 K ‖∇g‖₂`. -/
example (f g : Wkp (volume : Measure E) ⊤ 2 2) {K M : ℝ}
    (hfK : ∀ᵐ x ∂volume, ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f) x‖ ≤ K)
    (hgM : ∀ᵐ x ∂volume, ‖Wkp.value 2 g x‖ ≤ M) :
    (∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, Δ (φ : E → ℝ) x • (Wkp.value 2 f x * Wkp.value 2 g x) =
        ∫ x, (φ : E → ℝ) x • (Wkp.value 2 f x * LinearMap.trace ℝ E (Wkp.iteratedGradient 1 g x) +
          (Wkp.value 2 g x * LinearMap.trace ℝ E (Wkp.iteratedGradient 1 f x) +
            2 * ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f) x,
              Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g) x⟫_ℝ))) ∧
    eLpNorm (fun x ↦ Wkp.value 2 g x * LinearMap.trace ℝ E (Wkp.iteratedGradient 1 f x) +
        2 * ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f) x,
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g) x⟫_ℝ) 2 volume ≤
      ENNReal.ofReal M * eLpNorm (fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 f x))
        2 volume +
      ENNReal.ofReal (2 * K) * eLpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g)) 2 volume := by
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  -- The values, gradients and weak Hessians are locally square-integrable.
  have hloc : ∀ {G : Type _} [NormedAddCommGroup G] (u : Lp G 2 ((volume : Measure E).restrict
      ((⊤ : Opens E) : Set E))) (K : Set E), IsCompact K → K ⊆ (⊤ : Opens E) →
      MemLp u 2 (volume.restrict K) := fun u _ _ hK ↦
    (Lp.memLp u).mono_measure (Measure.restrict_mono hK le_rfl)
  have hlocℝ : ∀ (u : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
      (K : Set E), IsCompact K → K ⊆ (⊤ : Opens E) → MemLp u 2 (volume.restrict K) :=
    fun u _ _ hK ↦ (Lp.memLp u).mono_measure (Measure.restrict_mono hK le_rfl)
  refine ⟨fun φ ↦ ?_, ?_⟩
  · rw [Wkp.value_succ 1 f, Wkp.value_succ 1 g]
    exact HasWeakFDerivOn.integral_laplacian_smul_mul_eq
      (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 f)) (Wkp.hasWeakFDerivOn_iteratedGradient 0 f)
      (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 g)) (Wkp.hasWeakFDerivOn_iteratedGradient 0 g)
      (hlocℝ _) (hloc _) (hloc _) (hlocℝ _) (hloc _) (hloc _) φ
  have hM : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hgM.exists
    exact (norm_nonneg _).trans hx
  have hK : 0 ≤ K := by
    obtain ⟨x, hx⟩ := hfK.exists
    exact (norm_nonneg _).trans hx
  have hT : AEStronglyMeasurable (fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 f x))
      volume := by
    simpa only [hμ] using (Lp.aestronglyMeasurable (Wkp.value 0 (Wkp.laplacianL 0 f))).congr
      (Wkp.value_laplacianL_zero_ae_eq_trace f)
  have hg : AEStronglyMeasurable (Wkp.value 2 g) volume := by
    simpa only [hμ] using Lp.aestronglyMeasurable (Wkp.value 2 g)
  have ha : AEStronglyMeasurable (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f)) volume := by
    simpa only [hμ] using Lp.aestronglyMeasurable (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f))
  have hb : AEStronglyMeasurable (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g)) volume := by
    simpa only [hμ] using Lp.aestronglyMeasurable (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g))
  refine eLpNorm_le_of_ae_norm_le hM (by positivity) one_le_two ((hg.mul hT).add
    ((ha.inner hb).const_mul 2)) hT hb ?_
  filter_upwards [hfK, hgM] with x hx₁ hx₂
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx₂ (norm_nonneg _)
  · rw [norm_mul, Real.norm_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) zero_le_two
    exact mul_le_mul_of_nonneg_right hx₁ (norm_nonneg _)

end TauCeti
