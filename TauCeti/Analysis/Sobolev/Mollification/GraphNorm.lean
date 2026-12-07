/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Convolution.Derivative
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

/-!
# Smooth approximation in the graph norms of constant-coefficient operators

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and let
`X, Y` be real Banach spaces. A constant-coefficient differential operator from `X`-valued to
`Y`-valued functions is a finite sum `A u = ∑ⱼ cⱼ (Dⁿʲ u (vⱼ))` of iterated directional derivatives
`Dⁿʲ u (vⱼ)`, each followed by a continuous linear map `cⱼ : X →L[ℝ] Y`. Scalar coefficients are
the case `cⱼ = aⱼ • id`, and operator coefficients allow systems. For a locally integrable `f`, a
function `g` is `A f` in the sense of distributions when, for every smooth compactly supported
real test function `φ`,

  `∫ φ • g = ∑ⱼ (-1) ^ nⱼ • cⱼ (∫ Dⁿʲ φ (vⱼ) • f)`.

The main theorem (`MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_graph`)
says that for `1 ≤ p < ∞` every `f ∈ Lᵖ(E; X)` is the `Lᵖ` limit of smooth compactly supported
functions `uₖ` such that `A uₖ → A f` in `Lᵖ` for **every** such operator `A` for which the
distribution `A f` lies in `Lᵖ`. No intermediate derivative of `f` needs to exist, and the
sequence does not depend on `A`: approximating in the graph norm of a family of operators, such
as all partial derivatives through order `k`, is a special case.

The scalar form (`MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_graph_smul`)
treats a family of operators `Aᵢ u = ∑ⱼ cᵢⱼ • Dⁿʲ u (vⱼ)` with coefficients in `𝕜 = ℝ` or `ℂ`,
tested against `𝕜`-valued functions.

The proof mollifies, then cuts off. Mollification commutes with constant-coefficient operators in
the distributional sense
(`MeasureTheory.LocallyIntegrable.sum_iteratedFDeriv_convolution_eq_convolution`): pairing the
distributional identity with the test function `y ↦ ρ (x - y)` gives `A (ρ ⋆ f) = ρ ⋆ A f`. The
mollification `ρ ⋆ f` is smooth with every derivative in `Lᵖ`
(`HasCompactSupport.memLp_iteratedFDeriv_convolution_left`), so a diagonal choice of expanding
cutoffs approximates the mollifications in every derivative
(`TauCeti.exists_seq_contDiff_hasCompactSupport_tendsto_eLpNorm_iteratedFDeriv_sub`), and this
serves all operators at once.

## Main declarations

* `MeasureTheory.LocallyIntegrable.sum_iteratedFDeriv_convolution_eq_convolution`: mollification
  commutes with a constant-coefficient operator applied in the sense of distributions.
* `MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_graph`: simultaneous smooth
  compactly supported approximation in the graph norms of all constant-coefficient operators.
* `MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_graph_smul`: the same for a
  family of operators with scalar coefficients.

## References

* L. C. Evans, *Partial Differential Equations*, §5.3 (approximation by mollification and cutoff,
  for scalar Sobolev functions).
-/

public section

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff ENNReal Topology

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace MeasureTheory.LocallyIntegrable

/-- **Mollification commutes with constant-coefficient operators.** Let `f` be locally integrable
and let `g = ∑ⱼ cⱼ (Dⁿʲ f (vⱼ))` in the sense of distributions:
`∫ φ • g = ∑ⱼ (-1) ^ nⱼ • cⱼ (∫ Dⁿʲ φ (vⱼ) • f)` for every smooth compactly supported real `φ`.
Then for every smooth compactly supported real `ρ` the classical derivatives of `ρ ⋆ f` satisfy
`∑ⱼ cⱼ (Dⁿʲ (ρ ⋆ f) x (vⱼ)) = (ρ ⋆ g) x` at every point `x`. -/
theorem sum_iteratedFDeriv_convolution_eq_convolution {N : ℕ} {n : Fin N → ℕ}
    {v : (j : Fin N) → Fin (n j) → E} {c : Fin N → X →L[ℝ] Y} {f : E → X} {g : E → Y}
    (hf : LocallyIntegrable f μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • g x ∂μ =
        ∑ j, (-1 : ℝ) ^ n j • c j (∫ x, iteratedFDeriv ℝ (n j) φ x (v j) • f x ∂μ))
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (x : E) :
    ∑ j, c j (iteratedFDeriv ℝ (n j) (ρ ⋆[lsmul ℝ ℝ, μ] f) x (v j)) =
      (ρ ⋆[lsmul ℝ ℝ, μ] g) x := by
  have hψ : ContDiff ℝ ∞ fun y => ρ (x - y) := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport fun y => ρ (x - y) :=
    hρc.comp_homeomorph (Homeomorph.subLeft x)
  rw [convolution_lsmul_swap, hw _ hψ hψc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hρc.iteratedFDeriv_convolution_left_apply _ hρ hf (by exact_mod_cast le_top),
    convolution_lsmul_swap]
  simp only [TauCeti.iteratedFDeriv_comp_const_sub, smul_apply, smul_eq_mul, mul_smul,
    integral_smul, map_smul]
  rw [smul_smul, ← mul_pow]
  norm_num

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.MemLp

/-- If the derivatives of `u k` approach those of the mollifications `ρₖ ⋆ f` in `Lᵖ`, for
mollifiers `ρₖ` of shrinking support, then `A (u k) → g` in `Lᵖ` for every constant-coefficient
operator `A` with `A f = g ∈ Lᵖ` in the sense of distributions. -/
private theorem tendsto_eLpNorm_sum_iteratedFDeriv_sub [CompleteSpace Y] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : E → X} (hf : MemLp f p μ) {φ : ℕ → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0)) {u : ℕ → E → X}
    (hu : ∀ k, ContDiff ℝ ∞ (u k))
    (herr : ∀ i, Tendsto (fun k ↦ eLpNorm (iteratedFDeriv ℝ i (u k) -
      iteratedFDeriv ℝ i ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] f)) p μ) atTop (𝓝 0))
    {N : ℕ} (n : Fin N → ℕ) (v : (j : Fin N) → Fin (n j) → E) (c : Fin N → X →L[ℝ] Y)
    {g : E → Y} (hg : MemLp g p μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • g x ∂μ =
        ∑ j, (-1 : ℝ) ^ n j • c j (∫ x, iteratedFDeriv ℝ (n j) φ x (v j) • f x ∂μ)) :
    Tendsto (fun k => eLpNorm
      ((fun x => ∑ j, c j (iteratedFDeriv ℝ (n j) (u k) x (v j))) - g) p μ) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  set F : ℕ → E → X := fun k ↦ (φ k).normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hF (k : ℕ) : ContDiff ℝ ∞ (F k) :=
    (φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (φ k).contDiff_normed
      (hf.locallyIntegrable hp1)
  -- `L j` evaluates a multilinear map at `v j` and then applies `c j`.
  let L : (j : Fin N) → ContinuousMultilinearMap ℝ (fun _ : Fin (n j) => E) X →L[ℝ] Y :=
    fun j ↦ (c j).comp (ContinuousMultilinearMap.apply ℝ _ X (v j))
  -- Split `A (u k) - g` into the cutoff errors and the mollification error `ρₖ ⋆ g - g`.
  have hsplit (k : ℕ) : (fun x => ∑ j, c j (iteratedFDeriv ℝ (n j) (u k) x (v j))) - g =
      ∑ j, (fun x => L j ((iteratedFDeriv ℝ (n j) (u k) - iteratedFDeriv ℝ (n j) (F k)) x)) +
        ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] g - g) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    rw [← (hf.locallyIntegrable hp1).sum_iteratedFDeriv_convolution_eq_convolution hw
      (φ k).contDiff_normed (φ k).hasCompactSupport_normed x]
    simp only [L, coe_comp, Function.comp_apply, ContinuousMultilinearMap.apply_apply,
      map_sub, Finset.sum_sub_distrib]
    abel
  have hL (j : Fin N) (k : ℕ) :
      eLpNorm (fun x => L j ((iteratedFDeriv ℝ (n j) (u k) - iteratedFDeriv ℝ (n j) (F k)) x))
        p μ ≤ ‖L j‖ₑ *
          eLpNorm (iteratedFDeriv ℝ (n j) (u k) - iteratedFDeriv ℝ (n j) (F k)) p μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p ((L j).continuous.comp
      (((hu k).continuous_iteratedFDeriv (by exact_mod_cast le_top)).sub
        ((hF k).continuous_iteratedFDeriv (by exact_mod_cast le_top)))).aestronglyMeasurable
      (.of_forall fun x ↦ (L j).le_opENorm _)
  have hlim : Tendsto (fun k ↦ ∑ j, ‖L j‖ₑ *
      eLpNorm (iteratedFDeriv ℝ (n j) (u k) - iteratedFDeriv ℝ (n j) (F k)) p μ +
        eLpNorm ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] g - g) p μ) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum _ fun j _ ↦
      ENNReal.Tendsto.const_mul (herr (n j)) (.inr eNorm_ne_top)).add
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub hp hφ hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun k ↦ ?_
  rw [hsplit]
  exact (eLpNorm_add_le hp1).trans (add_le_add_left ((eLpNorm_sum_le hp1).trans
    (Finset.sum_le_sum fun j _ ↦ hL j k)) _)

/-- **Smooth approximation in the graph norms of constant-coefficient operators.** Let
`1 ≤ p < ∞` and `f ∈ Lᵖ(E; X)`. There are smooth compactly supported `uₖ` with `uₖ → f` in `Lᵖ`
such that, for every constant-coefficient operator `A u = ∑ⱼ cⱼ (Dⁿʲ u (vⱼ))` and every
`g ∈ Lᵖ(E; Y)` that equals `A f` in the sense of distributions,
`∫ φ • g = ∑ⱼ (-1) ^ nⱼ • cⱼ (∫ Dⁿʲ φ (vⱼ) • f)` for all smooth compactly supported real `φ`,
also `A uₖ → g` in `Lᵖ`. The sequence does not depend on the operator. -/
theorem exists_seq_contDiff_hasCompactSupport_tendsto_graph [CompleteSpace X] [CompleteSpace Y]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : E → X} (hf : MemLp f p μ) :
    ∃ u : ℕ → E → X, (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k)) ∧
      Tendsto (fun k => eLpNorm (u k - f) p μ) atTop (𝓝 0) ∧
      ∀ {N : ℕ} (n : Fin N → ℕ) (v : (j : Fin N) → Fin (n j) → E) (c : Fin N → X →L[ℝ] Y)
        {g : E → Y}, MemLp g p μ →
        (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ x, φ x • g x ∂μ =
            ∑ j, (-1 : ℝ) ^ n j • c j (∫ x, iteratedFDeriv ℝ (n j) φ x (v j) • f x ∂μ)) →
        Tendsto (fun k => eLpNorm
          ((fun x => ∑ j, c j (iteratedFDeriv ℝ (n j) (u k) x (v j))) - g) p μ) atTop (𝓝 0) := by
  -- Mollify with bumps of radius `1 / (k + 1)`, then cut off diagonally.
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u, hu, herr⟩ :=
    TauCeti.exists_seq_contDiff_hasCompactSupport_tendsto_eLpNorm_iteratedFDeriv_sub hp
    (f := fun k ↦ (φ k).normed μ ⋆[lsmul ℝ ℝ, μ] f)
    (fun k ↦ (φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ k).contDiff_normed (hf.locallyIntegrable hp1))
    (fun k i ↦ (φ k).hasCompactSupport_normed.memLp_iteratedFDeriv_convolution_left _
      (φ k).contDiff_normed (by exact_mod_cast le_top) hp1 hf)
  refine ⟨u, hu, ?_, fun n v c g hg hw ↦
    tendsto_eLpNorm_sum_iteratedFDeriv_sub hp1 hp hf hφ (fun k ↦ (hu k).1) herr n v c hg hw⟩
  -- Convergence in `Lᵖ` is the case of the identity operator.
  simpa using tendsto_eLpNorm_sum_iteratedFDeriv_sub hp1 hp hf hφ (fun k ↦ (hu k).1) herr
    (N := 1) (fun _ ↦ 0) (fun _ ↦ isEmptyElim) (fun _ ↦ ContinuousLinearMap.id ℝ X) hf
    (fun ψ _ _ ↦ by simp)

/-- **Smooth approximation in the graph norms of scalar constant-coefficient operators.** Let
`1 ≤ p < ∞`, let `X` be a Banach space over `𝕜 = ℝ` or `ℂ` and `f ∈ Lᵖ(E; X)`. Consider a family
of operators `Aᵢ u = ∑ⱼ cᵢⱼ • Dⁿʲ u (vⱼ)` with scalar coefficients `cᵢⱼ ∈ 𝕜`, and suppose each
`Aᵢ f` is a function `gᵢ ∈ Lᵖ` in the sense of distributions against `𝕜`-valued tests:
`∫ φ • gᵢ = ∫ (∑ⱼ (-1) ^ nⱼ cᵢⱼ Dⁿʲ φ (vⱼ)) • f` for every smooth compactly supported
`φ : E → 𝕜`. Then there are smooth compactly supported `uₖ` with `uₖ → f` and `Aᵢ uₖ → gᵢ` in
`Lᵖ` for every `i`. -/
theorem exists_seq_contDiff_hasCompactSupport_tendsto_graph_smul {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {ι : Type*} {N : ℕ} (n : Fin N → ℕ) (v : (j : Fin N) → Fin (n j) → E)
    (c : ι → Fin N → 𝕜) {f : E → X} {g : ι → E → X} (hf : MemLp f p μ)
    (hg : ∀ i, MemLp (g i) p μ)
    (hw : ∀ i (φ : E → 𝕜), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • g i x ∂μ =
        ∫ x, (∑ j, (-1) ^ n j * c i j * iteratedFDeriv ℝ (n j) φ x (v j)) • f x ∂μ) :
    ∃ u : ℕ → E → X, (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k)) ∧
      Tendsto (fun k => eLpNorm (u k - f) p μ) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm
        ((fun x => ∑ j, c i j • iteratedFDeriv ℝ (n j) (u k) x (v j)) - g i) p μ) atTop (𝓝 0) := by
  obtain ⟨u, hu, hlim, hA⟩ := hf.exists_seq_contDiff_hasCompactSupport_tendsto_graph (Y := X) hp1 hp
  refine ⟨u, hu, hlim, fun i ↦ ?_⟩
  -- Apply the operator form with the coefficients `cᵢⱼ • id`, testing only real `ψ`.
  refine (hA n v (fun j ↦ lsmul ℝ 𝕜 (c i j)) (hg i) fun ψ hψ hψc ↦ ?_).congr fun k ↦ by
    simp only [lsmul_apply]
  have hD (m : ℕ) (w : Fin m → E) (x : E) :
      iteratedFDeriv ℝ m (fun y ↦ (ψ y : 𝕜)) x w = (iteratedFDeriv ℝ m ψ x w : 𝕜) := by
    rw [show (fun y ↦ (ψ y : 𝕜)) = RCLike.ofRealCLM ∘ ψ by ext; simp [RCLike.ofRealCLM_apply],
      (RCLike.ofRealCLM (K := 𝕜)).iteratedFDeriv_comp_left (hψ.contDiffAt (x := x)) (i := m)
        (by exact_mod_cast le_top)]
    simp
  have hint (j : Fin N) : Integrable (fun x ↦ iteratedFDeriv ℝ (n j) ψ x (v j) • f x) μ :=
    (hf.locallyIntegrable hp1).integrable_smul_left_of_hasCompactSupport
      ((ContinuousMultilinearMap.apply ℝ _ ℝ (v j)).continuous.comp
        (hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)))
      ((hψc.iteratedFDeriv (n j)).comp_left
        (g := fun M : ContinuousMultilinearMap ℝ (fun _ : Fin (n j) ↦ E) ℝ ↦ M (v j)) (by simp))
  have h := hw i (fun y ↦ (ψ y : 𝕜)) ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp hψ)
    (hψc.comp_left RCLike.ofReal_zero)
  simp only [hD] at h
  calc ∫ x, ψ x • g i x ∂μ = ∫ x, (ψ x : 𝕜) • g i x ∂μ := by
        simp_rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    _ = ∫ x, ∑ j, ((-1) ^ n j * c i j) • (iteratedFDeriv ℝ (n j) ψ x (v j) • f x) ∂μ := by
        simp_rw [h, Finset.sum_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    _ = ∑ j, ((-1) ^ n j * c i j) • ∫ x, iteratedFDeriv ℝ (n j) ψ x (v j) • f x ∂μ := by
        rw [integral_finsetSum _ fun j _ ↦ ?_]
        · simp_rw [integral_smul]
        · exact (hint j).smul _
    _ = _ := by
        simp [lsmul_apply, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) ((-1 : ℝ) ^ _)]

end MeasureTheory.MemLp
