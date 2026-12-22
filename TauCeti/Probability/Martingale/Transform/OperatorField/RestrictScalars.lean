/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.LpExtension
import TauCeti.Probability.Martingale.Convergence.Generated

/-!
# Extensions of transforms with scalar-linear coefficients

Let `ℱ` be a filtration indexed by `ℤ` that generates the σ-algebra of `Ω`, with σ-finite
levels, and let `1 < p < ∞`. A bound on the martingale transform on finite tests extends it to a
unique real-linear operator `T` on `Lᵖ`
(`TauCeti.exists_Lp_extension_martingaleTransform_of_iSup_eq`). Here
`E` and `Y` are also vector spaces over a second normed field `𝕜`, typically `ℂ`, and the
coefficients `z` and `v j` are `𝕜`-linear. The transform of `c • g` is then `c` times the transform
of `g`, so `T (c • u) = c • T u` on the terminal values of finite tests, and by density and
continuity on all of `Lᵖ`. In other words, `T` is `𝕜`-linear.

* `TauCeti.map_smul_of_ae_eq_martingaleTransform`: a continuous real-linear operator on `Lᵖ` that
  agrees with the transform on finite tests commutes with multiplication by every `c : 𝕜`.
* `TauCeti.exists_Lp_extension_martingaleTransform_restrictScalars`: for `𝕜`-linear coefficients
  the extension of `TauCeti.exists_Lp_extension_martingaleTransform_of_iSup_eq` is a `𝕜`-linear
  operator of norm at most `K`, and every continuous real-linear operator that agrees with the
  transform on finite tests is this operator with its scalars restricted to `ℝ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.a, pp. 223–226 (the extension of martingale transforms from finite
  martingales).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E Y 𝕜 : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Filtration ℤ m} {p : ℝ≥0∞}

/-- **Scalar linearity of the extension.** Let the measure be σ-finite on every level of a
filtration `ℱ` indexed by `ℤ` that generates the σ-algebra of `Ω`, let `1 < p < ∞`, and let
`z`, `v` be `𝕜`-linear coefficient fields. If a continuous real-linear operator `T` on `Lᵖ`
agrees with the martingale transform on every finite test `g` on a window `[a, b]` (a martingale
on a cover, constant up to time `a` and from time `b` on), then `T (c • u) = c • T u` for every
`c : 𝕜` and `u ∈ Lᵖ`. -/
theorem map_smul_of_ae_eq_martingaleTransform [NormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜 Y] [SMulCommClass ℝ 𝕜 E] {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y}
    [SigmaFiniteFiltration μ ℱ] [Fact (1 ≤ p)] (hgen : ⨆ j, ℱ j = m) (hp : 1 < p) (hp_top : p ≠ ∞)
    {T : Lp E p μ →L[ℝ] Lp Y p μ}
    (hT : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → ∀ u : Lp E p μ,
      u =ᵐ[μ] g b → T u =ᵐ[μ] martingaleTransform z v a g b)
    (c : 𝕜) (u : Lp E p μ) : T (c • u) = c • T u := by
  refine congrFun (Continuous.ext_on (dense_setOf_ae_eq_martingaleOnCover hgen hp hp_top)
    (T.continuous.comp (continuous_const_smul c)) ((continuous_const_smul c).comp T.continuous)
    ?_) u
  rintro w ⟨a, b, hab, g, hg, hga, hgb, hw⟩
  -- `c • g` is a finite test with terminal value `c • g b`, and its transform is `c` times that
  -- of `g`.
  have hcw := hT hab (hg.smul c) (fun j hj ↦ by rw [Pi.smul_apply, Pi.smul_apply, hga j hj])
    (fun j hj ↦ by rw [Pi.smul_apply, Pi.smul_apply, hgb j hj]) (c • w)
    ((Lp.coeFn_smul c w).trans (hw.const_smul c))
  rw [martingaleTransform_smul] at hcw
  refine Lp.ext ?_
  filter_upwards [hcw, Lp.coeFn_smul c (T w), hT hab hg hga hgb w hw] with ω h₁ h₂ h₃
  simp only [Function.comp_apply, h₁, h₂, Pi.smul_apply, h₃]

/-- **Extension of a transform with scalar-linear coefficients to `Lᵖ`.** Let the measure be
σ-finite on every level of a filtration `ℱ` indexed by `ℤ` that generates the σ-algebra of `Ω`,
let `1 < p < ∞`, and let `z`, `v` be `𝕜`-linear coefficient fields whose martingale transform
satisfies `‖T g‖_p ≤ K ‖g b‖_p` on every finite test `g` on a window `[a, b]`. Then there is a
continuous `𝕜`-linear operator `T` on `Lᵖ` such that

* `T` agrees with the martingale transform on every finite test, even one that is only almost
  everywhere constant outside its window;
* every continuous real-linear operator that agrees with the martingale transform on finite tests
  is `T` with its scalars restricted to `ℝ`;
* `‖T‖ ≤ K`;
* for every `u ∈ Lᵖ`, every family `f` of relative conditional expectations of `u` with respect to
  the levels `ℱ j`, and every almost everywhere limit `c` of `f j` as `j → -∞`, the truncations
  `z c + ∑_{a < j ≤ b} v j (f j - f (j - 1))` converge to `T u` in `Lᵖ` as `a → -∞` and `b → ∞`
  independently. -/
theorem exists_Lp_extension_martingaleTransform_restrictScalars [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 Y] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 Y]
    {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} [SigmaFiniteFiltration μ ℱ] [CompleteSpace Y]
    [Fact (1 ≤ p)] (hgen : ⨆ j, ℱ j = m) (hp : 1 < p) (hp_top : p ≠ ∞) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLpNorm (martingaleTransform z v a g b) p μ ≤ K * eLpNorm (g b) p μ) :
    ∃ T : Lp E p μ →L[𝕜] Lp Y p μ,
      (∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
        (∀ j ≤ a, g j =ᵐ[μ] g a) → (∀ j, b ≤ j → g j =ᵐ[μ] g b) → ∀ u : Lp E p μ,
        u =ᵐ[μ] g b → T u =ᵐ[μ] martingaleTransform z v a g b) ∧
      (∀ S : Lp E p μ →L[ℝ] Lp Y p μ, (∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄,
        MartingaleOnCover g ℱ μ → (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) →
        ∀ u : Lp E p μ, u =ᵐ[μ] g b → S u =ᵐ[μ] martingaleTransform z v a g b) →
        S = T.restrictScalars ℝ) ∧
      ‖T‖ ≤ K ∧
      ∀ (u : Lp E p μ) (f : ℤ → Ω → E), (∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) →
        ∀ c : Ω → E, (∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) →
        Tendsto (fun t : ℤ × ℤ ↦ eLpNorm (fun ω ↦ z ω (c ω) +
          ∑ j ∈ Ioc t.1 t.2, v j ω (f j ω - f (j - 1) ω) - T u ω) p μ)
          (atBot ×ˢ atTop) (𝓝 0) := by
  -- The real-linear extension for the coefficients with scalars restricted to `ℝ`.
  obtain ⟨T, hagree, huniq, hnorm, hlim⟩ :=
    exists_Lp_extension_martingaleTransform_of_iSup_eq (z := fun ω ↦ (z ω).restrictScalars ℝ)
      (v := fun j ω ↦ (v j ω).restrictScalars ℝ) hgen hp hp_top
      (by simpa only [martingaleTransform_restrictScalars] using hK)
  simp only [martingaleTransform_restrictScalars,
    ContinuousLinearMap.coe_restrictScalars'] at hagree huniq hlim
  -- It commutes with multiplication by scalars of `𝕜`.
  have hsmul (c : 𝕜) (u : Lp E p μ) : T (c • u) = c • T u :=
    map_smul_of_ae_eq_martingaleTransform hgen hp hp_top
      (fun _ _ hab _ hg hga hgb u hu ↦ hagree hab hg (fun j hj ↦ .of_eq (hga j hj))
        (fun j hj ↦ .of_eq (hgb j hj)) u hu) c u
  let T𝕜 : Lp E p μ →L[𝕜] Lp Y p μ := ⟨⟨⟨T, T.map_add⟩, hsmul⟩, T.continuous⟩
  have hcoe : ⇑T𝕜 = ⇑T := rfl
  refine ⟨T𝕜, by simpa only [hcoe] using hagree,
    fun S hS ↦ (huniq S hS).trans (ContinuousLinearMap.ext fun u ↦ by simp [hcoe]),
    T𝕜.opNorm_le_bound K.coe_nonneg fun u ↦ ?_, by simpa only [hcoe] using hlim⟩
  rw [hcoe]
  exact (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))

end TauCeti
