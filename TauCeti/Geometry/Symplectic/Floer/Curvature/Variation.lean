/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# The curvature of a varied Hamiltonian perturbation

Let `K = K_s ds + K_t dt` be a Hamiltonian perturbation one-form on a domain with coordinates
`(s, t)`, and `δK = δK_s ds + δK_t dt` a variation of it. The curvature
`R_K = ∂_s K_t - ∂_t K_s + {K_s, K_t}` is quadratic in `K` through the Poisson bracket, so

`R_{K + δK} = R_K + R_{δK} + {K_s, δK_t} + {δK_s, K_t}`

(`TauCeti.SmoothTwoForm.hamiltonianCurvature_add`). Equivalently, the change
`R_{K + δK} - R_K = (∂_s δK_t - ∂_t δK_s) + {K_s, δK_t} + {δK_s, K_t} + {δK_s, δK_t}` is the domain
curl of `δK`, two brackets linear in `δK`, and one bracket quadratic in `δK`.

For a symplectic vector space target a Poisson bracket is bounded by `‖ω♭⁻¹‖ ‖dF‖ ‖dG‖`
(`TauCeti.SymplecticForm.abs_poissonBracket_le`), so the change of curvature is bounded pointwise
by the curl of `δK` and products of target derivatives
(`TauCeti.SymplecticForm.abs_hamiltonianCurvature_add_sub_le`). Integrating over the domain, with
the supremum over the target inside the integral, gives the curvature allowance of a variation
(`TauCeti.SymplecticForm.lintegral_iSup_enorm_hamiltonianCurvature_add_sub_le`):

`∫ sup_x |R_{K + δK} - R_K| ≤ ∫ g + ‖ω♭⁻¹‖ (2A + B) ∫ h`,

where `g(z)` bounds the curl of `δK` at `z`, `h(z)` its target derivative at `z`, `B` bounds `h`,
and `A` bounds the target derivative of `K`. The background brackets `{K_s, δK_t}` and
`{δK_s, K_t}` cost `‖ω♭⁻¹‖ A ∫ h` each, and the quadratic bracket `{δK_s, δK_t}` costs the
supremum `B` of the target derivative of `δK` times its integral. So for a control `e` of the
variation dominating `∫ g`, `∫ h` and `B`, the change is at most
`(1 + 2 ‖ω♭⁻¹‖ A) e + ‖ω♭⁻¹‖ e²`
(`TauCeti.SymplecticForm.lintegral_iSup_enorm_hamiltonianCurvature_add_sub_le_of_le`). Only
integrals over the domain enter linearly, so the bound does not grow with the length of
cylindrical ends or necks on which the variation is small in `L¹`.

The bound for the variation is uniform over all maps into the target, since the supremum over
the target is taken inside the integral. It needs no measurability of the integrand: the lower
Lebesgue integral of the supremum is estimated directly.

## Main results

* `TauCeti.SmoothTwoForm.hamiltonianCurvature_add`,
  `TauCeti.SymplecticForm.hamiltonianCurvature_add`: the curvature of `K + δK`, for manifold and
  vector space targets.
* `TauCeti.SymplecticForm.abs_hamiltonianCurvature_add_sub_le`: the pointwise bound on the change
  of curvature.
* `TauCeti.SymplecticForm.lintegral_iSup_enorm_hamiltonianCurvature_add_sub_le`: the integrated
  bound, with the supremum over the target inside the integral.
* `TauCeti.SymplecticForm.lintegral_iSup_enorm_hamiltonianCurvature_add_sub_le_of_le`: the
  allowance `C₁ e + C₂ e²` for a control `e` of the variation.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 8.1,
  on the curvature of Hamiltonian perturbations and the resulting energy bounds.
-/

public section

open MeasureTheory
open scoped ENNReal Manifold

/-! ### Manifold targets -/

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **The curvature of a varied perturbation.** For a smooth two-form on a manifold, the curvature
of the sum `K + δK` of two Hamiltonian one-forms `K = K_s ds + K_t dt` and
`δK = δK_s ds + δK_t dt` is

`R_{K + δK} = R_K + R_{δK} + {K_s, δK_t} + {δK_s, K_t}`.

The components are assumed differentiable in the domain variable at `z` and in the target
variable at `x`. -/
theorem hamiltonianCurvature_add (ω : SmoothTwoForm I M) {Ks Kt δs δt : ℝ × ℝ → M → ℝ}
    {z : ℝ × ℝ} {x : M}
    (hKs : DifferentiableAt ℝ (fun w ↦ Ks w x) z) (hKt : DifferentiableAt ℝ (fun w ↦ Kt w x) z)
    (hδs : DifferentiableAt ℝ (fun w ↦ δs w x) z) (hδt : DifferentiableAt ℝ (fun w ↦ δt w x) z)
    (hKs' : MDifferentiableAt I 𝓘(ℝ) (Ks z) x) (hKt' : MDifferentiableAt I 𝓘(ℝ) (Kt z) x)
    (hδs' : MDifferentiableAt I 𝓘(ℝ) (δs z) x) (hδt' : MDifferentiableAt I 𝓘(ℝ) (δt z) x) :
    ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) z x =
      ω.hamiltonianCurvature Ks Kt z x + ω.hamiltonianCurvature δs δt z x +
        ω.poissonBracket (Ks z) (δt z) x + ω.poissonBracket (δs z) (Kt z) x := by
  -- The target slices of the sums are the pointwise sums `Ks z + δs z` and `Kt z + δt z`.
  have hs : (fun y ↦ Ks z y + δs z y) = Ks z + δs z := rfl
  have ht : (fun y ↦ Kt z y + δt z y) = Kt z + δt z := rfl
  simp only [hamiltonianCurvature_def, fderiv_fun_add hKs hδs, fderiv_fun_add hKt hδt, add_apply,
    hs, ht, poissonBracket_add_left hKs' hδs', poissonBracket_add_right hKt' hδt']
  ring

end TauCeti.SmoothTwoForm

/-! ### Symplectic vector space targets -/

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ks Kt δs δt : ℝ × ℝ → V → ℝ}

/-- **The curvature of a varied perturbation.** For a symplectic vector space, the curvature of
the sum `K + δK` of two Hamiltonian one-forms `K = K_s ds + K_t dt` and `δK = δK_s ds + δK_t dt` is

`R_{K + δK} = R_K + R_{δK} + {K_s, δK_t} + {δK_s, K_t}`.

The components are assumed differentiable in the domain variable at `z` and in the target
variable at `x`. -/
theorem hamiltonianCurvature_add (ω : SymplecticForm V) {z : ℝ × ℝ} {x : V}
    (hKs : DifferentiableAt ℝ (fun w ↦ Ks w x) z) (hKt : DifferentiableAt ℝ (fun w ↦ Kt w x) z)
    (hδs : DifferentiableAt ℝ (fun w ↦ δs w x) z) (hδt : DifferentiableAt ℝ (fun w ↦ δt w x) z)
    (hKs' : DifferentiableAt ℝ (Ks z) x) (hKt' : DifferentiableAt ℝ (Kt z) x)
    (hδs' : DifferentiableAt ℝ (δs z) x) (hδt' : DifferentiableAt ℝ (δt z) x) :
    ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) z x =
      ω.hamiltonianCurvature Ks Kt z x + ω.hamiltonianCurvature δs δt z x +
        ω.poissonBracket (Ks z) (δt z) x + ω.poissonBracket (δs z) (Kt z) x := by
  simpa only [hamiltonianCurvature_constSmooth, poissonBracket_constSmooth] using
    ω.constSmooth.hamiltonianCurvature_add hKs hKt hδs hδt hKs'.mdifferentiableAt
      hKt'.mdifferentiableAt hδs'.mdifferentiableAt hδt'.mdifferentiableAt

/-- **Pointwise bound on the change of curvature.** For a symplectic vector space, the curvature
of `K + δK` differs from that of `K` by at most the curl `|∂_s δK_t - ∂_t δK_s|` of the variation
plus the three brackets `{K_s, δK_t}`, `{δK_s, K_t}` and `{δK_s, δK_t}`, each bounded by
`‖ω♭⁻¹‖` times the product of the target derivatives. -/
theorem abs_hamiltonianCurvature_add_sub_le (ω : SymplecticForm V) {z : ℝ × ℝ} {x : V}
    (hKs : DifferentiableAt ℝ (fun w ↦ Ks w x) z) (hKt : DifferentiableAt ℝ (fun w ↦ Kt w x) z)
    (hδs : DifferentiableAt ℝ (fun w ↦ δs w x) z) (hδt : DifferentiableAt ℝ (fun w ↦ δt w x) z)
    (hKs' : DifferentiableAt ℝ (Ks z) x) (hKt' : DifferentiableAt ℝ (Kt z) x)
    (hδs' : DifferentiableAt ℝ (δs z) x) (hδt' : DifferentiableAt ℝ (δt z) x) :
    |ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) z x -
        ω.hamiltonianCurvature Ks Kt z x| ≤
      |fderiv ℝ (fun w ↦ δt w x) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ δs w x) z stdComplexLineImag| +
        ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ * ‖fderiv ℝ (Ks z) x‖ *
          ‖fderiv ℝ (δt z) x‖ +
        ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ * ‖fderiv ℝ (δs z) x‖ *
          ‖fderiv ℝ (Kt z) x‖ +
        ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ * ‖fderiv ℝ (δs z) x‖ *
          ‖fderiv ℝ (δt z) x‖ := by
  calc _ = |(fderiv ℝ (fun w ↦ δt w x) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ δs w x) z stdComplexLineImag) + ω.poissonBracket (Ks z) (δt z) x +
          ω.poissonBracket (δs z) (Kt z) x + ω.poissonBracket (δs z) (δt z) x| := by
        rw [ω.hamiltonianCurvature_add hKs hKt hδs hδt hKs' hKt' hδs' hδt',
          hamiltonianCurvature_def ω δs δt]
        congr 1
        ring
    -- The triangle inequality, once for each bracket.
    _ ≤ |fderiv ℝ (fun w ↦ δt w x) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ δs w x) z stdComplexLineImag| + |ω.poissonBracket (Ks z) (δt z) x| +
          |ω.poissonBracket (δs z) (Kt z) x| + |ω.poissonBracket (δs z) (δt z) x| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ _ := by gcongr <;> exact ω.abs_poissonBracket_le _ _ _

/-- The pointwise bound of `abs_hamiltonianCurvature_add_sub_le` in terms of a bound `g z` on the
curl of the variation, a bound `A` on the target derivatives of `K` and a bound `h z ≤ B` on the
target derivatives of `δK` at the domain point `z`. -/
private theorem enorm_hamiltonianCurvature_add_sub_le (ω : SymplecticForm V) {z : ℝ × ℝ} {x : V}
    (hKs : DifferentiableAt ℝ (fun w ↦ Ks w x) z) (hKt : DifferentiableAt ℝ (fun w ↦ Kt w x) z)
    (hδs : DifferentiableAt ℝ (fun w ↦ δs w x) z) (hδt : DifferentiableAt ℝ (fun w ↦ δt w x) z)
    (hKs' : DifferentiableAt ℝ (Ks z) x) (hKt' : DifferentiableAt ℝ (Kt z) x)
    (hδs' : DifferentiableAt ℝ (δs z) x) (hδt' : DifferentiableAt ℝ (δt z) x)
    {g h A B : ℝ≥0∞}
    (hg : ‖fderiv ℝ (fun w ↦ δt w x) z stdComplexLineReal -
      fderiv ℝ (fun w ↦ δs w x) z stdComplexLineImag‖ₑ ≤ g)
    (hAs : ‖fderiv ℝ (Ks z) x‖ₑ ≤ A) (hAt : ‖fderiv ℝ (Kt z) x‖ₑ ≤ A)
    (hhs : ‖fderiv ℝ (δs z) x‖ₑ ≤ h) (hht : ‖fderiv ℝ (δt z) x‖ₑ ≤ h) (hB : h ≤ B) :
    ‖ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) z x -
        ω.hamiltonianCurvature Ks Kt z x‖ₑ ≤
      g + ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ₑ * (2 * A + B) * h := by
  set c := ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ₑ
  have hreal := ω.abs_hamiltonianCurvature_add_sub_le hKs hKt hδs hδt hKs' hKt' hδs' hδt'
  -- Pass to extended norms through `ENNReal.ofReal`, which is monotone and additive and
  -- multiplicative on nonnegative reals.
  have hennreal :
      ‖ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) z x -
          ω.hamiltonianCurvature Ks Kt z x‖ₑ ≤
        ‖fderiv ℝ (fun w ↦ δt w x) z stdComplexLineReal -
            fderiv ℝ (fun w ↦ δs w x) z stdComplexLineImag‖ₑ +
          c * ‖fderiv ℝ (Ks z) x‖ₑ * ‖fderiv ℝ (δt z) x‖ₑ +
          c * ‖fderiv ℝ (δs z) x‖ₑ * ‖fderiv ℝ (Kt z) x‖ₑ +
          c * ‖fderiv ℝ (δs z) x‖ₑ * ‖fderiv ℝ (δt z) x‖ₑ := by
    -- `ofReal_norm` is stated for this norm explicitly, since `simp` does not find its instance.
    have hc : ENNReal.ofReal ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ = c :=
      ofReal_norm ω.toBilinForm.toContinuousBilinearMap.inverse
    refine (Real.eNorm_eq_ofReal_abs _).trans_le ((ENNReal.ofReal_le_ofReal hreal).trans_eq ?_)
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ← Real.norm_eq_abs,
      ofReal_norm, hc]
  refine hennreal.trans ?_
  calc _ ≤ g + c * A * h + c * h * A + c * h * B := by
        gcongr
        exact hht.trans hB
    _ = g + c * (2 * A + B) * h := by ring

/-- **The integrated curvature allowance of a variation.** For a symplectic vector space, let
`δK = δK_s ds + δK_t dt` vary the Hamiltonian one-form `K = K_s ds + K_t dt`, all components
differentiable in the domain and in the target. Suppose that `g z` bounds the curl
`|∂_s δK_t - ∂_t δK_s|` at the domain point `z`, `A` bounds the target derivatives of `K`, and
`h z` bounds the target derivatives of `δK` at `z`, with `h ≤ B`. Then

`∫ sup_x |R_{K + δK} - R_K| ≤ ∫ g + ‖ω♭⁻¹‖ (2A + B) ∫ h`,

with the supremum over the target inside the integral. Only `h` needs to be measurable. -/
theorem lintegral_iSup_enorm_hamiltonianCurvature_add_sub_le (ω : SymplecticForm V)
    {μ : Measure (ℝ × ℝ)}
    (hKs : ∀ z x, DifferentiableAt ℝ (fun w ↦ Ks w x) z)
    (hKt : ∀ z x, DifferentiableAt ℝ (fun w ↦ Kt w x) z)
    (hδs : ∀ z x, DifferentiableAt ℝ (fun w ↦ δs w x) z)
    (hδt : ∀ z x, DifferentiableAt ℝ (fun w ↦ δt w x) z)
    (hKs' : ∀ z, Differentiable ℝ (Ks z)) (hKt' : ∀ z, Differentiable ℝ (Kt z))
    (hδs' : ∀ z, Differentiable ℝ (δs z)) (hδt' : ∀ z, Differentiable ℝ (δt z))
    {g h : ℝ × ℝ → ℝ≥0∞} {A B : ℝ≥0∞}
    (hg : ∀ z x, ‖fderiv ℝ (fun w ↦ δt w x) z stdComplexLineReal -
      fderiv ℝ (fun w ↦ δs w x) z stdComplexLineImag‖ₑ ≤ g z)
    (hAs : ∀ z x, ‖fderiv ℝ (Ks z) x‖ₑ ≤ A) (hAt : ∀ z x, ‖fderiv ℝ (Kt z) x‖ₑ ≤ A)
    (hhs : ∀ z x, ‖fderiv ℝ (δs z) x‖ₑ ≤ h z) (hht : ∀ z x, ‖fderiv ℝ (δt z) x‖ₑ ≤ h z)
    (hB : ∀ z, h z ≤ B) (hh : AEMeasurable h μ) :
    ∫⁻ z, ⨆ x, ‖ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y)
        (fun w y ↦ Kt w y + δt w y) z x - ω.hamiltonianCurvature Ks Kt z x‖ₑ ∂μ ≤
      ∫⁻ z, g z ∂μ +
        ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ₑ * (2 * A + B) * ∫⁻ z, h z ∂μ := by
  set C := ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ₑ * (2 * A + B)
  calc ∫⁻ z, ⨆ x, ‖ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y)
          (fun w y ↦ Kt w y + δt w y) z x - ω.hamiltonianCurvature Ks Kt z x‖ₑ ∂μ
      ≤ ∫⁻ z, g z + C * h z ∂μ :=
        lintegral_mono fun z ↦ iSup_le fun x ↦
          ω.enorm_hamiltonianCurvature_add_sub_le (hKs z x) (hKt z x) (hδs z x) (hδt z x)
            (hKs' z x) (hKt' z x) (hδs' z x) (hδt' z x) (hg z x) (hAs z x) (hAt z x)
            (hhs z x) (hht z x) (hB z)
    _ = ∫⁻ z, g z ∂μ + C * ∫⁻ z, h z ∂μ := by
        rw [lintegral_add_right' _ (hh.const_mul C), lintegral_const_mul'' C hh]

/-- **The curvature allowance `C₁ e + C₂ e²`.** In the setting of
`lintegral_iSup_enorm_hamiltonianCurvature_add_sub_le`, if a control `e` of the variation
dominates the integral of the curl bound `g`, the integral of the target derivative bound `h` and
its supremum `B`, then

`∫ sup_x |R_{K + δK} - R_K| ≤ (1 + 2 ‖ω♭⁻¹‖ A) e + ‖ω♭⁻¹‖ e²`.

The quadratic term comes from the bracket `{δK_s, δK_t}` of the variation with itself. -/
theorem lintegral_iSup_enorm_hamiltonianCurvature_add_sub_le_of_le (ω : SymplecticForm V)
    {μ : Measure (ℝ × ℝ)}
    (hKs : ∀ z x, DifferentiableAt ℝ (fun w ↦ Ks w x) z)
    (hKt : ∀ z x, DifferentiableAt ℝ (fun w ↦ Kt w x) z)
    (hδs : ∀ z x, DifferentiableAt ℝ (fun w ↦ δs w x) z)
    (hδt : ∀ z x, DifferentiableAt ℝ (fun w ↦ δt w x) z)
    (hKs' : ∀ z, Differentiable ℝ (Ks z)) (hKt' : ∀ z, Differentiable ℝ (Kt z))
    (hδs' : ∀ z, Differentiable ℝ (δs z)) (hδt' : ∀ z, Differentiable ℝ (δt z))
    {g h : ℝ × ℝ → ℝ≥0∞} {A B e : ℝ≥0∞}
    (hg : ∀ z x, ‖fderiv ℝ (fun w ↦ δt w x) z stdComplexLineReal -
      fderiv ℝ (fun w ↦ δs w x) z stdComplexLineImag‖ₑ ≤ g z)
    (hAs : ∀ z x, ‖fderiv ℝ (Ks z) x‖ₑ ≤ A) (hAt : ∀ z x, ‖fderiv ℝ (Kt z) x‖ₑ ≤ A)
    (hhs : ∀ z x, ‖fderiv ℝ (δs z) x‖ₑ ≤ h z) (hht : ∀ z x, ‖fderiv ℝ (δt z) x‖ₑ ≤ h z)
    (hB : ∀ z, h z ≤ B) (hh : AEMeasurable h μ)
    (hge : ∫⁻ z, g z ∂μ ≤ e) (hhe : ∫⁻ z, h z ∂μ ≤ e) (hBe : B ≤ e) :
    ∫⁻ z, ⨆ x, ‖ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y)
        (fun w y ↦ Kt w y + δt w y) z x - ω.hamiltonianCurvature Ks Kt z x‖ₑ ∂μ ≤
      (1 + 2 * ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ₑ * A) * e +
        ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ₑ * e ^ 2 := by
  refine (ω.lintegral_iSup_enorm_hamiltonianCurvature_add_sub_le hKs hKt hδs hδt hKs' hKt' hδs'
    hδt' hg hAs hAt hhs hht hB hh).trans ?_
  calc _ ≤ e + ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ₑ * (2 * A + e) * e := by gcongr
    _ = _ := by ring

end TauCeti.SymplecticForm
