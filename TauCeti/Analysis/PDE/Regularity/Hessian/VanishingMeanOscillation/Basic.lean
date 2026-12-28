/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.AlmostEverywhere
public import TauCeti.Analysis.PDE.Regularity.Hessian.SmallMeanOscillation
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.PDE.Regularity.Hessian.Interior
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Ball

/-!
# Interior and whole-space `W^{2,p}` estimates for coefficients of vanishing mean oscillation

Let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, and let
`u ∈ W^{2,p}(Ω)` be a strong solution of the non-divergence-form equation

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on a ball `B_R = B(x₀, R) ⊆ Ω`.

Suppose that `a` is uniformly elliptic with constants `0 < λ ≤ Λ` at almost every point of `B_R`,
where the equation holds, and that its VMO modulus at the scale `16 R` is at most `δ`: on every ball
of radius at most `16 R`, `a` deviates in mean from its average by at most `δ`, in the operator norm
of `a(x)` acting on Euclidean space (`Matrix.toEuclideanCLM`; this is also the norm of the attached
bilinear form, `TauCeti.PDE.norm_matrixBilinearForm_eq_norm_toEuclideanCLM`). This file proves the
interior estimate

`(R - r)² ‖D²u‖_{Lᵖ(B_r)} ≤ C (R² ‖f‖_{Lᵖ(B_R)} + ‖u‖_{Lᵖ(B_R)})`, `1 < p < ∞`, `r < R`,

with `C` and the threshold `δ` depending only on `n`, `p`, `λ` and `Λ`
(`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`). For coefficients of
vanishing mean oscillation the threshold is reached below some radius `r₀`, and on every ball of
radius `R ≤ r₀`
`‖D²u‖_{Lᵖ(B_{R/2})} ≤ C (‖f‖_{Lᵖ(B_R)} + R⁻² ‖u‖_{Lᵖ(B_R)})`
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_ball_le_of_memVMO`).

The interior estimate allows bounded lower-order terms: if `‖b‖ ≤ β` and `|c| ≤ γ` on `B_R` and
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f` there, then

`(R - r)² ‖D²u‖_{Lᵖ(B_r)} ≤ C (R² ‖f‖_{Lᵖ(B_R)} + (1 + β R + γ R²)² ‖u‖_{Lᵖ(B_R)})`

with the same dependence of `C` and `δ`, by
`exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`.
The lower-order coefficients enter only through the dimensionless `β R` and `γ R²`, so the
estimate is invariant under the rescaling `u ↦ u(x₀ + R ·)`; the estimate for the principal part
is its case `b = 0`, `c = 0`.

Averaging the `p`-th powers of the interior estimates over all centres turns them into the estimate
on the whole space (`TauCeti.lpNorm_le_of_ae_lpNorm_restrict_ball_le_add`): for `a` uniformly
elliptic almost everywhere on `ℝ^{n+1}` and every radius `r₀ > 0` with `η_a(16 r₀) ≤ δ`, every
`u ∈ W^{2,p}(ℝ^{n+1})` satisfies

`‖D²u‖_{Lᵖ} ≤ C (‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu‖_{Lᵖ} + r₀⁻² ‖u‖_{Lᵖ})`

with `C` and `δ` depending only on `n`, `p`, `λ` and `Λ`
(`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le`). So the
estimate depends on the coefficients only through `λ`, `Λ` and their VMO modulus; a field of
vanishing mean oscillation admits such a radius
(`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`). Bounded lower-order
terms `⟪b, ∇u⟫ + c u` are then absorbed by the interpolation inequality for the gradient with step
proportional to `r₀`, so that the constant depends on `b` and `c` only through the dimensionless
bounds `r₀ ‖b‖_∞` and `r₀² ‖c‖_∞` (in the `TauCeti.PDE` namespace,
`exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`; for
coefficients of vanishing mean oscillation,
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_memVMO`).
These give the Hessian part of the a priori estimate in Krylov's whole-space theorem. Its
zero-order shift `λ u`, `λ ≥ λ₀`, which removes `‖u‖_{Lᵖ}` from the right side, is proved in
`TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift`
(`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`).

## The argument

* **Extension of the coefficients.** The VMO modulus controls the mean oscillation of `a` on small
  balls only, while the whole-space estimate
  `TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le` needs small
  mean oscillation at every scale and ellipticity everywhere. Composing `a` with a Lipschitz
  retraction onto the uniformly elliptic operators, which form a closed convex set, gives a field
  `a₁` elliptic everywhere, equal to `a` where `a` is elliptic, with VMO modulus at most `L δ` at
  the scale `16 R`, where `L` depends only on `n`
  (`TauCeti.PDE.exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le`).
  The field `ψ a₁ + (1 - ψ) (a₁)_{B(x₀, 2 R)}`, for the ramp `ψ` from
  `1` on `B(x₀, R)` to `0` off `B(x₀, 2 R)`, agrees with `a₁` on `B_R`, is uniformly elliptic
  everywhere by convexity, and has BMO seminorm at most `(2 + 20 · 8ⁿ⁺¹) L δ`
  (`TauCeti.PDE.UniformlyEllipticOn.exists_bmoSeminorm_le_and_eqOn_ball`,
  `TauCeti.PDE.exists_forall_bmoSeminorm_le_and_forall_eq`). On every ball
  it is therefore close in mean to its average, which is uniformly elliptic
  (`TauCeti.PDE.exists_forall_eq_and_forall_setAverage_matrixBilinearForm_sub_le`).
* **Localization.** For a cutoff `ζ` between `B_s` and `B_t`, `t ≤ R`, the product `ζ u` lies in
  `W^{2,p}_0(B_t)`, and its Hessian is `ζ D²u + T` with the Leibniz remainder
  `T = ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ`. Its extension by zero lies in `W^{2,p}(ℝ^{n+1})` and is a
  whole-space solution with the extended coefficients and right side `ζ f + ∑ᵢⱼ aᵢⱼ Tᵢⱼ`, so the
  whole-space estimate for coefficients of small mean oscillation, which holds for every
  `1 < p < ∞`, bounds `D²u` on `B_s` by `f` and `∇u` on `B_t` and by `u` on `B_R`.
* **Absorption.** As for the estimate with coefficients of small oscillation
  (`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq`),
  the lower-order terms are moved to the right side
  (`ae_sum_mul_inner_eq_sub_and_memLp_and_lpNorm_le_of_sum_mul_inner_add_inner_add_mul_eq`), where
  `‖b‖_{L^∞} ‖∇u‖_{Lᵖ(B_t)}` and `‖c‖_{L^∞} ‖u‖_{Lᵖ(B_R)}` join the terms in `∇u` and `u` with
  coefficients of size `β R` and `γ R²` (`TauCeti.le_add_mul_of_le_add_of_le_add_mul_add_mul`), and
  the interpolation inequality between concentric balls
  (`TauCeti.Wkp.exists_lpNorm_gradient_ball_le`) and the weighted seminorms of
  `TauCeti.sq_mul_le_of_forall_le` remove the gradient term.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6 (the whole-space `W^{2,p}` estimate
  for coefficients of vanishing mean oscillation; the interior estimate follows by a cutoff).
* F. Chiarenza, M. Frasca, P. Longo, *Interior W^{2,p} estimates for non divergence elliptic
  equations with discontinuous coefficients*, Ricerche Mat. **40** (1991), 149–168.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.11 and its proof (the weighted interior seminorms).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace Metric Module Set
open scoped ENNReal NNReal InnerProductSpace Gradient ContDiff Matrix

section Coefficient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Extension of an elliptic coefficient field from a ball in BMO.** Let `a` be uniformly elliptic
with the constants `λ, Λ` on `B(x₀, 2 R)`, locally integrable as a function with values in the
operators on `ℝⁿ`, and let `η` be its VMO modulus. Then `a` agrees on `B(x₀, R)` with a locally
integrable coefficient field `a'`, uniformly elliptic with the constants `λ, Λ` everywhere, whose
BMO seminorm is at most `(2 + 20 · 8ⁿ) η(16 R)`. -/
theorem UniformlyEllipticOn.exists_bmoSeminorm_le_and_eqOn_ball {lam Lam R : ℝ}
    (hR : 0 < R) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hell : UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam)
    (hloc : LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a' x)) volume ∧
      UniformlyEllipticOn univ a' lam Lam ∧
      bmoSeminorm (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a' x)) volume ≤
        (2 + 20 * 8 ^ finrank ℝ (EuclideanSpace ℝ ι)) *
          vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ∧
      EqOn a' a (ball x₀ R) := by
  obtain ⟨β, hβloc, hβK, hbmo, hβb⟩ :=
    hloc.exists_forall_mem_and_bmoSeminorm_le_and_eqOn (E := EuclideanSpace ℝ ι)
      (F := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (μ := volume)
      (S := ellipticCLMSet lam Lam) (convex_ellipticCLMSet lam Lam)
      (isClosed_ellipticCLMSet lam Lam) hR fun x hx =>
        (toEuclideanCLM_mem_ellipticCLMSet_iff _).2 ((uniformlyEllipticOn_iff.1 hell).2.2 hx)
  have he : (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (β x))) = β :=
    funext fun x => StarAlgEquiv.apply_symm_apply _ _
  refine ⟨fun x => (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (β x), by rwa [he],
    uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hell.pos hell.le fun x _ => ?_, by rwa [he],
    fun x hx => ?_⟩
  · rw [StarAlgEquiv.apply_symm_apply]
    exact hβK x
  · simp only [hβb hx, StarAlgEquiv.symm_apply_apply]

/-- **Extension in BMO of a coefficient field elliptic at almost every point of a ball.** There is a
constant `D > 0`, depending only on `n`, with the following property. Let `0 < λ ≤ Λ`, and let `a`
be locally integrable, with VMO modulus `η(16 R) ≤ δ`, as a function with values in the operators on
`ℝⁿ`. Then some locally integrable coefficient field `a'`, uniformly elliptic with the constants
`λ, Λ` everywhere and with BMO seminorm at most `D δ`, equals `a` at every point of `B(x₀, R)` at
which `a` is elliptic with these constants. In contrast to
`TauCeti.PDE.UniformlyEllipticOn.exists_bmoSeminorm_le_and_eqOn_ball`, nothing is assumed on the
ellipticity of `a` outside `B(x₀, R)`. -/
theorem exists_forall_bmoSeminorm_le_and_forall_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam δ R : ℝ}, 0 < lam → lam ≤ Lam → 0 < R →
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (x₀ : EuclideanSpace ℝ ι),
      LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
        ENNReal.ofReal δ →
      ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a' x)) volume ∧
        UniformlyEllipticOn univ a' lam Lam ∧
        bmoSeminorm (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a' x)) volume ≤
          ENNReal.ofReal (D * δ) ∧
        ∀ x ∈ ball x₀ R, UniformlyEllipticOn {x} a lam Lam → a' x = a x := by
  obtain ⟨L, hL, hretr⟩ := exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le
    (EuclideanSpace ℝ ι) ι volume
  refine ⟨(2 + 20 * 8 ^ finrank ℝ (EuclideanSpace ℝ ι)) * L, by positivity,
    fun {lam Lam δ R} hlam hle hR {a} x₀ hloc hη => ?_⟩
  -- Make `a` elliptic everywhere, then make its mean oscillation small at every scale.
  obtain ⟨a₁, hloc₁, hell₁, hη₁, ha₁⟩ := hretr hlam hle hloc
  obtain ⟨a', hloc', hell', hbmo, haa'⟩ :=
    (hell₁.mono_set (subset_univ _)).exists_bmoSeminorm_le_and_eqOn_ball (x₀ := x₀) hR hloc₁
  refine ⟨a', hloc', hell', ?_, fun x hx hax => (haa' hx).trans (ha₁ x hax)⟩
  refine (hbmo.trans (mul_le_mul_right ((hη₁ _).trans (mul_le_mul_right hη _)) _)).trans_eq ?_
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul L.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  norm_cast

/-- **Extension of a coefficient field from a ball.** There is a constant `D > 0`, depending only on
`n`, with the following property. Let `0 < λ ≤ Λ`, and let `a` be locally integrable, with VMO
modulus `η(16 R) ≤ δ`, as a function with values in the operators on `ℝⁿ`. Then some measurable
coefficient field `a'`, uniformly elliptic with the constants `λ, Λ` everywhere, equals `a` at every
point of `B(x₀, R)` at which `a` is elliptic with these constants, and has mean deviation from some
constant matrix, uniformly elliptic with the same constants, at most `D δ` on every ball, of any
radius, in the operator norm of the attached bilinear forms. -/
theorem exists_forall_eq_and_forall_setAverage_matrixBilinearForm_sub_le (ι : Type*) [Fintype ι]
    [DecidableEq ι] :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam δ R : ℝ}, 0 < lam → lam ≤ Lam → 0 ≤ δ → 0 < R →
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (x₀ : EuclideanSpace ℝ ι),
      LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
        ENNReal.ofReal δ →
      ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, AEStronglyMeasurable a' volume ∧
        UniformlyEllipticOn univ a' lam Lam ∧
        (∀ x ∈ ball x₀ R, UniformlyEllipticOn {x} a lam Lam → a' x = a x) ∧
        ∀ (c : EuclideanSpace ℝ ι) (r : ℝ), 0 < r → ∃ A : Matrix ι ι ℝ,
          UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
            ⨍ x in ball c r, ‖matrixBilinearForm (a' x) - matrixBilinearForm A‖ ≤ D * δ := by
  obtain ⟨D, hD, hext⟩ := exists_forall_bmoSeminorm_le_and_forall_eq ι
  refine ⟨D, hD, fun {lam Lam δ R} hlam hle hδ hR {a} x₀ hloc hη => ?_⟩
  obtain ⟨a', hloc', hell', hbmo, haa'⟩ := hext hlam hle hR x₀ hloc hη
  have ha' : AEStronglyMeasurable a' volume :=
    Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hloc'.aestronglyMeasurable
  -- On a ball, freeze at the average of `a'`, whose mean oscillation is at most its BMO seminorm.
  exact ⟨a', ha', hell', haa', fun c r hr =>
    (hell'.mono_set (subset_univ _)).exists_uniformlyEllipticOn_const_and_setAverage_le
      measurableSet_ball ha'.restrict (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
      (by positivity)
      ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm _ volume c r).trans hbmo)⟩

end Coefficient

section Estimate

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The small mean oscillation estimate for functions vanishing on the boundary.** The
whole-space estimate `exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`,
applied to the extension by zero of `w ∈ W^{2,p}_0(U)`, bounds `‖D²w‖_{Lᵖ(U)}` by the `Lᵖ(U)` norm
of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_mem_wkp0Submodule (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
      ∀ {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))},
      ∀ w ∈ wkp0Submodule (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) U p 2,
      ∀ {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp F p (volume.restrict U) →
        (∀ᵐ x ∂volume.restrict U,
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) = F x) →
        lpNorm (Wkp.iteratedGradient 1 w) p (volume.restrict U) ≤
          C * lpNorm F p (volume.restrict U) := by
  obtain ⟨C, δ, hδ, hCZ⟩ :=
    exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le (n := n) (s := p) hp
      hp_top hp lam Lam
  refine ⟨C, δ, hδ, fun {a} ha haΛ hosc {U} w hw0 {F} hF heq => ?_⟩
  have hUm : MeasurableSet (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := U.isOpen.measurableSet
  set W : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 :=
    (Wkp0.extendByZeroₗᵢ (le_top : U ≤ ⊤) 2 ⟨w, hw0⟩).val
  have hW : ∀ᵐ x, Wkp.iteratedGradient 1 W x =
      (U : Set _).indicator (Wkp.iteratedGradient 1 w : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) x := by
    simpa only [Filter.EventuallyEq, Opens.coe_top, Measure.restrict_univ] using
      Wkp0.iteratedGradient_extendByZeroₗᵢ_ae_eq_indicator le_top 1 ⟨w, hw0⟩
  have hWeq : ∀ᵐ x, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        (U : Set _).indicator F x := by
    filter_upwards [ae_contraction_iteratedGradient_extendByZeroₗᵢ_eq_indicator (w := ⟨w, hw0⟩)
      heq] with x hx
    rw [← hx, Matrix.contraction_apply]
  have hkey := hCZ ha (fun x => haΛ.opNorm_matrixBilinearForm_le (mem_univ x)) hosc W _ hWeq
    (Lp.memLp_of_restrict_coe_opens_top _)
    ((memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 hF)
  have e1 : eLpNorm (Wkp.iteratedGradient 1 W : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume =
      eLpNorm (Wkp.iteratedGradient 1 w : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        (volume.restrict U) := by
    rw [eLpNorm_congr_ae hW]
    exact eLpNorm_indicator_eq_eLpNorm_restrict
      (ε := EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      hUm.nullMeasurableSet
  rw [e1, eLpNorm_indicator_eq_eLpNorm_restrict (f := F) hUm.nullMeasurableSet] at hkey
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hF.eLpNorm_ne_top) hkey

/-- **The localized estimate for coefficients of small mean oscillation.** For `1 < p < ∞`, a
coefficient field `a` of small mean oscillation at every scale, an open set `U ⊆ Ω` of finite
measure, a smooth cutoff `ζ` with compact support in `U` and `‖∇ζ‖ ≤ M₁`, `‖D²ζ‖ ≤ M₂`, every
`u ∈ W^{2,p}(Ω)` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` on `U` satisfies
`‖ζ D²u‖ ≤ C ‖ζ f‖ + (C (n + 1)² Λ + 1) (2 M₁ ‖∇u‖ + M₂ ‖u‖)` in `Lᵖ(U)`. -/
private theorem exists_lpNorm_smul_iteratedGradient_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
      ∀ {Omega U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, U ≤ Omega →
        volume (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      ∀ {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M₁ M₂ : ℝ}, ContDiff ℝ ∞ ζ →
        HasCompactSupport ζ → tsupport ζ ⊆ U → (∀ x, ‖∇ ζ x‖ ≤ M₁) →
        (∀ x, ‖fderiv ℝ (∇ ζ) x‖ ≤ M₂) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp f p (volume.restrict U) →
        (∀ᵐ x ∂volume.restrict U,
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) = f x) →
        lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict U) ≤
          C * lpNorm (fun x => ζ x * f x) p (volume.restrict U) +
            (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) *
              (2 * M₁ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                (volume.restrict U) + M₂ * lpNorm (Wkp.value 2 u) p (volume.restrict U)) := by
  obtain ⟨C, δ, hδ, hW0⟩ := exists_lpNorm_iteratedGradient_le_of_mem_wkp0Submodule (n := n) hp
    hp_top lam Lam
  refine ⟨C, δ, hδ, fun {a} ha haΛ hosc {Omega U} hU hUfin {ζ M₁ M₂} hζ hcpt hζU hM₁ hM₂ u f hf
    heq => ?_⟩
  obtain ⟨w, hw0, hDw⟩ := Wkp.exists_mem_wkp0Submodule_iteratedGradient_ae_eq (q := p) le_rfl
    hp_top hU hUfin hζ hcpt hζU u
  set T := fun x => leibnizRemainder ζ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x)
    (Wkp.value 2 u x) x
  have hζ_top := hζ.continuous.memLp_top_of_hasCompactSupport hcpt
    (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  have hζH : MemLp (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict U) :=
    hζ_top.smul ((Lp.memLp _).mono_measure (Measure.restrict_mono hU le_rfl))
  have hTm : AEStronglyMeasurable T (volume.restrict U) := by
    refine ((Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 w)).sub
      hζH.aestronglyMeasurable).congr ?_
    filter_upwards [hDw] with x hx
    simp only [Pi.sub_apply, hx, add_sub_cancel_left, T]
  obtain ⟨hTU, hTle⟩ := Wkp.memLp_leibnizRemainder_and_lpNorm_le hU hM₁ hM₂ u hTm
  obtain ⟨hE, hEle⟩ := Matrix.memLp_contraction_and_lpNorm_le ha.restrict
    (ae_of_all _ fun x i j => haΛ.abs_apply_le (mem_univ x) i j) hTU
  have hζf : MemLp (fun x => ζ x * f x) p (volume.restrict U) := hζ_top.smul hf
  -- The equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ(ζ u) = ζ f + ∑ᵢⱼ aᵢⱼ Tᵢⱼ` and the estimate for `ζ u`.
  have hkey := hW0 ha haΛ hosc w hw0 (hζf.add hE) (by
      filter_upwards [hDw, heq] with x h1 h2
      rw [h1, map_add, map_smul, h2, smul_eq_mul, Pi.add_apply])
  have hsub : lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict U) =
      lpNorm (fun x => Wkp.iteratedGradient 1 w x - T x) p (volume.restrict U) :=
    lpNorm_congr_ae (hDw.mono fun x h => by dsimp only; rw [h, add_sub_cancel_right])
  rw [hsub]
  have h1 := lpNorm_sub_le (g := T) (Lp.memLp (Wkp.iteratedGradient 1 w)) Fact.out
  have h2 := lpNorm_add_le (g := fun x => Matrix.contraction (a x) (T x)) hζf Fact.out
  have hC : (0 : ℝ) ≤ C := C.val_nonneg
  calc _ ≤ _ := h1
    _ ≤ C * (lpNorm (fun x => ζ x * f x) p (volume.restrict U) +
          ((n + 1 : ℕ) : ℝ) ^ 2 * Lam * lpNorm T p (volume.restrict U)) +
          lpNorm T p (volume.restrict U) := by
        gcongr
        exact hkey.trans (mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) hC)
    _ = C * lpNorm (fun x => ζ x * f x) p (volume.restrict U) +
          (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) * lpNorm T p (volume.restrict U) := by ring
    _ ≤ _ := by
        have hΛ : 0 ≤ Lam := haΛ.upper_nonneg
        gcongr

/-- **The localized estimate between concentric balls.** For `0 < s < t ≤ R`, the localized
estimate `exists_lpNorm_smul_iteratedGradient_le`, for the coefficients extended from `B_R` by
`exists_forall_eq_and_forall_setAverage_matrixBilinearForm_sub_le` and a cutoff between `B_s` and
`B_t`, bounds `D²u` on `B_s` by `f` and `∇u` on `B_t` and by `u` on `B_R`. -/
private theorem exists_lpNorm_iteratedGradient_ball_le_of_lt (hp : 1 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp f p (volume.restrict (ball x₀ R)) →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) = f x) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
          C * lpNorm f p (volume.restrict (ball x₀ t)) +
            (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) * (c / (t - s) *
              lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                (volume.restrict (ball x₀ t)) +
              c / (t - s) ^ 2 * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hloc'⟩ := exists_lpNorm_smul_iteratedGradient_le (n := n) hp hp_top lam Lam
  obtain ⟨c, hc0, hcut⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin (n + 1)))
  obtain ⟨D, hD, hext⟩ :=
    exists_forall_eq_and_forall_setAverage_matrixBilinearForm_sub_le (Fin (n + 1))
  refine ⟨C, δ / D, div_pos hδ hD, 4 * c,
    by positivity, fun {a x₀ R} hloc hell hη {Omega} hR u f hf heq s t hs hst htR => ?_⟩
  have hR0 : 0 < R := hs.trans (hst.trans_le htR)
  obtain ⟨hlam, hle⟩ :=
    pos_and_le_of_ae_restrict_uniformlyEllipticOn (measure_ball_pos volume x₀ hR0).ne' hell
  obtain ⟨a', ha'm, ha'Λ, ha'a, ha'osc⟩ :=
    hext hlam hle (div_pos hδ hD).le hR0 x₀ hloc hη
  obtain ⟨ζ, hζ, hζr, hζ1, hζts, hζg, hζh⟩ := hcut x₀ hs.le (show s < (s + t) / 2 by linarith)
  have hζc : HasCompactSupport ζ :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport ζ) hζts
  set U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ t, isOpen_ball⟩
  have hUR : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball x₀ R := ball_subset_ball htR
  have hres : volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      volume.restrict (ball x₀ R) := Measure.restrict_mono hUR le_rfl
  have key := hloc' ha'm ha'Λ (fun c r hr => (ha'osc c r hr).imp fun A hA =>
      ⟨hA.1, hA.2.trans_eq (by field_simp)⟩) (Omega := Omega) (U := U)
    (fun x hx => hR (hUR hx)) measure_ball_lt_top.ne hζ hζc
    (hζts.trans (closedBall_subset_ball (by linarith))) hζg hζh u (hf.mono_measure hres) (by
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := x₀) (ε := t)),
        ae_restrict_of_ae_restrict_of_subset hUR heq,
        ae_restrict_of_ae_restrict_of_subset hUR hell] with x hx h hax
      rw [ha'a x (hUR hx) hax]
      exact h)
  -- `ζ = 1` on `B_s`, `|ζ| ≤ 1`, and `B_t ⊆ B_R`.
  have hlow : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
      lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict U) := by
    rw [← inter_eq_left.2 (ball_subset_ball hst.le), ← Measure.restrict_restrict measurableSet_ball]
    exact lpNorm_restrict_le_lpNorm_smul measurableSet_ball
      (fun x hx => hζ1 (ball_subset_closedBall hx))
      ((hζ.continuous.memLp_top_of_hasCompactSupport hζc _).smul
        ((Lp.memLp _).mono_measure (Measure.restrict_mono (hUR.trans hR) le_rfl)))
  have hΛ : 0 ≤ Lam := hlam.le.trans hle
  have hm : (s + t) / 2 - s = (t - s) / 2 := by ring
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.ne'
  rw [show 2 * (c / ((s + t) / 2 - s)) = 4 * c / (t - s) by rw [hm]; field_simp; ring,
    show c / ((s + t) / 2 - s) ^ 2 = 4 * c / (t - s) ^ 2 by rw [hm]; field_simp; ring] at key
  refine hlow.trans (key.trans ?_)
  gcongr
  · refine (lpNorm_smul_le_mul_lpNorm_of_ae_le (ψ := ζ) (hf.mono_measure hres) (c := 1)
      (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [(hζr ⟨x, rfl⟩).1], (hζr ⟨x, rfl⟩).2⟩
    · exact (one_mul _).le
  · exact le_rfl
  · exact lpNorm_restrict_mono_set (Lp.memLp _) hR hUR

/-- The bookkeeping of constants in
`exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`:
the bound of `TauCeti.sq_mul_le_of_forall_le` is at most a constant times `R² X + Z`. -/
private theorem add_mul_le_mul_add {C C₂ K R X Z : ℝ} (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hX : 0 ≤ X)
    (hZ : 0 ≤ Z) :
    2 * (R ^ 2 * (C * X)) + C₂ * K ^ 2 * Z ≤ (2 * C + C₂ * K ^ 2) * (R ^ 2 * X + Z) := by
  have h : 0 ≤ 2 * C * Z + C₂ * K ^ 2 * (R ^ 2 * X) := by positivity
  linarith [show (2 * C + C₂ * K ^ 2) * (R ^ 2 * X + Z) =
    2 * (R ^ 2 * (C * X)) + C₂ * K ^ 2 * Z + (2 * C * Z + C₂ * K ^ 2 * (R ^ 2 * X)) by ring]

/-- The bookkeeping of constants in
`exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`:
the coefficient `K + C w` of the lower-order terms is at most `(K + C) (1 + w)`. -/
private theorem le_mul_add_mul_sq_of_le {C C₂ K R w F z X : ℝ} (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hF : 0 ≤ F) (hz : 0 ≤ z)
    (hX : X ≤ 2 * (R ^ 2 * (C * F)) + C₂ * (K + C * w) ^ 2 * z) :
    X ≤ (2 * C + C₂ * (K + C) ^ 2) * (R ^ 2 * F + (1 + w) ^ 2 * z) := by
  have hle : K + C * w ≤ (K + C) * (1 + w) := by nlinarith [mul_nonneg hK hw]
  have hsq : (K + C * w) ^ 2 ≤ (K + C) ^ 2 * (1 + w) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle 2
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC₂) hz
  refine hX.trans (le_trans ?_ (add_mul_le_mul_add hC hC₂ hF (mul_nonneg (sq_nonneg _) hz)))
  linarith

/-- **The step between concentric balls with lower-order terms.** For an equation
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f` on `B_R`, the lower-order terms are moved to the right side
of `exists_lpNorm_iteratedGradient_ball_le_of_lt`. On `B_t` they are bounded by `β ‖∇u‖_{B_t}`
and `γ ‖u‖_{B_R}`, and since `t - s ≤ R` they join the terms in `∇u` and `u`, whose coefficient
grows by `C (β R + γ R²)`. -/
private theorem exists_lpNorm_iteratedGradient_ball_le_of_lt_of_sum_mul_inner_add_inner_add_mul_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∃ cA : ℝ, 0 ≤ cA ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
        {R β γ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
          C * lpNorm f p (volume.restrict (ball x₀ R)) +
            (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1 + C * (β * R + γ * R ^ 2)) *
              ((cA + 1) / (t - s) *
                lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                  (volume.restrict (ball x₀ t)) +
                (cA + 1) / (t - s) ^ 2 *
                  lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, cA, hcA, hstep⟩ :=
    exists_lpNorm_iteratedGradient_ball_le_of_lt (n := n) hp hp_top lam Lam
  refine ⟨C, δ, hδ, cA, hcA, fun {a b c x₀ R β γ} hloc hell hη hb hbβ hc hcγ {Omega} hR u f heq
    {s t} hs hst htR => ?_⟩
  have hR0 : 0 < R := hs.trans (hst.trans_le htR)
  have hpos := (measure_ball_pos volume x₀ hR0).ne'
  have hβ := nonneg_of_ae_restrict_norm_le hpos ((ae_restrict_iff' measurableSet_ball).2 hbβ)
  have hγ := nonneg_of_ae_restrict_abs_le hpos ((ae_restrict_iff' measurableSet_ball).2 hcγ)
  -- Moving the lower-order terms `L = ⟪b, ∇u⟫ + c u` to the right side gives
  -- `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f - L`, with `‖f - L‖_{B_t} ≤ ‖f‖_{B_R} + β ‖∇u‖_{B_t} + γ ‖u‖_{B_R}`.
  obtain ⟨heq', hgm, hgt⟩ :=
    ae_sum_mul_inner_eq_sub_and_memLp_and_lpNorm_le_of_sum_mul_inner_add_inner_add_mul_eq hR u
      (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hloc.aestronglyMeasurable).restrict
      (((ae_restrict_iff' measurableSet_ball).1 hell).mono fun x h hx =>
        (h hx).abs_apply_le (mem_singleton x))
      hb hbβ hc hcγ heq
  have hK : 0 ≤ C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1 := by
    obtain ⟨hlam, hle⟩ := pos_and_le_of_ae_restrict_uniformlyEllipticOn hpos hell
    have := hlam.le.trans hle
    positivity
  exact le_add_mul_of_le_add_of_le_add_mul_add_mul C.val_nonneg hK hcA hβ hγ lpNorm_nonneg
    lpNorm_nonneg hs hst htR
    (hstep hloc hell hη hR u hgm (heq'.mono fun x hx => by rw [Matrix.contraction_apply, hx]) hs
      hst htR) (hgt htR)

/-- **The interior Calderón–Zygmund estimate with lower-order terms for coefficients of vanishing
mean oscillation.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending
only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on
`ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)` are locally
integrable, uniformly elliptic with the constants `λ, Λ` at almost every point of `B(x₀, R)`, and of
VMO modulus `η_a(16 R) ≤ δ`, and let `b` and `c` be measurable lower-order coefficients with
`‖b(x)‖ ≤ β` and `|c(x)| ≤ γ` for almost every `x ∈ B_R = B(x₀, R)`. Let `r < R` with `B_R ⊆ Ω`.
Then every `u ∈ W^{2,p}(Ω)` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f` almost everywhere on `B_R`
satisfies

`(R - r)² ‖D²u‖_{Lᵖ(B_r)} ≤ C (R² ‖f‖_{Lᵖ(B_R)} + (1 + β R + γ R²)² ‖u‖_{Lᵖ(B_R)})`,

where `D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u` and `∇u` the weak gradient
`TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)`. The lower-order coefficients enter
only through the dimensionless quantities `β R` and `γ R²`, so the estimate is invariant under
the rescaling `u ↦ u(x₀ + R ·)`, and the right side involves only `f` and `u`, not the gradient of
`u`. No boundary condition on `u` is imposed, and `f` is not assumed to be in `Lᵖ`: the equation
and the bounds on the coefficients force it. -/
theorem
  exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
        {R β γ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
      ∀ {r : ℝ}, r < R →
        (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (R ^ 2 * lpNorm f p (volume.restrict (ball x₀ R)) +
            (1 + β * R + γ * R ^ 2) ^ 2 *
              lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, cA, hcA, hstep⟩ :=
    exists_lpNorm_iteratedGradient_ball_le_of_lt_of_sum_mul_inner_add_inner_add_mul_eq (n := n) hp
      hp_top lam Lam
  obtain ⟨cB, hcB, hinterp⟩ :=
    Wkp.exists_lpNorm_gradient_ball_le (E := EuclideanSpace ℝ (Fin (n + 1))) (mu := volume) hp_top
  -- The constants: `C`, `cA` from the step between concentric balls, `cB` from interpolation.
  set N : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 with hN
  set K : ℝ := C * N * max Lam 0 + 1 with hK
  set C₂ : ℝ := 8 * (cA + 1) + 256 * (cA + 1) ^ 2 * N + 16 * (cA + 1) * N * (4 * cB + 1) with hD
  refine ⟨Real.toNNReal (2 * C + C₂ * (K + C) ^ 2), δ, hδ,
    fun {a b c x₀ R β γ} hloc hell hη hb hbβ hc hcγ {Omega} hR u f heq {r} hrR => ?_⟩
  have hK1 : 1 ≤ K := le_add_of_nonneg_left (by rw [hN]; positivity)
  have hC₂ : 0 ≤ C₂ := by rw [hD, hN]; positivity
  have hC₃ : 0 ≤ 2 * C + C₂ * (K + C) ^ 2 := by positivity
  have hCfin := Real.coe_toNNReal _ hC₃
  have hF0 : 0 ≤ lpNorm f p (volume.restrict (ball x₀ R)) := lpNorm_nonneg
  have hz0 : 0 ≤ lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R)) := lpNorm_nonneg
  -- For `r ≤ 0` the ball `B_r` is empty and the left side vanishes.
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, Measure.restrict_empty, lpNorm_measure_zero, mul_zero, hCfin]
    exact mul_nonneg hC₃ (by positivity)
  have hR0 : 0 < R := hr.trans hrR
  have hpos := (measure_ball_pos volume x₀ hR0).ne'
  obtain ⟨hlam, hle⟩ := pos_and_le_of_ae_restrict_uniformlyEllipticOn hpos hell
  have hKΛ : C * N * Lam + 1 = K := by rw [hK, max_eq_left (hlam.le.trans hle)]
  have hβ := nonneg_of_ae_restrict_norm_le hpos ((ae_restrict_iff' measurableSet_ball).2 hbβ)
  have hγ := nonneg_of_ae_restrict_abs_le hpos ((ae_restrict_iff' measurableSet_ball).2 hcγ)
  have hw : 0 ≤ β * R + γ * R ^ 2 := by positivity
  -- Absorption: the weighted interior seminorms of `D²u`, `∇u` and `u`
  -- (`TauCeti.sq_mul_le_of_forall_le`) bound `(R - r)² ‖D²u‖_{B_r}`.
  have hΦ := sq_mul_le_of_forall_le
    (k := fun σ => lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ σ)))
    (h := fun σ => lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
      (volume.restrict (ball x₀ σ)))
    (y := fun σ => lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ σ))) hR0
    (mul_nonneg C.val_nonneg hF0)
    (by linarith [mul_nonneg (NNReal.coe_nonneg C) hw] : 1 ≤ K + C * (β * R + γ * R ^ 2))
    (by linarith : 0 ≤ cA + 1) hcB
    (by positivity : (0 : ℝ) ≤ N) (fun _ => lpNorm_nonneg) (fun _ => lpNorm_nonneg)
    (fun σ hσ => lpNorm_restrict_mono_set (Lp.memLp _) hR (ball_subset_ball hσ.2.le))
    (fun σ hσ => lpNorm_restrict_mono_set (Lp.memLp _) hR (ball_subset_ball hσ.2.le))
    (fun σ hσ => lpNorm_restrict_mono_set (Lp.memLp _) hR (ball_subset_ball hσ.2.le))
    (fun {s t} hs hst htR => by
      have h := hstep hloc hell hη hb hbβ hc hcγ hR u f heq hs hst htR
      rwa [hKΛ] at h)
    (fun {s t} hs hst htR {ε} hε => by
      simpa only [finrank_euclideanSpace_fin] using
        hinterp u hs hst ((ball_subset_ball htR).trans hR) hε) hr hrR
  rw [hCfin, add_assoc 1]
  exact le_mul_add_mul_sq_of_le C.val_nonneg hC₂ (by linarith) hw hF0 hz0 hΦ

/-- **The interior Calderón–Zygmund estimate for coefficients of vanishing mean oscillation.** Let
`1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`, `λ`
and `Λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, neither
symmetric nor continuous in general, whose operators `a(x)` are locally integrable, uniformly
elliptic with the constants `λ, Λ` at almost every point of `B(x₀, R)`, and of VMO modulus
`η_a(16 R) ≤ δ`: on every ball of radius at most `16 R`, `a` deviates in mean from its average by at
most `δ` in operator norm. Let `r < R` with `B(x₀, R) ⊆ Ω`. Then every `u ∈ W^{2,p}(Ω)` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `B_R = B(x₀, R)` satisfies

`(R - r)² ‖D²u‖_{Lᵖ(B_r)} ≤ C (R² ‖f‖_{Lᵖ(B_R)} + ‖u‖_{Lᵖ(B_R)})`,

where `D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u`. No boundary condition on `u`
is imposed, and `f` is not assumed to be in `Lᵖ`: the equation and the bound on `a` force it. This
is the case `b = 0`, `c = 0` of
`exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`.
For coefficients of vanishing mean oscillation the smallness holds below a radius `r₀` depending
on `a`, see `TauCeti.PDE.exists_lpNorm_iteratedGradient_ball_le_of_memVMO`. -/
theorem exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
      ∀ {r : ℝ}, r < R →
        (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (R ^ 2 * lpNorm f p (volume.restrict (ball x₀ R)) +
            lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) :=
  exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam |>.elim fun C ⟨δ, hδ, hmain⟩ =>
    ⟨C, δ, hδ, fun {a x₀ R} hloc hell hη {Omega} hR u f heq {r} hrR => by
      simpa using hmain (b := 0) (c := 0) (β := 0) (γ := 0) hloc hell hη aestronglyMeasurable_const
        (ae_of_all _ fun _ _ => by simp) aestronglyMeasurable_const (ae_of_all _ fun _ _ => by simp)
        hR u f (heq.mono fun x hx => by simpa using hx) hrR⟩

/-- **The interior estimate on the half ball, explicit in the VMO modulus.** The case
`r = R / 2` of `TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`, divided
by `(R / 2)²`: for `R > 0` with `η_a(16 R) ≤ δ`,

`‖D²u‖_{Lᵖ(B_{R/2})} ≤ C (‖f‖_{Lᵖ(B_R)} + R⁻² ‖u‖_{Lᵖ(B_R)})`. -/
private theorem exists_lpNorm_iteratedGradient_ball_half_le_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ → 0 < R →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict (ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨4 * C, δ, hδ, fun {a x₀ R} hloc hell hη hR0 {Omega} hR u f heq => ?_⟩
  have h := hmain hloc hell hη hR u f heq (show R / 2 < R by linarith)
  rw [show R - R / 2 = R / 2 by ring] at h
  calc lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2)))
      = 4 / R ^ 2 * ((R / 2) ^ 2 *
          lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2)))) := by
        field_simp
        ring
    _ ≤ 4 / R ^ 2 * (C * (R ^ 2 * lpNorm f p (volume.restrict (ball x₀ R)) +
          lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R)))) := by gcongr
    _ = _ := by
        push_cast
        field_simp

/-- **The interior Calderón–Zygmund estimate for coefficients of vanishing mean oscillation, below
a radius `r₀`.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`, depending only on `n`,
`p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`
whose operators `a(x)` have vanishing mean oscillation. Then there is a radius `r₀ > 0` such that
for every ball `B_R = B(x₀, R) ⊆ Ω` with `R ≤ r₀` at almost every point of which `a` is uniformly
elliptic with the constants `λ, Λ`, every `u ∈ W^{2,p}(Ω)` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost
everywhere on `B_R` satisfies

`‖D²u‖_{Lᵖ(B_{R/2})} ≤ C (‖f‖_{Lᵖ(B_R)} + R⁻² ‖u‖_{Lᵖ(B_R)})`.

For the explicit dependence of the admissible radii on the VMO modulus of `a`, see
`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`. -/
theorem exists_lpNorm_iteratedGradient_ball_le_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, R ≤ r₀ →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), UniformlyEllipticOn {x} a lam Lam) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict (ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_lpNorm_iteratedGradient_ball_half_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo => ?_⟩
  obtain ⟨hbmo, hlim⟩ := memVMO_iff_tendsto.1 hvmo
  -- The VMO modulus is below `δ` on `(0, r₁)`.
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  have hr₁' : 0 < r₁ := hr₁
  refine ⟨r₁ / 32, by positivity, fun {x₀ R} hRr hell {Omega} hR u f heq => ?_⟩
  rcases le_or_gt R 0 with hR0 | hR0
  · rw [ball_eq_empty.2 (by linarith), Measure.restrict_empty, lpNorm_measure_zero]
    exact mul_nonneg C.val_nonneg (add_nonneg lpNorm_nonneg
      (mul_nonneg (inv_nonneg.2 (sq_nonneg R)) lpNorm_nonneg))
  have hη : vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
      ENNReal.ofReal δ := (hsub ⟨by positivity, by linarith⟩).le
  exact hmain hbmo.locallyIntegrable hell hη hR0 hR u f heq

/-! ### The estimate on the whole space -/

/-- **The Calderón–Zygmund estimate in `W^{2,p}(ℝ^{n+1})`, explicit in the VMO modulus.** Let
`1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`, `λ`
and `Λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, neither
symmetric nor continuous in general, whose operators `a(x)` are locally integrable and uniformly
elliptic with the constants `λ, Λ` almost everywhere, and let `r₀ > 0` be a radius at which the VMO
modulus satisfies `η_a(16 r₀) ≤ δ`. Then every `u ∈ W^{2,p}(ℝ^{n+1})` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f ∈ Lᵖ(ℝ^{n+1})` almost everywhere satisfies

`‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} + r₀⁻² ‖u‖_{Lᵖ})`.

So the coefficient field enters only through `λ`, `Λ` and its VMO modulus. A field of vanishing
mean oscillation admits such a radius
(`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`), and a constant one
admits every radius (`TauCeti.vmoModulus_const`). -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_lpNorm_iteratedGradient_ball_half_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨2 ^ (n + 2) * C, δ, hδ, fun {a r₀} hloc hell hr₀ hη u f heq => ?_⟩
  -- The interior estimate on `B(y, r₀)`, at every centre `y`.
  have hlocal : ∀ y, lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball y (r₀ / 2))) ≤
      C * lpNorm f p (volume.restrict (ball y (2 * (r₀ / 2)))) +
        C * (r₀ ^ 2)⁻¹ *
          lpNorm (Wkp.value 2 u) p (volume.restrict (ball y (2 * (r₀ / 2)))) := fun y => by
    rw [show 2 * (r₀ / 2) = r₀ by ring]
    exact (hmain (x₀ := y) hloc (ae_restrict_of_ae hell) hη hr₀ (fun x _ => trivial) u f
      (ae_restrict_of_ae heq)).trans_eq (by ring)
  have hglobal := lpNorm_le_of_ae_lpNorm_restrict_ball_le_add (Fact.out : 1 ≤ p) hp_top
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top f)
    (Lp.memLp_of_restrict_coe_opens_top _) (by positivity) (by positivity) (half_pos hr₀)
    (Filter.Eventually.of_forall hlocal)
  rw [finrank_euclideanSpace_fin, ← Lp.norm_eq_lpNorm_of_restrict_coe_opens_top,
    ← Lp.norm_eq_lpNorm_of_restrict_coe_opens_top,
    ← Lp.norm_eq_lpNorm_of_restrict_coe_opens_top] at hglobal
  refine hglobal.trans_eq ?_
  push_cast
  ring

/-- **The Calderón–Zygmund estimate in `W^{2,p}(ℝ^{n+1})` for coefficients of vanishing mean
oscillation.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`, depending only on `n`, `p`,
`λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly
elliptic with the constants `λ, Λ` almost everywhere, whose operators `a(x)` have vanishing mean
oscillation. Then there is a radius `r₀ > 0` such that every `u ∈ W^{2,p}(ℝ^{n+1})` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f ∈ Lᵖ(ℝ^{n+1})` almost everywhere satisfies

`‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} + r₀⁻² ‖u‖_{Lᵖ})`.

There is such a radius `r₀`; any radius with `η_a(16 r₀) ≤ δ` works in
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le`, which states
the estimate for a given `r₀`. -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) →
      ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, hC hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- **The Calderón–Zygmund estimate in `W^{2,p}(ℝ^{n+1})` with lower-order terms, explicit in the
VMO modulus.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is `δ > 0`, depending only on `n`, `p`, `λ`
and `Λ`, and for all bounds `B, G ≥ 0` a constant `C`, depending only on `n`, `p`, `λ`, `Λ`, `B` and
`G`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, neither symmetric
nor continuous in general, whose operators `a(x)` are locally integrable and uniformly elliptic with
the constants `λ, Λ` almost everywhere, let `r₀ > 0` be a radius at which the VMO modulus satisfies
`η_a(16 r₀) ≤ δ`, and let `b`, `c` be measurable with `r₀ ‖b‖ ≤ B` and `r₀² |c| ≤ G` almost
everywhere. Then every `u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(ℝ^{n+1})`
almost everywhere satisfies

`‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} + r₀⁻² ‖u‖_{Lᵖ})`.

So the coefficients enter only through `λ`, `Λ`, the VMO modulus of `a` and the dimensionless
bounds `r₀ ‖b‖_∞` and `r₀² ‖c‖_∞`. The theorem generalises
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le`: with `b = 0`
and `c = 0` it recovers that estimate with a larger constant. -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B G : ℝ≥0, ∃ C : ℝ≥0,
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
        AEStronglyMeasurable b volume → (∀ᵐ x, r₀ * ‖b x‖ ≤ B) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r₀ ^ 2 * |c x| ≤ G) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C₀, δ, hδ, hC₀⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨δ, hδ, fun B G => ?_⟩
  -- The interpolation inequality is applied with the step `r₀ ε`, where `C₀ B ε ≤ 1 / 2`.
  set ε : ℝ := (2 * C₀ * B + 1)⁻¹ with hε_def
  have hε : 0 < ε := by positivity
  have hCε : (C₀ : ℝ) * B * ε ≤ 1 / 2 := by
    rw [hε_def, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg C₀.coe_nonneg B.coe_nonneg]
  set K : ℝ := B * (((n + 1 : ℕ) : ℝ) ^ 2 / ε) + G + 1
  have hK : 0 ≤ K := by positivity
  refine ⟨(2 * C₀ * (1 + K)).toNNReal,
    fun {a b c r₀} hloc hell hr₀ hη hb hbB hc hcG u f heq => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hr₀2 : 0 < r₀ ^ 2 := by positivity
  -- Move the lower-order terms to the right side, with `‖b‖ ≤ r₀⁻¹ B` and `|c| ≤ r₀⁻² G`.
  obtain ⟨g, hg, hgf⟩ := Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq hb.restrict
    (ae_restrict_of_ae (hbB.mono fun _ hx => (le_inv_mul_iff₀ hr₀).2 hx)) hc.restrict
    (ae_restrict_of_ae (hcG.mono fun _ hx => (Real.norm_eq_abs _).trans_le
      ((le_inv_mul_iff₀ hr₀2).2 hx))) _ (Wkp.value 2 u) f (ae_restrict_of_ae heq)
  set D := ‖Wkp.iteratedGradient 1 u‖
  set U := ‖Wkp.value 2 u‖
  set V := ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
  have hf : 0 ≤ ‖f‖ := norm_nonneg _
  -- The gradient term, by the interpolation inequality with step `r₀ ε`.
  have hV : r₀⁻¹ * B * V ≤ B * ε * D + B * (((n + 1 : ℕ) : ℝ) ^ 2 / ε) * (r₀ ^ 2)⁻¹ * U := by
    have hinterp := Wkp.norm_iteratedGradient_lowerOrder_le hp_top u (mul_pos hr₀ hε)
    rw [finrank_euclideanSpace_fin] at hinterp
    calc r₀⁻¹ * B * V ≤ r₀⁻¹ * B * (r₀ * ε * D + ((n + 1 : ℕ) : ℝ) ^ 2 / (r₀ * ε) * U) := by
          gcongr
      _ = _ := by field_simp
  -- Absorb the Hessian term `C₀ B ε D ≤ D / 2`.
  have hCBD : (C₀ : ℝ) * (B * ε * D) ≤ D / 2 := by
    have := mul_le_mul_of_nonneg_right hCε (norm_nonneg (Wkp.iteratedGradient 1 u))
    linarith
  have hD : D ≤ C₀ * (‖f‖ + K * ((r₀ ^ 2)⁻¹ * U)) + D / 2 := by
    calc D ≤ C₀ * (‖g‖ + (r₀ ^ 2)⁻¹ * U) :=
          hC₀ hloc hell hr₀ hη u g (hg.filter_mono Measure.ae_le_ae_restrict_coe_opens_top)
      _ ≤ C₀ * ((‖f‖ + (B * ε * D + B * (((n + 1 : ℕ) : ℝ) ^ 2 / ε) * (r₀ ^ 2)⁻¹ * U) +
          (r₀ ^ 2)⁻¹ * G * U) + (r₀ ^ 2)⁻¹ * U) := by
        gcongr
        exact hgf.trans (by gcongr)
      _ = C₀ * (‖f‖ + K * ((r₀ ^ 2)⁻¹ * U)) + C₀ * (B * ε * D) := by ring
      _ ≤ _ := by gcongr
  have hρU : 0 ≤ (r₀ ^ 2)⁻¹ * U := by positivity
  calc D ≤ 2 * C₀ * (‖f‖ + K * ((r₀ ^ 2)⁻¹ * U)) := by linarith
    _ ≤ 2 * C₀ * (1 + K) * (‖f‖ + (r₀ ^ 2)⁻¹ * U) := by
      rw [mul_assoc (2 * (C₀ : ℝ))]
      gcongr
      nlinarith [mul_nonneg hK hf]

/-- **The Calderón–Zygmund estimate in `W^{2,p}(ℝ^{n+1})` for coefficients of vanishing mean
oscillation, with lower-order terms.** Let `1 < p < ∞`, let `a` be a coefficient matrix on
`ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ` almost everywhere, whose operators `a(x)` have
vanishing mean oscillation, and let `b`, `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` almost
everywhere. Then there is a constant `C` such that every `u ∈ W^{2,p}(ℝ^{n+1})` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(ℝ^{n+1})` almost everywhere satisfies

`‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} + ‖u‖_{Lᵖ})`.

The constant `C` depends on `a` through a radius `r₀` below which its mean oscillation is small;
the estimate in terms of the VMO modulus and `r₀` is, in the `TauCeti.PDE` namespace,
`exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`. -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : ∀ᵐ x, UniformlyEllipticOn {x} a lam Lam)
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {β γ : ℝ} (hb : AEStronglyMeasurable b volume)
    (hbβ : ∀ᵐ x, ‖b x‖ ≤ β) (hc : AEStronglyMeasurable c volume) (hcγ : ∀ᵐ x, |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
      (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
      (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
      ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hC⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  obtain ⟨C, hC⟩ := hC (r₀ * β).toNNReal (r₀ ^ 2 * γ).toNNReal
  refine ⟨C * max 1 (r₀ ^ 2)⁻¹, fun u f heq => ?_⟩
  refine (hC hvmo.memBMO.locallyIntegrable hell hr₀ hη hb (hbβ.mono fun _ hx => ?_) hc
    (hcγ.mono fun _ hx => ?_) u f heq).trans ?_
  · exact (mul_le_mul_of_nonneg_left hx hr₀.le).trans (Real.le_coe_toNNReal _)
  · exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (Real.le_coe_toNNReal _)
  · rw [mul_assoc]
    gcongr
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Estimate

end PDE

end TauCeti
