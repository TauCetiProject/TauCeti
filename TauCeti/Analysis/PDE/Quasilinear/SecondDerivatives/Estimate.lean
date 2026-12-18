/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Quasilinear.GlobalHolder
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.DivergenceForm
import TauCeti.Analysis.Holder.C2HolderBoundary.Chart
import TauCeti.Analysis.PDE.Quasilinear.GradientEstimate
import TauCeti.Analysis.PDE.Quasilinear.Regularity
import TauCeti.Analysis.PDE.Quasilinear.SecondDerivatives.Basic
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Representative
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The global `C^{2,α}` estimate for quasilinear divergence-form equations

Let `0 < α < 1` and let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`). Consider the quasilinear Dirichlet problem

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`,

for `u ∈ H¹(Ω)` and boundary values `φ ∈ C^{2,α}(Ω)` represented by `g ∈ H¹(Ω)`, the boundary
condition meaning `u - g ∈ H¹₀(Ω)`, whose coefficient matrix depends on the solution. This file
proves the quantitative form of the global `C^{2,α}` regularity of its weak solutions (in the
`TauCeti.PDE` namespace,
`exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear`).
Fix a range `[-M, M]`, ellipticity constants `λ, Λ`, constants `K_x, L, K` and a bound `D` on the
data. Let `A(x, s)`, for `s ∈ [-M, M]` only, be uniformly elliptic with constants `λ, Λ` on
`closure Ω`, `α`-Hölder in `x ∈ closure Ω` with constant `K_x` and Lipschitz in `s` with constant
`L`, and let the entries of `A` be `C¹` in `(x, s)` on `Ω × ℝ` with derivatives bounded by `K` and
`α`-Hölder with constant `K` on `Ω × [-M, M]`. Let `f` and the weak divergence `d` of `G` be bounded
by `D` and `α`-Hölder with constant `D` on `Ω`, and let `‖φ‖_{C^{2,α}(Ω)} ≤ D`. If
`‖u - g‖_{H¹(Ω)} ≤ D` and `|u| ≤ M` almost everywhere, then `u` agrees almost everywhere with an
element `v` of `C^{2,α}(Ω)` such that `v - φ` vanishes on `∂Ω` and `‖v‖_{C^{2,α}(Ω)} ≤ C`, where `C`
depends only on `Ω`, `α`, `λ`, `Λ`, `M`, `K_x`, `L`, `K` and `D`, and not on `A`, `f`, `G`, `φ`, `g`
or `u` otherwise. For zero boundary values, `u ∈ H¹₀(Ω)`, the element `v` vanishes on `∂Ω`
(`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear`).

The estimate is also stated normalized by the ellipticity constant, as the README's conventions ask
of Schauder estimates: if `Λ ≤ ratio · λ`, the constants `K_x, L, K` of `A` are replaced by
`K_x λ, L λ, K λ` and the bounds and Hölder constants of `f` and `d` by `D λ`, then the constant
depends on `ratio` in place of `λ, Λ`, and holds for every `λ > 0` (in the `TauCeti.PDE` namespace,
`exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear_of_le_mul`
and its zero-boundary-value form
`exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear_of_le_mul`).
Dividing `A`, `f` and `G` by `λ` does not change the weak solutions, and reduces these to the
estimates at the ellipticity constants `1, ratio`.

So only the constants of `A` on the range of the solution enter. This makes the qualitative
theorem
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`
quantitative. As for the global `C^{1,β}` estimate
`TauCeti.PDE.exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule`,
the bound `M` on `u` is an input; in the classical theory it is supplied by a maximum principle.

## The argument

* **The boundary values.** On the Lipschitz domain `Ω`, `∇g` agrees almost everywhere with a field
  that is bounded by `‖φ‖_{C^{2,α}(Ω)}` and `α`-Hölder on `closure Ω` with constant a multiple of it
  (`TauCeti.W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend`).
* **The divergence datum.** If `G` has weak divergence `d`, then `u` is a weak solution with the
  single datum `f - d` and no divergence term
  (`TauCeti.HasWeakDivergenceOn.setIntegral_inner_gradient_add_setIntegral_mul_eq`), and
  `|f - d| ≤ 2D`.
* **`C^{1,α}`, with constants.** The global `C^{1,β}` estimate for quasilinear equations with
  boundary values at `β = α` and with the datum in `L^∞(Ω)`
  (in the `TauCeti.PDE` namespace,
  `exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule`, whose
  boundary charts a `C^{2,α}` boundary supplies by
  `Set.HasC2HolderBoundary.exists_chart_of_mem_frontier`) makes `∇u` agree almost everywhere with a
  field `h` that is `α`-Hölder on `closure Ω` with constant `C₁` and bounded there by `C₁`, with
  `C₁` fixed before `A`.
* **A Lipschitz representative.** The difference `u - g ∈ H¹₀(Ω)` has the continuous bounded
  gradient `h - ∇g`, so it has a continuous representative
  (`TauCeti.W1p0.exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith`), and adding `φ` gives a
  continuous representative `ū` of `u`, with `|ū| ≤ M` on `Ω` by continuity
  (`ContinuousOn.le_of_ae_le`). On the Lipschitz domain `Ω` it is `C¹` with `∇ū = h` and Lipschitz
  with constant a multiple of `C₁ + M`
  (`TauCeti.W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq`).
* **The frozen coefficient.** By the chain rule the derivative of `x ↦ A(x, ū(x))` is
  `DA(x, ū(x)) ∘ (id, Dū(x))`, so it is bounded by `K max(1, C₁)` and `α`-Hölder on `Ω` with a
  constant depending only on `K`, `C₁`, the Lipschitz constant of `ū` and `α`
  (`TauCeti.PDE.holderOnWith_fderiv_comp_and_norm_fderiv_comp_le`).
* **The linear estimate.** `u` solves the linear problem with the frozen coefficient, and the global
  linear Schauder estimate with boundary values, uniform in the coefficients
  (`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le`), bounds
  the `C^{2,α}` norm of the solution by its constant times `5D`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 6.6 (the global Schauder estimate) and Chapter 13 (gradient Hölder estimates for
  quasilinear equations, and higher regularity once the gradient is Hölder).
* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968, Chapter 4, Section 6.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **`C^{1,α}` with boundary values and a divergence datum, with constants.** Under the hypotheses
of
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear`
other than the differentiability of `A`, there is `C₁`, fixed before `A`, `f`, `G`, `φ`, `g` and
`u`, such that `∇u` agrees almost everywhere on `Ω` with a field that is `α`-Hölder on `Ω` with
constant `C₁` and bounded there by `C₁`. The divergence datum is absorbed into the bounded datum
`f - d`. -/
private theorem exists_holderOnWith_gradient_and_norm_le_of_sub_mem_w1p0Submodule
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (lam Lam : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L D : ℝ≥0) :
    ∃ C₁ : ℝ≥0, ∀ {u g : W1p volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {φ : CkHolderSpaceOn 2 α Ω ℝ},
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ D) → HolderOnWith D α f Ω →
      HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ D) → HolderOnWith D α d Ω →
      ‖φ‖ ≤ D → W1p.value g =ᵐ[volume.restrict Ω] φ.extend →
      u - g ∈ w1p0Submodule volume Ω 2 → ‖u - g‖ ≤ D →
      (∀ᵐ x ∂volume.restrict Ω, |W1p.value u x| ≤ M) →
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧ HolderOnWith C₁ α h Ω ∧
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h y‖ ≤ C₁ := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  obtain ⟨Cf, hCf⟩ := W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend
    (μ := volume) hb hLip hα hα1.le (p := 2)
  -- The global `C^{1,β}` estimate with boundary values at `β = α`, for a datum in `L^∞(Ω)`, with
  -- every bound on the data at most `D₁ = 2D + C_f D`.
  set D₁ : ℝ≥0 := 2 * D + Cf * D
  obtain ⟨C₁, -, H₁⟩ :=
    exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule hα hα1
      le_rfl le_top (by simpa using hα1.le) hb
      (fun x hx => hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hα1.le hx) lam Lam
      hM Kx L D₁
  refine ⟨C₁.toNNReal, fun {u g A f d G φ} hA hAx hAs hfM hf hG hdM hd hφD hg hug hugD huM hu =>
    ?_⟩
  have hDD₁ : (D : ℝ) ≤ D₁ :=
    NNReal.coe_le_coe.2 (le_add_right (by rw [two_mul]; exact le_add_self))
  have hφD' : ‖φ‖₊ ≤ D := by rwa [← NNReal.coe_le_coe, coe_nnNorm]
  -- The gradient of the boundary datum.
  obtain ⟨Dg, hgDg, hDgK, hDgM⟩ := hCf φ hg
  -- The divergence datum is absorbed into `f - d`, which is bounded by `2D`.
  have hu' : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
      (∫ x in Ω, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
        ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, (f x - d x) * ψ x :=
    fun ψ => by
      rw [hu ψ, hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
        ((hf.continuousOn hα).locallyIntegrableOn hΩm) ψ]
      simp
  have hFtop : MemLp (fun x => f x - d x) ⊤ (volume.restrict Ω) :=
    (hf.sub hd).memLp_top hα hb hΩm subset_rfl
  have hFD : (eLpNorm (fun x => f x - d x) ⊤ (volume.restrict Ω)).toReal ≤ D₁ := by
    refine (toReal_eLpNorm_top_le_max_of_ae_bound hFtop.aestronglyMeasurable
      (ae_restrict_of_forall_mem hΩm fun x hx => ?_)).trans (max_le le_rfl (by positivity))
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ((add_le_add (hfM x hx) (hdM x hx)).trans ?_)
    exact_mod_cast le_add_right (two_mul D).ge
  obtain ⟨h, hae, hhK, hhM⟩ := H₁ (G := 0) (KG := 0) hA hAx hAs (fun _ _ _ _ => by simp)
    zero_le hFtop hFD hug (hugD.trans hDD₁) hg φ.contDiffOn_extend.continuousOn
    (fun x hx => by
      rw [φ.extend_apply_of_mem hx, ← Real.norm_eq_abs]
      exact ((φ.norm_apply_le _).trans hφD).trans hDD₁)
    hgDg hDgK ((mul_le_mul_right hφD' Cf).trans le_add_self)
    (fun y hy => ((hDgM y hy).trans hφD).trans hDD₁) huM hu'
  exact ⟨h, hae, hhK.mono subset_closure, fun y hy =>
    (hhM y (subset_closure hy)).trans (Real.le_coe_toNNReal _)⟩

/-- **A continuous representative with boundary values.** Let `Ω` be bounded, let `g ∈ H¹(Ω)`
represent `φ ∈ C^{2,α}(Ω)`, and let `u - g ∈ H¹₀(Ω)` with `|u| ≤ M` almost everywhere on `Ω`. If
`∇u` and `∇g` agree almost everywhere on `Ω` with fields that are continuous and bounded on `Ω`,
then `u` agrees almost everywhere on `Ω` with a function that is `C¹` on `Ω` and bounded there by
`M`: the sum of `φ` and a `C¹` representative of `u - g`
(`TauCeti.W1p0.exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith`). -/
private theorem exists_value_ae_eq_and_contDiffOn_and_abs_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) {M : ℝ}
    {u g : W1p volume Ω 2} {φ : CkHolderSpaceOn 2 α Ω ℝ}
    {h Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {Kh KD : ℝ}
    (hug : u - g ∈ w1p0Submodule volume Ω 2) (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend)
    (hu : ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h) (hh : ContinuousOn h Ω)
    (hhK : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h x‖ ≤ Kh)
    (hgD : ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg) (hD : ContinuousOn Dg Ω)
    (hDK : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖Dg x‖ ≤ KD)
    (huM : ∀ᵐ x ∂volume.restrict Ω, |W1p.value u x| ≤ M) :
    ∃ ub : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, W1p.value u =ᵐ[volume.restrict Ω] ub ∧
      ContDiffOn ℝ 1 ub Ω ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |ub x| ≤ M := by
  obtain ⟨w, hw, hwC, -, -⟩ := W1p0.exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith hb
    (⟨u - g, hug⟩ : W1p0 volume Ω 2) (g := fun x => h x - Dg x) (K := Kh.toNNReal + KD.toNNReal)
    ((W1p.gradient_sub_ae u g).trans (hu.sub hgD)) (hh.sub hD) fun x hx =>
      (norm_sub_le _ _).trans (add_le_add ((hhK x hx).trans (Real.le_coe_toNNReal _))
        ((hDK x hx).trans (Real.le_coe_toNNReal _)))
  have huub : W1p.value u =ᵐ[volume.restrict Ω] fun x => w x + φ.extend x := by
    filter_upwards [hw, W1p.value_sub_ae u g, hg] with x h1 h2 h3
    simp only [← h1, h2, Pi.sub_apply, ← h3, sub_add_cancel]
  have hubC : ContDiffOn ℝ 1 (fun x => w x + φ.extend x) Ω :=
    hwC.add (φ.contDiffOn_extend.of_le (by norm_num))
  exact ⟨_, huub, hubC, ContinuousOn.le_of_ae_le Ω.isOpen hubC.continuousOn.abs continuousOn_const
    (by filter_upwards [huub, huM] with y h1 h2; rwa [← h1])⟩

/-- **The global `C^{2,α}` estimate for quasilinear equations with boundary values.** Let
`0 < α < 1`, let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary, and fix `λ, Λ`, a range
bound `M ≥ 0`, constants `K_x, L, K` and a bound `D` on the data. There is a constant `C ≥ 0` such
that the following holds.

Let `A(x, s)` be, for `s ∈ [-M, M]`, uniformly elliptic with constants `λ, Λ` on `closure Ω`,
`α`-Hölder in `x ∈ closure Ω` with constant `K_x` and Lipschitz in `s ∈ [-M, M]` with constant `L`.
Let the entries of `A` be `C¹` in `(x, s)` on `Ω × ℝ`, with derivatives bounded by `K` and
`α`-Hölder with constant `K` on `Ω × [-M, M]`. Let `f` be bounded by `D` and `α`-Hölder with
constant `D` on `Ω`, and let the vector field `G` have a weak divergence `d` on `Ω` bounded by `D`
and `α`-Hölder with constant `D` there. Let `φ ∈ C^{2,α}(Ω)` with `‖φ‖_{C^{2,α}(Ω)} ≤ D` be
represented by `g ∈ H¹(Ω)`, and let `u ∈ H¹(Ω)` with `‖u - g‖_{H¹(Ω)} ≤ D` and `|u| ≤ M` almost
everywhere on `Ω` be a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`,

that is `u - g ∈ H¹₀(Ω)` and `∫_Ω ⟨A(x, u) ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test
function `ψ`. Then `u` agrees almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` such that
`v - φ` vanishes on `∂Ω` and `‖v‖_{C^{2,α}(Ω)} ≤ C`.

The constant depends only on `Ω`, `α`, `λ`, `Λ`, `M`, `K_x`, `L`, `K` and `D`: only the constants of
`A` on the range `[-M, M]` of the solution enter, and of the boundary values only their norm in
`C^{2,α}(Ω)`. -/
theorem exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (lam Lam : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L K D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {φ : CkHolderSpaceOn 2 α Ω ℝ},
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      (∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
        ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ)) →
      (∀ i j, ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M,
        ‖fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j) p‖ ≤ K) →
      (∀ i j, HolderOnWith K α
        (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
        ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M)) →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ D) → HolderOnWith D α f Ω →
      HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ D) → HolderOnWith D α d Ω →
      ‖φ‖ ≤ D → W1p.value g =ᵐ[volume.restrict Ω] φ.extend →
      u - g ∈ w1p0Submodule volume Ω 2 → ‖u - g‖ ≤ D →
      (∀ᵐ x ∂volume.restrict Ω, |W1p.value u x| ≤ M) →
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ v : CkHolderSpaceOn 2 α Ω ℝ,
        v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
        W1p.value u =ᵐ[volume.restrict Ω] v.extend ∧ ‖v‖ ≤ C := by
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  -- **`C^{1,α}`, with constants**: a bound `C₁` on `∇u` and its Hölder constant, fixed first.
  obtain ⟨C₁, H₁⟩ := exists_holderOnWith_gradient_and_norm_le_of_sub_mem_w1p0Submodule hb hbdry hα
    hα1 lam Lam hM Kx L D
  obtain ⟨Cf, hCf⟩ := W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend
    (μ := volume) hb hLip hα hα1.le (p := 2)
  -- Continuous representatives with continuous bounded gradients are Lipschitz on `Ω`.
  obtain ⟨CL, hCL⟩ :=
    W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq (μ := volume) hb hLip (p := 2)
  -- **The linear estimate**, uniform over coefficients whose `C^{1,α}` bounds depend only on `K`,
  -- `C₁`, the Lipschitz constant `K_v` of the solution and `α`, as those of the frozen coefficient
  -- do.
  set Kv := CL * (C₁ + M.toNNReal)
  set K' := max (K * max 1 C₁) (K * C₁ + max 1 C₁ * (K * max 1 Kv ^ (α : ℝ)))
  obtain ⟨C₂, hC₂, H₂⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le hb hbdry hα hα1 lam
      Lam K'
  refine ⟨C₂ * (D + D + D + D + D), by positivity,
    fun {u g A f d G φ} hA hAx hAs hAC hdAM hdA hfM hf hG hdM hd hφD hg hug hugD huM hu => ?_⟩
  obtain ⟨h, hae, hhK, hhM⟩ := H₁ hA hAx hAs hfM hf hG hdM hd hφD hg hug hugD huM hu
  obtain ⟨Dg, hgDg, hDgK, hDgM⟩ := hCf φ hg
  -- **A continuous representative** `ū` of `u`, with values in `[-M, M]`.
  obtain ⟨ub, huub, hubC, hubM⟩ := exists_value_ae_eq_and_contDiffOn_and_abs_le hb hug hg hae
    (hhK.continuousOn hα) hhM hgDg ((hDgK.continuousOn hα).mono subset_closure)
    (fun x hx => hDgM x (subset_closure hx)) huM
  -- **A `C¹` representative** with `∇ū = h`, `K_v`-Lipschitz and with values in `[-M, M]`.
  obtain ⟨hder, hubL⟩ := hCL (M := M.toNNReal) (L := C₁) huub hubC.continuousOn
    (fun x hx => (hubM x hx).trans (Real.le_coe_toNNReal M)) hae (hhK.continuousOn hα) hhM
  have hubI : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ub x ∈ Icc (-M) M :=
    fun x hx => abs_le.1 (hubM x hx)
  -- **The frozen coefficient** `x ↦ A(x, ū(x))` is `C^{1,α}` on `Ω` with bounds `K'`.
  have hFr := holderOnWith_fderiv_comp_and_norm_fderiv_comp_le hAC subset_rfl hdA
    (fun x hx => ⟨hx, hubI x hx⟩) (fun i j x hx => hdAM i j _ ⟨hx, hubI x hx⟩) hubL hder hhK hhM
  have hM0 : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.2 hM, hM⟩
  -- **The linear estimate** for the equation with the frozen coefficient.
  obtain ⟨v, hv, huv, hvC⟩ := H₂ (fun x => A x (ub x))
    (UniformlyEllipticOn.of_bounds (hA 0 hM0).pos (hA 0 hM0).le
      (fun x hx => (hA _ (hubI x hx)).lower_bound (subset_closure hx))
      fun x hx => (hA _ (hubI x hx)).upper_bound (subset_closure hx))
    (fun i j => (hAC i j).comp (contDiffOn_id.prodMk hubC) fun _ hx => ⟨hx, trivial⟩)
    (fun i j x hx => ((hFr i j).2 x hx).trans (by exact_mod_cast le_max_left _ _))
    (fun i j => ((hFr i j).1.mono_const (le_max_right _ _)))
    f d G D D D D hfM hf hG hdM hd φ u g hug hg fun ψ => by
      rw [← hu ψ]
      exact energyFormH1_congr_ae (huub.mono fun x hx => by rw [hx]) .rfl .rfl _ _
  exact ⟨v, hv, huv, hvC.trans (by gcongr)⟩

/-- **The global `C^{2,α}` estimate for quasilinear equations.** Let `0 < α < 1`, let
`Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary, and fix `λ, Λ`, a range bound `M ≥ 0`,
constants `K_x, L, K` and a bound `D` on the data. There is a constant `C ≥ 0` such that the
following holds.

Let `A(x, s)` be, for `s ∈ [-M, M]`, uniformly elliptic with constants `λ, Λ` on `closure Ω`,
`α`-Hölder in `x ∈ closure Ω` with constant `K_x` and Lipschitz in `s ∈ [-M, M]` with constant `L`.
Let the entries of `A` be `C¹` in `(x, s)` on `Ω × ℝ`, with derivatives bounded by `K` and
`α`-Hölder with constant `K` on `Ω × [-M, M]`. Let `f` be bounded by `D` and `α`-Hölder with
constant `D` on `Ω`, and let the vector field `G` have a weak divergence `d` on `Ω` bounded by `D`
and `α`-Hölder with constant `D` there. Let `u ∈ H¹₀(Ω)` with `‖u‖_{H¹(Ω)} ≤ D` and `|u| ≤ M`
almost everywhere on `Ω` be a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`,

that is `∫_Ω ⟨A(x, u) ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test function `ψ`. Then `u`
agrees almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` vanishing on `∂Ω` with
`‖v‖_{C^{2,α}(Ω)} ≤ C`.

The constant depends only on `Ω`, `α`, `λ`, `Λ`, `M`, `K_x`, `L`, `K` and `D`: only the constants of
`A` on the range `[-M, M]` of the solution enter. This is the case `φ = 0` of the estimate with
boundary values (in the `TauCeti.PDE` namespace,
`exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear`). -/
theorem exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (lam Lam : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L K D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : W1p0 volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))},
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      (∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
        ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ)) →
      (∀ i j, ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M,
        ‖fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j) p‖ ≤ K) →
      (∀ i j, HolderOnWith K α
        (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
        ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M)) →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ D) → HolderOnWith D α f Ω →
      HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ D) → HolderOnWith D α d Ω →
      ‖u‖ ≤ D → (∀ᵐ x ∂volume.restrict Ω, |W1p.value (u : W1p volume Ω 2) x| ≤ M) →
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
          (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
        W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend ∧ ‖v‖ ≤ C := by
  obtain ⟨C, hC0, H⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear hb
      hbdry hα hα1 lam Lam hM Kx L K D
  refine ⟨C, hC0, fun {u A f d G} hA hAx hAs hAC hdAM hdA hfM hf hG hdM hd huD huM hu => ?_⟩
  obtain ⟨v, hv, huv, hvC⟩ := H (g := 0) (φ := 0) hA hAx hAs hAC hdAM hdA hfM hf hG hdM hd
    (by simp) (by
      rw [CkHolderSpaceOn.extend_zero]
      exact W1p.value_zero_ae)
    (by simp) (by rwa [sub_zero]) huM hu
  exact ⟨v, by simpa using hv, huv, hvC⟩


/-! ### The estimates normalized by the ellipticity constant -/

/-- **The global `C^{2,α}` estimate for quasilinear equations with boundary values, normalized by
the ellipticity constant.** Let `0 < α < 1`, let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}`
boundary, and fix `ratio`, a range bound `M ≥ 0`, constants `K_x, L, K` and a bound `D`. There is a
constant `C ≥ 0`, depending only on `Ω`, `α`, `ratio`, `M`, `K_x`, `L`, `K` and `D`, such that the
following holds for every `λ > 0`.

Let `A(x, s)` be, for `s ∈ [-M, M]`, uniformly elliptic with constants `λ, Λ` on `closure Ω`, where
`Λ ≤ ratio · λ`, `α`-Hölder in `x ∈ closure Ω` with constant `K_x λ` and Lipschitz in
`s ∈ [-M, M]` with constant `L λ`. Let the entries of `A` be `C¹` in `(x, s)` on `Ω × ℝ`, with
derivatives bounded by `K λ` and `α`-Hölder with constant `K λ` on `Ω × [-M, M]`. Let `f` be
bounded by `D λ` and `α`-Hölder with constant `D λ` on `Ω`, and let the vector field `G` have a weak
divergence `d` on `Ω` bounded by `D λ` and `α`-Hölder with constant `D λ` there. Let
`φ ∈ C^{2,α}(Ω)` with `‖φ‖_{C^{2,α}(Ω)} ≤ D` be represented by `g ∈ H¹(Ω)`, and let `u ∈ H¹(Ω)`
with `‖u - g‖_{H¹(Ω)} ≤ D` and `|u| ≤ M` almost everywhere on `Ω` be a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`.

Then `u` agrees almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` such that `v - φ`
vanishes on `∂Ω` and `‖v‖_{C^{2,α}(Ω)} ≤ C`.

Dividing `A`, `f` and `G` by `λ` does not change the weak solutions, so the ellipticity constants
enter only through their ratio, while the constants of `A` and the data are measured relative to
`λ`. The bounds on `φ` and `u` are not divided, since they concern the solution. Compare the
estimate for fixed `λ, Λ` (in the `TauCeti.PDE` namespace,
`exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear`), whose
constant depends on `λ` and `Λ` separately. -/
theorem
exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear_of_le_mul
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (ratio : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L K D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ≥0} {Lam : ℝ} {u g : W1p volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {φ : CkHolderSpaceOn 2 α Ω ℝ}, Lam ≤ ratio * lam →
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith (Kx * lam) α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith (L * lam) (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      (∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
        ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ)) →
      (∀ i j, ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M,
        ‖fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j) p‖ ≤ K * lam) →
      (∀ i j, HolderOnWith (K * lam) α
        (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
        ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M)) →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ D * lam) →
      HolderOnWith (D * lam) α f Ω → HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ D * lam) →
      HolderOnWith (D * lam) α d Ω →
      ‖φ‖ ≤ D → W1p.value g =ᵐ[volume.restrict Ω] φ.extend →
      u - g ∈ w1p0Submodule volume Ω 2 → ‖u - g‖ ≤ D →
      (∀ᵐ x ∂volume.restrict Ω, |W1p.value u x| ≤ M) →
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ v : CkHolderSpaceOn 2 α Ω ℝ,
        v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
        W1p.value u =ᵐ[volume.restrict Ω] v.extend ∧ ‖v‖ ≤ C := by
  obtain ⟨C, hC, H⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear hb
      hbdry hα hα1 1 ratio hM Kx L K D
  refine ⟨C, hC, fun {lam Lam u g A f d G φ} hratio hA hAx hAs hAC hdAM hdA hfM hf hG hdM hd hφD
    hg hug hugD huM hu => ?_⟩
  have hlam : (0 : ℝ) < lam := (hA 0 ⟨neg_nonpos.2 hM, hM⟩).pos
  -- Divide `A`, `f`, `d` and `G` by `λ`.
  obtain ⟨hA', hAx', hAs'⟩ :=
    uniformlyEllipticOn_and_holderOnWith_and_lipschitzOnWith_inv_smul_of_le_mul hratio hA hAx hAs
  have hentry : ∀ i j, (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => ((lam : ℝ)⁻¹ • A p.1 p.2) i j)
      = (lam : ℝ)⁻¹ • fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j :=
    fun i j => funext fun p => by simp
  have : Invertible ((lam : ℝ)⁻¹) := invertibleOfNonzero (inv_ne_zero hlam.ne')
  have hderiv : ∀ i j,
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => ((lam : ℝ)⁻¹ • A p.1 p.2) i j) =
        (lam : ℝ)⁻¹ • fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j :=
    fun i j => funext fun p => by rw [hentry]; exact fderiv_const_smul_of_invertible _
  -- Dividing a constant `N λ` by `λ` gives `N`.
  have hdiv : ∀ (N : ℝ≥0) (X : ℝ), X ≤ N * lam → (lam : ℝ)⁻¹ * X ≤ N :=
    fun N X hX => (inv_mul_le_iff₀ hlam).2 (hX.trans_eq (mul_comm _ _))
  have hK : ∀ N : ℝ≥0, N * lam * ‖(lam : ℝ)⁻¹‖₊ ≤ N := fun N => by
    rw [← NNReal.coe_inv, NNReal.nnNorm_eq, mul_assoc]
    exact mul_le_of_le_one_right' mul_inv_le_one
  have hscale : ∀ {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |h x| ≤ D * lam) →
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |((lam : ℝ)⁻¹ • h) x| ≤ D :=
    fun hh x hx => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hlam)]
      exact hdiv D _ (hh x hx)
  refine H (A := fun x s => (lam : ℝ)⁻¹ • A x s) (f := (lam : ℝ)⁻¹ • f) (d := (lam : ℝ)⁻¹ • d)
    (G := (lam : ℝ)⁻¹ • G) hA' hAx' hAs'
    (fun i j => by rw [hentry]; exact (hAC i j).const_smul (lam : ℝ)⁻¹) (fun i j p hp => ?_)
    (fun i j => by rw [hderiv]; exact ((hdA i j).smul (lam : ℝ)⁻¹).mono_const (hK K))
    (hscale hfM) ((hf.smul _).mono_const (hK D)) (hG.const_smul _) (hscale hdM)
    ((hd.smul _).mono_const (hK D)) hφD hg hug hugD huM fun ψ => ?_
  · rw [hderiv, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
    exact hdiv K _ (hdAM i j p hp)
  · have hψ := energyFormH1_smul_coefficients_eq_of_eq (lam : ℝ)⁻¹ (hu ψ)
    simp only [smul_zero] at hψ
    exact hψ

/-- **The global `C^{2,α}` estimate for quasilinear equations, normalized by the ellipticity
constant.** Let `0 < α < 1`, let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary, and fix
`ratio`, a range bound `M ≥ 0`, constants `K_x, L, K` and a bound `D`. There is a constant `C ≥ 0`,
depending only on `Ω`, `α`, `ratio`, `M`, `K_x`, `L`, `K` and `D`, such that the following holds
for every `λ > 0`.

Let `A`, `f`, `G` and `d` be as in the estimate with boundary values (in the `TauCeti.PDE`
namespace,
`exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear_of_le_mul`),
with ellipticity constants `λ, Λ ≤ ratio · λ` and with constants of `A`, `f` and `d` measured
relative to `λ`. Let `u ∈ H¹₀(Ω)` with `‖u‖_{H¹(Ω)} ≤ D` and `|u| ≤ M` almost everywhere on `Ω` be
a weak solution of `-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`. Then `u` agrees almost
everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` vanishing on `∂Ω` with
`‖v‖_{C^{2,α}(Ω)} ≤ C`. This is the case `φ = 0` of the estimate with boundary values. -/
theorem exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear_of_le_mul
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (ratio : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L K D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ≥0} {Lam : ℝ} {u : W1p0 volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}, Lam ≤ ratio * lam →
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith (Kx * lam) α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith (L * lam) (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      (∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
        ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ)) →
      (∀ i j, ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M,
        ‖fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j) p‖ ≤ K * lam) →
      (∀ i j, HolderOnWith (K * lam) α
        (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
        ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M)) →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ D * lam) →
      HolderOnWith (D * lam) α f Ω → HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ D * lam) →
      HolderOnWith (D * lam) α d Ω →
      ‖u‖ ≤ D → (∀ᵐ x ∂volume.restrict Ω, |W1p.value (u : W1p volume Ω 2) x| ≤ M) →
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
          (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
        W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend ∧ ‖v‖ ≤ C := by
  obtain ⟨C, hC0, H⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear_of_le_mul
      hb hbdry hα hα1 ratio hM Kx L K D
  refine ⟨C, hC0, fun {lam Lam u A f d G} hratio hA hAx hAs hAC hdAM hdA hfM hf hG hdM hd huD huM
    hu => ?_⟩
  obtain ⟨v, hv, huv, hvC⟩ := H (g := 0) (φ := 0) hratio hA hAx hAs hAC hdAM hdA hfM hf hG hdM hd
    (by simp) (by
      rw [CkHolderSpaceOn.extend_zero]
      exact W1p.value_zero_ae)
    (by simp) (by rwa [sub_zero]) huM hu
  exact ⟨v, by simpa using hv, huv, hvC⟩

end PDE

end TauCeti
