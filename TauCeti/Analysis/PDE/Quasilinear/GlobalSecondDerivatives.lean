/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Quasilinear.GlobalSchauder
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.DivergenceForm
import TauCeti.Analysis.Holder.C2HolderBoundary.Chart
import TauCeti.Analysis.Holder.LipschitzDomain
import TauCeti.Analysis.PDE.Quasilinear.SecondDerivatives
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{2,α}` regularity for quasilinear divergence-form equations

Let `0 < α < 1`, let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`), and consider the quasilinear Dirichlet problem

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`,

whose coefficient matrix depends on the solution. Suppose that on `closure Ω` every `A(·, s)` is
uniformly elliptic with constants `λ, Λ`, `α`-Hölder in `x` uniformly in `s` and Lipschitz in `s`
uniformly in `x`; that the entries of `A` are `C¹` in `(x, s)` on `Ω × ℝ`, with derivatives that are
`α`-Hölder on `Ω × [-M, M]` for every `M`; that `f` is `α`-Hölder on `Ω`; and that the vector field
`G` has a weak divergence which is `α`-Hölder on `Ω`, as every `G` of class `C^{1,α}` on `Ω` does.
This file proves that every weak solution `u ∈ H¹₀(Ω)` agrees almost everywhere on `Ω` with an
element of `C^{2,α}(Ω)` vanishing on `∂Ω`
(`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`): a
function which is `C²` on `Ω`, with derivatives through order two bounded on `Ω`, second
derivative `α`-Hölder on `Ω`, and limit `0` at `∂Ω`. Together with the existence of weak solutions
(`TauCeti.PDE.exists_forall_energyFormH1_quasilinear_eq_and_holderOnWith_gradient_closure`, for
`G` that is moreover `α`-Hölder on `closure Ω`), the problem has a solution in `C^{2,α}(Ω)`. No
uniqueness is claimed.

## The bootstrap

* **The divergence datum.** If `G` has weak divergence `g`, then
  `∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ = ∫_Ω (f - g) φ` for every test function `φ`
  (`TauCeti.HasWeakDivergenceOn.setIntegral_inner_gradient_add_setIntegral_mul_eq`), so `u` is a
  weak solution with the single `α`-Hölder datum `f - g` in place of `f - div G`.

* **`C^{1,α}` up to the boundary.** A `C^{2,α}` boundary has graph charts of class `C^{1,α}`
  (`Set.HasC2HolderBoundary.exists_chart_of_mem_frontier`), so the global estimates for
  quasilinear equations apply: `u` agrees almost everywhere with a function `ū` that is Hölder,
  hence bounded, on `closure Ω`
  (`TauCeti.PDE.exists_value_ae_eq_and_holderOnWith_closure_of_forall_energyFormH1_quasilinear_eq`),
  and `∇u` with a field `g` that is `α`-Hölder on `closure Ω`
  (`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_forall_energyFormH1_quasilinear_eq`).
  The continuous function `ū` has the continuous weak derivative `g`, so it is `C¹` on `Ω` with
  `∇ū = g` (`TauCeti.HasWeakFDerivOn.hasFDerivAt_of_continuousOn`), and Lipschitz on the Lipschitz
  domain `Ω` (`Set.IsLipschitzDomain.exists_holderOnWith_of_holderOnWith_fderiv`).
* **The frozen coefficient is `C^{1,α}` on `Ω`.** By the chain rule the derivative of
  `x ↦ A(x, ū(x))` is `DA(x, ū(x)) ∘ (id, Dū(x))`. The first factor is `α`-Hölder on `Ω`, since
  `x ↦ (x, ū(x))` is Lipschitz and takes values in `Ω × [-M, M]` with `M` a bound on `ū`; the second
  is `α`-Hölder since `g` is; and products of bounded Hölder functions on a bounded set are Hölder
  (`TauCeti.PDE.exists_holderOnWith_fderiv_comp`).
* **Linear `C^{2,α}` regularity.** `u` is a weak solution of the linear equation with the frozen
  coefficient, and the global linear theorem
  (`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn`) applies.

Since `ū` is already `C^{1,α}`, one pass reaches the exponent `α` of the data.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 6.14 and 8.33, and the regularity of quasilinear equations in Chapter 13.
* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968, Chapter 4.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- **`C^{1,α}` up to the boundary.** Under the hypotheses of
`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq` other
than the differentiability of `A`, the weak solution `u` agrees almost everywhere on `Ω` with a
function `ū` which is bounded, Lipschitz and `C¹` on `Ω`, with `∇ū = g` for a field `g` that is
`α`-Hölder on `Ω`. -/
private theorem exists_value_ae_eq_and_lipschitzOnWith_and_hasFDerivAt
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ} {Kx L : ℝ≥0}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ s, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzWith L fun s => matrixBilinearForm (A x s))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {u : W1p0 volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
      (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, f x * φ x) :
    ∃ (ub : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (M : ℝ)
      (Kv Kg : ℝ≥0), W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] ub ∧
        ContDiffOn ℝ 1 ub Ω ∧ (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          HasFDerivAt ub (innerSL ℝ (g x)) x) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |ub x| ≤ M) ∧
        LipschitzOnWith Kv ub Ω ∧ HolderOnWith Kg α g Ω := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hftop : MemLp f ⊤ (volume.restrict Ω) := hf.memLp_top hα hb hΩm subset_rfl
  have hG : HolderOnWith 0 α (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (closure Ω) := fun _ _ _ _ => by simp
  -- The equation in the form of the global estimates, with no divergence datum.
  have hu' : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
      (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * φ x := fun φ => by
    simp [hu φ]
  -- A representative `ū`, Hölder on `closure Ω`, and a field `g`, `α`-Hölder on `closure Ω`.
  obtain ⟨γ₀, C₀, ub, hγ₀, huub, hub⟩ :=
    exists_value_ae_eq_and_holderOnWith_closure_of_forall_energyFormH1_quasilinear_eq hb hLip hα hA
      hAx hAs hG le_top (by simp) hftop hu'
  obtain ⟨g, hg, Cg, hgH⟩ :=
    exists_holderOnWith_gradient_closure_of_forall_energyFormH1_quasilinear_eq hb
      (fun x hx => hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hα1.le hx) hA
      hAx hAs hG le_top hftop hu' hα hα1 le_rfl (by simpa using hα1.le)
  -- `ū` has the continuous weak derivative `g`, so it is `C¹` on `Ω` with `∇ū = g`.
  have hgc : ContinuousOn g Ω := (hgH.continuousOn hα).mono hΩΩ
  have hW := ((W1p.hasWeakFDerivOn (u : W1p volume Ω 2)).congr_ae huub).congr_ae_deriv
    (hg.fun_comp (innerSL ℝ))
  have hder : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      HasFDerivAt ub (innerSL ℝ (g x)) x := fun x hx =>
    hW.hasFDerivAt_of_continuousOn ((hub.continuousOn hγ₀).mono hΩΩ)
      ((innerSL ℝ).continuous.comp_continuousOn hgc) hx
  have hubC : ContDiffOn ℝ 1 ub Ω := by
    simpa using hW.contDiffOn_succ ((hub.continuousOn hγ₀).mono hΩΩ) (n := 0)
      (contDiffOn_zero.2 ((innerSL ℝ).continuous.comp_continuousOn hgc))
  -- `ū` is bounded on `closure Ω` with `α`-Hölder derivative, so it is Lipschitz on the Lipschitz
  -- domain `Ω`.
  obtain ⟨M₀, hM₀⟩ := (hub.isBounded_image hb.closure).exists_norm_le
  have hubM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖ub x‖ ≤ M₀ :=
    fun x hx => hM₀ _ (mem_image_of_mem _ (hΩΩ hx))
  obtain ⟨Kv, hKv⟩ := hLip.exists_holderOnWith_of_holderOnWith_fderiv hb (α := 1) le_rfl
    (fun x hx => (hder x hx).differentiableAt) hubM
    (((innerSL ℝ).lipschitzWith.comp_holderOnWith (hgH.mono hΩΩ)).congr fun x hx =>
      ((hder x hx).fderiv).symm)
  exact ⟨ub, g, M₀, Kv, Cg, huub, hubC, hder, fun x hx => by simpa using hubM x hx,
    holderOnWith_one.1 hKv, hgH.mono hΩΩ⟩

/-- **Global `C^{2,α}` regularity for quasilinear divergence-form equations.** Let `0 < α < 1`, let
`Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary, and let `A(x, s)` be a field of matrices
which, on `closure Ω`, is uniformly elliptic with constants `λ, Λ` in `x` for every `s`, `α`-Hölder
in `x` with a constant independent of `s`, and Lipschitz in `s` with a constant independent of `x`.
Suppose that the entries of `A` are `C¹` in `(x, s)` on `Ω × ℝ`, with derivatives `α`-Hölder on
`Ω × [-M, M]` for every `M`, let `f` be `α`-Hölder on `Ω`, and let the vector field `G` have a weak
divergence `g` on `Ω` which is `α`-Hölder on `Ω`. If `u ∈ H¹₀(Ω)` is a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`,

that is `∫_Ω ⟨A(x, u) ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ`, then `u`
agrees almost everywhere on `Ω` with an element of `C^{2,α}(Ω)` vanishing on `∂Ω`. Every `G` of
class `C^{1,α}` on `Ω` qualifies: its weak divergence is its classical divergence `tr DG`
(`ContDiffOn.hasWeakDivergenceOn`), which is `α`-Hölder on `Ω` when `DG` is. For `G = 0` the
equation is `-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f`. -/
theorem exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ} {Kx L : ℝ≥0}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ s, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzWith L fun s => matrixBilinearForm (A x s))
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kg : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G g)
    (hg : HolderOnWith Kg α g Ω) {u : W1p0 volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
      (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) :
    ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend := by
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  -- The divergence datum is absorbed into the zeroth-order datum `F = f - g`, `α`-Hölder on `Ω`.
  obtain ⟨F, hF, hFu⟩ : ∃ F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, HolderOnWith (Kf + Kg) α F Ω ∧
      ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
        (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, F x * φ x :=
    ⟨fun x => f x - g x, hf.sub hg, fun φ => by
      rw [hu φ, hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
        ((hf.continuousOn hα).locallyIntegrableOn Ω.isOpen.measurableSet) φ]⟩
  -- **`C^{1,α}` up to the boundary**: a bounded, Lipschitz, `C¹` representative `ū`.
  obtain ⟨ub, gu, M, Kv, Kgu, huub, hubC, hder, hubM, hubL, hgH⟩ :=
    exists_value_ae_eq_and_lipschitzOnWith_and_hasFDerivAt hb hbdry hα hα1 hA hAx hAs hF hFu
  -- **The frozen coefficient** `x ↦ A(x, ū(x))` is `C^{1,α}` on `Ω`.
  obtain ⟨K, hK⟩ := hdA M
  obtain ⟨Ka, hKa⟩ := exists_holderOnWith_fderiv_comp hAC hb subset_rfl hK
    (fun y hy => ⟨hy, abs_le.1 (hubM y hy)⟩) hubL hder hgH
  -- **Linear `C^{2,α}` regularity** for the equation with the frozen coefficient.
  refine exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn hb hbdry hα hα1
    ((UniformlyEllipticOn.apply_of_forall hA ub).mono_set hΩΩ)
    (fun i j => (hAC i j).comp (contDiffOn_id.prodMk hubC) fun _ hx => ⟨hx, trivial⟩) hKa hF
    HasWeakDivergenceOn.zero ((HolderWith.zero (C := 0)).holderOnWith _) fun φ => ?_
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, zero_add]
  rw [← hFu φ]
  exact energyFormH1_congr_ae (huub.mono fun x hx => by simp only [hx]) .rfl .rfl _ _

end PDE

end TauCeti
