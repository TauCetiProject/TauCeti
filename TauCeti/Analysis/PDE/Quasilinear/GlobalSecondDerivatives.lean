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
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{2,α}` regularity for quasilinear divergence-form equations

Let `0 < α < 1`, let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`), and consider the quasilinear Dirichlet problem

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f` in `Ω`, `u = 0` on `∂Ω`,

whose coefficient matrix depends on the solution. Suppose that on `closure Ω` every `A(·, s)` is
uniformly elliptic with constants `λ, Λ`, `α`-Hölder in `x` uniformly in `s` and Lipschitz in `s`
uniformly in `x`; that the entries of `A` are `C¹` in `(x, s)` on `Ω × ℝ`, with derivatives that are
`α`-Hölder on `Ω × [-M, M]` for every `M`; and that `f` is `α`-Hölder on `Ω`. This file proves that
every weak solution `u ∈ H¹₀(Ω)` agrees almost everywhere on `Ω` with an element of `C^{2,α}(Ω)`
vanishing on `∂Ω`
(`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`): a
function which is `C²` on `Ω`, with derivatives through order two bounded on `Ω`, second
derivative `α`-Hölder on `Ω`, and limit `0` at `∂Ω`. Together with the existence of weak solutions
(`TauCeti.PDE.exists_forall_energyFormH1_quasilinear_eq_and_holderOnWith_gradient_closure`), the
problem has a solution in `C^{2,α}(Ω)`. No uniqueness is claimed.

## The bootstrap

* **`C^{1,α}` up to the boundary.** A `C^{2,α}` boundary has graph charts of class `C^{1,α}`
  (`Set.HasC2HolderBoundary.exists_chart_of_mem_frontier`), so the global estimates for
  quasilinear equations apply: `u` agrees almost everywhere with a function `ū` that is Hölder,
  hence bounded, on `closure Ω`
  (`TauCeti.PDE.exists_value_ae_eq_and_holderOnWith_closure_of_forall_energyFormH1_quasilinear_eq`),
  and `∇u` with a field `g` that is `α`-Hölder on `closure Ω`
  (`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_forall_energyFormH1_quasilinear_eq`).
  The continuous function `ū` has the continuous weak derivative `g`, so it is `C¹` on `Ω` with
  `∇ū = g` (`TauCeti.HasWeakFDerivOn.hasFDerivAt_of_continuousOn`), and Lipschitz on the Lipschitz
  domain `Ω` (`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`).
* **The frozen coefficient is `C^{1,α}` on `Ω`.** By the chain rule the derivative of
  `x ↦ A(x, ū(x))` is `DA(x, ū(x)) ∘ (id, Dū(x))`. The first factor is `α`-Hölder on `Ω`, since
  `x ↦ (x, ū(x))` is Lipschitz and takes values in `Ω × [-M, M]` with `M` a bound on `ū`; the second
  is `α`-Hölder since `g` is; and products of bounded Hölder functions on a bounded set are Hölder.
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

/-- **The frozen coefficient is `C^{1,α}`.** Let `ū` be Lipschitz, `C¹` and bounded by `M` on `Ω`,
with `∇ū = g` `α`-Hölder on `Ω`. If the entries of `A` are `C¹` on `Ω × ℝ` with `α`-Hölder
derivatives on `Ω × [-M, M]`, then the entries of `x ↦ A(x, ū(x))` are `C¹` on `Ω` with derivatives
`α`-Hölder on `Ω`, with one constant for all entries. -/
private theorem exists_holderOnWith_fderiv_comp
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {g : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))} {M : ℝ} {K Kv Kg : ℝ≥0}
    (hdA : ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    (hvM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |v x| ≤ M)
    (hvL : LipschitzOnWith Kv v Ω) (hder : ∀ x ∈ Ω, HasFDerivAt v (innerSL ℝ (g x)) x)
    (hg : HolderOnWith Kg α g Ω) :
    ∃ Ka : ℝ≥0, ∀ i j, HolderOnWith Ka α (fderiv ℝ fun x => A x (v x) i j) Ω := by
  -- The chain rule: `D[A(·, v(·))](y) = DA(y, v(y)) ∘ (id, Dv(y))`.
  have hfd : ∀ i j, ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      fderiv ℝ (fun x => A x (v x) i j) y =
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j) (y, v y)).comp
          ((ContinuousLinearMap.id ℝ _).prod (innerSL ℝ (g y))) := fun i j y hy => by
    have hA : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j) (y, v y))
        (y, v y) :=
      (((hAC i j).differentiableOn one_ne_zero).differentiableAt
        ((Ω.isOpen.prod isOpen_univ).mem_nhds ⟨hy, trivial⟩)).hasFDerivAt
    exact (hA.comp y ((hasFDerivAt_id y).prodMk (hder y hy))).fderiv
  -- `y ↦ DA(y, v(y))` is `α`-Hölder on `Ω`: `y ↦ (y, v(y))` is Lipschitz into `Ω × [-M, M]`.
  have hmaps : MapsTo (fun y => (y, v y)) Ω
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M) :=
    fun y hy => ⟨hy, abs_le.1 (hvM y hy)⟩
  have hDA : ∀ i j, HolderOnWith (K * max 1 Kv ^ (α : ℝ)) α
      (fun y => fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j) (y, v y))
      Ω := fun i j => by
    have h := (hdA i j).comp (LipschitzWith.id.lipschitzOnWith.prodMk hvL).holderOnWith hmaps
    rw [mul_one] at h
    exact h
  -- `y ↦ (id, Dv(y))` is `α`-Hölder on `Ω`.
  have hDv := ((ContinuousLinearMap.prodₗᵢ ℝ : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))) × (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) × ℝ).lipschitzWith.comp
    (LipschitzWith.prodMk_left (ContinuousLinearMap.id ℝ _))).comp_holderOnWith
      ((innerSL ℝ).lipschitzWith.comp_holderOnWith hg)
  choose C hC using fun i j => ContinuousLinearMap.exists_holderOnWith_comp₂_of_isBounded
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ℝ) hb (hDA i j) hDv
  refine ⟨∑ i, ∑ j, C i j, fun i j => ((hC i j).congr fun y hy => (hfd i j y hy).symm).mono_const
    ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C i j) (fun _ _ => zero_le) (Finset.mem_univ i)))⟩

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
  -- `ū` and `g` are bounded on `closure Ω`, so `ū` is Lipschitz on the Lipschitz domain `Ω`.
  obtain ⟨M₀, hM₀⟩ := (hub.isBounded_image hb.closure).exists_norm_le
  obtain ⟨M₁, hM₁⟩ := (hgH.isBounded_image hb.closure).exists_norm_le
  obtain ⟨CL, hCL⟩ := hLip.exists_holderOnWith_of_norm_fderiv_le hb (α := 1) le_rfl
  refine ⟨ub, g, M₀, _, Cg, huub, hubC, hder,
    fun x hx => by simpa using hM₀ _ (mem_image_of_mem _ (hΩΩ hx)),
    holderOnWith_one.1 (hCL (g := ub) (M := M₀.toNNReal) (L := M₁.toNNReal)
      (fun x hx => (hder x hx).differentiableAt)
      (fun x hx => (hM₀ _ (mem_image_of_mem _ (hΩΩ hx))).trans (Real.le_coe_toNNReal _))
      fun x hx => ?_), hgH.mono hΩΩ⟩
  rw [(hder x hx).fderiv, innerSL_apply_norm]
  exact (hM₁ _ (mem_image_of_mem _ (hΩΩ hx))).trans (Real.le_coe_toNNReal _)

/-- **Global `C^{2,α}` regularity for quasilinear divergence-form equations.** Let `0 < α < 1`, let
`Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary, and let `A(x, s)` be a field of matrices
which, on `closure Ω`, is uniformly elliptic with constants `λ, Λ` in `x` for every `s`, `α`-Hölder
in `x` with a constant independent of `s`, and Lipschitz in `s` with a constant independent of `x`.
Suppose that the entries of `A` are `C¹` in `(x, s)` on `Ω × ℝ`, with derivatives `α`-Hölder on
`Ω × [-M, M]` for every `M`, and let `f` be `α`-Hölder on `Ω`. If `u ∈ H¹₀(Ω)` is a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f` in `Ω`, `u = 0` on `∂Ω`,

that is `∫_Ω ⟨A(x, u) ∇u, ∇φ⟩ = ∫_Ω f φ` for every test function `φ`, then `u` agrees almost
everywhere on `Ω` with an element of `C^{2,α}(Ω)` vanishing on `∂Ω`. -/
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
    {u : W1p0 volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
      (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, f x * φ x) :
    ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend := by
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  -- **`C^{1,α}` up to the boundary**: a bounded, Lipschitz, `C¹` representative `ū`.
  obtain ⟨ub, g, M, Kv, Kg, huub, hubC, hder, hubM, hubL, hgH⟩ :=
    exists_value_ae_eq_and_lipschitzOnWith_and_hasFDerivAt hb hbdry hα hα1 hA hAx hAs hf hu
  -- **The frozen coefficient** `x ↦ A(x, ū(x))` is `C^{1,α}` on `Ω`.
  obtain ⟨K, hK⟩ := hdA M
  obtain ⟨Ka, hKa⟩ := exists_holderOnWith_fderiv_comp hb hAC hK hubM hubL hder hgH
  -- **Linear `C^{2,α}` regularity** for the equation with the frozen coefficient.
  refine exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn hb hbdry hα hα1
    ((UniformlyEllipticOn.apply_of_forall hA ub).mono_set hΩΩ)
    (fun i j => (hAC i j).comp (contDiffOn_id.prodMk hubC) fun _ hx => ⟨hx, trivial⟩) hKa hf
    fun φ => ?_
  rw [← hu φ]
  exact energyFormH1_congr_ae (huub.mono fun x hx => by simp only [hx]) .rfl .rfl _ _

end PDE

end TauCeti
