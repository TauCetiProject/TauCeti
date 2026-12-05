/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Quasilinear.GlobalHolder
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.DivergenceForm
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Analysis.Holder.C2HolderBoundary.Chart
import TauCeti.Analysis.PDE.Quasilinear.GradientEstimate
import TauCeti.Analysis.PDE.Quasilinear.SecondDerivatives
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.LipschitzRepresentative
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith

/-!
# The global `C^{2,α}` estimate for quasilinear divergence-form equations

Let `0 < α < 1` and let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`). Consider the quasilinear Dirichlet problem with zero boundary values

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`,

for `u ∈ H¹₀(Ω)`, whose coefficient matrix depends on the solution. This file proves the
quantitative form of the global `C^{2,α}` regularity of its weak solutions
(`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear`).
Fix a range `[-M, M]`, ellipticity constants `λ, Λ`, constants `K_x, L, K` and a bound `D` on the
data. Let `A(x, s)`, for `s ∈ [-M, M]` only, be uniformly elliptic with constants `λ, Λ` on
`closure Ω`, `α`-Hölder in `x ∈ closure Ω` with constant `K_x` and Lipschitz in `s` with constant
`L`, and let the entries of `A` be `C¹` in `(x, s)` on `Ω × ℝ` with derivatives bounded by `K` and
`α`-Hölder with constant `K` on `Ω × [-M, M]`. Let `f` and the weak divergence `d` of `G` be bounded
by `D` and `α`-Hölder with constant `D` on `Ω`. If `‖u‖_{H¹(Ω)} ≤ D` and `|u| ≤ M` almost
everywhere, then `u` agrees almost everywhere with an element `v` of `C^{2,α}(Ω)` vanishing on `∂Ω`
with `‖v‖_{C^{2,α}(Ω)} ≤ C`, where `C` depends only on `Ω`, `α`, `λ`, `Λ`, `M`, `K_x`, `L`, `K` and
`D`, and not on `A`, `f`, `G` or `u` otherwise.

So only the constants of `A` on the range of the solution enter. This makes the qualitative
theorem `TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`
quantitative. As for the global `C^{1,β}` estimate
`TauCeti.PDE.exists_holderOnWith_gradient_closure_and_norm_le_quasilinear`, the bound `M` on `u`
is an input; in the classical theory it is supplied by a maximum principle.

## The argument

* **The divergence datum.** If `G` has weak divergence `d`, then `u` is a weak solution with the
  single datum `f - d` and no divergence term
  (`TauCeti.HasWeakDivergenceOn.setIntegral_inner_gradient_add_setIntegral_mul_eq`), and
  `|f - d| ≤ 2D`.
* **`C^{1,α}`, with constants.** The global `C^{1,β}` estimate for quasilinear equations at
  `β = α` and with the datum in `L^∞(Ω)`
  (`TauCeti.PDE.exists_holderOnWith_gradient_closure_and_norm_le_quasilinear`, whose boundary
  charts a `C^{2,α}` boundary supplies by `Set.HasC2HolderBoundary.exists_chart_of_mem_frontier`)
  makes `∇u` agree almost everywhere with a field `h` that is `α`-Hölder on `closure Ω` with
  constant `C₁` and bounded there by `C₁`, with `C₁` fixed before `A`.
* **A Lipschitz representative.** Extended by zero, `u` has gradient bounded by `C₁`, so it has a
  `C₁`-Lipschitz representative `ū` on a ball containing `Ω`
  (`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`). This representative is
  `C¹` on `Ω` with `∇ū = h`
  (`TauCeti.W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq`), and `|ū| ≤ M`
  on `Ω` by continuity.
* **The frozen coefficient.** By the chain rule the derivative of `x ↦ A(x, ū(x))` is
  `DA(x, ū(x)) ∘ (id, Dū(x))`, so it is bounded by `K max(1, C₁)` and `α`-Hölder on `Ω` with a
  constant depending only on `K`, `C₁` and `α`
  (`TauCeti.PDE.holderOnWith_fderiv_comp_and_norm_fderiv_comp_le`).
* **The linear estimate.** `u` solves the linear problem with the frozen coefficient, and the global
  linear Schauder estimate, uniform in the coefficients
  (`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le`), bounds
  the `C^{2,α}` norm of the solution by its constant times `4D`.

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

/-- **`C^{1,α}` with a divergence datum, with constants.** Under the hypotheses of
`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_quasilinear`
other than the differentiability of `A`, there is `C₁`, fixed before `A`, `f`, `G` and `u`, such
that `∇u` agrees almost everywhere on `Ω` with a field that is `α`-Hölder on `Ω` with constant `C₁`
and bounded there by `C₁`. The divergence datum is absorbed into the bounded datum `f - d`. -/
private theorem exists_holderOnWith_gradient_and_norm_le_of_hasWeakDivergenceOn
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (lam Lam : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L D : ℝ≥0) :
    ∃ C₁ : ℝ≥0, ∀ {u : W1p0 volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))},
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ D) → HolderOnWith D α f Ω →
      HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ D) → HolderOnWith D α d Ω →
      ‖u‖ ≤ D → (∀ᵐ x ∂volume.restrict Ω, |W1p.value (u : W1p volume Ω 2) x| ≤ M) →
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
          (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient (u : W1p volume Ω 2)) =ᵐ[volume.restrict Ω] h ∧ HolderOnWith C₁ α h Ω ∧
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h y‖ ≤ C₁ := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  -- The global `C^{1,β}` estimate at `β = α`, for a datum in `L^∞(Ω)` bounded by `2D`.
  obtain ⟨C₁, -, H₁⟩ := exists_holderOnWith_gradient_closure_and_norm_le_quasilinear hα hα1 le_rfl
    le_top (by simpa using hα1.le) hb
    (fun x hx => hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hα1.le hx) lam Lam
    hM Kx L (2 * D)
  refine ⟨C₁.toNNReal, fun {u A f d G} hA hAx hAs hfM hf hG hdM hd huD huM hu => ?_⟩
  -- The divergence datum is absorbed into `f - d`, which is bounded by `2D`.
  have hu' : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
      (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
      (∫ x in Ω, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
        ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, (f x - d x) * ψ x :=
    fun ψ => by
      rw [hu ψ, hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
        ((hf.continuousOn hα).locallyIntegrableOn hΩm) ψ]
      simp
  have hFtop : MemLp (fun x => f x - d x) ⊤ (volume.restrict Ω) :=
    (hf.sub hd).memLp_top hα hb hΩm subset_rfl
  have hFD : (eLpNorm (fun x => f x - d x) ⊤ (volume.restrict Ω)).toReal ≤ (2 * D : ℝ≥0) := by
    rw [eLpNorm_exponent_top hFtop.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound ?_)
    refine ae_restrict_of_forall_mem hΩm fun x hx => ?_
    rw [Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_two, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hfM x hx) (hdM x hx))
  obtain ⟨h, hae, hhK, hhM⟩ := H₁ (G := 0) (KG := 0) hA hAx hAs (fun _ _ _ _ => by simp)
    zero_le hFtop hFD (huD.trans (by push_cast; linarith [D.coe_nonneg])) huM hu'
  exact ⟨h, hae, hhK.mono subset_closure, fun y hy =>
    (hhM y (subset_closure hy)).trans (Real.le_coe_toNNReal _)⟩

/-- **A `C¹` representative with constants.** Let `Ω ⊆ ℝⁿ⁺¹` be a bounded Lipschitz domain and
`u ∈ H¹₀(Ω)` with `|u| ≤ M` almost everywhere on `Ω`. If `∇u` agrees almost everywhere on `Ω` with
a field `h` that is `α`-Hölder on `Ω` and bounded there by `K`, then `u` agrees almost everywhere on
`Ω` with a function `ū` that is `C¹` on `Ω` with `∇ū = h`, `K`-Lipschitz on `Ω` and has values in
`[-M, M]` on `Ω`. It is the representative of the extension of `u` by zero, on a ball containing
`Ω` centred outside `closure Ω`. -/
private theorem exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n))) (hα : 0 < α) {u : W1p0 volume Ω 2}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {K Kh : ℝ≥0}
    (hae : ⇑(W1p.gradient (u : W1p volume Ω 2)) =ᵐ[volume.restrict Ω] h)
    (hhK : HolderOnWith Kh α h Ω) (hhM : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖h y‖ ≤ K) {M : ℝ} (hM : 0 ≤ M)
    (huM : ∀ᵐ x ∂volume.restrict Ω, |W1p.value (u : W1p volume Ω 2) x| ≤ M) :
    ∃ ub : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] ub ∧ ContDiffOn ℝ 1 ub Ω ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), HasFDerivAt ub (innerSL ℝ (h x)) x) ∧
        LipschitzOnWith K ub Ω ∧
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ub x ∈ Icc (-M) M := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  -- A point outside `closure Ω`, and a ball around it containing `Ω`.
  obtain ⟨x₀, hx₀⟩ : (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))ᶜ.Nonempty := by
    rw [nonempty_compl]
    exact fun h => NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (h ▸ hb.closure)
  obtain ⟨ρ, hρ, hΩρ⟩ := hb.subset_ball_lt 0 x₀
  obtain ⟨ub, huub, hubL, -⟩ := W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le
    isClosed_closure subset_closure u (subset_closure hx₀) hρ (M := K) (by
      filter_upwards [(ae_restrict_iff' hΩm).1 hae] with x hx hxΩ
      rw [hx hxΩ.1]
      exact hhM x hxΩ.1)
  obtain ⟨hubC, hder, -⟩ := W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq hb
    hLip one_pos hα huub (hubL.mono hΩρ).holderOnWith hae hhK
  refine ⟨ub, huub, hubC, hder, hubL.mono hΩρ, fun x hx => ?_⟩
  -- `|ū| ≤ M` almost everywhere, hence everywhere on `Ω` by continuity.
  have hvae : ub =ᵐ[volume.restrict Ω] fun x => max (-M) (min M (ub x)) := by
    filter_upwards [huub, huM] with x h1 h2
    rw [← h1, max_neg_min_eq_self_of_abs_le h2]
  have hc := hubL.continuousOn.mono hΩρ
  rw [Measure.eqOn_open_of_ae_eq hvae Ω.isOpen hc
    ((continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hc) hx]
  exact abs_le.1 (abs_max_min_le M _ |>.trans_eq (abs_of_nonneg hM))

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
`A` on the range `[-M, M]` of the solution enter. -/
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
  -- **`C^{1,α}`, with constants**: a bound `C₁` on `∇u` and its Hölder constant, fixed first.
  obtain ⟨C₁, H₁⟩ := exists_holderOnWith_gradient_and_norm_le_of_hasWeakDivergenceOn hb hbdry hα
    hα1 lam Lam hM Kx L D
  -- **The linear estimate**, uniform over coefficients whose `C^{1,α}` bounds depend only on `K`,
  -- `C₁` and `α`, as those of the frozen coefficient do.
  set K' := max (K * max 1 C₁) (K * C₁ + max 1 C₁ * (K * max 1 C₁ ^ (α : ℝ)))
  obtain ⟨C₂, hC₂, H₂⟩ :=
    exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le hb hbdry hα hα1 lam Lam
      K'
  refine ⟨C₂ * (D + D + D + D), by positivity,
    fun {u A f d G} hA hAx hAs hAC hdAM hdA hfM hf hG hdM hd huD huM hu => ?_⟩
  obtain ⟨h, hae, hhK, hhM⟩ := H₁ hA hAx hAs hfM hf hG hdM hd huD huM hu
  -- **A `C¹` representative** `ū` with `∇ū = h`, `C₁`-Lipschitz and with values in `[-M, M]`.
  obtain ⟨ub, huub, hubC, hder, hubL, hubM⟩ := exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith
    hb (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hα hae hhK
    hhM hM huM
  -- **The frozen coefficient** `x ↦ A(x, ū(x))` is `C^{1,α}` on `Ω` with bounds `K'`.
  have hFr := holderOnWith_fderiv_comp_and_norm_fderiv_comp_le hAC subset_rfl hdA
    (fun x hx => ⟨hx, hubM x hx⟩) (fun i j x hx => hdAM i j _ ⟨hx, hubM x hx⟩) hubL hder hhK hhM
  have hM0 : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.2 hM, hM⟩
  -- **The linear estimate** for the equation with the frozen coefficient.
  obtain ⟨v, hv, huv, hvC⟩ := H₂ (fun x => A x (ub x))
    (UniformlyEllipticOn.of_bounds (hA 0 hM0).pos (hA 0 hM0).le
      (fun x hx => (hA _ (hubM x hx)).lower_bound (subset_closure hx))
      fun x hx => (hA _ (hubM x hx)).upper_bound (subset_closure hx))
    (fun i j => (hAC i j).comp (contDiffOn_id.prodMk hubC) fun _ hx => ⟨hx, trivial⟩)
    (fun i j x hx => ((hFr i j).2 x hx).trans (by exact_mod_cast le_max_left _ _))
    (fun i j => ((hFr i j).1.mono_const (le_max_right _ _)))
    f d G D D D D hfM hf hG hdM hd u fun ψ => by
      rw [← hu ψ]
      exact energyFormH1_congr_ae (huub.mono fun x hx => by rw [hx]) .rfl .rfl _ _
  exact ⟨v, hv, huv, hvC⟩

end PDE

end TauCeti
