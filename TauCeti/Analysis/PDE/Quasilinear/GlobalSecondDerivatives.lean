/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.DivergenceForm
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Holder.C2HolderBoundary.Chart
import TauCeti.Analysis.Holder.LipschitzDomain
import TauCeti.Analysis.PDE.Quasilinear.CoefficientExtension
import TauCeti.Analysis.PDE.Quasilinear.GlobalSchauder
import TauCeti.Analysis.PDE.Quasilinear.SecondDerivatives.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.LipschitzRepresentative
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{2,α}` regularity for quasilinear divergence-form equations

Let `0 < α < 1`, let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`), let `φ ∈ C^{2,α}(Ω)`, and consider the quasilinear Dirichlet problem

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`,

whose coefficient matrix depends on the solution. The boundary condition means `u - g ∈ H¹₀(Ω)`
for some `g ∈ H¹(Ω)` representing `φ`. Suppose that every `A(·, s)` is uniformly elliptic on `Ω`
with constants `λ, Λ`; that the entries of `A` are `C¹` in `(x, s)` on `Ω × ℝ`, with derivatives
that are `α`-Hölder on `Ω × [-M, M]` for every `M`, so that `A` is of class `C^{1,α}` on each
bounded range of `s`; that `f` is `α`-Hölder on `Ω`; and that the vector field `G` has a weak
divergence which is `α`-Hölder on `Ω`, as every `G` of class `C^{1,α}` on `Ω` does. Nothing is
assumed of `A` outside `Ω × ℝ`. This file proves that every weak solution `u ∈ H¹(Ω)` agrees almost
everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` with `v - φ` vanishing on `∂Ω`
(`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`):
a function which is `C²` on `Ω`, with derivatives through order two bounded on `Ω`, second
derivative `α`-Hölder on `Ω`, and `v - φ` tending to `0` at `∂Ω`. For `φ = 0`, every weak solution
`u ∈ H¹₀(Ω)` agrees almost everywhere with an element of `C^{2,α}(Ω)` vanishing on `∂Ω`
(`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`).

Together with the existence of weak solutions by Schauder's fixed-point theorem
(`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq`), this solves the
problem in `C^{2,α}`: under the same hypotheses it has a weak solution `u ∈ H¹(Ω)` with
`u - g ∈ H¹₀(Ω)` which agrees almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` with
`v - φ` vanishing on `∂Ω`
(`exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend`, in the
`TauCeti.PDE` namespace; for `φ = 0`,
`TauCeti.PDE.exists_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend`). The
divergence datum enters the existence theorem through `f - d`, which is bounded on `Ω`, so `G`
itself need not lie in `L²(Ω)`. No uniqueness is claimed.

When the coefficient does not depend on the solution, `A(x, s) = a(x)`, the problem is the linear
one for `a`, and its solution set is a single point: by
`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_value_ae_eq_extend`,
applied with `A := fun x _ => a x`, there is exactly one weak solution, and it agrees almost
everywhere with the solution in `C^{2,α}(Ω)` of the equation in non-divergence form,
`∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼv + aⁱʲ ∂ᵢ∂ⱼv) = d - f`, with `d` the weak divergence of `G`. This is the linear
`C^{2,α}` theory that the bootstrap below reduces to.

## The bootstrap

* **The coefficients up to the boundary.** The global Hölder and Schauder theorems used below take
  their coefficients on `closure Ω`. On the bounded Lipschitz domain `Ω` the entries of `A(·, s)`
  are bounded by `Λ` and have derivatives bounded on `Ω × [-M, M]`, so they are Lipschitz on `Ω`
  uniformly in `s ∈ [-M, M]` (`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`), and by
  the mean value inequality they are Lipschitz in `s ∈ [-M, M]` uniformly in `x ∈ Ω`. Extending each
  entry to `closure Ω` by its limit along `Ω` (`HolderOnWith.extendFrom_closure`) gives a field `A'`
  that agrees with `A` on `Ω`, is uniformly elliptic on `closure Ω`, since ellipticity is a closed
  condition, and keeps both Lipschitz bounds there
  (`TauCeti.PDE.exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn`).
  The weak formulation only sees `A` on `Ω`, so `u` solves the problem with `A'` in place of `A`.
* **The divergence datum.** If `G` has weak divergence `d`, then
  `∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ = ∫_Ω (f - d) ψ` for every test function `ψ`
  (`TauCeti.HasWeakDivergenceOn.setIntegral_inner_gradient_add_setIntegral_mul_eq`), so `u` is a
  weak solution with the single `α`-Hölder datum `f - d` in place of `f - div G`.
* **The boundary values.** On the Lipschitz domain `Ω`, the bounded derivatives of `φ` make it
  Lipschitz on `Ω`, with gradient `α`-Hölder on `Ω`
  (`TauCeti.CkHolderSpaceOn.exists_lipschitzOnWith_of_isLipschitzDomain`,
  `TauCeti.CkHolderSpaceOn.exists_holderOnWith_fderiv_of_isLipschitzDomain`).
* **`C^{1,α}` up to the boundary.** De Giorgi's estimate up to the boundary for quasilinear
  equations with Lipschitz boundary values
  (`TauCeti.PDE.exists_value_ae_eq_and_holderOnWith_closure_of_forall_energyFormH1_quasilinear_eq`)
  makes `u` agree almost everywhere with a function `ū` that is `γ₀`-Hölder on `Ω`. A `C^{2,α}`
  boundary has graph charts of class `C^{1,α}`
  (`Set.HasC2HolderBoundary.exists_chart_of_mem_frontier`), so the global `C^{1,β}` theorem for
  quasilinear equations with boundary values
  (`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_quasilinear_eq`),
  at `β = α`, makes `∇u` agree almost everywhere with a field `h` that is `α`-Hölder on
  `closure Ω`. The continuous function `ū` has this continuous weak derivative, so it is `C¹` on
  `Ω` with `∇ū = h`, and Lipschitz on the Lipschitz domain `Ω`
  (`TauCeti.W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq`).
* **The frozen coefficient is `C^{1,α}` on `Ω`.** By the chain rule the derivative of
  `x ↦ A(x, ū(x))` is `DA(x, ū(x)) ∘ (id, Dū(x))`. The first factor is `α`-Hölder on `Ω`, since
  `x ↦ (x, ū(x))` is Lipschitz and takes values in `Ω × [-M, M]` with `M` a bound on `ū`; the second
  is `α`-Hölder since `h` is; and products of bounded Hölder functions on a bounded set are Hölder
  (`TauCeti.PDE.exists_holderOnWith_fderiv_comp`).
* **Linear `C^{2,α}` regularity.** `u` is a weak solution of the linear equation with the frozen
  coefficient and the boundary values `φ`, and the global linear theorem
  (`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn`)
  applies.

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

/-- **Boundary values in `C^{2,α}(Ω)`.** On a bounded Lipschitz domain `Ω`, for `0 < α ≤ 1`,
an element `φ` of `C^{2,α}(Ω)` is Lipschitz on `Ω`, and the gradient of every `g ∈ H¹(Ω)`
representing it agrees almost everywhere on `Ω` with a field that is `α`-Hölder on `closure Ω`. -/
private theorem exists_lipschitzOnWith_and_holderOnWith_gradient
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n))) (hα : 0 < α) (hα1 : α ≤ 1)
    (φ : CkHolderSpaceOn 2 α Ω ℝ) {g : W1p volume Ω 2}
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend) :
    ∃ (K₁ KD : ℝ≥0) (D : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
      LipschitzOnWith K₁ φ.extend Ω ∧ ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] D ∧
        HolderOnWith KD α D (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hd : ContDiffOn ℝ 2 φ.extend Ω := φ.contDiffOn_extend
  -- On the Lipschitz domain `Ω`, the bounded derivatives make `φ` Lipschitz and `Dφ` `α`-Hölder.
  obtain ⟨C₀, hC₀⟩ := CkHolderSpaceOn.exists_lipschitzOnWith_of_isLipschitzDomain hLip hb (α := α)
  obtain ⟨C₁, hC₁⟩ := CkHolderSpaceOn.exists_holderOnWith_fderiv_of_isLipschitzDomain hLip hb hα1
  have hφL := hC₀ φ φ.extend_apply
  have hDφ := hC₁ φ φ.extend_apply
  -- The gradient is the derivative read through the Riesz isometry.
  obtain ⟨D, hD, hDK⟩ :=
    ((toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.lipschitzWith.comp_holderOnWith
      hDφ).exists_eqOn_holderOnWith_closure hα
  exact ⟨_, _, D, hφL,
    (W1p.gradient_ae_eq_of_contDiffOn g (hd.of_le (by norm_num)) hg).trans
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => (hD hx).symm), hDK⟩

/-- **`C^{1,α}` up to the boundary.** Under the hypotheses of
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`
for `G = 0`, other than the differentiability of `A`, the weak solution `u` agrees almost
everywhere on `Ω` with a function `ū` which is bounded, Lipschitz and `C¹` on `Ω`, with `∇ū = h` for
a field `h` that is `α`-Hölder on `Ω`. -/
private theorem exists_value_ae_eq_and_lipschitzOnWith_and_hasFDerivAt
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    (φ : CkHolderSpaceOn 2 α Ω ℝ) {u g : W1p volume Ω 2}
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) = ∫ x in Ω, f x * ψ x) :
    ∃ (ub : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (M : ℝ)
      (Kv Kh : ℝ≥0), W1p.value u =ᵐ[volume.restrict Ω] ub ∧
        ContDiffOn ℝ 1 ub Ω ∧ (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          HasFDerivAt ub (innerSL ℝ (h x)) x) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |ub x| ≤ M) ∧
        LipschitzOnWith Kv ub Ω ∧ HolderOnWith Kh α h Ω := by
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hftop : MemLp f ⊤ (volume.restrict Ω) := hf.memLp_top hα hb Ω.isOpen.measurableSet subset_rfl
  have hG : HolderOnWith 0 α (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (closure Ω) := fun _ _ _ _ => by simp
  -- The equation, with no divergence datum.
  have hu' : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * ψ x := fun ψ => by
    simp [hu ψ]
  -- **The boundary values**: `φ` is Lipschitz on `Ω`, and `∇g` is `α`-Hölder.
  obtain ⟨K₁, KD, D, hφL, hgD, hDK⟩ :=
    exists_lipschitzOnWith_and_holderOnWith_gradient hb hLip hα hα1.le φ hg
  -- **De Giorgi up to the boundary**: `u` agrees with a function `v`, Hölder on `closure Ω`.
  obtain ⟨γ₀, Cv, v, hγ₀, huv, hv⟩ :=
    exists_value_ae_eq_and_holderOnWith_closure_of_forall_energyFormH1_quasilinear_eq hb hLip hα hA
      hAx hAs hG le_top (by simp) hftop hug hg hφL hu'
  -- **`C^{1,α}` up to the boundary**: `∇u` agrees with a field `h`, `α`-Hölder on `closure Ω`, so
  -- `v` is `C¹` and Lipschitz on `Ω` with `∇v = h`.
  obtain ⟨h, hh, C, hhH⟩ :=
    exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_quasilinear_eq hb
      (fun x hx => hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hα1.le hx) hA hAx
      hAs hG le_top hftop hug hg hφL hgD hDK hu' hα hα1 le_rfl (by simpa using hα1.le)
  obtain ⟨hvC, hder, Kv, hvL⟩ :=
    W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq hb hLip hγ₀ hα huv
      (hv.mono hΩΩ) hh (hhH.mono hΩΩ)
  obtain ⟨M₀, hM₀⟩ := (hv.isBounded_image hb.closure).exists_norm_le
  exact ⟨v, h, M₀, Kv, C, huv, hvC, hder,
    fun x hx => by simpa using hM₀ _ (mem_image_of_mem _ (hΩΩ hx)), hvL, hhH.mono hΩΩ⟩

/-- **`C^{2,α}` regularity with the coefficient hypotheses on `closure Ω`.** The theorem
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`
when `A` is moreover uniformly elliptic on `closure Ω` and, for every `M`, `α`-Hölder in `x` on
`closure Ω` uniformly in `s ∈ [-M, M]` and Lipschitz in `s ∈ [-M, M]` uniformly in
`x ∈ closure Ω`. -/
private theorem exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_closure
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M))
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kd : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G d)
    (hdH : HolderOnWith Kd α d Ω) (φ : CkHolderSpaceOn 2 α Ω ℝ) {u g : W1p volume Ω 2}
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) :
    ∃ v : CkHolderSpaceOn 2 α Ω ℝ, v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      W1p.value u =ᵐ[volume.restrict Ω] v.extend := by
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  -- The divergence datum is absorbed into the zeroth-order datum `F = f - d`, `α`-Hölder on `Ω`.
  obtain ⟨F, hF, hFu⟩ : ∃ F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, HolderOnWith (Kf + Kd) α F Ω ∧
      ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
        (W1p.ofTestFunctionₗ volume Ω 2 ψ) = ∫ x in Ω, F x * ψ x :=
    ⟨fun x => f x - d x, hf.sub hdH, fun ψ => by
      rw [hu ψ, hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
        ((hf.continuousOn hα).locallyIntegrableOn Ω.isOpen.measurableSet) ψ]⟩
  -- **`C^{1,α}` up to the boundary**: a bounded, Lipschitz, `C¹` representative `ū`.
  obtain ⟨ub, h, M, Kv, Kh, huub, hubC, hder, hubM, hubL, hhH⟩ :=
    exists_value_ae_eq_and_lipschitzOnWith_and_hasFDerivAt hb hbdry hα hα1 hA hAx hAs hF φ hug hg
      hFu
  -- **The frozen coefficient** `x ↦ A(x, ū(x))` is `C^{1,α}` on `Ω`.
  obtain ⟨K, hK⟩ := hdA M
  obtain ⟨Ka, hKa⟩ := exists_holderOnWith_fderiv_comp hAC hb subset_rfl hK
    (fun y hy => ⟨hy, abs_le.1 (hubM y hy)⟩) hubL hder hhH
  -- **Linear `C^{2,α}` regularity** for the equation with the frozen coefficient.
  refine exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn hb hbdry hα
    hα1 ((UniformlyEllipticOn.apply_of_forall hA ub).mono_set hΩΩ)
    (fun i j => (hAC i j).comp (contDiffOn_id.prodMk hubC) fun _ hx => ⟨hx, trivial⟩) hKa hf hG
    hdH φ hug hg fun ψ => ?_
  rw [← hu ψ]
  exact energyFormH1_congr_ae (huub.mono fun x hx => by simp only [hx]) .rfl .rfl _ _

/-- **Global `C^{2,α}` regularity for quasilinear divergence-form equations with `C^{2,α}` boundary
values.** Let `0 < α < 1`, let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary, and let
`A(x, s)` be a field of matrices which, for every `s`, is uniformly elliptic on `Ω` with constants
`λ, Λ`, whose entries are `C¹` in `(x, s)` on `Ω × ℝ`, with derivatives `α`-Hölder on `Ω × [-M, M]`
for every `M`. Let `f` be `α`-Hölder on `Ω`, let the vector field `G` have a weak divergence `d` on
`Ω` which is `α`-Hölder on `Ω`, and let `φ ∈ C^{2,α}(Ω)` be represented by `g ∈ H¹(Ω)`. If
`u ∈ H¹(Ω)` is a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`,

that is `u - g ∈ H¹₀(Ω)` and `∫_Ω ⟨A(x, u) ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test
function `ψ`, then `u` agrees almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` such that
`v - φ` vanishes on `∂Ω`. Every `G` of class `C^{1,α}` on `Ω` qualifies
(`ContDiffOn.hasWeakDivergenceOn`). Nothing is assumed of `A` outside `Ω × ℝ`. -/
theorem exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun x => A x s)
      lam Lam)
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kd : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G d)
    (hdH : HolderOnWith Kd α d Ω) (φ : CkHolderSpaceOn 2 α Ω ℝ) {u g : W1p volume Ω 2}
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) :
    ∃ v : CkHolderSpaceOn 2 α Ω ℝ, v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      W1p.value u =ᵐ[volume.restrict Ω] v.extend := by
  have hΩ : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ (univ : Set ℝ)) :=
    Ω.isOpen.prod isOpen_univ
  -- **The coefficients on `closure Ω`.** The derivatives of `A` are Hölder, hence bounded, on the
  -- bounded sets `Ω × [-M, M]`, so `A` agrees on `Ω` with a field `A'` which satisfies the
  -- coefficient hypotheses on `closure Ω`.
  obtain ⟨A', hAA', hA', hA'x, hA's⟩ :=
    exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn hb
      (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hA
      (fun i j => (hAC i j).differentiableOn one_ne_zero) fun M i j => by
        obtain ⟨K, hK⟩ := hdA M
        obtain ⟨L, hL⟩ :=
          ((hK i j).isBounded_image (hb.prod (Metric.isBounded_Icc _ _))).exists_norm_le
        exact ⟨L, fun p hp => hL _ (mem_image_of_mem _ hp)⟩
  have hEq : ∀ i j, EqOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A' p.1 p.2 i j)
      (fun p => A p.1 p.2 i j) ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ) :=
    fun i j p hp => by simp only [hAA' p.1 hp.1]
  refine exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_closure hb hbdry hα hα1
    hA' (fun M => ?_) hA's (fun i j => (hAC i j).congr (hEq i j)) (fun M => ?_) hf hG hdH φ hug hg
    fun ψ => ?_
  · -- Lipschitz in `x` and bounded by `Λ` on `closure Ω`, hence `α`-Hölder there.
    obtain ⟨K, hK⟩ := hA'x M
    exact ⟨_, fun s hs => (hK s hs).holderOnWith_of_norm_le (M := Lam.toNNReal)
      (fun x hx => ((hA' s).opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _))
      hα1.le⟩
  · -- On the open set `Ω × ℝ`, `A'` and `A` have the same derivatives.
    obtain ⟨K, hK⟩ := hdA M
    exact ⟨K, fun i j => (hK i j).congr fun p hp =>
      (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds ⟨hp.1, trivial⟩)
        (hEq i j))).symm⟩
  · rw [← hu ψ]
    exact energyFormH1_congr_ae (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => by
      simp only [hAA' x hx]) .rfl .rfl _ _

/-- **Global `C^{2,α}` regularity for quasilinear divergence-form equations.** Let `0 < α < 1`, let
`Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary, and let `A(x, s)` be a field of matrices
which, for every `s`, is uniformly elliptic on `Ω` with constants `λ, Λ`, whose entries are `C¹` in
`(x, s)` on `Ω × ℝ`, with derivatives `α`-Hölder on `Ω × [-M, M]` for every `M`. Let `f` be
`α`-Hölder on `Ω`, and let the vector field `G` have a weak divergence `g` on `Ω` which is
`α`-Hölder on `Ω`. If `u ∈ H¹₀(Ω)` is a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`,

that is `∫_Ω ⟨A(x, u) ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ`, then `u`
agrees almost everywhere on `Ω` with an element of `C^{2,α}(Ω)` vanishing on `∂Ω`. Every `G` of
class `C^{1,α}` on `Ω` qualifies: its weak divergence is its classical divergence `tr DG`
(`ContDiffOn.hasWeakDivergenceOn`), which is `α`-Hölder on `Ω` when `DG` is. For `G = 0` the
equation is `-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f`. -/
theorem exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun x => A x s)
      lam Lam)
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
  obtain ⟨v, hv, huv⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq hb hbdry hα
      hα1 hA hAC hdA hf hG hg 0 (g := 0) (by simp)
      (by rw [W1p.value_zero, CkHolderSpaceOn.extend_zero]; exact Lp.coeFn_zero ..) hu
  exact ⟨v, by simpa using hv, huv⟩

/-- **The quasilinear Dirichlet problem has a solution in `C^{2,α}`.** Let `0 < α < 1`, let
`Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary, and let `A(x, s)` be a field of matrices
which, on `closure Ω`, is uniformly elliptic with constants `λ, Λ` in `x` for every `s` and, for
every `M`, `α`-Hölder in `x` with a constant independent of `s ∈ [-M, M]` and Lipschitz in
`s ∈ [-M, M]` with a constant independent of `x`. Suppose that the entries of `A` are `C¹` in
`(x, s)` on `Ω × ℝ`, with derivatives `α`-Hölder on `Ω × [-M, M]` for every `M`, let `f` be
`α`-Hölder on `Ω`, let the vector field `G` have a weak divergence `d` on `Ω` which is `α`-Hölder on
`Ω`, and let `φ ∈ C^{2,α}(Ω)` be represented by `g ∈ H¹(Ω)`. Then the problem

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`

has a weak solution `u ∈ H¹(Ω)`, that is `u - g ∈ H¹₀(Ω)` and
`∫_Ω ⟨A(x, u) ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test function `ψ`, which agrees almost
everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` such that `v - φ` vanishes on `∂Ω`. No
uniqueness is claimed; that every weak solution has this regularity is
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`.
Every `φ ∈ C^{2,α}(Ω)` has such a representative `g`: it is the restriction of a `C²` function on
the whole space (`TauCeti.CkHolderSpaceOn.exists_contDiff_eq`), which lies in `H¹(Ω)` on the bounded
set `Ω` (`TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact`). -/
theorem exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M))
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kd : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G d)
    (hdH : HolderOnWith Kd α d Ω) (φ : CkHolderSpaceOn 2 α Ω ℝ) {g : W1p volume Ω 2}
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend) :
    ∃ u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 ∧
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
        (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
          (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in Ω, f x * ψ x) ∧
      ∃ v : CkHolderSpaceOn 2 α Ω ℝ,
        v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
          W1p.value u =ᵐ[volume.restrict Ω] v.extend := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨hAΩ, hAm, hAc⟩ := caratheodory_of_holderOnWith hα hA hAx hAs
  -- The divergence datum is absorbed into the zeroth-order datum `f - d`, bounded on `Ω`.
  have hF : MemLp (fun x => f x - d x) 2 (volume.restrict Ω) :=
    ((hf.sub hdH).memLp_top hα hb hΩm subset_rfl).mono_exponent le_top
  -- **Existence** of a weak solution, by Schauder's fixed-point theorem.
  obtain ⟨u, hug, hu⟩ := exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq hAΩ hAm
    hAc hb g (dirichletForcing (hF.toLp _))
  have hu' : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x := fun ψ => by
    rw [hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
      ((hf.continuousOn hα).locallyIntegrableOn hΩm) ψ,
      hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩, dirichletForcing_apply_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ]
      with x h₁ h₂
    rw [h₁, h₂]
  -- **Regularity** of every weak solution.
  exact ⟨u, hug, hu',
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq hb hbdry hα
      hα1 (fun s => (hA s).mono_set subset_closure) hAC hdA hf hG hdH φ hug hg hu'⟩

/-- **The quasilinear Dirichlet problem with zero boundary values has a solution in `C^{2,α}`.**
Under the hypotheses of
`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`, the
problem

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`

has a weak solution `u ∈ H¹₀(Ω)`, tested against every test function, which agrees almost
everywhere on `Ω` with an element of `C^{2,α}(Ω)` vanishing on `∂Ω`. No uniqueness is claimed. -/
theorem exists_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M))
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kg : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G g)
    (hg : HolderOnWith Kg α g Ω) :
    ∃ u : W1p0 volume Ω 2,
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
        (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
          (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in Ω, f x * φ x) ∧
      ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
        W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend := by
  obtain ⟨u, hu0, hu, v, hv, huv⟩ :=
    exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend hb
      hbdry hα hα1 hA hAx hAs hAC hdA hf hG hg 0 (g := 0)
      (by rw [W1p.value_zero, CkHolderSpaceOn.extend_zero]; exact Lp.coeFn_zero ..)
  exact ⟨⟨u, by simpa using hu0⟩, hu, v, by simpa using hv, huv⟩

end PDE

end TauCeti
