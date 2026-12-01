/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.DivergenceForm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.C2HolderBoundary.Chart
import TauCeti.Analysis.Holder.LipschitzDomain
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Quasilinear.BoundaryRegularity
import TauCeti.Analysis.PDE.Quasilinear.GlobalHolder
import TauCeti.Analysis.PDE.Quasilinear.SecondDerivatives
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{2,α}` regularity for quasilinear divergence-form equations

Let `0 < α < 1`, let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`), let `φ ∈ C^{2,α}(Ω)`, and consider the quasilinear Dirichlet problem

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f` in `Ω`, `u = φ` on `∂Ω`,

whose coefficient matrix depends on the solution. The boundary condition means `u - g ∈ H¹₀(Ω)`
for some `g ∈ H¹(Ω)` representing `φ`. Suppose that on `closure Ω` every `A(·, s)` is
uniformly elliptic with constants `λ, Λ`, `α`-Hölder in `x` uniformly in `s` and Lipschitz in `s`
uniformly in `x`; that the entries of `A` are `C¹` in `(x, s)` on `Ω × ℝ`, with derivatives that are
`α`-Hölder on `Ω × [-M, M]` for every `M`; and that `f` is `α`-Hölder on `Ω`. This file proves that
every weak solution `u ∈ H¹(Ω)` agrees almost everywhere on `Ω` with an element `v` of
`C^{2,α}(Ω)` with `v - φ` vanishing on `∂Ω`
(`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`):
a function which is `C²` on `Ω`, with derivatives through order two bounded on `Ω`, second
derivative `α`-Hölder on `Ω`, and `v - φ` tending to `0` at `∂Ω`. For `φ = 0`, every weak solution
`u ∈ H¹₀(Ω)` agrees almost everywhere with an element of `C^{2,α}(Ω)` vanishing on `∂Ω`
(`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`).
Together with the existence of weak solutions
(`TauCeti.PDE.exists_forall_energyFormH1_quasilinear_eq_and_holderOnWith_gradient_closure`), the
problem with `φ = 0` has a solution in `C^{2,α}(Ω)`. No uniqueness is claimed.

## The bootstrap

* **The boundary values.** On the Lipschitz domain `Ω`, the bounded derivatives of `φ` make it
  bounded and Lipschitz on `Ω`, with gradient `α`-Hölder on `Ω`
  (`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`).
* **`C^{1,α}` up to the boundary.** The global Hölder estimate for quasilinear equations with
  Lipschitz boundary values (`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`)
  makes `u` agree almost everywhere with a function `ū` that is `γ₀`-Hölder on `Ω`. A `C^{2,α}`
  boundary has graph charts of class `C^{1,α}`
  (`Set.HasC2HolderBoundary.exists_chart_of_mem_frontier`), so the gradient estimate up to the
  boundary for quasilinear equations with boundary values
  (`TauCeti.PDE.exists_gradient_ae_eq_and_holderOnWith_closure_quasilinear_of_holderOnWith`)
  makes `∇u` agree with a field that is Hölder, hence bounded, on `closure Ω`. The continuous
  function `ū` has this continuous weak derivative, so it is `C¹` on `Ω`
  (`TauCeti.HasWeakFDerivOn.hasFDerivAt_of_continuousOn`) with bounded derivative, and Lipschitz
  on the Lipschitz domain `Ω`. A second application of the gradient estimate, now with the
  Lipschitz `ū`, makes `∇ū = h` for a field `h` that is `α`-Hölder on `closure Ω`.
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

/-- **Boundary values in `C^{2,α}(Ω)`.** On a bounded open set `Ω` with `C^{2,α}` boundary, an
element `φ` of `C^{2,α}(Ω)` is bounded by `‖φ‖` and Lipschitz on `Ω`, and the gradient of every
`g ∈ H¹(Ω)` representing it agrees almost everywhere on `Ω` with a field that is `α`-Hölder on
`closure Ω`. -/
private theorem exists_lipschitzOnWith_and_holderOnWith_gradient
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (φ : CkHolderSpaceOn 2 α Ω ℝ) {g : W1p volume Ω 2}
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend) :
    ∃ (K₁ KD : ℝ≥0) (D : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
      LipschitzOnWith K₁ φ.extend Ω ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |φ.extend x| ≤ ‖φ‖₊) ∧
        ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] D ∧
        HolderOnWith KD α D (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hd : ContDiffOn ℝ 2 φ.extend Ω := φ.contDiffOn_extend
  have hd₁ : ContDiffOn ℝ 1 (fderiv ℝ φ.extend) Ω := hd.fderiv_of_isOpen Ω.isOpen (by norm_num)
  -- The value and the first two derivatives are bounded by the norm of `φ`.
  have hbd (i : ℕ) (hi : i ≤ 2) (x : EuclideanSpace ℝ (Fin (n + 1)))
      (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
      ‖iteratedFDeriv ℝ i φ.extend x‖ ≤ ‖φ‖₊ := φ.norm_iteratedFDeriv_extend_le hi ⟨x, hx⟩
  -- On the Lipschitz domain `Ω`, bounded derivatives make `φ` Lipschitz and `Dφ` `α`-Hölder. The
  -- constant quantifies over codomains in one universe, so it is obtained once for each codomain.
  obtain ⟨C₀, hC₀⟩ := hLip.exists_holderOnWith_of_norm_fderiv_le hb (α := 1) le_rfl
  obtain ⟨C₁, hC₁⟩ := hLip.exists_holderOnWith_of_norm_fderiv_le hb hα1.le
  have hφL := hC₀ (g := φ.extend) (M := ‖φ‖₊) (L := ‖φ‖₊)
    (fun x hx => (hd.differentiableOn (by norm_num) x hx).differentiableAt (Ω.isOpen.mem_nhds hx))
    (fun x hx => by simpa using hbd 0 (by norm_num) x hx)
    (fun x hx => by simpa using hbd 1 (by norm_num) x hx)
  have hDφ := hC₁ (g := fderiv ℝ φ.extend) (M := ‖φ‖₊) (L := ‖φ‖₊)
    (fun x hx => (hd₁.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx))
    (fun x hx => by simpa using hbd 1 (by norm_num) x hx)
    (fun x hx => by simpa [norm_fderiv_fderiv] using hbd 2 le_rfl x hx)
  -- The gradient is the derivative read through the Riesz isometry.
  obtain ⟨D, hD, hDK⟩ :=
    ((toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.lipschitzWith.comp_holderOnWith
      hDφ).exists_eqOn_holderOnWith_closure hα
  exact ⟨_, _, D, holderOnWith_one.1 hφL, fun x hx => by simpa using hbd 0 (by norm_num) x hx,
    (W1p.gradient_ae_eq_of_contDiffOn g (hd.of_le (by norm_num)) hg).trans
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => (hD hx).symm), hDK⟩

/-- **De Giorgi up to the boundary.** Under the hypotheses of
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`
other than the differentiability of `A`, for boundary values `G` that are bounded and Lipschitz on
`Ω`, the weak solution `u` agrees almost everywhere on `Ω` with a function that is `γ₀`-Hölder on
`Ω`, for some `γ₀ > 0`. -/
private theorem exists_value_ae_eq_and_holderOnWith_of_sub_mem_w1p0Submodule
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n))) (hα : 0 < α) {lam Lam : ℝ} {Kx L : ℝ≥0}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ s, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzWith L fun s => matrixBilinearForm (A x s))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemLp f ⊤ (volume.restrict Ω))
    {u g : W1p volume Ω 2} (hug : u - g ∈ w1p0Submodule volume Ω 2)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K₀ K₁ : ℝ≥0}
    (hgG : W1p.value g =ᵐ[volume.restrict Ω] G) (hGL : LipschitzOnWith K₁ G Ω)
    (hG0 : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G x| ≤ K₀)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * ψ x) :
    ∃ (γ₀ Cv : ℝ≥0) (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), 0 < γ₀ ∧
      W1p.value u =ᵐ[volume.restrict Ω] v ∧ HolderOnWith Cv γ₀ v Ω := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  -- The coefficient is Carathéodory on `Ω`, and the equation holds against all of `H¹₀(Ω)`.
  have hAΩ : ∀ s, UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun x => A x s)
      lam Lam := fun s => (hA s).mono_set hΩΩ
  have hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Ω) := fun s =>
    ((continuousOn_of_continuousOn_matrixBilinearForm ((hAx s).continuousOn hα)).mono
      hΩΩ).aestronglyMeasurable hΩm
  have hAc : ∀ᵐ x ∂volume.restrict Ω, Continuous (A x) := ae_restrict_of_forall_mem hΩm
    fun x hx => continuous_of_continuous_matrixBilinearForm (hAs x (hΩΩ hx)).continuous
  have hell := UniformlyEllipticOn.apply_of_forall hAΩ (W1p.value u)
  have hint : MemLp (fun x => energyIntegrand (A x (W1p.value u x)) 0 0) ⊤ (volume.restrict Ω) :=
    memLp_energyIntegrand_of_bounds hell.upper_nonneg
      ((Lp.aestronglyMeasurable _).apply_of_forall_of_continuousAt hAm
        (hAc.mono fun _ hx => hx.continuousAt)) aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ hx η ξ => hell.upper_bound hx η ξ) (beta := 0)
      (fun _ _ => by simp) (gamma := 0) (fun _ _ => by simp)
  have hw := forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner le_rfl hint hu
    MemLp.zero (hf.mono_exponent le_top)
  -- The global Hölder estimate for quasilinear equations with Lipschitz boundary values.
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  obtain ⟨γ₀, C₀, hγ₀, -, -, hDG⟩ := hLip.exists_ae_eq_and_holderOnWith_quasilinear
    (mu := volume) hb (lam := lam) (Lam := Lam) (r := n + 2) (q := n + 3)
    (by exact_mod_cast (show (1 : ℝ) < n + 2 by linarith))
    (by rw [hcard]; push_cast; linarith) (by push_cast; linarith)
    (by rw [hcard]; push_cast; linarith)
  obtain ⟨v, huv, hv⟩ := hDG (u := u) (g := g) (K₀ := K₀) (K₁ := K₁) (F := 0) hAΩ hAm hAc
    (hf.mono_exponent le_top) MemLp.zero hug
    (fun ψ => by simpa only [W1p.restrictL_self, Pi.zero_apply, neg_zero] using hw ψ) hgG hGL hG0
  exact ⟨γ₀, _, v, hγ₀, huv, hv⟩

/-- **A Lipschitz representative.** Under the hypotheses of
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`
other than the differentiability of `A`, with `∇g` agreeing on `Ω` with a field that is `α`-Hölder
on `closure Ω`, a function `v` that is `γ`-Hölder on `Ω`, `γ > 0`, and agrees almost everywhere on
`Ω` with the weak solution `u` is Lipschitz on `Ω`. -/
private theorem exists_lipschitzOnWith_of_holderOnWith
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ} {Kx L : ℝ≥0}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ s, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzWith L fun s => matrixBilinearForm (A x s))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemLp f ⊤ (volume.restrict Ω))
    {u g : W1p volume Ω 2} (hug : u - g ∈ w1p0Submodule volume Ω 2)
    {D : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {KD : ℝ≥0}
    (hgD : ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] D)
    (hDK : HolderOnWith KD α D (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * ψ x)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {γ Cv : ℝ≥0} (hγ : 0 < γ)
    (huv : W1p.value u =ᵐ[volume.restrict Ω] v) (hv : HolderOnWith Cv γ v Ω) :
    ∃ Kv : ℝ≥0, LipschitzOnWith Kv v Ω := by
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hG : HolderOnWith 0 α (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (closure Ω) := fun _ _ _ _ => by simp
  -- **Schauder**: `∇u` agrees with a field `h`, Hölder and so bounded on `closure Ω`.
  have hβ : 0 < min γ α := lt_min hγ hα
  have hβ1 : min γ α < 1 := (min_le_right _ _).trans_lt hα1
  obtain ⟨h, C, hh, hhH⟩ :=
    exists_gradient_ae_eq_and_holderOnWith_closure_quasilinear_of_holderOnWith hβ hβ1
      (min_le_right _ _) (min_le_left _ _) le_top (by simpa using hβ1.le) hb
      (fun x hx => hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hα1.le hx) hA hAx
      hAs hG hf hug hgD hDK huv hv hu
  -- `v` is differentiable on `Ω` with the bounded derivative `⟪h, ·⟫`, hence Lipschitz.
  have hW := ((W1p.hasWeakFDerivOn u).congr_ae huv).congr_ae_deriv (hh.fun_comp (innerSL ℝ))
  have hder : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      HasFDerivAt v (innerSL ℝ (h x)) x := fun x hx =>
    hW.hasFDerivAt_of_continuousOn (hv.continuousOn hγ)
      ((innerSL ℝ).continuous.comp_continuousOn ((hhH.continuousOn hβ).mono hΩΩ)) hx
  obtain ⟨M₀, hM₀⟩ := (hv.isBounded_image hb).exists_norm_le
  obtain ⟨M₁, hM₁⟩ := (hhH.isBounded_image hb.closure).exists_norm_le
  obtain ⟨CL, hCL⟩ := hLip.exists_holderOnWith_of_norm_fderiv_le hb (α := 1) le_rfl
  exact ⟨_, holderOnWith_one.1 (hCL (g := v) (M := M₀.toNNReal) (L := M₁.toNNReal)
    (fun x hx => (hder x hx).differentiableAt)
    (fun x hx => (hM₀ _ (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal _))
    (fun x hx => by
      rw [(hder x hx).fderiv, innerSL_apply_norm]
      exact (hM₁ _ (mem_image_of_mem _ (hΩΩ hx))).trans (Real.le_coe_toNNReal _)))⟩

/-- **`C^{1,α}` up to the boundary.** Under the hypotheses of
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`
other than the differentiability of `A`, the weak solution `u` agrees almost everywhere on `Ω` with
a function `ū` which is bounded, Lipschitz and `C¹` on `Ω`, with `∇ū = h` for a field `h` that is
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
  -- **The boundary values**: `φ` is bounded and Lipschitz on `Ω`, and `∇g` is `α`-Hölder.
  obtain ⟨K₁, KD, D, hφL, hφb, hgD, hDK⟩ :=
    exists_lipschitzOnWith_and_holderOnWith_gradient hb hbdry hα hα1 φ hg
  -- **De Giorgi**, then **Schauder**: `u` agrees with a function `v` that is Lipschitz on `Ω`.
  obtain ⟨γ₀, Cv, v, hγ₀, huv, hv⟩ := exists_value_ae_eq_and_holderOnWith_of_sub_mem_w1p0Submodule
    hb hLip hα hA hAx hAs hftop hug hg hφL hφb hu'
  obtain ⟨Kv, hvL⟩ := exists_lipschitzOnWith_of_holderOnWith hb hbdry hα hα1 hA hAx hAs hftop hug
    hgD hDK hu' hγ₀ huv hv
  -- **Schauder again**, with the coefficient frozen at the Lipschitz function `v`.
  obtain ⟨h, C, hh, hhH⟩ :=
    exists_gradient_ae_eq_and_holderOnWith_closure_quasilinear_of_holderOnWith hα hα1 le_rfl
      hα1.le le_top (by simpa using hα1.le) hb
      (fun x hx => hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hα1.le hx) hA hAx
      hAs hG hftop hug hgD hDK huv (holderOnWith_one.2 hvL) hu'
  -- `v` has the continuous weak derivative `h`, so it is `C¹` on `Ω` with `∇v = h`.
  have hW := ((W1p.hasWeakFDerivOn u).congr_ae huv).congr_ae_deriv (hh.fun_comp (innerSL ℝ))
  have hhc := (innerSL ℝ).continuous.comp_continuousOn ((hhH.continuousOn hα).mono hΩΩ)
  obtain ⟨M₀, hM₀⟩ := (hv.isBounded_image hb).exists_norm_le
  exact ⟨v, h, M₀, Kv, C, huv,
    by simpa using hW.contDiffOn_succ (hv.continuousOn hγ₀) (n := 0) (contDiffOn_zero.2 hhc),
    fun x hx => hW.hasFDerivAt_of_continuousOn (hv.continuousOn hγ₀) hhc hx,
    fun x hx => by simpa using hM₀ _ (mem_image_of_mem _ hx), hvL, hhH.mono hΩΩ⟩

/-- **Global `C^{2,α}` regularity for quasilinear divergence-form equations with `C^{2,α}`
boundary values.** Let `0 < α < 1`, let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{2,α}` boundary,
and let `A(x, s)` be a field of matrices which, on `closure Ω`, is uniformly elliptic with constants
`λ, Λ` in `x` for every `s`, `α`-Hölder in `x` with a constant independent of `s`, and Lipschitz in
`s` with a constant independent of `x`. Suppose that the entries of `A` are `C¹` in `(x, s)` on
`Ω × ℝ`, with derivatives `α`-Hölder on `Ω × [-M, M]` for every `M`, let `f` be `α`-Hölder on `Ω`,
and let `φ ∈ C^{2,α}(Ω)` be represented by `g ∈ H¹(Ω)`. If `u ∈ H¹(Ω)` is a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f` in `Ω`, `u = φ` on `∂Ω`,

that is `u - g ∈ H¹₀(Ω)` and `∫_Ω ⟨A(x, u) ∇u, ∇ψ⟩ = ∫_Ω f ψ` for every test function `ψ`, then `u`
agrees almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` such that `v - φ` vanishes on
`∂Ω`. -/
theorem exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq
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
    (φ : CkHolderSpaceOn 2 α Ω ℝ) {u g : W1p volume Ω 2}
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) = ∫ x in Ω, f x * ψ x) :
    ∃ v : CkHolderSpaceOn 2 α Ω ℝ, v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      W1p.value u =ᵐ[volume.restrict Ω] v.extend := by
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  -- **`C^{1,α}` up to the boundary**: a bounded, Lipschitz, `C¹` representative `ū`.
  obtain ⟨ub, h, M, Kv, Kh, huub, hubC, hder, hubM, hubL, hhH⟩ :=
    exists_value_ae_eq_and_lipschitzOnWith_and_hasFDerivAt hb hbdry hα hα1 hA hAx hAs hf φ hug hg
      hu
  -- **The frozen coefficient** `x ↦ A(x, ū(x))` is `C^{1,α}` on `Ω`.
  obtain ⟨K, hK⟩ := hdA M
  obtain ⟨Ka, hKa⟩ := exists_holderOnWith_fderiv_comp hAC hb subset_rfl hK
    (fun y hy => ⟨hy, abs_le.1 (hubM y hy)⟩) hubL hder hhH
  -- **Linear `C^{2,α}` regularity** for the equation with the frozen coefficient.
  refine exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn hb hbdry hα
    hα1 ((UniformlyEllipticOn.apply_of_forall hA ub).mono_set hΩΩ)
    (fun i j => (hAC i j).comp (contDiffOn_id.prodMk hubC) fun _ hx => ⟨hx, trivial⟩) hKa hf φ hug
    hg fun ψ => ?_
  rw [← hu ψ]
  exact energyFormH1_congr_ae (huub.mono fun x hx => by simp only [hx]) .rfl .rfl _ _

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
  -- The zero element of `H¹(Ω)` represents the zero element of `C^{2,α}(Ω)`.
  have h0 : W1p.value (0 : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
      (0 : CkHolderSpaceOn 2 α Ω ℝ).extend := by
    rw [W1p.value_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, CkHolderSpaceOn.extend_apply_of_mem _ hxΩ, CkHolderSpaceOn.coe_zero]
    rfl
  obtain ⟨v, hv, huv⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq hb hbdry hα
      hα1 hA hAx hAs hAC hdA hf 0 (by simp) h0 hu
  exact ⟨v, by simpa using hv, huv⟩

end PDE

end TauCeti
