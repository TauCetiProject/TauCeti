/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Maximal kernel operators on L²

The maximal domain requires almost-everywhere integrability of each kernel row
and square integrability of the resulting output, including its measurability.
No measurability assumption on the kernel or finiteness of the measures is imposed
on the construction. In particular, the total Bochner integral's value on a
nonintegrable row does not admit a vector to the domain.

The graph is built using the native L² classes and `Submodule.toLinearPMap`.
Under explicit product integrability, Fubini gives the formal-adjoint identity
for the conjugate transpose kernel. Density gives inclusion in the Hilbert
adjoint, with the actual domains and actions, rather than equality of adjoints.

## References

* G. Teschl, Mathematical Methods in Quantum Mechanics, §2.2, for formal adjoints.
* M. Reed and B. Simon, Methods of Modern Mathematical Physics I, §VI.6,
  for kernel operators; the maximal-domain pairing here states its Fubini hypotheses.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory.Lp

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]

/-- The row integral of a kernel against the canonical representative of an L² class. -/
def kernelIntegral (ν : Measure β) (K : α × β → 𝕜) (f : Lp 𝕜 2 ν) : α → 𝕜 :=
  fun x ↦ ∫ y, K (x, y) * f y ∂ν

omit [MeasurableSpace α] in
/-- Evaluation of the row integral against the original L² representative. -/
@[simp]
theorem kernelIntegral_apply (ν : Measure β) (K : α × β → 𝕜)
    (f : Lp 𝕜 2 ν) (x : α) : kernelIntegral ν K f x = ∫ y, K (x, y) * f y ∂ν :=
  (rfl)

omit [MeasurableSpace α] in
/-- The row integral of the zero L² class is zero at every row. -/
@[simp]
theorem kernelIntegral_zero (ν : Measure β) (K : α × β → 𝕜) :
    kernelIntegral ν K 0 = 0 := by
  funext x
  rw [kernelIntegral_apply]
  change (∫ y, K (x, y) * (0 : Lp 𝕜 2 ν) y ∂ν) = 0
  calc
    _ = ∫ _, (0 : 𝕜) ∂ν := integral_congr_ae
      ((Lp.coeFn_zero 𝕜 2 ν).mono fun y hy ↦ by simp only [hy, Pi.zero_apply, mul_zero])
    _ = 0 := integral_zero β 𝕜

/-- Row integrals are additive almost everywhere when both original rows are integrable. -/
theorem kernelIntegral_add {μ : Measure α} {ν : Measure β} (K : α × β → 𝕜)
    (f g : Lp 𝕜 2 ν)
    (hf : ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * f y) ν)
    (hg : ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * g y) ν) :
    kernelIntegral ν K (f + g) =ᵐ[μ] kernelIntegral ν K f + kernelIntegral ν K g := by
  filter_upwards [hf, hg] with x hfx hgx
  simp only [kernelIntegral_apply, Pi.add_apply]
  rw [← integral_add hfx hgx]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with y hy
  simp only [hy, Pi.add_apply, mul_add]

omit [MeasurableSpace α] in
/-- Scalar multiplication of an L² class commutes with each total row integral. -/
@[simp]
theorem kernelIntegral_smul (ν : Measure β) (K : α × β → 𝕜) (c : 𝕜) (f : Lp 𝕜 2 ν) :
    kernelIntegral ν K (c • f) = c • kernelIntegral ν K f := by
  funext x
  simp only [kernelIntegral_apply, Pi.smul_apply]
  rw [← integral_smul c]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with y hy
  simp only [hy, Pi.smul_apply, smul_eq_mul]
  ring

private theorem ae_integrable_kernel_mul_zero (μ : Measure α) (ν : Measure β)
    (K : α × β → 𝕜) : ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * (0 : Lp 𝕜 2 ν) y) ν := by
  refine Eventually.of_forall fun x ↦ ?_
  refine (MeasureTheory.integrable_zero β 𝕜 ν).congr ?_
  filter_upwards [Lp.coeFn_zero 𝕜 2 ν] with y hy
  simp only [hy, Pi.zero_apply, mul_zero]

private theorem ae_integrable_kernel_mul_add {μ : Measure α} {ν : Measure β}
    (K : α × β → 𝕜) (f g : Lp 𝕜 2 ν)
    (hf : ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * f y) ν)
    (hg : ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * g y) ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * (f + g) y) ν := by
  filter_upwards [hf, hg] with x hx hy
  refine (hx.add hy).congr ?_
  filter_upwards [Lp.coeFn_add f g] with y hy
  simp only [hy, Pi.add_apply, mul_add]

private theorem ae_integrable_kernel_mul_smul {μ : Measure α} {ν : Measure β}
    (K : α × β → 𝕜) (c : 𝕜) (f : Lp 𝕜 2 ν)
    (hf : ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * f y) ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * (c • f) y) ν := by
  filter_upwards [hf] with x hx
  refine (hx.smul c).congr ?_
  filter_upwards [Lp.coeFn_smul c f] with y hy
  simp only [hy, Pi.smul_apply, smul_eq_mul]
  ring

end MeasureTheory.Lp

namespace TauCeti

open MeasureTheory.Lp

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]

/-- The graph specified by almost-everywhere row integrability and the L² output class. -/
private def maximalIntegralOperatorL2Graph (μ : Measure α) (ν : Measure β) (K : α × β → 𝕜) :
    Submodule 𝕜 (Lp 𝕜 2 ν × Lp 𝕜 2 μ) where
  carrier := {w | (∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * w.1 y) ν) ∧
    w.2 =ᵐ[μ] kernelIntegral ν K w.1}
  zero_mem' := by
    constructor
    · exact ae_integrable_kernel_mul_zero μ ν K
    · change (0 : Lp 𝕜 2 μ) =ᵐ[μ] kernelIntegral ν K (0 : Lp 𝕜 2 ν)
      simpa only [kernelIntegral_zero] using Lp.coeFn_zero 𝕜 2 μ
  add_mem' {u v} hu hv := by
    constructor
    · exact ae_integrable_kernel_mul_add K u.1 v.1 hu.1 hv.1
    · exact ((Lp.coeFn_add u.2 v.2).trans (hu.2.add hv.2)).trans
        (kernelIntegral_add K u.1 v.1 hu.1 hv.1).symm
  smul_mem' c {u} hu := by
    constructor
    · exact ae_integrable_kernel_mul_smul K c u.1 hu.1
    · change (c • u.2) =ᵐ[μ] kernelIntegral ν K (c • u.1)
      rw [kernelIntegral_smul]
      exact (Lp.coeFn_smul c u.2).trans (hu.2.fun_comp fun z ↦ c • z)

/-- The maximal partial kernel operator, requiring integrable rows and an L² output. -/
def maximalIntegralOperatorL2 (μ : Measure α) (ν : Measure β) (K : α × β → 𝕜) :
    Lp 𝕜 2 ν →ₗ.[𝕜] Lp 𝕜 2 μ :=
  (maximalIntegralOperatorL2Graph μ ν K).toLinearPMap

/-- The graph-to-partial-map construction has exactly the specified kernel graph. -/
private theorem graph_maximalIntegralOperatorL2 (μ : Measure α) (ν : Measure β) (K : α × β → 𝕜) :
    (maximalIntegralOperatorL2 μ ν K).graph = maximalIntegralOperatorL2Graph μ ν K := by
  rw [maximalIntegralOperatorL2]
  apply Submodule.toLinearPMap_graph_eq
  intro w hw hz
  have hq : kernelIntegral ν K w.1 = 0 := hz ▸ kernelIntegral_zero ν K
  exact Lp.ext (hw.2.trans (by rw [hq]; exact (Lp.coeFn_zero 𝕜 2 μ).symm))

/-- Membership in the maximal graph includes row integrability, not only the integral formula. -/
theorem mem_graph_maximalIntegralOperatorL2_iff {μ : Measure α} {ν : Measure β} {K : α × β → 𝕜}
    {w : Lp 𝕜 2 ν × Lp 𝕜 2 μ} :
    w ∈ (maximalIntegralOperatorL2 μ ν K).graph ↔
      (∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * w.1 y) ν) ∧
      w.2 =ᵐ[μ] kernelIntegral ν K w.1 := by
  rw [graph_maximalIntegralOperatorL2]
  rfl

/-- The maximal domain is precisely the integrable-row, square-integrable-output domain. -/
theorem mem_domain_maximalIntegralOperatorL2_iff {μ : Measure α} {ν : Measure β} {K : α × β → 𝕜}
    {f : Lp 𝕜 2 ν} :
    f ∈ (maximalIntegralOperatorL2 μ ν K).domain ↔
      (∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * f y) ν) ∧
      MemLp (kernelIntegral ν K f) 2 μ := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨g, hg⟩
    have h := mem_graph_maximalIntegralOperatorL2_iff.mp hg
    exact ⟨h.1, (Lp.memLp g).ae_eq h.2⟩
  · rintro ⟨hf, hq⟩
    exact ⟨hq.toLp _, mem_graph_maximalIntegralOperatorL2_iff.mpr ⟨hf, hq.coeFn_toLp⟩⟩

/-- On its actual domain, the maximal kernel operator acts by the row integral almost everywhere. -/
theorem coeFn_maximalIntegralOperatorL2 {μ : Measure α} {ν : Measure β} {K : α × β → 𝕜}
    (f : (maximalIntegralOperatorL2 μ ν K).domain) :
    maximalIntegralOperatorL2 μ ν K f =ᵐ[μ] kernelIntegral ν K (f : Lp 𝕜 2 ν) :=
  (mem_graph_maximalIntegralOperatorL2_iff.mp ((maximalIntegralOperatorL2 μ ν K).mem_graph f)).2

/-- Changing the kernel on a product null set preserves the maximal domain and action.
Only the second measure is required to be s-finite. -/
theorem maximalIntegralOperatorL2_congr_ae {μ : Measure α} {ν : Measure β} [SFinite ν]
    {K L : α × β → 𝕜} (hKL : K =ᵐ[μ.prod ν] L) :
    maximalIntegralOperatorL2 μ ν K = maximalIntegralOperatorL2 μ ν L := by
  apply LinearPMap.eq_of_eq_graph
  ext w
  rw [mem_graph_maximalIntegralOperatorL2_iff, mem_graph_maximalIntegralOperatorL2_iff]
  have hrow : ∀ᵐ x ∂μ,
      (fun y ↦ K (x, y) * w.1 y) =ᵐ[ν] fun y ↦ L (x, y) * w.1 y := by
    filter_upwards [Measure.ae_ae_of_ae_prod hKL] with x hx
    exact hx.mono fun y hy ↦ by
      change K (x, y) * w.1 y = L (x, y) * w.1 y
      rw [hy]
  have hq : kernelIntegral ν K w.1 =ᵐ[μ] kernelIntegral ν L w.1 :=
    hrow.mono fun _ hx ↦ integral_congr_ae hx
  constructor
  · intro h
    exact ⟨(h.1.and hrow).mono fun _ hx ↦ hx.1.congr hx.2, h.2.trans hq⟩
  · intro h
    exact ⟨(h.1.and hrow).mono fun _ hx ↦ hx.1.congr hx.2.symm, h.2.trans hq.symm⟩

/-- Under product integrability for each pair of domain vectors, the conjugate-transpose
maximal integral operator is a formal adjoint of the forward operator. -/
theorem isFormalAdjoint_maximalIntegralOperatorL2 {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] (K : α × β → 𝕜)
    (hprod : ∀ (f : (maximalIntegralOperatorL2 μ ν K).domain)
      (g : (maximalIntegralOperatorL2 ν μ (fun p ↦ conj (K p.swap))).domain),
      Integrable (fun p : α × β ↦ conj ((g : Lp 𝕜 2 μ) p.1) *
        (K p * (f : Lp 𝕜 2 ν) p.2)) (μ.prod ν)) :
    (maximalIntegralOperatorL2 μ ν K).IsFormalAdjoint
      (maximalIntegralOperatorL2 ν μ (fun p ↦ conj (K p.swap))) := by
  intro f g
  rw [← inner_conj_symm, ← inner_conj_symm (f : Lp 𝕜 2 ν)]
  congr 1
  rw [L2.inner_def, L2.inner_def]
  calc
    (∫ x, ⟪(g : Lp 𝕜 2 μ) x, maximalIntegralOperatorL2 μ ν K f x⟫_𝕜 ∂μ)
        = ∫ x, ∫ y, conj ((g : Lp 𝕜 2 μ) x) *
            (K (x, y) * (f : Lp 𝕜 2 ν) y) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [coeFn_maximalIntegralOperatorL2 f] with x hx
      rw [hx, RCLike.inner_apply, kernelIntegral_apply, ← integral_mul_const]
      apply integral_congr_ae
      exact Eventually.of_forall fun y ↦ by ring
    _ = ∫ y, ∫ x, conj ((g : Lp 𝕜 2 μ) x) *
        (K (x, y) * (f : Lp 𝕜 2 ν) y) ∂μ ∂ν := integral_integral_swap (hprod f g)
    _ = ∫ y, ⟪maximalIntegralOperatorL2 ν μ (fun p ↦ conj (K p.swap)) g y,
        (f : Lp 𝕜 2 ν) y⟫_𝕜 ∂ν := by
      apply integral_congr_ae
      filter_upwards [coeFn_maximalIntegralOperatorL2 g] with y hy
      rw [hy, RCLike.inner_apply, kernelIntegral_apply, ← integral_conj,
        ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        simp only [Prod.swap_prod_mk, map_mul, RCLike.conj_conj]
        ring

/-- With a dense forward domain, the conjugate-transpose maximal kernel operator
is contained in the Hilbert adjoint, including both its domain and its action. -/
theorem maximalIntegralOperatorL2_le_adjoint {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] (K : α × β → 𝕜)
    (hdense : Dense ((maximalIntegralOperatorL2 μ ν K).domain : Set (Lp 𝕜 2 ν)))
    (hprod : ∀ (f : (maximalIntegralOperatorL2 μ ν K).domain)
      (g : (maximalIntegralOperatorL2 ν μ (fun p ↦ conj (K p.swap))).domain),
      Integrable (fun p : α × β ↦ conj ((g : Lp 𝕜 2 μ) p.1) *
        (K p * (f : Lp 𝕜 2 ν) p.2)) (μ.prod ν)) :
    maximalIntegralOperatorL2 ν μ (fun p ↦ conj (K p.swap)) ≤
      (maximalIntegralOperatorL2 μ ν K).adjoint :=
  (isFormalAdjoint_maximalIntegralOperatorL2 K hprod).le_adjoint hdense

end TauCeti
