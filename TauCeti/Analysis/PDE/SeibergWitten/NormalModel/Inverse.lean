/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.MemLp
public import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Operator
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
public import TauCeti.MeasureTheory.Function.Lp.ProdLp
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.Analysis.PDE.Vortex.AdjointKernel
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Normal slow projections, kernel identifications, and complementary `L²` inverse

By `gaugeFixedFlatOperator_normalPerturbation`, linearizing the four-dimensional gauge-fixed flat
Seiberg–Witten operator along a normal plane around a pulled-back configuration `x : ℂ → ℝ⁴` gives
the decoupled pair `𝓜_x (y, η) = (L_x y, L_x* η)` (`normalModelOperator`) with formal `L²` adjoint
`𝓜_x* (ϕ, ψ) = (L_x* ϕ, L_x ψ)` (`normalModelAdjoint`), where `L_x = Vortex.gaugeFixedOperator x`
and `L_x* = Vortex.gaugeFixedAdjoint x`.

At a differentiable plane vortex (`Vortex.equation x = 0`), the classical `C²` square-integrable
kernel of `L_x*` vanishes, so the classical `C²` square-integrable kernels of `𝓜_x` and `𝓜_x*` both
identify with `Vortex.gaugeFixedKernel x` in the `y`- and `ψ`-slots respectively. In the normal
reduction, this splits the product Hilbert space `NormalL2 volume = L²(ℂ; ℝ⁴) ⊕₂ L²(ℂ; ℝ⁴)` into
slow components along `K_x = Vortex.weakGaugeFixedKernel x` — projected out by
`normalDomainSlowProj` (`Π₊(y, η) = (P_{K_x} y, 0)`) and `normalTargetSlowProj`
(`Π₋(f, g) = (0, P_{K_x} g)`) — and fast components on their complements. On `NormalL2 μ` for a
general measure `μ`, `normalComplementaryInverse Q` defines the block-diagonal map
`𝒬(f, g) = (Q f, Q† g)`. For `μ = volume`, when `x` is continuous and `Q` is a weak right inverse
of `L_x` with range orthogonal to `K_x`, `𝒬` satisfies `IsNormalComplementaryInverse x 𝒬`: the
slow-projection annihilations `Π₊ ∘ 𝒬 = 0` and `𝒬 ∘ Π₋ = 0`, the `L²` left-inverse identity
`𝒬 (𝓜_x (y, η)) = (1 - Π₊) (y, η)` on compactly supported `C¹ × C²` inputs
(`normalComplementaryInverse_toLp_normalModelOperator`), and the weak right-inverse identity
`𝓜_x (𝒬 w) = (1 - Π₋) w` against `normalModelAdjoint x` on compactly supported `C² × C¹` test
pairs (`integral_inner_normalComplementaryInverse_normalModelAdjoint`).

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334, §2–3.
-/

public section

noncomputable section

open Complex Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

namespace TauCeti.SeibergWitten

/-! ### Classical kernel and adjoint-kernel identifications -/

section NormalModel

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}
  {w ξ : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- **Formal `L²` adjointness of `normalModelOperator` and `normalModelAdjoint`**. -/
theorem integral_inner_normalModelOperator {μ : Measure ℂ} [μ.IsAddHaarMeasure]
    (hx : Continuous x) (hw : ContDiff ℝ 1 w) (hξ : ContDiff ℝ 1 ξ)
    (hc : HasCompactSupport w ∨ HasCompactSupport ξ) :
    ∫ z, (⟪(normalModelOperator x w z).fst, (ξ z).fst⟫ +
        ⟪(normalModelOperator x w z).snd, (ξ z).snd⟫) ∂μ =
      ∫ z, (⟪(w z).fst, (normalModelAdjoint x ξ z).fst⟫ +
        ⟪(w z).snd, (normalModelAdjoint x ξ z).snd⟫) ∂μ := by
  have hw₁ := contDiff_fst.comp hw; have hw₂ := contDiff_snd.comp hw
  have hξ₁ := contDiff_fst.comp hξ; have hξ₂ := contDiff_snd.comp hξ
  have hc₁ : HasCompactSupport (Prod.fst ∘ w) ∨ HasCompactSupport (Prod.fst ∘ ξ) :=
    hc.imp (·.comp_left rfl) (·.comp_left rfl)
  have hc₂ : HasCompactSupport (Prod.snd ∘ w) ∨ HasCompactSupport (Prod.snd ∘ ξ) :=
    hc.imp (·.comp_left rfl) (·.comp_left rfl)
  simp only [normalModelOperator_apply, normalModelAdjoint_apply]
  rw [integral_add
        ((hc₁.imp Vortex.hasCompactSupport_gaugeFixedOperator id).elim
          ((Vortex.continuous_gaugeFixedOperator hx hw₁).integrable_inner_of_hasCompactSupport_left
            hξ₁.continuous)
          ((Vortex.continuous_gaugeFixedOperator hx hw₁).integrable_inner_of_hasCompactSupport_right
            hξ₁.continuous))
        ((hc₂.imp Vortex.hasCompactSupport_gaugeFixedAdjoint id).elim
          ((Vortex.continuous_gaugeFixedAdjoint hx hw₂).integrable_inner_of_hasCompactSupport_left
            hξ₂.continuous)
          ((Vortex.continuous_gaugeFixedAdjoint hx hw₂).integrable_inner_of_hasCompactSupport_right
            hξ₂.continuous)),
    integral_add
        ((hc₁.imp id Vortex.hasCompactSupport_gaugeFixedAdjoint).elim
          (hw₁.continuous.integrable_inner_of_hasCompactSupport_left
            (Vortex.continuous_gaugeFixedAdjoint hx hξ₁))
          (hw₁.continuous.integrable_inner_of_hasCompactSupport_right
            (Vortex.continuous_gaugeFixedAdjoint hx hξ₁)))
        ((hc₂.imp id Vortex.hasCompactSupport_gaugeFixedOperator).elim
          (hw₂.continuous.integrable_inner_of_hasCompactSupport_left
            (Vortex.continuous_gaugeFixedOperator hx hξ₂))
          (hw₂.continuous.integrable_inner_of_hasCompactSupport_right
            (Vortex.continuous_gaugeFixedOperator hx hξ₂)))]
  refine congrArg₂ (· + ·) (Vortex.integral_inner_gaugeFixedOperator hw₁ hξ₁ hc₁) ?_
  exact (integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)).trans <|
    (Vortex.integral_inner_gaugeFixedOperator hξ₂ hw₂ hc₂.symm).symm.trans <|
      integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)

/-- **The classical `C²` `L²` kernel of `normalModelOperator x`**. -/
def normalModelKernel (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    Submodule ℝ (ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  contDiffMemLpKernel ℝ 2 (by simp) 2 volume (normalModelOperator x) (normalModelOperator_zero x)
    (normalModelOperator_add x) (normalModelOperator_smul x)

@[simp] theorem mem_normalModelKernel :
    w ∈ normalModelKernel x ↔ ContDiff ℝ 2 w ∧ MemLp (Prod.fst ∘ w) 2 volume ∧
      MemLp (Prod.snd ∘ w) 2 volume ∧ ∀ z, normalModelOperator x w z = 0 := by
  simp only [normalModelKernel, mem_contDiffMemLpKernel, memLp_prod_iff, Function.comp_def,
    and_assoc]

/-- **The classical `C²` `L²` kernel of `normalModelAdjoint x`**. -/
def normalModelAdjointKernel (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    Submodule ℝ (ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  contDiffMemLpKernel ℝ 2 (by simp) 2 volume (normalModelAdjoint x) (normalModelAdjoint_zero x)
    (normalModelAdjoint_add x) (normalModelAdjoint_smul x)

@[simp] theorem mem_normalModelAdjointKernel :
    ξ ∈ normalModelAdjointKernel x ↔ ContDiff ℝ 2 ξ ∧ MemLp (Prod.fst ∘ ξ) 2 volume ∧
      MemLp (Prod.snd ∘ ξ) 2 volume ∧ ∀ z, normalModelAdjoint x ξ z = 0 := by
  simp only [normalModelAdjointKernel, mem_contDiffMemLpKernel, memLp_prod_iff, Function.comp_def,
    and_assoc]
private def normalModelKernelSwapEquiv (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    normalModelKernel x ≃ₗ[ℝ] normalModelAdjointKernel x :=
  let e : (ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ]
      (ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
    LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.prodComm ℝ _ _
  have hf₁ (w : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      Prod.fst ∘ e w = Prod.snd ∘ w := rfl
  have hf₂ (w : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      Prod.snd ∘ e w = Prod.fst ∘ w := rfl
  have he_mem (w : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      w ∈ normalModelKernel x ↔ e w ∈ normalModelAdjointKernel x := by
    have hcont : ContDiff ℝ 2 (e w) ↔ ContDiff ℝ 2 w :=
      ⟨fun hc ↦ (contDiff_snd.comp hc).prodMk (contDiff_fst.comp hc),
        fun hc ↦ (contDiff_snd.comp hc).prodMk (contDiff_fst.comp hc)⟩
    have hker : (∀ z, normalModelAdjoint x (e w) z = 0) ↔ ∀ z, normalModelOperator x w z = 0 :=
      forall_congr' fun z ↦ by
        rw [normalModelAdjoint_apply, normalModelOperator_apply, hf₁, hf₂]
        simp [Prod.ext_iff, and_comm]
    rw [mem_normalModelKernel, mem_normalModelAdjointKernel, hcont]
    simp only [hf₁, hf₂, hker]
    tauto
  (e.submoduleMap (normalModelKernel x)).trans <| LinearEquiv.ofEq _ _ <| by
    ext ξ
    rw [Submodule.mem_map_equiv]
    exact (he_mem (e.symm ξ)).trans (by rw [e.apply_symm_apply])

/-- At a differentiable plane vortex, the `L_x*` block of `normalModelOperator x` has trivial
classical `C²` square-integrable kernel, so the second component of every element of
`normalModelKernel x` vanishes. -/
theorem snd_eq_zero_of_mem_normalModelKernel (hx : Differentiable ℝ x)
    (hsol : ∀ z, Vortex.equation x z = 0) (hw : w ∈ normalModelKernel x) : Prod.snd ∘ w = 0 := by
  rcases (mem_normalModelKernel.1 hw) with ⟨hwc, -, hw₂, hwk⟩
  exact Vortex.eq_zero_of_memLp_of_gaugeFixedAdjoint_eq_zero hx (contDiff_snd.comp hwc) hw₂ hsol
    (funext fun z ↦ by simpa [normalModelOperator_apply] using (Prod.mk.inj (hwk z)).2)

/-- At a differentiable plane vortex, the `L_x*` block of `normalModelAdjoint x` has trivial
classical `C²` square-integrable kernel, so the first component of every element of
`normalModelAdjointKernel x` vanishes. -/
theorem fst_eq_zero_of_mem_normalModelAdjointKernel (hx : Differentiable ℝ x)
    (hsol : ∀ z, Vortex.equation x z = 0) (hξ : ξ ∈ normalModelAdjointKernel x) :
    Prod.fst ∘ ξ = 0 :=
  snd_eq_zero_of_mem_normalModelKernel hx hsol
    ((normalModelKernelSwapEquiv x).symm ⟨ξ, hξ⟩).property

section KernelEquivs
variable (hx : Differentiable ℝ x) (hsol : ∀ z, Vortex.equation x z = 0)
/-- **Classical kernel identification at a plane vortex**: `y ↦ (y, 0)`. -/
def normalModelKernelEquiv : Vortex.gaugeFixedKernel x ≃ₗ[ℝ] normalModelKernel x where
  toFun y := let hy := Vortex.mem_gaugeFixedKernel.1 y.property
    ⟨fun z ↦ (y.val z, 0), mem_normalModelKernel.2
      ⟨hy.1.prodMk contDiff_const, hy.2.1, MemLp.zero, fun z ↦ by
        rw [normalModelOperator_apply]
        exact Prod.ext (hy.2.2 z) (congrFun (Vortex.gaugeFixedAdjoint_zero x) z)⟩⟩
  map_add' _ _ := by ext z <;> simp
  map_smul' _ _ := by ext z <;> simp
  invFun w := let hw := mem_normalModelKernel.1 w.property
    ⟨Prod.fst ∘ w.val, Vortex.mem_gaugeFixedKernel.2
      ⟨contDiff_fst.comp hw.1, hw.2.1, fun z ↦ by
        simpa [normalModelOperator_apply] using (Prod.mk.inj (hw.2.2.2 z)).1⟩⟩
  left_inv _ := by ext z; simp
  right_inv w := Subtype.ext <| funext fun z ↦ Prod.ext rfl
    (congrFun (snd_eq_zero_of_mem_normalModelKernel hx hsol w.property) z).symm
/-- **Classical adjoint-kernel identification at a plane vortex**: `g ↦ (0, g)`. -/
def normalModelAdjointKernelEquiv : Vortex.gaugeFixedKernel x ≃ₗ[ℝ] normalModelAdjointKernel x :=
  (normalModelKernelEquiv hx hsol).trans (normalModelKernelSwapEquiv x)
@[simp] theorem coe_normalModelKernelEquiv_apply (y : Vortex.gaugeFixedKernel x) (z : ℂ) :
    (normalModelKernelEquiv hx hsol y : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) z =
      (y.val z, 0) := (rfl)
@[simp] theorem coe_normalModelAdjointKernelEquiv_apply (g : Vortex.gaugeFixedKernel x) (z : ℂ) :
    (normalModelAdjointKernelEquiv hx hsol g :
      ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) z = (0, g.val z) := (rfl)
@[simp] theorem coe_normalModelKernelEquiv_symm_apply (w : normalModelKernel x) (z : ℂ) :
    ((normalModelKernelEquiv hx hsol).symm w : ℂ → EuclideanSpace ℝ (Fin 4)) z = (w.val z).fst :=
  (rfl)
@[simp] theorem coe_normalModelAdjointKernelEquiv_symm_apply
    (ξ : normalModelAdjointKernel x) (z : ℂ) :
    ((normalModelAdjointKernelEquiv hx hsol).symm ξ : ℂ → EuclideanSpace ℝ (Fin 4)) z =
      (ξ.val z).snd := (rfl)
end KernelEquivs

section KernelToLp

/-- The real-linear map sending a classical kernel element `w ∈ normalModelKernel x` to its
componentwise `L²` class in `L²(ℂ; ℝ⁴) ⊕₂ L²(ℂ; ℝ⁴)`. -/
def normalModelKernelToLp (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    normalModelKernel x →ₗ[ℝ]
      WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) ×
        Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) :=
  (normalModelKernel x).withLpProdToLp 2 2 volume
    (fun _ hw ↦ (mem_normalModelKernel.1 hw).2.1)
    (fun _ hw ↦ (mem_normalModelKernel.1 hw).2.2.1)

/-- The real-linear map sending a classical adjoint-kernel element `ξ ∈ normalModelAdjointKernel x`
to its componentwise `L²` class in `L²(ℂ; ℝ⁴) ⊕₂ L²(ℂ; ℝ⁴)`. -/
def normalModelAdjointKernelToLp (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    normalModelAdjointKernel x →ₗ[ℝ]
      WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) ×
        Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) :=
  (normalModelAdjointKernel x).withLpProdToLp 2 2 volume
    (fun _ hξ ↦ (mem_normalModelAdjointKernel.1 hξ).2.1)
    (fun _ hξ ↦ (mem_normalModelAdjointKernel.1 hξ).2.2.1)

@[simp] theorem fst_normalModelKernelToLp (w : normalModelKernel x) :
    (normalModelKernelToLp x w).fst =
      (mem_normalModelKernel.1 w.property).2.1.toLp (Prod.fst ∘ w.val) :=
  Submodule.fst_withLpProdToLp w

@[simp] theorem snd_normalModelKernelToLp (w : normalModelKernel x) :
    (normalModelKernelToLp x w).snd =
      (mem_normalModelKernel.1 w.property).2.2.1.toLp (Prod.snd ∘ w.val) :=
  Submodule.snd_withLpProdToLp w

@[simp] theorem fst_normalModelAdjointKernelToLp (ξ : normalModelAdjointKernel x) :
    (normalModelAdjointKernelToLp x ξ).fst =
      (mem_normalModelAdjointKernel.1 ξ.property).2.1.toLp (Prod.fst ∘ ξ.val) :=
  Submodule.fst_withLpProdToLp ξ

@[simp] theorem snd_normalModelAdjointKernelToLp (ξ : normalModelAdjointKernel x) :
    (normalModelAdjointKernelToLp x ξ).snd =
      (mem_normalModelAdjointKernel.1 ξ.property).2.2.1.toLp (Prod.snd ∘ ξ.val) :=
  Submodule.snd_withLpProdToLp ξ

/-- `normalModelKernelToLp` is injective. -/
theorem normalModelKernelToLp_injective : Function.Injective (normalModelKernelToLp x) :=
  Submodule.withLpProdToLp_injective fun _ hw ↦ (mem_normalModelKernel.1 hw).1.continuous

/-- `normalModelAdjointKernelToLp` is injective. -/
theorem normalModelAdjointKernelToLp_injective :
    Function.Injective (normalModelAdjointKernelToLp x) :=
  Submodule.withLpProdToLp_injective fun _ hξ ↦ (mem_normalModelAdjointKernel.1 hξ).1.continuous

end KernelToLp
end NormalModel

/-! ### Normal slow projections `Π₊`, `Π₋` and complementary weak `L²` inverse `𝒬` -/

section SlowProjectionsAndInverse

/-- The eight-real-component normal `L²` Hilbert space `L²(ℂ; ℝ⁴) ⊕₂ L²(ℂ; ℝ⁴)`. -/
abbrev NormalL2 (μ : Measure ℂ) : Type :=
  WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}

section SlowProj
/-- **The normal domain slow projection** `Π₊(y, η) = (P_{K_x} y, 0)` on `NormalL2 volume`. -/
def normalDomainSlowProj (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    NormalL2 volume →L[ℝ] NormalL2 volume :=
  (Vortex.weakGaugeFixedKernel x).starProjection.withLpProdMap 2 0
/-- **The normal target slow projection** `Π₋(f, g) = (0, P_{K_x} g)` on `NormalL2 volume`. -/
def normalTargetSlowProj (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    NormalL2 volume →L[ℝ] NormalL2 volume :=
  (0 : _ →L[ℝ] _).withLpProdMap 2 (Vortex.weakGaugeFixedKernel x).starProjection
/-- `normalDomainSlowProj` is idempotent. -/
@[simp] theorem normalDomainSlowProj_comp_self :
    normalDomainSlowProj x ∘L normalDomainSlowProj x = normalDomainSlowProj x := by
  rw [normalDomainSlowProj, ← ContinuousLinearMap.withLpProdMap_comp,
    Submodule.starProjection_comp_starProjection_of_le (le_refl _), ContinuousLinearMap.zero_comp]
/-- `normalTargetSlowProj` is idempotent. -/
@[simp] theorem normalTargetSlowProj_comp_self :
    normalTargetSlowProj x ∘L normalTargetSlowProj x = normalTargetSlowProj x := by
  rw [normalTargetSlowProj, ← ContinuousLinearMap.withLpProdMap_comp, ContinuousLinearMap.zero_comp,
    Submodule.starProjection_comp_starProjection_of_le (le_refl _)]
/-- `normalDomainSlowProj` is self-adjoint on `NormalL2 volume`. -/
theorem isSelfAdjoint_normalDomainSlowProj : IsSelfAdjoint (normalDomainSlowProj x) :=
  (ContinuousLinearMap.isSelfAdjoint_withLpProdMap_iff _ _).2
    ⟨isSelfAdjoint_starProjection (Vortex.weakGaugeFixedKernel x), IsSelfAdjoint.zero _⟩
/-- `normalTargetSlowProj` is self-adjoint on `NormalL2 volume`. -/
theorem isSelfAdjoint_normalTargetSlowProj : IsSelfAdjoint (normalTargetSlowProj x) :=
  (ContinuousLinearMap.isSelfAdjoint_withLpProdMap_iff _ _).2
    ⟨IsSelfAdjoint.zero _, isSelfAdjoint_starProjection (Vortex.weakGaugeFixedKernel x)⟩
/-- `normalDomainSlowProj` is a contraction (`‖Π₊‖ ≤ 1`). -/
theorem norm_normalDomainSlowProj_le : ‖normalDomainSlowProj x‖ ≤ 1 := by
  rw [normalDomainSlowProj, ContinuousLinearMap.norm_withLpProdMap, norm_zero, max_le_iff]
  exact ⟨(Vortex.weakGaugeFixedKernel x).starProjection_norm_le, zero_le_one⟩
/-- `normalTargetSlowProj` is a contraction (`‖Π₋‖ ≤ 1`). -/
theorem norm_normalTargetSlowProj_le : ‖normalTargetSlowProj x‖ ≤ 1 := by
  rw [normalTargetSlowProj, ContinuousLinearMap.norm_withLpProdMap, norm_zero, max_le_iff]
  exact ⟨zero_le_one, (Vortex.weakGaugeFixedKernel x).starProjection_norm_le⟩

/-- At a smooth plane vortex with bounded derivatives through order `3`, the range of
`normalDomainSlowProj x` is the componentwise `L²` image of the classical kernel
`normalModelKernel x`. -/
theorem range_normalDomainSlowProj (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, Vortex.equation x z = 0) :
    (normalDomainSlowProj x).range = LinearMap.range (normalModelKernelToLp x) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hmem : (normalDomainSlowProj x v).fst ∈
        LinearMap.range (Vortex.gaugeFixedKernelToLp x) := by
      rw [normalDomainSlowProj, ContinuousLinearMap.withLpProdMap_apply, WithLp.toLp_fst,
        Vortex.range_gaugeFixedKernelToLp hx hbound]
      exact Submodule.starProjection_apply_mem _ _
    obtain ⟨y, hy⟩ := hmem
    refine ⟨normalModelKernelEquiv (hx.differentiable (by simp)) hsol y,
      WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · rw [WithLp.ofLp_fst, fst_normalModelKernelToLp, ContinuousLinearMap.coe_coe,
        WithLp.ofLp_fst, ← hy, Vortex.gaugeFixedKernelToLp_apply]
      exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (funext fun _ ↦ rfl))
    · rw [WithLp.ofLp_snd, snd_normalModelKernelToLp, ContinuousLinearMap.coe_coe,
        WithLp.ofLp_snd, normalDomainSlowProj, ContinuousLinearMap.withLpProdMap_apply,
        WithLp.toLp_snd, zero_apply]
      have h0 : MemLp (0 : ℂ → EuclideanSpace ℝ (Fin 4)) 2 volume := MemLp.zero
      rw [← MemLp.toLp_zero h0]
      exact MemLp.toLp_congr _ h0 (Filter.EventuallyEq.of_eq (funext fun _ ↦ rfl))
  · rintro _ ⟨w, rfl⟩
    have hw := mem_normalModelKernel.1 w.property
    have hmem : (normalModelKernelToLp x w).fst ∈ Vortex.weakGaugeFixedKernel x := by
      rw [fst_normalModelKernelToLp]
      exact Vortex.toLp_mem_weakGaugeFixedKernel_of_gaugeFixedOperator_eq_zero hx.continuous
        (contDiff_fst.comp (hw.1.of_le one_le_two)) hw.2.1
        fun z ↦ by simpa [normalModelOperator_apply] using (Prod.mk.inj (hw.2.2.2 z)).1
    have hsnd : (normalModelKernelToLp x w).snd = 0 := by
      rw [snd_normalModelKernelToLp]
      have h0 : MemLp (0 : ℂ → EuclideanSpace ℝ (Fin 4)) 2 volume := MemLp.zero
      rw [← MemLp.toLp_zero h0]
      exact MemLp.toLp_congr _ h0 (Filter.EventuallyEq.of_eq
        (snd_eq_zero_of_mem_normalModelKernel (hx.differentiable (by simp)) hsol w.property))
    refine ⟨normalModelKernelToLp x w, WithLp.ofLp_injective 2 ?_⟩
    rw [ContinuousLinearMap.coe_coe, normalDomainSlowProj,
      ContinuousLinearMap.withLpProdMap_apply, WithLp.ofLp_toLp, zero_apply]
    exact Prod.ext (by simpa [WithLp.ofLp_fst] using Submodule.starProjection_eq_self_iff.2 hmem)
      (by simpa [WithLp.ofLp_snd] using hsnd.symm)

/-- At a smooth plane vortex with bounded derivatives through order `3`, the range of
`normalTargetSlowProj x` is the componentwise `L²` image of the classical adjoint kernel
`normalModelAdjointKernel x`. -/
theorem range_normalTargetSlowProj (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, Vortex.equation x z = 0) :
    (normalTargetSlowProj x).range = LinearMap.range (normalModelAdjointKernelToLp x) := by
  let S := LinearIsometryEquiv.withLpProdComm 2 ℝ
    (Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ))
    (Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ))
  have hproj : (normalTargetSlowProj x).range =
      (normalDomainSlowProj x).range.map S.toLinearEquiv.toLinearMap := by
    have hcomp : (normalTargetSlowProj x).toLinearMap ∘ₗ S.toLinearEquiv.toLinearMap =
        S.toLinearEquiv.toLinearMap ∘ₗ (normalDomainSlowProj x).toLinearMap := by
      refine LinearMap.ext fun w ↦ WithLp.ofLp_injective 2 ?_
      simp [S, normalTargetSlowProj, normalDomainSlowProj]
    have hrange := congrArg LinearMap.range hcomp
    rwa [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.range_comp] at hrange
  have hker : LinearMap.range (normalModelAdjointKernelToLp x) =
      (LinearMap.range (normalModelKernelToLp x)).map S.toLinearEquiv.toLinearMap := by
    have hcomp : normalModelAdjointKernelToLp x ∘ₗ (normalModelKernelSwapEquiv x).toLinearMap =
        S.toLinearEquiv.toLinearMap ∘ₗ normalModelKernelToLp x := by
      refine LinearMap.ext fun w ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · simp only [S, LinearMap.comp_apply, LinearEquiv.coe_coe, WithLp.ofLp_fst,
          fst_normalModelAdjointKernelToLp, LinearIsometryEquiv.coe_toLinearEquiv,
          LinearIsometryEquiv.withLpProdComm_apply, snd_normalModelKernelToLp]
        exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq rfl)
      · simp only [S, LinearMap.comp_apply, LinearEquiv.coe_coe, WithLp.ofLp_snd,
          snd_normalModelAdjointKernelToLp, LinearIsometryEquiv.coe_toLinearEquiv,
          LinearIsometryEquiv.withLpProdComm_apply, fst_normalModelKernelToLp]
        exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq rfl)
    have hrange := congrArg LinearMap.range hcomp
    rwa [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearMap.range_comp] at hrange
  rw [hproj, hker, range_normalDomainSlowProj hx hbound hsol]
end SlowProj

section ComplementaryInverse
variable {μ : Measure ℂ}
  (Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
/-- The block-diagonal operator `𝒬(f, g) = (Q f, Q† g)` on `NormalL2 μ` for a general measure `μ`.
For `μ = volume`, when `x` is continuous and `Q` is a weak right inverse of `L_x` with range
orthogonal to `Vortex.weakGaugeFixedKernel x`, `𝒬` satisfies `IsNormalComplementaryInverse x 𝒬`,
including the `L²` left-inverse identity `𝒬 (𝓜_x (y, η)) = (1 - Π₊) (y, η)` on compactly
supported `C¹ × C²` inputs (`normalComplementaryInverse_toLp_normalModelOperator`) and the weak
right-inverse identity `𝓜_x (𝒬 w) = (1 - Π₋) w` against `normalModelAdjoint x` on compactly
supported `C² × C¹` test pairs (`integral_inner_normalComplementaryInverse_normalModelAdjoint`). -/
def normalComplementaryInverse : NormalL2 μ →L[ℝ] NormalL2 μ :=
  Q.withLpProdMap 2 (ContinuousLinearMap.adjoint Q)
/-- The operator norm of `normalComplementaryInverse Q` equals `‖Q‖`. -/
@[simp] theorem norm_normalComplementaryInverse : ‖normalComplementaryInverse Q‖ = ‖Q‖ := by
  simp [normalComplementaryInverse]
end ComplementaryInverse

variable {Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) →L[ℝ]
  Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}

/-- If the range of `Q` is orthogonal to `Vortex.weakGaugeFixedKernel x`, then
`normalDomainSlowProj x ∘L normalComplementaryInverse Q = 0`. -/
theorem normalDomainSlowProj_comp_normalComplementaryInverse
    (hQorth : ∀ f, Q f ∈ (Vortex.weakGaugeFixedKernel x)ᗮ) :
    normalDomainSlowProj x ∘L normalComplementaryInverse Q = 0 := by
  have hPQ : (Vortex.weakGaugeFixedKernel x).starProjection ∘L Q = 0 :=
    ContinuousLinearMap.coe_inj.1 <| LinearMap.range_le_ker_iff.1 <| by
      rw [Submodule.ker_starProjection]
      rintro _ ⟨f, rfl⟩
      exact hQorth f
  rw [normalDomainSlowProj, normalComplementaryInverse, ← ContinuousLinearMap.withLpProdMap_comp,
    hPQ, ContinuousLinearMap.zero_comp, ContinuousLinearMap.withLpProdMap_zero]

/-- If the range of `Q` is orthogonal to `Vortex.weakGaugeFixedKernel x`, then
`normalComplementaryInverse Q ∘L normalTargetSlowProj x = 0`. -/
theorem normalComplementaryInverse_comp_normalTargetSlowProj
    (hQorth : ∀ f, Q f ∈ (Vortex.weakGaugeFixedKernel x)ᗮ) :
    normalComplementaryInverse Q ∘L normalTargetSlowProj x = 0 := by
  have hadj : ContinuousLinearMap.adjoint Q ∘L (Vortex.weakGaugeFixedKernel x).starProjection =
      0 := by
    rw [← (isSelfAdjoint_starProjection (Vortex.weakGaugeFixedKernel x)).adjoint_eq,
      ← ContinuousLinearMap.adjoint_comp,
      show (Vortex.weakGaugeFixedKernel x).starProjection ∘L Q = 0 from
        ContinuousLinearMap.coe_inj.1 <| LinearMap.range_le_ker_iff.1 <| by
          rw [Submodule.ker_starProjection]
          rintro _ ⟨f, rfl⟩
          exact hQorth f,
      map_zero]
  rw [normalComplementaryInverse, normalTargetSlowProj, ← ContinuousLinearMap.withLpProdMap_comp,
    ContinuousLinearMap.comp_zero, hadj, ContinuousLinearMap.withLpProdMap_zero]

/-- **Exact `L²` left-inverse identity**: `𝒬 (𝓜_x (y, η)) = (1 - Π₊) (y, η)` for `y ∈ C¹_c`
and `η ∈ C²_c`. -/
theorem normalComplementaryInverse_toLp_normalModelOperator (hx : Continuous x)
    (hQsol : ∀ f, Vortex.IsGaugeFixedWeakSolution volume x f (Q f))
    (hQorth : ∀ f, Q f ∈ (Vortex.weakGaugeFixedKernel x)ᗮ)
    {y η : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ 1 y) (hyc : HasCompactSupport y)
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    let w : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun z ↦ (y z, η z)
    let hy_lp : MemLp y 2 volume := hy.continuous.memLp_of_hasCompactSupport hyc
    let hη_lp : MemLp η 2 volume := hη.continuous.memLp_of_hasCompactSupport hηc
    let hLy_lp : MemLp (Prod.fst ∘ normalModelOperator x w) 2 volume :=
      (fst_comp_normalModelOperator_mk x y η).symm ▸
        (Vortex.continuous_gaugeFixedOperator hx hy).memLp_of_hasCompactSupport
          (Vortex.hasCompactSupport_gaugeFixedOperator hyc)
    let hAη_lp : MemLp (Prod.snd ∘ normalModelOperator x w) 2 volume :=
      (snd_comp_normalModelOperator_mk x y η).symm ▸
        Vortex.memLp_gaugeFixedAdjoint hx (hη.of_le one_le_two) hηc
    normalComplementaryInverse Q (WithLp.toLp 2 (hLy_lp.toLp (Prod.fst ∘ normalModelOperator x w),
        hAη_lp.toLp (Prod.snd ∘ normalModelOperator x w))) =
      (1 - normalDomainSlowProj x) (WithLp.toLp 2 (hy_lp.toLp y, hη_lp.toLp η)) := by
  intro w hy_lp hη_lp hLy_lp hAη_lp; apply WithLp.ofLp_injective 2
  simp only [normalComplementaryInverse, normalDomainSlowProj, sub_apply, one_apply_eq_self,
    WithLp.ofLp_sub, ContinuousLinearMap.withLpProdMap_apply, WithLp.ofLp_toLp,
    WithLp.toLp_fst, WithLp.toLp_snd, zero_apply]
  have hLy_eq : hLy_lp.toLp (Prod.fst ∘ normalModelOperator x w) =
      ((Vortex.continuous_gaugeFixedOperator hx hy).memLp_of_hasCompactSupport
        (Vortex.hasCompactSupport_gaugeFixedOperator hyc)).toLp
        (Vortex.gaugeFixedOperator x y) :=
    MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (fst_comp_normalModelOperator_mk x y η))
  refine Prod.ext ?_ ?_
  · dsimp only [Prod.fst_sub]
    rw [hLy_eq]
    exact Vortex.apply_toLp_gaugeFixedOperator_eq_sub_starProjection hx hQsol hQorth hy hyc
  · dsimp only [Prod.snd_sub]; rw [sub_zero]; exact ext_inner_right ℝ fun h ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, L2.inner_toLp (Q h) hAη_lp]
      dsimp only [w]
      simp_rw [congrFun (snd_comp_normalModelOperator_mk x y η)]
      rw [(hQsol h).integral_inner_eq hη hηc, ← L2.inner_toLp h hη_lp, real_inner_comm]

/-- **Weak right-inverse identity**: `𝓜_x (𝒬 w) = (1 - Π₋) w` weakly against `ϕ ∈ C²_c` and
`ψ ∈ C¹_c`. -/
theorem integral_inner_normalComplementaryInverse_normalModelAdjoint (hx : Continuous x)
    (hQsol : ∀ f, Vortex.IsGaugeFixedWeakSolution volume x f (Q f))
    (hQorth : ∀ f, Q f ∈ (Vortex.weakGaugeFixedKernel x)ᗮ)
    (w : NormalL2 volume) {ϕ ψ : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hϕ : ContDiff ℝ 2 ϕ) (hϕc : HasCompactSupport ϕ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    let ξ : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun z ↦ (ϕ z, ψ z)
    let q := WithLp.ofLp (normalComplementaryInverse Q w)
    let r := WithLp.ofLp ((1 - normalTargetSlowProj x) w)
    (∫ z, ⟪q.fst z, (normalModelAdjoint x ξ z).fst⟫) +
        (∫ z, ⟪q.snd z, (normalModelAdjoint x ξ z).snd⟫) =
      (∫ z, ⟪r.fst z, (ξ z).fst⟫) + (∫ z, ⟪r.snd z, (ξ z).snd⟫) := by
  intro ξ q r
  have hr1 : r.fst = (WithLp.ofLp w).fst := by
    simp [r, normalTargetSlowProj, WithLp.ofLp_sub]
  have hr2 : r.snd = (WithLp.ofLp w).snd -
      (Vortex.weakGaugeFixedKernel x).starProjection (WithLp.ofLp w).snd := by
    simp [r, normalTargetSlowProj, WithLp.ofLp_sub]
  have hq2 : q.snd = ContinuousLinearMap.adjoint Q (WithLp.ofLp w).snd := by
    simp [q, normalComplementaryInverse]
  have hfst : Prod.fst ∘ ξ = ϕ := funext fun _ ↦ rfl
  have hsnd : Prod.snd ∘ ξ = ψ := funext fun _ ↦ rfl
  simp only [normalModelAdjoint_apply, hfst, hsnd]
  refine congrArg₂ (· + ·) ?_ ?_
  · simpa [q, hr1, normalComplementaryInverse, ξ] using (hQsol _).integral_inner_eq hϕ hϕc
  · have hψ_lp : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
    have hLψ_lp := (Vortex.continuous_gaugeFixedOperator hx hψ).memLp_of_hasCompactSupport
      (μ := volume) (p := 2) (Vortex.hasCompactSupport_gaugeFixedOperator hψc)
    rw [hq2, ← L2.inner_toLp _ hLψ_lp, ContinuousLinearMap.adjoint_inner_left,
      Vortex.apply_toLp_gaugeFixedOperator_eq_sub_starProjection hx hQsol hQorth hψ hψc,
      inner_sub_right, ← (Vortex.weakGaugeFixedKernel x).inner_starProjection_left_eq_right,
      ← inner_sub_left, ← hr2, L2.inner_toLp r.snd hψ_lp]

/-- `𝒬` is a **complementary weak `L²` inverse** of `normalModelOperator x` relative to the slow
projections `normalDomainSlowProj x` (`Π₊`) and `normalTargetSlowProj x` (`Π₋`) when:
1. `Π₊ ∘ 𝒬 = 0`;
2. `𝒬 ∘ Π₋ = 0`;
3. `𝒬` is an `L²` left-inverse of `normalModelOperator x` modulo `Π₊` on compactly supported
   `C¹ × C²` pairs `(y, η)`;
4. `𝒬` is a weak right-inverse of `normalModelOperator x` modulo `Π₋` against
   `normalModelAdjoint x` on compactly supported `C² × C¹` test pairs `(ϕ, ψ)`. -/
def IsNormalComplementaryInverse (x : ℂ → EuclideanSpace ℝ (Fin 4))
    (𝒬 : NormalL2 volume →L[ℝ] NormalL2 volume) : Prop :=
  normalDomainSlowProj x ∘L 𝒬 = 0 ∧
    𝒬 ∘L normalTargetSlowProj x = 0 ∧
    (∀ (y η : ℂ → EuclideanSpace ℝ (Fin 4)) (hy : ContDiff ℝ 1 y) (hyc : HasCompactSupport y)
        (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η),
      let w : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun z ↦ (y z, η z)
      let hy_lp : MemLp y 2 volume := hy.continuous.memLp_of_hasCompactSupport hyc
      let hη_lp : MemLp η 2 volume := hη.continuous.memLp_of_hasCompactSupport hηc
      ∀ (hLy_lp : MemLp (Prod.fst ∘ normalModelOperator x w) 2 volume)
        (hAη_lp : MemLp (Prod.snd ∘ normalModelOperator x w) 2 volume),
        𝒬 (WithLp.toLp 2 (hLy_lp.toLp (Prod.fst ∘ normalModelOperator x w),
            hAη_lp.toLp (Prod.snd ∘ normalModelOperator x w))) =
          (1 - normalDomainSlowProj x) (WithLp.toLp 2 (hy_lp.toLp y, hη_lp.toLp η))) ∧
    ∀ (w : NormalL2 volume) (ϕ ψ : ℂ → EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ 2 ϕ → HasCompactSupport ϕ → ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      let ξ : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun z ↦ (ϕ z, ψ z)
      let q := WithLp.ofLp (𝒬 w)
      let r := WithLp.ofLp ((1 - normalTargetSlowProj x) w)
      (∫ z, ⟪q.fst z, (normalModelAdjoint x ξ z).fst⟫) +
          (∫ z, ⟪q.snd z, (normalModelAdjoint x ξ z).snd⟫) =
        (∫ z, ⟪r.fst z, (ξ z).fst⟫) + (∫ z, ⟪r.snd z, (ξ z).snd⟫)

namespace IsNormalComplementaryInverse

variable {𝒬 : NormalL2 volume →L[ℝ] NormalL2 volume}

/-- A complementary weak `L²` inverse annihilates `normalDomainSlowProj x` on the left. -/
theorem normalDomainSlowProj_comp (h : IsNormalComplementaryInverse x 𝒬) :
    normalDomainSlowProj x ∘L 𝒬 = 0 :=
  h.1

/-- A complementary weak `L²` inverse annihilates `normalTargetSlowProj x` on the right. -/
theorem comp_normalTargetSlowProj (h : IsNormalComplementaryInverse x 𝒬) :
    𝒬 ∘L normalTargetSlowProj x = 0 :=
  h.2.1

/-- Left-inverse identity `𝒬 (𝓜_x (y, η)) = (1 - Π₊) (y, η)` for compactly supported `C¹ × C²`
pairs `(y, η)` when `x` is continuous. -/
theorem toLp_normalModelOperator (h : IsNormalComplementaryInverse x 𝒬) (hx : Continuous x)
    {y η : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ 1 y) (hyc : HasCompactSupport y)
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    let w : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun z ↦ (y z, η z)
    let hy_lp : MemLp y 2 volume := hy.continuous.memLp_of_hasCompactSupport hyc
    let hη_lp : MemLp η 2 volume := hη.continuous.memLp_of_hasCompactSupport hηc
    let hLy_lp : MemLp (Prod.fst ∘ normalModelOperator x w) 2 volume :=
      (fst_comp_normalModelOperator_mk x y η).symm ▸
        (Vortex.continuous_gaugeFixedOperator hx hy).memLp_of_hasCompactSupport
          (Vortex.hasCompactSupport_gaugeFixedOperator hyc)
    let hAη_lp : MemLp (Prod.snd ∘ normalModelOperator x w) 2 volume :=
      (snd_comp_normalModelOperator_mk x y η).symm ▸
        Vortex.memLp_gaugeFixedAdjoint hx (hη.of_le one_le_two) hηc
    𝒬 (WithLp.toLp 2 (hLy_lp.toLp (Prod.fst ∘ normalModelOperator x w),
        hAη_lp.toLp (Prod.snd ∘ normalModelOperator x w))) =
      (1 - normalDomainSlowProj x) (WithLp.toLp 2 (hy_lp.toLp y, hη_lp.toLp η)) :=
  h.2.2.1 y η hy hyc hη hηc _ _

/-- Weak right-inverse identity `𝓜_x (𝒬 w) = (1 - Π₋) w` against `normalModelAdjoint x` on
compactly supported `C² × C¹` test pairs `(ϕ, ψ)`. -/
theorem integral_inner_normalModelAdjoint (h : IsNormalComplementaryInverse x 𝒬)
    (w : NormalL2 volume) {ϕ ψ : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hϕ : ContDiff ℝ 2 ϕ) (hϕc : HasCompactSupport ϕ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    let ξ : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun z ↦ (ϕ z, ψ z)
    let q := WithLp.ofLp (𝒬 w)
    let r := WithLp.ofLp ((1 - normalTargetSlowProj x) w)
    (∫ z, ⟪q.fst z, (normalModelAdjoint x ξ z).fst⟫) +
        (∫ z, ⟪q.snd z, (normalModelAdjoint x ξ z).snd⟫) =
      (∫ z, ⟪r.fst z, (ξ z).fst⟫) + (∫ z, ⟪r.snd z, (ξ z).snd⟫) :=
  h.2.2.2 w ϕ ψ hϕ hϕc hψ hψc

end IsNormalComplementaryInverse

/-- When `x` is continuous and `Q` is a weak right inverse of `L_x` orthogonal to
`Vortex.weakGaugeFixedKernel x`, `normalComplementaryInverse Q` satisfies
`IsNormalComplementaryInverse x`. -/
theorem isNormalComplementaryInverse_normalComplementaryInverse (hx : Continuous x)
    (hQsol : ∀ f, Vortex.IsGaugeFixedWeakSolution volume x f (Q f))
    (hQorth : ∀ f, Q f ∈ (Vortex.weakGaugeFixedKernel x)ᗮ) :
    IsNormalComplementaryInverse x (normalComplementaryInverse Q) :=
  ⟨normalDomainSlowProj_comp_normalComplementaryInverse hQorth,
    normalComplementaryInverse_comp_normalTargetSlowProj hQorth,
    fun _ _ hy hyc hη hηc _ _ ↦
      normalComplementaryInverse_toLp_normalModelOperator hx hQsol hQorth hy hyc hη hηc,
    fun w _ _ hϕ hϕc hψ hψc ↦
      integral_inner_normalComplementaryInverse_normalModelAdjoint hx hQsol hQorth w hϕ hϕc
        hψ hψc⟩

/-- **Existence of the complementary normal weak `L²` inverse at a plane vortex.** Given a
`ContDiff ℝ 1` plane vortex `x` (`Vortex.equation x = 0`) satisfying the asymptotic boundary
condition `4 * (x z 2 ^ 2 + x z 3 ^ 2) → 1` along `cocompact ℂ`, there exists a bounded linear map
`𝒬 : NormalL2 volume →L[ℝ] NormalL2 volume` satisfying `IsNormalComplementaryInverse x 𝒬`. -/
theorem exists_normalComplementaryInverse (hx : ContDiff ℝ 1 x)
    (hsol : ∀ z, Vortex.equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ 𝒬 : NormalL2 volume →L[ℝ] NormalL2 volume, IsNormalComplementaryInverse x 𝒬 := by
  obtain ⟨Q, hQ⟩ :=
    Vortex.exists_continuousLinearMap_mem_orthogonal_weakGaugeFixedKernel hx hsol hlim
  exact ⟨normalComplementaryInverse Q,
    isNormalComplementaryInverse_normalComplementaryInverse hx.continuous
      (fun f ↦ (hQ f).1) (fun f ↦ (hQ f).2)⟩

end SlowProjectionsAndInverse

end TauCeti.SeibergWitten
