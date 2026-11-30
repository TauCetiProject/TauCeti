/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Operator
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
public import TauCeti.MeasureTheory.Function.Lp.ProdLp
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.Analysis.PDE.Vortex.AdjointKernel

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
  let S := ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
  let e : (ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ]
      (ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
    LinearEquiv.piCongrRight fun _ ↦ S.toLinearEquiv
  have he_mem (w) : w ∈ normalModelKernel x ↔ e w ∈ normalModelAdjointKernel x := by
    have hker : (∀ z, normalModelAdjoint x (e w) z = 0) ↔ ∀ z, normalModelOperator x w z = 0 :=
      forall_congr' fun z ↦ by
        rw [normalModelAdjoint_apply, normalModelOperator_apply, Prod.mk_eq_zero, Prod.mk_eq_zero]
        exact and_comm
    rw [mem_normalModelKernel, mem_normalModelAdjointKernel, hker]
    refine ⟨fun ⟨a, b, c, d⟩ ↦ ⟨S.contDiff.comp a, c, b, d⟩,
      fun ⟨a, b, c, d⟩ ↦ ⟨S.symm.contDiff.comp a, c, b, d⟩⟩
  (e.submoduleMap (normalModelKernel x)).trans <| LinearEquiv.ofEq _ _ <| by
    ext ξ; rw [Submodule.mem_map_equiv]; exact (he_mem _).trans (by rw [e.apply_symm_apply])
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
    Prod.fst ∘ ξ = 0 := snd_eq_zero_of_mem_normalModelKernel hx hsol
  ((normalModelKernelSwapEquiv x).symm ⟨ξ, hξ⟩).property
section KernelEquivs
variable (hx : Differentiable ℝ x) (hsol : ∀ z, Vortex.equation x z = 0)
/-- **Classical kernel identification at a plane vortex**: `y ↦ (y, 0)`. -/
def normalModelKernelEquiv : Vortex.gaugeFixedKernel x ≃ₗ[ℝ] normalModelKernel x where
  toFun y := let hy := Vortex.mem_gaugeFixedKernel.1 y.property
    ⟨fun z ↦ (y.val z, 0), mem_normalModelKernel.2 ⟨hy.1.prodMk contDiff_const, hy.2.1,
      MemLp.zero, fun z ↦ by
        rw [normalModelOperator_apply]
        exact Prod.ext (hy.2.2 z) (congrFun (Vortex.gaugeFixedAdjoint_zero x) z)⟩⟩
  map_add' _ _ := by ext z <;> simp
  map_smul' _ _ := by ext z <;> simp
  invFun w := let hw := mem_normalModelKernel.1 w.property
    ⟨Prod.fst ∘ w.val, Vortex.mem_gaugeFixedKernel.2 ⟨contDiff_fst.comp hw.1, hw.2.1, fun z ↦ by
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
    ((normalModelKernelEquiv hx hsol).symm w : ℂ → EuclideanSpace ℝ (Fin 4)) z =
      (w.val z).fst := (rfl)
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
    (fun _ hw ↦ (mem_normalModelKernel.1 hw).2.1) (fun _ hw ↦ (mem_normalModelKernel.1 hw).2.2.1)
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
/-- Pointwise component formula for `normalDomainSlowProj x`. -/
@[simp] theorem normalDomainSlowProj_apply (w : NormalL2 volume) :
    normalDomainSlowProj x w =
      WithLp.toLp 2 ((Vortex.weakGaugeFixedKernel x).starProjection w.fst, 0) := by
  simp [normalDomainSlowProj, ContinuousLinearMap.withLpProdMap_apply]
/-- Pointwise component formula for `normalTargetSlowProj x`. -/
@[simp] theorem normalTargetSlowProj_apply (w : NormalL2 volume) :
    normalTargetSlowProj x w =
      WithLp.toLp 2 (0, (Vortex.weakGaugeFixedKernel x).starProjection w.snd) := by
  simp [normalTargetSlowProj, ContinuousLinearMap.withLpProdMap_apply]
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
/-- An element of `NormalL2 volume` lies in the range of `normalDomainSlowProj x` iff its first
component lies in `Vortex.weakGaugeFixedKernel x` and its second component vanishes. -/
theorem mem_range_normalDomainSlowProj_iff {w : NormalL2 volume} :
    w ∈ (normalDomainSlowProj x).range ↔ w.fst ∈ Vortex.weakGaugeFixedKernel x ∧ w.snd = 0 := by
  rw [normalDomainSlowProj, ContinuousLinearMap.range_withLpProdMap, Submodule.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ by simpa [ContinuousLinearMap.toLinearMap_zero] using ha,
    fun h ↦ ⟨(w.fst, 0), by simp [h, ContinuousLinearMap.toLinearMap_zero],
      WithLp.ofLp_injective 2 (Prod.ext rfl h.2.symm)⟩⟩
/-- An element of `NormalL2 volume` lies in the range of `normalTargetSlowProj x` iff its first
component vanishes and its second component lies in `Vortex.weakGaugeFixedKernel x`. -/
theorem mem_range_normalTargetSlowProj_iff {w : NormalL2 volume} :
    w ∈ (normalTargetSlowProj x).range ↔ w.fst = 0 ∧ w.snd ∈ Vortex.weakGaugeFixedKernel x := by
  rw [normalTargetSlowProj, ContinuousLinearMap.range_withLpProdMap, Submodule.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ by simpa [ContinuousLinearMap.toLinearMap_zero] using ha,
    fun h ↦ ⟨(0, w.snd), by simp [h, ContinuousLinearMap.toLinearMap_zero],
      WithLp.ofLp_injective 2 (Prod.ext h.1.symm rfl)⟩⟩
private theorem normalModelKernelToLp_comp_equiv (hx : Differentiable ℝ x)
    (hsol : ∀ z, Vortex.equation x z = 0) :
    normalModelKernelToLp x ∘ₗ (normalModelKernelEquiv hx hsol).toLinearMap =
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ
        Vortex.gaugeFixedKernelToLp x := by
  refine LinearMap.ext fun y ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, WithLp.ofLp_fst,
      fst_normalModelKernelToLp, WithLp.linearEquiv_symm_apply, LinearMap.inl_apply,
      Vortex.gaugeFixedKernelToLp_apply]
    exact MemLp.toLp_congr _ (Vortex.memLp_of_mem_gaugeFixedKernel y.property) (.of_eq rfl)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, WithLp.ofLp_snd,
      snd_normalModelKernelToLp, WithLp.linearEquiv_symm_apply, LinearMap.inl_apply]
    have h0 : MemLp (0 : ℂ → EuclideanSpace ℝ (Fin 4)) 2 volume := MemLp.zero
    rw [← MemLp.toLp_zero h0]; exact MemLp.toLp_congr _ h0 (.of_eq rfl)
private theorem normalModelAdjointKernelToLp_comp_equiv (hx : Differentiable ℝ x)
    (hsol : ∀ z, Vortex.equation x z = 0) :
    normalModelAdjointKernelToLp x ∘ₗ (normalModelAdjointKernelEquiv hx hsol).toLinearMap =
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ
        Vortex.gaugeFixedKernelToLp x := by
  refine LinearMap.ext fun g ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, WithLp.ofLp_fst,
      fst_normalModelAdjointKernelToLp, WithLp.linearEquiv_symm_apply, LinearMap.inr_apply]
    have h0 : MemLp (0 : ℂ → EuclideanSpace ℝ (Fin 4)) 2 volume := MemLp.zero
    rw [← MemLp.toLp_zero h0]; exact MemLp.toLp_congr _ h0 (.of_eq rfl)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, WithLp.ofLp_snd,
      snd_normalModelAdjointKernelToLp, WithLp.linearEquiv_symm_apply, LinearMap.inr_apply,
      Vortex.gaugeFixedKernelToLp_apply]
    exact MemLp.toLp_congr _ (Vortex.memLp_of_mem_gaugeFixedKernel g.property) (.of_eq rfl)
/-- At a smooth plane vortex with bounded derivatives through order `3`, the range of
`normalDomainSlowProj x` is the componentwise `L²` image of the classical kernel
`normalModelKernel x`. -/
theorem range_normalDomainSlowProj (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, Vortex.equation x z = 0) :
    (normalDomainSlowProj x).range = LinearMap.range (normalModelKernelToLp x) := by
  have hd := hx.differentiable (by simp)
  rw [normalDomainSlowProj, ContinuousLinearMap.range_withLpProdMap, Submodule.range_starProjection,
    ← Vortex.range_gaugeFixedKernelToLp hx hbound, ContinuousLinearMap.toLinearMap_zero,
    LinearMap.range_zero, ← LinearMap.range_comp_of_range_eq_top (normalModelKernelToLp x)
      (LinearEquiv.range (normalModelKernelEquiv hd hsol)),
    normalModelKernelToLp_comp_equiv hd hsol, LinearMap.range_comp, LinearMap.range_comp]
  exact congrArg (Submodule.map _) (by ext ⟨_, _⟩; simp)
/-- At a smooth plane vortex with bounded derivatives through order `3`, the range of
`normalTargetSlowProj x` is the componentwise `L²` image of the classical adjoint kernel
`normalModelAdjointKernel x`. -/
theorem range_normalTargetSlowProj (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, Vortex.equation x z = 0) :
    (normalTargetSlowProj x).range = LinearMap.range (normalModelAdjointKernelToLp x) := by
  have hd := hx.differentiable (by simp)
  rw [normalTargetSlowProj, ContinuousLinearMap.range_withLpProdMap, Submodule.range_starProjection,
    ← Vortex.range_gaugeFixedKernelToLp hx hbound, ContinuousLinearMap.toLinearMap_zero,
    LinearMap.range_zero, ← LinearMap.range_comp_of_range_eq_top (normalModelAdjointKernelToLp x)
      (LinearEquiv.range (normalModelAdjointKernelEquiv hd hsol)),
    normalModelAdjointKernelToLp_comp_equiv hd hsol, LinearMap.range_comp, LinearMap.range_comp]
  exact congrArg (Submodule.map _) (by ext ⟨_, _⟩; simp)
end SlowProj
section ComplementaryInverse
variable {μ : Measure ℂ}
  (Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
/-- The block-diagonal operator `𝒬(f, g) = (Q f, Q† g)` on `NormalL2 μ`. For `μ = volume` and a
weak right inverse `Q` orthogonal to `Vortex.weakGaugeFixedKernel x`, `𝒬` satisfies
`IsNormalComplementaryInverse x 𝒬`. -/
def normalComplementaryInverse : NormalL2 μ →L[ℝ] NormalL2 μ :=
  Q.withLpProdMap 2 (ContinuousLinearMap.adjoint Q)
/-- Pointwise component formula for `normalComplementaryInverse Q`. -/
@[simp] theorem normalComplementaryInverse_apply (w : NormalL2 μ) :
    normalComplementaryInverse Q w =
      WithLp.toLp 2 (Q w.fst, ContinuousLinearMap.adjoint Q w.snd) := by
  simp [normalComplementaryInverse, ContinuousLinearMap.withLpProdMap_apply]
/-- The operator norm of `normalComplementaryInverse Q` equals `‖Q‖`. -/
@[simp] theorem norm_normalComplementaryInverse : ‖normalComplementaryInverse Q‖ = ‖Q‖ := by
  simp [normalComplementaryInverse]
end ComplementaryInverse
variable {Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) →L[ℝ]
  Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}
/-- If `range Q ⊥ Vortex.weakGaugeFixedKernel x`, then
`normalDomainSlowProj x ∘L normalComplementaryInverse Q = 0`. -/
theorem normalDomainSlowProj_comp_normalComplementaryInverse
    (hQorth : ∀ f, Q f ∈ (Vortex.weakGaugeFixedKernel x)ᗮ) :
    normalDomainSlowProj x ∘L normalComplementaryInverse Q = 0 :=
  ContinuousLinearMap.ext fun w ↦ WithLp.ofLp_injective 2 <| by
    simp [(Submodule.starProjection_apply_eq_zero_iff
      (Vortex.weakGaugeFixedKernel x)).2 (hQorth w.fst)]
/-- If `range Q ⊥ Vortex.weakGaugeFixedKernel x`, then
`normalComplementaryInverse Q ∘L normalTargetSlowProj x = 0`. -/
theorem normalComplementaryInverse_comp_normalTargetSlowProj
    (hQorth : ∀ f, Q f ∈ (Vortex.weakGaugeFixedKernel x)ᗮ) :
    normalComplementaryInverse Q ∘L normalTargetSlowProj x = 0 := by
  have hQproj : (Vortex.weakGaugeFixedKernel x).starProjection ∘L Q = 0 :=
    ContinuousLinearMap.ext fun f ↦
      (Submodule.starProjection_apply_eq_zero_iff (Vortex.weakGaugeFixedKernel x)).2 (hQorth f)
  have hadj : ContinuousLinearMap.adjoint Q ∘L (Vortex.weakGaugeFixedKernel x).starProjection =
      0 := by
    rw [← (isSelfAdjoint_starProjection (Vortex.weakGaugeFixedKernel x)).adjoint_eq,
      ← ContinuousLinearMap.adjoint_comp, hQproj, map_zero]
  rw [normalComplementaryInverse, normalTargetSlowProj, ← ContinuousLinearMap.withLpProdMap_comp,
    ContinuousLinearMap.comp_zero, hadj, ContinuousLinearMap.withLpProdMap_zero]
/-- For a continuous background `x`, `normalModelOperator x` maps a pair of compactly supported
`C¹` fields `(y, η)` into `L²`. -/
theorem memLp_normalModelOperator_mk (hx : Continuous x)
    {y η : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ 1 y) (hyc : HasCompactSupport y)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    MemLp (normalModelOperator x (fun z ↦ (y z, η z))) 2 volume :=
  memLp_normalModelOperator hx (hy.prodMk hη) <|
    HasCompactSupport.intro (hyc.isCompact.union hηc.isCompact) fun _ hz ↦ Prod.ext
      (image_eq_zero_of_notMem_tsupport (f := y) fun h ↦ hz (Set.mem_union_left _ h))
      (image_eq_zero_of_notMem_tsupport (f := η) fun h ↦ hz (Set.mem_union_right _ h))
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
      (memLp_prod_iff.1 (memLp_normalModelOperator_mk hx hy hyc (hη.of_le one_le_two) hηc)).1
    let hAη_lp : MemLp (Prod.snd ∘ normalModelOperator x w) 2 volume :=
      (memLp_prod_iff.1 (memLp_normalModelOperator_mk hx hy hyc (hη.of_le one_le_two) hηc)).2
    normalComplementaryInverse Q (WithLp.toLp 2 (hLy_lp.toLp (Prod.fst ∘ normalModelOperator x w),
        hAη_lp.toLp (Prod.snd ∘ normalModelOperator x w))) =
      (1 - normalDomainSlowProj x) (WithLp.toLp 2 (hy_lp.toLp y, hη_lp.toLp η)) := by
  intro w hy_lp hη_lp hLy_lp hAη_lp; apply WithLp.ofLp_injective 2
  simp only [normalComplementaryInverse_apply, normalDomainSlowProj_apply, sub_apply,
    one_apply_eq_self, WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sub, MemLp.toLp_congr hLy_lp _ (.of_eq (fst_comp_normalModelOperator_mk x y η))]
    exact Vortex.apply_toLp_gaugeFixedOperator_eq_sub_starProjection hx hQsol hQorth hy hyc
  · rw [Prod.snd_sub, sub_zero]; exact ext_inner_right ℝ fun h ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, L2.inner_toLp (Q h) hAη_lp]
      simp_rw [w, congrFun (snd_comp_normalModelOperator_mk x y η)]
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
  have hr2 : r.snd = (WithLp.ofLp w).snd -
      (Vortex.weakGaugeFixedKernel x).starProjection (WithLp.ofLp w).snd := by
    simp [r, WithLp.ofLp_sub]
  simp only [normalModelAdjoint_apply, show Prod.fst ∘ ξ = ϕ from rfl,
    show Prod.snd ∘ ξ = ψ from rfl]
  refine congrArg₂ (· + ·) ?_ ?_
  · simpa [q, r, WithLp.ofLp_sub, ξ] using (hQsol _).integral_inner_eq hϕ hϕc
  · have hψ_lp : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
    have hLψ_lp := (Vortex.continuous_gaugeFixedOperator hx hψ).memLp_of_hasCompactSupport
      (μ := volume) (p := 2) (Vortex.hasCompactSupport_gaugeFixedOperator hψc)
    rw [show q.snd = ContinuousLinearMap.adjoint Q (WithLp.ofLp w).snd by simp [q],
      ← L2.inner_toLp _ hLψ_lp, ContinuousLinearMap.adjoint_inner_left,
      Vortex.apply_toLp_gaugeFixedOperator_eq_sub_starProjection hx hQsol hQorth hψ hψc,
      inner_sub_right, ← (Vortex.weakGaugeFixedKernel x).inner_starProjection_left_eq_right,
      ← inner_sub_left, ← hr2, L2.inner_toLp r.snd hψ_lp]
/-- `𝒬` is a **complementary weak `L²` inverse** of `normalModelOperator x` relative to `Π₊`
(`normalDomainSlowProj x`) and `Π₋` (`normalTargetSlowProj x`). -/
def IsNormalComplementaryInverse (x : ℂ → EuclideanSpace ℝ (Fin 4))
    (𝒬 : NormalL2 volume →L[ℝ] NormalL2 volume) : Prop :=
  normalDomainSlowProj x ∘L 𝒬 = 0 ∧ 𝒬 ∘L normalTargetSlowProj x = 0 ∧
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
/-- Introduction rule for `IsNormalComplementaryInverse x 𝒬`. -/
theorem mk (hdom : normalDomainSlowProj x ∘L 𝒬 = 0) (htgt : 𝒬 ∘L normalTargetSlowProj x = 0)
    (hleft : ∀ (y η : ℂ → EuclideanSpace ℝ (Fin 4)) (hy : ContDiff ℝ 1 y)
        (hyc : HasCompactSupport y) (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η),
      let w : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun z ↦ (y z, η z)
      let hy_lp : MemLp y 2 volume := hy.continuous.memLp_of_hasCompactSupport hyc
      let hη_lp : MemLp η 2 volume := hη.continuous.memLp_of_hasCompactSupport hηc
      ∀ (hLy_lp : MemLp (Prod.fst ∘ normalModelOperator x w) 2 volume)
        (hAη_lp : MemLp (Prod.snd ∘ normalModelOperator x w) 2 volume),
        𝒬 (WithLp.toLp 2 (hLy_lp.toLp (Prod.fst ∘ normalModelOperator x w),
            hAη_lp.toLp (Prod.snd ∘ normalModelOperator x w))) =
          (1 - normalDomainSlowProj x) (WithLp.toLp 2 (hy_lp.toLp y, hη_lp.toLp η)))
    (hright : ∀ (w : NormalL2 volume) (ϕ ψ : ℂ → EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ 2 ϕ → HasCompactSupport ϕ → ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      let ξ : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun z ↦ (ϕ z, ψ z)
      let q := WithLp.ofLp (𝒬 w)
      let r := WithLp.ofLp ((1 - normalTargetSlowProj x) w)
      (∫ z, ⟪q.fst z, (normalModelAdjoint x ξ z).fst⟫) +
          (∫ z, ⟪q.snd z, (normalModelAdjoint x ξ z).snd⟫) =
        (∫ z, ⟪r.fst z, (ξ z).fst⟫) + (∫ z, ⟪r.snd z, (ξ z).snd⟫)) :
    IsNormalComplementaryInverse x 𝒬 := ⟨hdom, htgt, hleft, hright⟩
/-- A complementary weak `L²` inverse annihilates `normalDomainSlowProj x` on the left. -/
theorem normalDomainSlowProj_comp (h : IsNormalComplementaryInverse x 𝒬) :
    normalDomainSlowProj x ∘L 𝒬 = 0 := h.1
/-- A complementary weak `L²` inverse annihilates `normalTargetSlowProj x` on the right. -/
theorem comp_normalTargetSlowProj (h : IsNormalComplementaryInverse x 𝒬) :
    𝒬 ∘L normalTargetSlowProj x = 0 := h.2.1
/-- Left-inverse identity `𝒬 (𝓜_x (y, η)) = (1 - Π₊) (y, η)` on compactly supported `C¹ × C²`. -/
theorem toLp_normalModelOperator (h : IsNormalComplementaryInverse x 𝒬) (hx : Continuous x)
    {y η : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ 1 y) (hyc : HasCompactSupport y)
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    let w : ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun z ↦ (y z, η z)
    let hy_lp : MemLp y 2 volume := hy.continuous.memLp_of_hasCompactSupport hyc
    let hη_lp : MemLp η 2 volume := hη.continuous.memLp_of_hasCompactSupport hηc
    let hLy_lp : MemLp (Prod.fst ∘ normalModelOperator x w) 2 volume :=
      (memLp_prod_iff.1 (memLp_normalModelOperator_mk hx hy hyc (hη.of_le one_le_two) hηc)).1
    let hAη_lp : MemLp (Prod.snd ∘ normalModelOperator x w) 2 volume :=
      (memLp_prod_iff.1 (memLp_normalModelOperator_mk hx hy hyc (hη.of_le one_le_two) hηc)).2
    𝒬 (WithLp.toLp 2 (hLy_lp.toLp (Prod.fst ∘ normalModelOperator x w),
        hAη_lp.toLp (Prod.snd ∘ normalModelOperator x w))) =
      (1 - normalDomainSlowProj x) (WithLp.toLp 2 (hy_lp.toLp y, hη_lp.toLp η)) :=
  h.2.2.1 y η hy hyc hη hηc _ _
/-- Weak right-inverse identity `𝓜_x (𝒬 w) = (1 - Π₋) w` against `normalModelAdjoint x`. -/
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
  .mk (normalDomainSlowProj_comp_normalComplementaryInverse hQorth)
    (normalComplementaryInverse_comp_normalTargetSlowProj hQorth)
    (fun _ _ hy hyc hη hηc _ _ ↦
      normalComplementaryInverse_toLp_normalModelOperator hx hQsol hQorth hy hyc hη hηc)
    (fun w _ _ hϕ hϕc hψ hψc ↦
      integral_inner_normalComplementaryInverse_normalModelAdjoint hx hQsol hQorth w hϕ hϕc
        hψ hψc)
/-- **Existence of the complementary normal weak `L²` inverse at a plane vortex.** Given a
`C¹` plane vortex `x` with `4 (x₂² + x₃²) → 1` along `cocompact ℂ`, there exists `𝒬` satisfying
`IsNormalComplementaryInverse x 𝒬`. -/
theorem exists_normalComplementaryInverse (hx : ContDiff ℝ 1 x)
    (hsol : ∀ z, Vortex.equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ 𝒬 : NormalL2 volume →L[ℝ] NormalL2 volume, IsNormalComplementaryInverse x 𝒬 :=
  let ⟨Q, hQ⟩ := Vortex.exists_continuousLinearMap_mem_orthogonal_weakGaugeFixedKernel hx hsol hlim
  ⟨normalComplementaryInverse Q, isNormalComplementaryInverse_normalComplementaryInverse
    hx.continuous (fun f ↦ (hQ f).1) (fun f ↦ (hQ f).2)⟩
end SlowProjectionsAndInverse
end TauCeti.SeibergWitten
