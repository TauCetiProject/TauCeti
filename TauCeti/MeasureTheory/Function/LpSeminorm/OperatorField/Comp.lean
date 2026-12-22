/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Compositions of operator fields in `Lᵖ`

Over a nontrivially normed field `𝕜`, for fields of continuous linear maps `A : X → F →L[𝕜] G` and
`B : X → E →L[𝕜] F`, the pointwise composition satisfies the Hölder bound
`‖A ∘ B‖_p ≤ ‖A‖_∞ ‖B‖_p` (`TauCeti.eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm`). Consequently,
if `A_j → A` in `L^∞` with `A ∈ L^∞` and `B_j → B` in `Lᵖ` with `B ∈ Lᵖ`, then
`A_j ∘ B_j → A ∘ B` in `Lᵖ` (`TauCeti.tendsto_eLpNorm_clm_comp_sub_clm_comp`), by
`A_j B_j - A B = A_j (B_j - B) + (A_j - A) B`.
This holds for every exponent `p`, including `p = ∞`. For `p < ∞` the convergence of `A_j` in `L^∞`
can be replaced by convergence almost everywhere with a uniform bound
(`TauCeti.tendsto_eLpNorm_clm_comp_sub_clm_comp_of_ae_tendsto`), by dominated convergence.

A finite sum `x ↦ ∑ j, Ψ j ∘ H j x` of compositions of fields `H j ∈ Lᵖ` with fixed operators
`Ψ j` lies in `Lᵖ` (`TauCeti.memLp_sum_clm_comp`), and so does a single composition
`x ↦ L ∘ V x` (`MeasureTheory.MemLp.const_clm_comp`). Likewise the values `x ↦ V x a` and
`x ↦ V x a a'` of a field `V ∈ Lᵖ` of bilinear maps at fixed vectors lie in `Lᵖ`
(`MeasureTheory.MemLp.apply`, `MeasureTheory.MemLp.apply_apply`), and so
does its trace `x ↦ ∑ᵢ V x (bᵢ) (bᵢ)` along a finite family of vectors
(`MeasureTheory.MemLp.sum_apply_apply`), which is the Laplacian when `V` is a Hessian.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 X ι E F G : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace X] {ν : Measure X}
  {l : Filter ι} {p : ℝ≥0∞} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Hölder bound for compositions of operator fields.** `‖A ∘ B‖_p ≤ ‖A‖_∞ ‖B‖_p`. -/
theorem eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm {A : X → F →L[𝕜] G} {B : X → E →L[𝕜] F}
    (hA : AEStronglyMeasurable A ν) :
    eLpNorm (fun x ↦ (A x).comp (B x)) p ν ≤ eLpNorm A ∞ ν * eLpNorm B p ν := by
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_top_mul_eLpNorm p (fun (a : F →L[𝕜] G) (b : E →L[𝕜] F) ↦ a.comp b) 1
      (ContinuousLinearMap.compL 𝕜 E F G).continuous₂ hA
      (Eventually.of_forall fun x ↦ by simpa using (A x).opNNNorm_comp_le (B x))

/-- If `f j → 0` and `g j → 0` in `Lᵖ`, then `f j + g j → 0` in `Lᵖ`. -/
private theorem tendsto_eLpNorm_add_of_tendsto {H : Type*} [NormedAddCommGroup H]
    {f g : ι → X → H} (hf : Tendsto (fun j ↦ eLpNorm (f j) p ν) l (𝓝 0))
    (hg : Tendsto (fun j ↦ eLpNorm (g j) p ν) l (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (f j + g j) p ν) l (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (hf.add hg) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  rw [add_zero, mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun _ ↦ eLpNorm_add_le' p

/-- **Products of operator fields converge in `Lᵖ`.** If `A_j → A` in `L^∞` with `A ∈ L^∞`, and
`B_j → B` in `Lᵖ` with `B ∈ Lᵖ`, then `A_j ∘ B_j → A ∘ B` in `Lᵖ`. -/
theorem tendsto_eLpNorm_clm_comp_sub_clm_comp {A : ι → X → F →L[𝕜] G} {A₀ : X → F →L[𝕜] G}
    {B : ι → X → E →L[𝕜] F} {B₀ : X → E →L[𝕜] F}
    (hA : ∀ᶠ j in l, AEStronglyMeasurable (A j) ν) (hA₀ : AEStronglyMeasurable A₀ ν)
    (hAA : Tendsto (fun j ↦ eLpNorm (A j - A₀) ∞ ν) l (𝓝 0)) (hA₀t : eLpNorm A₀ ∞ ν ≠ ∞)
    (hBB : Tendsto (fun j ↦ eLpNorm (B j - B₀) p ν) l (𝓝 0)) (hB₀t : eLpNorm B₀ p ν ≠ ∞) :
    Tendsto (fun j ↦ eLpNorm (fun x ↦ (A j x).comp (B j x) - (A₀ x).comp (B₀ x)) p ν) l
      (𝓝 0) := by
  -- `A_j B_j - A B = A_j (B_j - B) + (A_j - A) B`.
  have hsplit (j : ι) : (fun x ↦ (A j x).comp (B j x) - (A₀ x).comp (B₀ x)) =
      (fun x ↦ (A j x).comp ((B j - B₀) x)) + fun x ↦ ((A j - A₀) x).comp (B₀ x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp]
    abel
  simp only [hsplit]
  refine tendsto_eLpNorm_add_of_tendsto ?_ ?_
  · -- The first term: `‖A_j‖_∞ ≤ ‖A_j - A‖_∞ + ‖A‖_∞` stays bounded.
    have h := ENNReal.Tendsto.mul (hAA.add_const (eLpNorm A₀ ∞ ν)) (Or.inr ENNReal.zero_ne_top)
      hBB (Or.inr (by simpa using hA₀t))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hA] with j hAj
    refine (eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm hAj).trans ?_
    gcongr
    simpa using eLpNorm_add_le (f := A j - A₀) (g := A₀) (μ := ν) (p := ∞) le_top
  · -- The second term: `‖(A_j - A) B‖_p ≤ ‖A_j - A‖_∞ ‖B‖_p`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hAA (Or.inr hB₀t))
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hA] with j hAj
    exact eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm (hAj.sub hA₀)

/-- **Products of operator fields converge in `Lᵖ` under a uniform bound.** For `p < ∞`, if
`A_j → A` almost everywhere with `‖A_j‖ ≤ M` almost everywhere, and `B_j → B` in `Lᵖ` with
`B ∈ Lᵖ`, then `A_j ∘ B_j → A ∘ B` in `Lᵖ`. -/
theorem tendsto_eLpNorm_clm_comp_sub_clm_comp_of_ae_tendsto [l.IsCountablyGenerated]
    {A : ι → X → F →L[𝕜] G} {A₀ : X → F →L[𝕜] G} {B : ι → X → E →L[𝕜] F} {B₀ : X → E →L[𝕜] F}
    {M : ℝ≥0} (hp : p ≠ ∞) (hA : ∀ᶠ j in l, AEStronglyMeasurable (A j) ν)
    (hAM : ∀ᶠ j in l, ∀ᵐ x ∂ν, ‖A j x‖ ≤ M) (hAA : ∀ᵐ x ∂ν, Tendsto (fun j ↦ A j x) l (𝓝 (A₀ x)))
    (hB : ∀ᶠ j in l, AEStronglyMeasurable (B j) ν)
    (hBB : Tendsto (fun j ↦ eLpNorm (B j - B₀) p ν) l (𝓝 0)) (hB₀ : MemLp B₀ p ν) :
    Tendsto (fun j ↦ eLpNorm (fun x ↦ (A j x).comp (B j x) - (A₀ x).comp (B₀ x)) p ν) l
      (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- The limit `A` is also bounded by `M`, along a sequence `s n → l`.
  have hA₀M : ∀ᵐ x ∂ν, ‖A₀ x‖ ≤ M := by
    obtain ⟨s, hs⟩ := l.exists_seq_tendsto
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually hAM)
    exact ae_norm_le_of_ae_tendsto (M := fun n ↦ A (s (n + N)))
      (fun n ↦ hN (n + N) (Nat.le_add_left _ _))
      (hAA.mono fun x hx ↦ hx.comp (hs.comp (tendsto_add_atTop_nat N)))
  -- `A_j B_j - A B = A_j (B_j - B) + (A_j B - A B)`.
  have hsplit (j : ι) : (fun x ↦ (A j x).comp (B j x) - (A₀ x).comp (B₀ x)) =
      (fun x ↦ (A j x).comp ((B j - B₀) x)) + fun x ↦ (A j x).comp (B₀ x) - (A₀ x).comp (B₀ x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.comp_sub]
    abel
  simp only [hsplit]
  refine tendsto_eLpNorm_add_of_tendsto ?_ ?_
  · -- The first term is at most `M ‖B_j - B‖_p`.
    have h := ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) hBB (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hA, hAM, hB] with j hAj hAMj hBj
    rw [← ENNReal.ofReal_coe_nnreal]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((ContinuousLinearMap.compL 𝕜 E F G).continuous₂.comp_aestronglyMeasurable₂ hAj
        (hBj.sub hB₀.aestronglyMeasurable)) ?_ p
    filter_upwards [hAMj] with x hx
    exact ((A j x).opNorm_comp_le _).trans (by gcongr)
  · -- The second term tends to zero by dominated convergence, with the bound `2 M ‖B‖`.
    refine tendsto_eLpNorm_sub_of_ae_tendsto hp (f := fun j x ↦ (A j x).comp (B₀ x))
      (C := 1) (hA.mono fun j hAj ↦
        (ContinuousLinearMap.compL 𝕜 E F G).continuous₂.comp_aestronglyMeasurable₂ hAj
          hB₀.aestronglyMeasurable) (hB₀.norm.const_mul (2 * M)) (hAM.mono fun j hAMj ↦ ?_) ?_
    · filter_upwards [hAMj, hA₀M] with x hx hx₀
      have h : ‖(A j x).comp (B₀ x) - (A₀ x).comp (B₀ x)‖ ≤ 2 * M * ‖B₀ x‖ := by
        rw [← ContinuousLinearMap.sub_comp]
        exact ((A j x - A₀ x).opNorm_comp_le _).trans
          (by gcongr; exact (norm_sub_le _ _).trans (by linarith))
      simpa using eNorm_le_iff_norm_le.2 (h.trans (Real.le_norm_self _))
    · filter_upwards [hAA] with x hx
      exact ((continuous_id.clm_comp continuous_const).tendsto _).comp hx

/-- The composition `x ↦ L ∘ V x` of a field `V ∈ Lᵖ` of operators with a fixed operator `L` lies
in `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.const_clm_comp {V : X → E →L[𝕜] F} (hV : MemLp V p ν)
    (L : F →L[𝕜] G) : MemLp (fun x ↦ L.comp (V x)) p ν :=
  -- `ContinuousLinearMap.comp_memLp'` with `ContinuousLinearMap.compL` does not apply when `E` or
  -- `F` is itself an operator space: the two topologies on the doubly nested operator space do not
  -- unify because `nhds` is not exposed, so the bound is proved by hand.
  hV.of_le_mul (c := ‖L‖) ((continuous_id.const_clm_comp L).comp_aestronglyMeasurable
    hV.aestronglyMeasurable) (ae_of_all _ fun x ↦ L.opNorm_comp_le (V x))

/-- A finite sum `x ↦ ∑ j, Ψ j ∘ H j x` of compositions of fields `H j ∈ Lᵖ` with fixed operators
`Ψ j` lies in `Lᵖ`. -/
theorem memLp_sum_clm_comp {κ : Type*} [Fintype κ] {Ψ : κ → F →L[𝕜] G} {H : κ → X → E →L[𝕜] F}
    (hH : ∀ j, MemLp (H j) p ν) : MemLp (fun x ↦ ∑ j, (Ψ j).comp (H j x)) p ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑ j, (Ψ j).comp (H j x)) ν :=
    Finset.aestronglyMeasurable_fun_sum (f := fun j x ↦ (Ψ j).comp (H j x)) _ fun j _ ↦
      (continuous_const.clm_comp continuous_id).comp_aestronglyMeasurable
        (hH j).aestronglyMeasurable
  -- `memLp_finsetSum` times out on doubly nested operator spaces such as `E →L[𝕜] E →L[𝕜] F`,
  -- so the norm is dominated by the real sum `∑ j, ‖Ψ j‖ ‖H j x‖` instead.
  refine MemLp.of_le (f := fun x ↦ ∑ j, (Ψ j).comp (H j x))
    (g := fun x ↦ ∑ j, ‖Ψ j‖ * ‖H j x‖) (memLp_finsetSum _ fun j _ ↦ (hH j).norm.const_mul _)
    hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
    (Ψ j).opNorm_comp_le (H j x)).trans (le_abs_self _))

/-- The values `x ↦ V x a` of a field `V ∈ Lᵖ` of bilinear maps at a fixed vector `a` lie in
`Lᵖ`. When `V` is the Hessian of a field `u`, these are the derivatives of `∇u` along `a`. -/
theorem _root_.MeasureTheory.MemLp.apply {V : X → E →L[𝕜] F →L[𝕜] G} (hV : MemLp V p ν) (a : E) :
    MemLp (fun x ↦ V x a) p ν :=
  hV.of_le_mul (g := V) (f := fun x ↦ V x a) (c := ‖a‖)
    ((ContinuousLinearMap.apply 𝕜 (F →L[𝕜] G) a).continuous.comp_aestronglyMeasurable
      hV.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ((V x).le_opNorm a).trans_eq (mul_comm _ _))

/-- The values `x ↦ V x a a'` of a field `V ∈ Lᵖ` of bilinear maps at fixed vectors `a, a'` lie
in `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.apply_apply {V : X → E →L[𝕜] F →L[𝕜] G} (hV : MemLp V p ν)
    (a : E) (a' : F) : MemLp (fun x ↦ V x a a') p ν :=
  -- `ContinuousLinearMap.comp_memLp'` does not apply on the doubly nested operator space: its two
  -- topologies do not unify because `nhds` is not exposed, so the bound is proved by hand.
  hV.of_le_mul (g := V) (f := fun x ↦ V x a a') (c := ‖a‖ * ‖a'‖)
    (((ContinuousLinearMap.apply 𝕜 G a').continuous.comp
      (ContinuousLinearMap.apply 𝕜 (F →L[𝕜] G) a).continuous).comp_aestronglyMeasurable
        hV.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ((V x).le_opNorm₂ a a').trans_eq (by ring))

/-- The trace `x ↦ ∑ᵢ V x (bᵢ) (bᵢ)` of a field `V ∈ Lᵖ` of bilinear maps along a finite family of
vectors `(bᵢ)` lies in `Lᵖ`. When `V` is the weak Hessian of a field `u` and `(bᵢ)` is an
orthonormal basis, this is the Laplacian `Δu`. -/
theorem _root_.MeasureTheory.MemLp.sum_apply_apply {κ : Type*} [Fintype κ]
    {V : X → E →L[𝕜] E →L[𝕜] G} (hV : MemLp V p ν) (b : κ → E) :
    MemLp (fun x ↦ ∑ i, V x (b i) (b i)) p ν :=
  memLp_finsetSum _ fun i _ ↦ hV.apply_apply (b i) (b i)

end TauCeti
