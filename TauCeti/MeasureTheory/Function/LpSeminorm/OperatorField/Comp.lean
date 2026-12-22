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
  -- The first term: `‖A_j‖_∞ ≤ ‖A_j - A‖_∞ + ‖A‖_∞` stays bounded.
  have h₁ : Tendsto (fun j ↦ (eLpNorm (A j - A₀) ∞ ν + eLpNorm A₀ ∞ ν) *
      eLpNorm (B j - B₀) p ν) l (𝓝 0) := by
    have h := ENNReal.Tendsto.mul (hAA.add_const (eLpNorm A₀ ∞ ν)) (Or.inr ENNReal.zero_ne_top)
      hBB (Or.inr (by simpa using hA₀t))
    simpa using h
  -- The second term: `‖(A_j - A) B‖_p ≤ ‖A_j - A‖_∞ ‖B‖_p`.
  have h₂ : Tendsto (fun j ↦ eLpNorm (A j - A₀) ∞ ν * eLpNorm B₀ p ν) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hAA (Or.inr hB₀t)
  have h₃ := ENNReal.Tendsto.const_mul (h₁.add h₂) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  rw [add_zero, mul_zero] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hA] with j hAj
  have hAj' : AEStronglyMeasurable (A j - A₀) ν := hAj.sub hA₀
  rw [hsplit j]
  refine (eLpNorm_add_le' (μ := ν) (f := fun x ↦ (A j x).comp ((B j - B₀) x))
    (g := fun x ↦ ((A j - A₀) x).comp (B₀ x)) p).trans ?_
  have hAjb : eLpNorm (A j) ∞ ν ≤ eLpNorm (A j - A₀) ∞ ν + eLpNorm A₀ ∞ ν := by
    have h := eLpNorm_add_le (f := A j - A₀) (g := A₀) (μ := ν) (p := ∞) le_top
    rwa [sub_add_cancel] at h
  have h₁ := (eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm hAj (B := B j - B₀) (p := p)).trans
    (mul_le_mul_of_nonneg_right hAjb zero_le)
  have h₂ := eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm hAj' (B := B₀) (p := p)
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le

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
    filter_upwards [ae_all_iff.2 fun n ↦ hN (n + N) (Nat.le_add_left _ _), hAA] with x hx hxA
    exact le_of_tendsto' (hxA.comp (hs.comp (tendsto_add_atTop_nat N))).norm hx
  -- `A_j B_j - A B = A_j (B_j - B) + (A_j - A) B`.
  have hsplit (j : ι) : (fun x ↦ (A j x).comp (B j x) - (A₀ x).comp (B₀ x)) =
      (fun x ↦ (A j x).comp ((B j - B₀) x)) + fun x ↦ (A j x).comp (B₀ x) - (A₀ x).comp (B₀ x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.comp_sub]
    abel
  -- The first term is at most `M ‖B_j - B‖_p`.
  have h₁ : ∀ᶠ j in l, eLpNorm (fun x ↦ (A j x).comp ((B j - B₀) x)) p ν ≤
      M * eLpNorm (B j - B₀) p ν := by
    filter_upwards [hA, hAM, hB] with j hAj hAMj hBj
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((ContinuousLinearMap.compL 𝕜 E F G).continuous₂.comp_aestronglyMeasurable₂ hAj
        (hBj.sub hB₀.aestronglyMeasurable)) ?_ p
    filter_upwards [hAMj] with x hx
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
    exact ((A j x).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  -- The second term tends to zero by dominated convergence, with the bound `2 M ‖B‖`.
  have h₂ : Tendsto (fun j ↦ eLpNorm (fun x ↦ (A j x).comp (B₀ x) - (A₀ x).comp (B₀ x)) p ν) l
      (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto hp (f := fun j x ↦ (A j x).comp (B₀ x))
      (C := 2 * M) (hA.mono fun j hAj ↦
        (ContinuousLinearMap.compL 𝕜 E F G).continuous₂.comp_aestronglyMeasurable₂ hAj
          hB₀.aestronglyMeasurable) hB₀ (hAM.mono fun j hAMj ↦ ?_) ?_
    · filter_upwards [hAMj, hA₀M] with x hx hx₀
      simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        NNReal.coe_mul, coe_nnNorm, NNReal.coe_ofNat, ← ContinuousLinearMap.sub_comp]
      refine ((A j x - A₀ x).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (norm_sub_le _ _).trans ((add_le_add hx hx₀).trans_eq (two_mul _).symm)
    · filter_upwards [hAA] with x hx
      exact ((continuous_id.clm_comp continuous_const).tendsto _).comp hx
  have h₃ := ENNReal.Tendsto.const_mul
    ((ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) hBB (Or.inr ENNReal.coe_ne_top)).add h₂)
    (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h₃)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h₁] with j hj
  rw [hsplit j]
  refine (eLpNorm_add_le' (μ := ν) (f := fun x ↦ (A j x).comp ((B j - B₀) x))
    (g := fun x ↦ (A j x).comp (B₀ x) - (A₀ x).comp (B₀ x)) p).trans ?_
  gcongr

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
