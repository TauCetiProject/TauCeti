/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.MeasureTheory.Function.Lp.ProdLp
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Weak compactness in `Lᵖ(ν; W^{1,q}_σ)`

Let `E` be a finite-dimensional real inner product space with a measure `μ`, and let
`1 < p, q < ∞`. The solenoidal Sobolev space `W^{1,q}_σ(E)` is reflexive, and so is the Bochner
space `Lᵖ(ν; W^{1,q}_σ(E))` over any measure `ν`. Consequently a sequence bounded in
`Lᵖ(ν; W^{1,q}_σ(E))` has a subsequence converging weakly there. For `p = q = 2` and `ν` Lebesgue
measure on a time interval this is weak compactness of bounded sets of `L²(a, b; H¹_σ(E))`, the
space of the dissipation bound of the Navier–Stokes energy inequality: approximate solutions with
a uniform energy bound converge weakly in `L²(a, b; H¹_σ(E))` along a subsequence.

The norm of `W^{1,q}_σ(E)` measures the derivative with pointwise operator norms, so it is not
uniformly convex and the Milman–Pettis theorem does not apply to it directly. Instead the map
`u ↦ (u, C ∘ ∇u)`, where `C` identifies `E →L[ℝ] E` with a Euclidean space, embeds
`W^{1,q}_σ(E)` into `L^q(μ; E × ℝⁿ)` with the Euclidean norm on `E × ℝⁿ`. This target is uniformly
convex, and the embedding is antilipschitz, so reflexivity transfers to `W^{1,q}_σ(E)`
(`ContinuousLinearMap.surjective_inclusionInDoubleDual_of_antilipschitz`) and, by composing with
the embedding pointwise in time, to `Lᵖ(ν; W^{1,q}_σ(E))`
(`MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_antilipschitz`).

Three general facts about weak limits in `Lᵖ` complete the picture for approximate solutions.
Weak limits in `L²(a, b; H¹_σ(E))` agree with the strong local limits given by the Aubin–Lions
theorem (`ContinuousLinearMap.tendsto_eLpNorm_comp_sub_of_tendsto_toWeakSpace`). Essential bounds,
such as the energy bound in `L^∞(a, b; L²)`, pass to weak limits
(`MeasureTheory.Lp.ae_mem_of_tendsto_toWeakSpace`). The dissipation integral
`∫ₛ ∫ ‖∇u‖²_HS = ∫ₛ gradientForm μ u u`, with pointwise Hilbert–Schmidt norms
(`TauCeti.gradientForm_apply_self`), is weakly lower semicontinuous
(`TauCeti.exists_setIntegral_lower_comparison`).

## Main declarations

* `TauCeti.SolenoidalW1p.surjective_inclusionInDoubleDual`: `W^{1,q}_σ(E)` is reflexive.
* `TauCeti.SolenoidalW1p.surjective_inclusionInDoubleDual_Lp`: `Lᵖ(ν; W^{1,q}_σ(E))` is reflexive.
* `TauCeti.SolenoidalW1p.tendsto_subseq_toWeakSpace_of_eLpNorm_le`: a sequence bounded in
  `Lᵖ(ν; W^{1,q}_σ(E))` has a weakly convergent subsequence.
* `TauCeti.SolenoidalW1p.norm_weakFDerivL_le_of_tendsto`: bounds on the gradient pass to limits in
  `L²(E; E)` of fields in `H¹_σ(E)`.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter III, §3 (the weak limits in the proof of Theorem 3.1).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2011, Proposition 9.1 (reflexivity of `W^{1,p}` through an isometric embedding into a product of
  `Lᵖ` spaces).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module NormedSpace Filter Topology
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {q : ℝ≥0∞} [Fact (1 ≤ q)] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ]

namespace SolenoidalW1p

variable (E) in
/-- The Euclidean space `E × ℝⁿ`, `n = dim (E →L[ℝ] E)`, into which the pair of a field and its
derivative is mapped. -/
private abbrev Pair : Type _ :=
  WithLp 2 (E × EuclideanSpace ℝ (Fin (finrank ℝ (E →L[ℝ] E))))

variable (E) in
/-- A linear identification of the derivatives `E →L[ℝ] E` with a Euclidean space. -/
private abbrev euclideanEquiv :
    (E →L[ℝ] E) ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (E →L[ℝ] E))) :=
  toEuclidean

variable (E) in
/-- `euclideanEquiv` as a continuous linear map. -/
private abbrev euclideanL :
    (E →L[ℝ] E) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (E →L[ℝ] E))) :=
  (euclideanEquiv E).toContinuousLinearMap

variable (E q μ) in
/-- The embedding `u ↦ (u, C ∘ ∇u)` of `W^{1,q}_σ(E)` into `L^q(μ; E × ℝⁿ)`. -/
private def pairL : SolenoidalW1p E q μ →L[ℝ] Lp (Pair E) q μ :=
  (Lp.withLpProdEquiv ℝ 2 μ).symm.toContinuousLinearMap.comp
    (((solenoidalLp E q μ).toSubmodule.subtypeL.comp (toLpL E q μ)).prod
      (((euclideanL E).compLpL q μ).comp (weakFDerivL E q μ)))

/-- The components of `pairL u` are the field `u` and its transformed derivative. -/
private theorem withLpProdEquiv_pairL (u : SolenoidalW1p E q μ) :
    Lp.withLpProdEquiv ℝ 2 μ (pairL E q μ u) =
      ((toLpL E q μ u : Lp E q μ),
        (euclideanL E).compLpL q μ (weakFDerivL E q μ u)) := by
  simp only [pairL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply,
    Submodule.subtypeL_apply]

/-- The embedding `pairL` is antilipschitz: the norm of `u` is controlled by the norms of the field
and of the transformed derivative. -/
private theorem exists_antilipschitzWith_pairL : ∃ K, AntilipschitzWith K (pairL E q μ) := by
  set e := (Lp.withLpProdEquiv ℝ 2 μ (E := E) (F := EuclideanSpace ℝ (Fin (finrank ℝ (E →L[ℝ] E))))
    (p := q)).toContinuousLinearMap
  set C := euclideanL E
  set C' := (euclideanEquiv E).symm.toContinuousLinearMap
  refine ⟨(1 + ‖C'‖₊) * ‖e‖₊, (pairL E q μ).antilipschitz_of_bound fun u ↦ ?_⟩
  have he : ‖e (pairL E q μ u)‖ ≤ ‖e‖ * ‖pairL E q μ u‖ := e.le_opNorm _
  have hpair : e (pairL E q μ u) =
      ((toLpL E q μ u : Lp E q μ), C.compLpL q μ (weakFDerivL E q μ u)) :=
    withLpProdEquiv_pairL u
  have hfst : ‖(toLpL E q μ u : Lp E q μ)‖ ≤ ‖e (pairL E q μ u)‖ := by
    rw [hpair]
    exact norm_fst_le ((toLpL E q μ u : Lp E q μ), C.compLpL q μ (weakFDerivL E q μ u))
  have hsnd : ‖C.compLpL q μ (weakFDerivL E q μ u)‖ ≤ ‖e (pairL E q μ u)‖ := by
    rw [hpair]
    exact norm_snd_le ((toLpL E q μ u : Lp E q μ), C.compLpL q μ (weakFDerivL E q μ u))
  -- The derivative is recovered from its image under `C` by applying `C⁻¹` pointwise.
  have hD : ‖weakFDerivL E q μ u‖ ≤ ‖C'‖ * ‖C.compLpL q μ (weakFDerivL E q μ u)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [C.coeFn_compLpL (weakFDerivL E q μ u)] with x hx
    rw [hx]
    calc ‖weakFDerivL E q μ u x‖ = ‖C' (C (weakFDerivL E q μ u x))‖ := by simp [C, C']
      _ ≤ ‖C'‖ * ‖C (weakFDerivL E q μ u x)‖ := C'.le_opNorm _
  have hu : ‖u‖ ≤ ‖(toLpL E q μ u : Lp E q μ)‖ + ‖weakFDerivL E q μ u‖ := by
    rw [Submodule.norm_coe]
    exact norm_le_norm_toLpL_add_norm_weakFDerivL u
  calc ‖u‖ ≤ ‖e (pairL E q μ u)‖ + ‖C'‖ * ‖e (pairL E q μ u)‖ :=
        hu.trans (add_le_add hfst (hD.trans (mul_le_mul_of_nonneg_left hsnd (norm_nonneg C'))))
    _ = (1 + ‖C'‖) * ‖e (pairL E q μ u)‖ := by ring
    _ ≤ (1 + ‖C'‖) * (‖e‖ * ‖pairL E q μ u‖) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = ↑((1 + ‖C'‖₊) * ‖e‖₊) * ‖pairL E q μ u‖ := by push_cast; ring

variable (E q μ) in
/-- **`W^{1,q}_σ(E)` is reflexive** for `1 < q < ∞`. -/
theorem surjective_inclusionInDoubleDual (hq : 1 < q) (hq_top : q ≠ ∞) :
    Function.Surjective (inclusionInDoubleDual ℝ (SolenoidalW1p E q μ)) := by
  obtain ⟨K, hK⟩ := exists_antilipschitzWith_pairL (E := E) (q := q) (μ := μ)
  exact (pairL E q μ).surjective_inclusionInDoubleDual_of_antilipschitz hK
    (Lp.surjective_inclusionInDoubleDual hq hq_top)

variable (E q μ) in
/-- **`Lᵖ(ν; W^{1,q}_σ(E))` is reflexive** for `1 < p, q < ∞` and every measure `ν`. -/
theorem surjective_inclusionInDoubleDual_Lp {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) :
    Function.Surjective (inclusionInDoubleDual ℝ (Lp (SolenoidalW1p E q μ) p ν)) := by
  obtain ⟨K, hK⟩ := exists_antilipschitzWith_pairL (E := E) (q := q) (μ := μ)
  have := Lp.uniformConvexSpace (E := Pair E) (μ := μ) hq hq_top
  exact Lp.surjective_inclusionInDoubleDual_of_antilipschitz hp hp_top (pairL E q μ) hK

/-- **Weak compactness in `Lᵖ(ν; W^{1,q}_σ(E))`.** For `1 < p, q < ∞`, a sequence of functions
`u n : α → W^{1,q}_σ(E)` bounded in `Lᵖ(ν; W^{1,q}_σ(E))` has a subsequence converging weakly in
`Lᵖ(ν; W^{1,q}_σ(E))` to some `v` in that space. -/
theorem tendsto_subseq_toWeakSpace_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {u : ℕ → α → SolenoidalW1p E q μ} (hu : ∀ n, MemLp (u n) p ν) {M : ℝ≥0}
    (hM : ∀ n, eLpNorm (u n) p ν ≤ M) :
    ∃ v : α → SolenoidalW1p E q μ, ∃ hv : MemLp v p ν, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp (SolenoidalW1p E q μ) p ν) ((hu (φ n)).toLp (u (φ n))))
        atTop (𝓝 (toWeakSpace ℝ (Lp (SolenoidalW1p E q μ) p ν) (hv.toLp v))) := by
  have hb : Bornology.IsBounded (Set.range fun n ↦ (hu n).toLp (u n)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_coe_of_le_coe (hM n)
  obtain ⟨g, φ, hφ, hlim⟩ := tendsto_subseq_toWeakSpace_of_isBounded
    (surjective_inclusionInDoubleDual_Lp E q μ ν hp hp_top hq hq_top) hb
  exact ⟨g, Lp.memLp g, φ, hφ, by rwa [Lp.toLp_coeFn]⟩

/-- **The gradient bound passes to strong limits.** Let `wₙ → W` in `L²(E; E)`, with `wₙ` and `W`
in `H¹_σ(E)`. If `‖∇wₙ‖₂ ≤ C` for infinitely many `n`, then `‖∇W‖₂ ≤ C`: these `wₙ` are bounded in
`H¹_σ`, a weak limit point of them is `W`, and the norm of the gradient is weakly lower
semicontinuous. -/
theorem norm_weakFDerivL_le_of_tendsto [BorelSpace E] {W : SolenoidalW1p E 2 μ}
    {w : ℕ → SolenoidalW1p E 2 μ}
    (hw : Tendsto (fun n ↦ (toLpL E 2 μ (w n) : Lp E 2 μ)) atTop (𝓝 (toLpL E 2 μ W : Lp E 2 μ)))
    {C : ℝ} (hC : ∃ᶠ n in atTop, ‖weakFDerivL E 2 μ (w n)‖ ≤ C) :
    ‖weakFDerivL E 2 μ W‖ ≤ C := by
  obtain ⟨ψ, hψ, hψC⟩ := extraction_of_frequently_atTop hC
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
    (Metric.isBounded_range_of_tendsto _ (hw.comp hψ.tendsto_atTop))
  -- These fields are bounded in `H¹_σ`.
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ w (ψ n)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨B + C, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq (w (ψ n))
    have h₁ : ‖toLpL E 2 μ (w (ψ n))‖ ≤ B := by
      rw [← Submodule.norm_coe]
      exact hB _ ⟨n, rfl⟩
    have h₂ := hψC n
    have h₃ := norm_nonneg (toLpL E 2 μ (w (ψ n)))
    have h₄ := norm_nonneg (weakFDerivL E 2 μ (w (ψ n)))
    nlinarith [norm_nonneg (w (ψ n))]
  obtain ⟨z, χ, hχ, hz⟩ := tendsto_subseq_toWeakSpace_of_isBounded
    (surjective_inclusionInDoubleDual E 2 μ ENNReal.one_lt_two ENNReal.ofNat_ne_top) hbdd
  -- The weak limit point is `W`: the two have the same values under every functional on `L²`.
  have hzW : z = W := by
    refine toLpL_injective (Subtype.ext ((SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
      fun g ↦ ?_))
    have h₁ := tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hz
      (g.comp ((Submodule.subtypeL _).comp (toLpL E 2 μ)))
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at h₁
    exact tendsto_nhds_unique h₁
      ((g.continuous.tendsto _).comp (hw.comp (hψ.comp hχ).tendsto_atTop))
  have hclosed := (ContinuousLinearMap.lowerSemicontinuous_comp_norm_comp_toWeakSpace_symm
    (𝕜 := ℝ) (weakFDerivL E 2 μ) monotoneOn_id
      continuous_id.lowerSemicontinuous).isClosed_preimage C
  simpa [hzW] using hclosed.mem_of_tendsto hz (.of_forall fun n ↦ by simpa using hψC (χ n))

end SolenoidalW1p

end TauCeti
