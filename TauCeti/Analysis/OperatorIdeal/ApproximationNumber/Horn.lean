/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.StrongConvergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.InnerProductSpace.SingularValues.Compression
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Instances.ENNReal

/-!
# Horn's inequality for approximation numbers

For bounded linear maps `T : E → F` and `S : F → G` between inner product spaces over `ℝ` or `ℂ`,
with `E` complete, the approximation numbers of the product `S T` are weakly majorized, in every
power `r ≥ 0`, by the products of the approximation numbers of the two factors:

  `∑_{n < k} aₙ(S T)^r ≤ ∑_{n < k} (aₙ(S) aₙ(T))^r` for every `k`

(`ContinuousLinearMap.sum_rpow_singularValue_comp_le`). This is the inequality behind Hölder's
inequality `‖S T‖_r ≤ ‖S‖_p ‖T‖_q` for the Schatten classes, `1/r = 1/p + 1/q`.

Between finite-dimensional spaces the approximation numbers are the singular values
(`ContinuousLinearMap.singularValue_eq_linearMap_singularValues`), and the inequality is Horn's
product inequality in its additive form `LinearMap.sum_comp_singularValues_comp_le`. When only the
source of `T` is finite-dimensional, `S T` factors through the finite-dimensional ranges of `T` and
of `S` on that range, and cutting `S` and `T` down to these ranges does not increase their
approximation numbers. In general `S T` is the strong limit of its compressions `S T P` to the
spans `P` of finite sets of vectors (`TauCeti.tendsto_starProjection_span_finset_atTop`), and the
approximation numbers are lower semicontinuous under strong limits
(`TauCeti.singularValue_le_liminf_singularValue_of_tendsto`).

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  Theorem 3.3.14.
* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS, 1969, Chapter II, §4.
* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapters 1–2.
-/

public section

noncomputable section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- Horn's inequality between finite-dimensional spaces, where the approximation numbers are the
singular values. -/
private theorem sum_rpow_singularValue_comp_le_of_finiteDimensional [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 G] (S : F →L[𝕜] G) (T : E →L[𝕜] F) {r : ℝ}
    (hr : 0 ≤ r) (k : ℕ) :
    ∑ n ∈ range k, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r ≤
      ∑ n ∈ range k, ((S.singularValue n : ℝ≥0∞) * T.singularValue n) ^ r := by
  -- `t ↦ tʳ` is monotone on `[0, ∞)`, and `t ↦ (exp t)ʳ = exp (r t)` is convex.
  have hφe : ConvexOn ℝ Set.univ ((fun t : ℝ ↦ t ^ r) ∘ Real.exp) := by
    have h := convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ r)
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa [Function.comp_def, ← Real.exp_mul, mul_comm r] using h.2 (Set.mem_univ x)
      (Set.mem_univ y) ha hb hab
  have h := LinearMap.sum_comp_singularValues_comp_le (S : F →ₗ[𝕜] G) (T : E →ₗ[𝕜] F)
    (fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab hr) hφe k
  have h' : ∑ n ∈ range k, (S ∘L T).singularValue n ^ r ≤
      ∑ n ∈ range k, (S.singularValue n * T.singularValue n) ^ r := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hc : ((S ∘L T : E →L[𝕜] G) : E →ₗ[𝕜] G) = (S : F →ₗ[𝕜] G) ∘ₗ (T : E →ₗ[𝕜] F) :=
      toLinearMap_comp S T
    simpa only [singularValue_eq_linearMap_singularValues, hc] using h
  simpa [← ENNReal.coe_rpow_of_nonneg _ hr, ← ENNReal.coe_mul] using
    ENNReal.coe_le_coe.2 h'

/-- Horn's inequality when the source of `T` is finite-dimensional: `S T` factors through the
finite-dimensional ranges of `T` and of `S` on that range. -/
private theorem sum_rpow_singularValue_comp_le_of_finiteDimensional_dom [FiniteDimensional 𝕜 E]
    (S : F →L[𝕜] G) (T : E →L[𝕜] F) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ∑ n ∈ range k, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r ≤
      ∑ n ∈ range k, ((S.singularValue n : ℝ≥0∞) * T.singularValue n) ^ r := by
  set W := LinearMap.range (T : E →ₗ[𝕜] F)
  set V := LinearMap.range ((S ∘L W.subtypeL : W →L[𝕜] G) : W →ₗ[𝕜] G)
  -- The cut-down factors `T' = π_W T` and `S' = π_V S ι_W` satisfy `S T = ι_V S' T'`.
  set T' : E →L[𝕜] W := W.orthogonalProjectionOnto ∘L T
  set S' : W →L[𝕜] V := V.orthogonalProjectionOnto ∘L S ∘L W.subtypeL
  have hT : W.subtypeL ∘L T' = T := by
    ext x
    simp [T', Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨T x, LinearMap.mem_range_self _ x⟩ : W)]
  have hS : V.subtypeL ∘L S' = S ∘L W.subtypeL := by
    ext x
    simp [S', Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨S x, LinearMap.mem_range_self _ x⟩ : V)]
  have hST : S ∘L T = V.subtypeL ∘L (S' ∘L T') := by
    rw [← comp_assoc, hS, comp_assoc, hT]
  have hπW := W.orthogonalProjectionOnto_norm_le
  have hπV := V.orthogonalProjectionOnto_norm_le
  calc ∑ n ∈ range k, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r
      ≤ ∑ n ∈ range k, ((S' ∘L T').singularValue n : ℝ≥0∞) ^ r := by
        gcongr with n
        rw [hST]
        simpa using singularValue_comp_comp_le_of_norm_le_one (Submodule.norm_subtypeL_le V)
          norm_id_le (S' ∘L T') n
    _ ≤ ∑ n ∈ range k, ((S'.singularValue n : ℝ≥0∞) * T'.singularValue n) ^ r :=
        sum_rpow_singularValue_comp_le_of_finiteDimensional S' T' hr k
    _ ≤ ∑ n ∈ range k, ((S.singularValue n : ℝ≥0∞) * T.singularValue n) ^ r := by
        gcongr with n
        · exact singularValue_comp_comp_le_of_norm_le_one hπV (Submodule.norm_subtypeL_le W) S n
        · simpa using singularValue_comp_comp_le_of_norm_le_one hπW norm_id_le T n

/-- **Horn's inequality for approximation numbers**, in additive form. For bounded linear maps
`T : E → F` and `S : F → G` between inner product spaces, with `E` complete, and every `r ≥ 0`,
`∑_{n < k} aₙ(S T)^r ≤ ∑_{n < k} (aₙ(S) aₙ(T))^r` for every `k`. -/
theorem sum_rpow_singularValue_comp_le [CompleteSpace E] (S : F →L[𝕜] G) (T : E →L[𝕜] F)
    {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ∑ n ∈ range k, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r ≤
      ∑ n ∈ range k, ((S.singularValue n : ℝ≥0∞) * T.singularValue n) ^ r := by
  -- `S T` is the strong limit of its compressions to the spans of finite sets of vectors.
  set P : Finset E → Submodule 𝕜 E := fun s ↦ Submodule.span 𝕜 (s : Set E)
  have hP (x : E) : Tendsto (fun s ↦ ((S ∘L T) ∘L (P s).starProjection) x) atTop
      (𝓝 ((S ∘L T) x)) :=
    ((S ∘L T).continuous.tendsto x).comp (TauCeti.tendsto_starProjection_span_finset_atTop x)
  calc ∑ n ∈ range k, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r
      ≤ ∑ n ∈ range k, liminf (fun s ↦
          (((S ∘L T) ∘L (P s).starProjection).singularValue n : ℝ≥0∞) ^ r) atTop := by
        refine sum_le_sum fun n _ ↦ ?_
        rw [← ENNReal.liminf_rpow _ hr]
        exact ENNReal.rpow_le_rpow (TauCeti.singularValue_le_liminf_singularValue_of_tendsto hP n)
          hr
    _ ≤ liminf (fun s ↦ ∑ n ∈ range k,
          (((S ∘L T) ∘L (P s).starProjection).singularValue n : ℝ≥0∞) ^ r) atTop :=
        ENNReal.sum_liminf_le_liminf_sum _ _
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun s ↦ ?_)
  -- The compression is `S (T ι) π` for the inclusion `ι` of `P s` and its adjoint projection `π`.
  have hc : (S ∘L T) ∘L (P s).starProjection =
      (S ∘L (T ∘L (P s).subtypeL)) ∘L (P s).orthogonalProjectionOnto := by
    simp only [Submodule.starProjection, comp_assoc]
  calc ∑ n ∈ range k, (((S ∘L T) ∘L (P s).starProjection).singularValue n : ℝ≥0∞) ^ r
      ≤ ∑ n ∈ range k, ((S ∘L (T ∘L (P s).subtypeL)).singularValue n : ℝ≥0∞) ^ r := by
        gcongr with n
        rw [hc]
        simpa using singularValue_comp_comp_le_of_norm_le_one norm_id_le
          (P s).orthogonalProjectionOnto_norm_le (S ∘L (T ∘L (P s).subtypeL)) n
    _ ≤ ∑ n ∈ range k,
          ((S.singularValue n : ℝ≥0∞) * (T ∘L (P s).subtypeL).singularValue n) ^ r :=
        sum_rpow_singularValue_comp_le_of_finiteDimensional_dom S _ hr k
    _ ≤ ∑ n ∈ range k, ((S.singularValue n : ℝ≥0∞) * T.singularValue n) ^ r := by
        gcongr with n
        simpa using singularValue_comp_comp_le_of_norm_le_one norm_id_le
          (Submodule.norm_subtypeL_le (P s)) T n

end ContinuousLinearMap
