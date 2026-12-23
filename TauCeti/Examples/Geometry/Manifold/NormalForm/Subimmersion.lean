/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.Normed.Lp.Diagonal.HarmonicDiagonal
public import TauCeti.Geometry.Manifold.NormalForm.Subimmersion
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Examples.Analysis.Normed.Operator.GeneralizedInverse.Characterization
import TauCeti.Geometry.Manifold.NormalForm.Theorem
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Checks of subimmersions and of the constant rank theorem

* **Powers.** For `k ≥ 2`, for instance for the square and the cube, `x ↦ x ^ k` on `ℝ` is not a
  `C^n` subimmersion at `0`, `1 ≤ n`: its derivative has rank `0` at `0` and rank `1` at every other
  point. It nevertheless has normal-form charts at `0`. So finite rank alone, without local
  constancy, is not enough in the constant rank theorem.
* **A map of rank one.** `(x, y) ↦ (x, 0)` on `ℝ²` is a subimmersion of rank `1` at every point,
  and neither an immersion nor a submersion.
* **Constant maps** have rank `0`.
* **A generalized inverse is needed.** The diagonal map `j = diag(1/(n + 1))` of `ℓ²(ℕ, 𝕜)`
  (`TauCeti.Examples.HarmonicDiagonal.j`) is linear, but it is not a `C^n` subimmersion at any
  point, `1 ≤ n`, and has no `C^n` normal-form charts.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, §3.
-/

public section

open Filter Manifold Set
open scoped Manifold Topology

namespace TauCeti.Examples.Subimmersion

variable {n : WithTop ℕ∞}

/-! ### Powers -/

/-- For `k ≥ 2`, `x ↦ x ^ k` is not a subimmersion at `0`: the rank of its derivative jumps
there. -/
theorem not_isSubimmersionAt_pow {k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ¬ IsSubimmersionAt 𝓘(ℝ) 𝓘(ℝ) n (fun x : ℝ ↦ x ^ k) 0 := fun h ↦ by
  have hrank (y : ℝ) : Module.rank ℝ (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ k) y).range =
      Module.rank ℝ (ContinuousLinearMap.toSpanSingleton ℝ (k * y ^ (k - 1))).range :=
    congrArg (fun T : ℝ →L[ℝ] ℝ ↦ Module.rank ℝ T.range)
      (hasDerivAt_pow k y).hasFDerivAt.hasMFDerivAt.mfderiv
  have hev := (h.eventually_rank_eq hn).mono fun y hy ↦
    (hrank y).symm.trans (hy.trans (hrank 0))
  rw [zero_pow (by omega), mul_zero, ContinuousLinearMap.toSpanSingleton_zero,
    ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, rank_bot] at hev
  -- So the derivative also vanishes at some `y ≠ 0`, where it is `k y ^ (k - 1) ≠ 0`.
  obtain ⟨y, hy, hy0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have hy1 : ContinuousLinearMap.toSpanSingleton ℝ (k * y ^ (k - 1)) 1 = 0 :=
    (Submodule.mem_bot ℝ).1 (Submodule.rank_eq_zero.1 hy ▸ LinearMap.mem_range_self _ 1)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, mul_eq_zero, hk0,
    false_or] at hy1
  exact hy0 (eq_zero_of_pow_eq_zero hy1)

/-- `x ↦ x ^ k` has normal-form charts at `0`, although for `k ≥ 2` it is not a subimmersion there
(`not_isSubimmersionAt_pow`). -/
theorem hasNormalFormAt_pow (k : ℕ) (hn : 1 ≤ n) :
    HasNormalFormAt 𝓘(ℝ) 𝓘(ℝ) n (fun x : ℝ ↦ x ^ k) 0 :=
  (contDiff_id.pow k).contMDiff.contMDiffOn.hasNormalFormAt_of_finiteDimensional_source
    isOpen_univ (mem_univ 0) hn

/-! ### A map of rank one on the plane -/

/-- The linear map `(x, y) ↦ (x, 0)` of `ℝ²`. -/
noncomputable def firstAxis : ℝ × ℝ →L[ℝ] ℝ × ℝ := .inl ℝ ℝ ℝ ∘L .fst ℝ ℝ ℝ

@[simp]
theorem firstAxis_apply (p : ℝ × ℝ) : firstAxis p = (p.1, 0) := by
  simp [firstAxis]

/-- `(x, y) ↦ (x, 0)` is a subimmersion at every point. -/
theorem isSubimmersionAt_firstAxis (p : ℝ × ℝ) :
    IsSubimmersionAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n firstAxis p :=
  (ContinuousLinearMap.IsIdempotentElem.hasGeneralizedInverse <| ContinuousLinearMap.ext fun q ↦ by
    simp).isSubimmersionAt p

/-- The derivative of `(x, y) ↦ (x, 0)` has rank `1` at every point. -/
theorem rank_range_mfderiv_firstAxis (p : ℝ × ℝ) :
    Module.rank ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) firstAxis p).range = 1 := by
  have hrank : Module.rank ℝ firstAxis.range = 1 := by
    rw [firstAxis, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 Prod.fst_surjective)]
    exact (rank_range_of_injective _ LinearMap.inl_injective).trans (Module.rank_self ℝ)
  rw [ContinuousLinearMap.mfderiv_eq]
  exact hrank

/-- Points of `ℝ²` other than `p`, on the vertical line through `p`, lie in every neighbourhood
of `p`. -/
private theorem exists_ne_mk_mem {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ t ≠ p.2, (p.1, t) ∈ U := by
  have hev : ∀ᶠ t in 𝓝 p.2, (p.1, t) ∈ U :=
    (Continuous.prodMk_right p.1).continuousAt.preimage_mem_nhds hU
  obtain ⟨t, ht, ht'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := p.2) (s := {p.2}ᶜ))).exists
  exact ⟨t, ht', ht⟩

/-- `(x, y) ↦ (x, 0)` is not an immersion at any point: it is not injective near any point. -/
theorem not_isImmersionAt_firstAxis (p : ℝ × ℝ) :
    ¬ IsImmersionAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n firstAxis p := fun h ↦ by
  obtain ⟨t, ht, htU⟩ := exists_ne_mk_mem (h.domChart.open_source.mem_nhds h.mem_domChart_source)
  let φ := h.domChart.extend 𝓘(ℝ, ℝ × ℝ)
  -- In the charts, `f` reads as `u ↦ L (u, 0)` with `L` injective.
  have hread (q : ℝ × ℝ) (hq : q ∈ φ.source) :
      h.codChart.extend 𝓘(ℝ, ℝ × ℝ) (firstAxis q) = h.equiv (φ q, 0) := by
    simpa only [Function.comp_apply, φ, PartialEquiv.left_inv _ hq] using
      h.writtenInCharts (φ.map_source hq)
  have hp : p ∈ φ.source := by
    rw [h.domChart.extend_source]
    exact h.mem_domChart_source
  have hq : (p.1, t) ∈ φ.source := by rwa [h.domChart.extend_source]
  have heq : h.equiv (φ (p.1, t), 0) = h.equiv (φ p, 0) := by
    rw [← hread _ hq, ← hread _ hp, firstAxis_apply, firstAxis_apply]
  exact ht (congrArg Prod.snd (φ.injOn hq hp (congrArg Prod.fst (h.equiv.injective heq))))

/-- `(x, y) ↦ (x, 0)` is not a submersion at any point: it is not open near any point. -/
theorem not_isSubmersionAt_firstAxis (p : ℝ × ℝ) :
    ¬ IsSubmersionAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n firstAxis p := fun h ↦ by
  obtain ⟨U, hU, hpU, hopen⟩ := h.exists_isOpen_forall_isOpen_image
  obtain ⟨t, ht, q, -, hq⟩ :=
    exists_ne_mk_mem ((hopen U subset_rfl hU).mem_nhds (mem_image_of_mem _ hpU))
  rw [firstAxis_apply] at ht hq
  exact ht (congrArg Prod.snd hq).symm

/-! ### Constant maps -/

/-- The derivative of a constant map, a subimmersion by `TauCeti.isSubimmersionAt_const`, has rank
`0`. -/
example (x y : ℝ) : IsSubimmersionAt 𝓘(ℝ) 𝓘(ℝ) n (fun _ : ℝ ↦ y) x ∧
    Module.rank ℝ (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ y) x).range = 0 := by
  refine ⟨isSubimmersionAt_const _ _ n x y, ?_⟩
  rw [mfderiv_const, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, rank_bot]

end TauCeti.Examples.Subimmersion

namespace TauCeti.Examples.HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜] {n : WithTop ℕ∞}

/-- `j` is linear, but it is not a subimmersion at any point, since it has no generalized
inverse. -/
theorem not_isSubimmersionAt_j (hn : 1 ≤ n) (u : L2 𝕜) :
    ¬ IsSubimmersionAt 𝓘(𝕜, L2 𝕜) 𝓘(𝕜, L2 𝕜) n (j 𝕜) u := fun h ↦
  not_hasGeneralizedInverse_j ((ContinuousLinearMap.isSubimmersionAt_iff hn).1 h)

/-- `j` has no normal-form charts at any point, since it has no generalized inverse. -/
theorem not_hasNormalFormAt_j (hn : 1 ≤ n) (u : L2 𝕜) :
    ¬ HasNormalFormAt 𝓘(𝕜, L2 𝕜) 𝓘(𝕜, L2 𝕜) n (j 𝕜) u := fun h ↦ by
  have hj := h.hasGeneralizedInverse_mfderiv hn
  rw [ContinuousLinearMap.mfderiv_eq] at hj
  exact not_hasGeneralizedInverse_j hj

end TauCeti.Examples.HarmonicDiagonal
