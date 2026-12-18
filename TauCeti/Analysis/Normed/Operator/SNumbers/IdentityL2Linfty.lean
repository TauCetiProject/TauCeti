/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Operator.SNumbers.Bernstein
import TauCeti.Analysis.Normed.Module.Submodule.FlatVector

/-!
# Bernstein numbers of the identities between `ℓ₂^N` and `ℓ∞^N`

For a finite index type `ι` with `N` elements, over `ℝ` or `ℂ`, the Bernstein numbers of the
coordinate identities between the Euclidean space `ℓ₂^N = EuclideanSpace 𝕜 ι` and the sup-normed
space `ℓ∞^N = PiLp ∞ (fun _ : ι ↦ 𝕜)` satisfy

* `bₙ(id : ℓ₂^N → ℓ∞^N) ≤ 1 / √(n + 1)`
  (`ContinuousLinearMap.bernsteinNumber_id_piLp_two_top_le`), and
* `bₙ(id : ℓ∞^N → ℓ₂^N) ≤ √(N / (n + 1))`
  (`ContinuousLinearMap.bernsteinNumber_id_piLp_top_two_le`),

for every index `n`. For `n ≥ N` the Bernstein numbers vanish, since no subspace has dimension
`n + 1`.

The two identities compose to the identity of `ℓ₂^N`, whose Bernstein numbers are `1` below `N`.
The product of the two bounds is `√N / (n + 1)`, which is less than `1` for `N = 3` and `n = 1`.
These estimates are what show that the Bernstein numbers are neither multiplicative nor additive.

For the first bound, every subspace `M` of dimension `n + 1` contains a vector `x` whose
coordinates have modulus at most `1`, at least `n + 1` of them exactly `1`
(`Submodule.exists_mem_forall_norm_le_one_and_finrank_le_card`), so that
`‖x‖∞ = 1 ≤ ‖x‖₂ / √(n + 1)`. For the second, let `v₀, …, vₙ` be an orthonormal basis of `M` in
`ℓ₂^N` and `c` a coercivity constant `c ‖x‖∞ ≤ ‖x‖₂` on `M`. For a coordinate `k`, the vector
`x = ∑ᵢ conj (vᵢ k) • vᵢ ∈ M` has `x k = ‖x‖₂²`, so `c ‖x‖₂² ≤ ‖x‖₂` and
`c² ∑ᵢ ‖vᵢ k‖² ≤ 1`. Summing over the `N` coordinates gives `c² (n + 1) ≤ N`.

## References

* A. Pietsch, *s-Numbers of operators in Banach spaces*, Studia Math. 51 (1974), Lemma 7.1.
* A. Pietsch, *Bad properties of the Bernstein numbers*, Studia Math. 184 (2008), Theorem 3,
  for the failure of additivity and multiplicativity.
* M. Ullrich, Lean-SNumbers (Apache-2.0), <https://github.com/mario-ullrich/Lean-SNumbers>,
  `Examples/IdentityL2Linfty.lean` and its blueprint (proof of Theorem 3.4): an earlier Lean
  formalization of these two estimates.
-/

public section

open Finset Module WithLp
open scoped ENNReal NNReal ComplexConjugate

namespace ContinuousLinearMap

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- The `n`-th Bernstein number of the coordinate identity `ℓ₂^N → ℓ∞^N` is at most
`1 / √(n + 1)`. -/
theorem bernsteinNumber_id_piLp_two_top_le (n : ℕ) :
    (((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι ↦ 𝕜)).trans
      (PiLp.continuousLinearEquiv ∞ 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap.bernsteinNumber
        n : ℝ) ≤ 1 / √(n + 1) := by
  set T := ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι ↦ 𝕜)).trans
    (PiLp.continuousLinearEquiv ∞ 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap
  have hc : (0 : ℝ) ≤ 1 / √(n + 1) := by positivity
  suffices h : T.bernsteinNumber n ≤ (1 / √(n + 1)).toNNReal by
    have := NNReal.coe_le_coe.mpr h
    rwa [Real.coe_toNNReal _ hc] at this
  refine bernsteinNumber_le_of_forall_rank_eq fun M hM ↦ ?_
  have hfin : finrank 𝕜 M = n + 1 := finrank_eq_of_rank_eq (by exact_mod_cast hM)
  obtain ⟨v, hvM, hv1, hvcard⟩ :=
    Submodule.exists_mem_forall_norm_le_one_and_finrank_le_card
      (M.map (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).toLinearMap)
  rw [LinearEquiv.finrank_map_eq, hfin] at hvcard
  obtain ⟨x, hxM, rfl⟩ := Submodule.mem_map.mp hvM
  simp only [LinearEquiv.coe_toLinearMap, WithLp.linearEquiv_apply] at hv1 hvcard
  -- `x` has at least `n + 1` coordinates of modulus `1`, so `n + 1 ≤ ‖x‖₂²`.
  have hsum : (n + 1 : ℝ) ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc (n + 1 : ℝ) ≤ #{i | ‖x i‖ = 1} := by exact_mod_cast hvcard
      _ = ∑ i ∈ {i | ‖x i‖ = 1}, ‖x i‖ ^ 2 := by
        rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2, one_pow]]
        simp
      _ ≤ ∑ i, ‖x i‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hx : √(n + 1) ≤ ‖x‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg x, hsum⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < √(n + 1) := by positivity
    simp only [norm_zero] at hx
    linarith
  refine ⟨x, hxM, hx0, ?_⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hc, coe_nnNorm, coe_nnNorm]
  have hTx : ‖T x‖ ≤ 1 := by
    simp only [T, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      PiLp.coe_continuousLinearEquiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun i ↦ by simpa using hv1 i) zero_le_one
  calc ‖T x‖ ≤ 1 := hTx
    _ ≤ 1 / √(n + 1) * ‖x‖ := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      exact hx

/-- If `d ‖x k‖ ≤ ‖x‖` for every vector `x` of a subspace `M` of `ℓ₂^N` at the coordinate `k`,
then `d² ∑ᵢ ‖bᵢ k‖² ≤ 1` for every orthonormal basis `b` of `M`. The vector
`w = ∑ᵢ conj (bᵢ k) • bᵢ ∈ M` has `w k = ‖w‖²`. -/
private theorem sq_mul_sum_norm_apply_sq_le {κ : Type*} [Fintype κ]
    {M : Submodule 𝕜 (EuclideanSpace 𝕜 ι)} (b : OrthonormalBasis κ 𝕜 M) {d : ℝ} (hd0 : 0 ≤ d)
    {k : ι} (hd : ∀ x ∈ M, d * ‖x k‖ ≤ ‖x‖) :
    d ^ 2 * ∑ i, ‖(b i : EuclideanSpace 𝕜 ι) k‖ ^ 2 ≤ 1 := by
  obtain ⟨w, hwdef⟩ : ∃ w : M,
      w = b.repr.symm (toLp 2 fun i ↦ conj ((b i : EuclideanSpace 𝕜 ι) k)) := ⟨_, rfl⟩
  have hw : ‖w‖ ^ 2 = ∑ i, ‖(b i : EuclideanSpace 𝕜 ι) k‖ ^ 2 := by
    simp [hwdef, EuclideanSpace.norm_sq_eq]
  have hwk : (w : EuclideanSpace 𝕜 ι) k = ((‖w‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hw, hwdef, ← b.sum_repr_symm]
    simp [RCLike.conj_mul]
  have hdw : d * ‖w‖ ^ 2 ≤ ‖w‖ := by
    have := hd w w.property
    rwa [hwk, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), Submodule.norm_coe] at this
  rw [← hw]
  rcases (norm_nonneg w).eq_or_lt with h | h
  · simp [← h]
  · have : d * ‖w‖ ≤ 1 := by nlinarith
    nlinarith

/-- The `n`-th Bernstein number of the coordinate identity `ℓ∞^N → ℓ₂^N` is at most
`√(N / (n + 1))`, where `N` is the number of coordinates. -/
theorem bernsteinNumber_id_piLp_top_two_le (n : ℕ) :
    (((PiLp.continuousLinearEquiv ∞ 𝕜 (fun _ : ι ↦ 𝕜)).trans
      (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap.bernsteinNumber
        n : ℝ) ≤ √(Fintype.card ι / (n + 1)) := by
  set T := ((PiLp.continuousLinearEquiv ∞ 𝕜 (fun _ : ι ↦ 𝕜)).trans
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap
  suffices h : T.bernsteinNumber n ≤ (√(Fintype.card ι / (n + 1))).toNNReal by
    have := NNReal.coe_le_coe.mpr h
    rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at this
  refine bernsteinNumber_le_iff.mpr fun M hM d hd ↦ ?_
  -- Move `M` to `ℓ₂^N`, where `T` becomes the inclusion, and pick an orthonormal basis `b`.
  let e : PiLp ∞ (fun _ : ι ↦ 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 ι :=
    (WithLp.linearEquiv ∞ 𝕜 (ι → 𝕜)).trans (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
  have hTe (x : PiLp ∞ (fun _ : ι ↦ 𝕜)) : T x = e x := by
    simp [T, e, PiLp.coe_continuousLinearEquiv]
  have hek (x : PiLp ∞ (fun _ : ι ↦ 𝕜)) (k : ι) : e x k = x k := by simp [e]
  set M' := M.map e.toLinearMap
  have hfin : finrank 𝕜 M' = n + 1 := by
    rw [LinearEquiv.finrank_map_eq]
    exact finrank_eq_of_rank_eq (by exact_mod_cast hM)
  let b := stdOrthonormalBasis 𝕜 M'
  -- The coercivity of `T` on `M` bounds every coordinate of the vectors of `M'`.
  have hcoord (k : ι) (w : EuclideanSpace 𝕜 ι) (hw : w ∈ M') : (d : ℝ) * ‖w k‖ ≤ ‖w‖ := by
    obtain ⟨x, hxM, rfl⟩ := Submodule.mem_map.mp hw
    have := NNReal.coe_le_coe.mpr (hd x hxM)
    rw [NNReal.coe_mul, coe_nnNorm, coe_nnNorm, hTe] at this
    rw [LinearEquiv.coe_toLinearMap, hek]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x k) d.coe_nonneg).trans this
  -- Summing over the coordinates, `∑ₖ ∑ᵢ ‖bᵢ k‖² = ∑ᵢ ‖bᵢ‖² = n + 1`.
  have hsum : ∑ k, ∑ i, ‖(b i : EuclideanSpace 𝕜 ι) k‖ ^ 2 = n + 1 := by
    rw [sum_comm]
    simp_rw [← EuclideanSpace.norm_sq_eq, Submodule.norm_coe, b.norm_eq_one]
    simp [hfin]
  have hd : (d : ℝ) ^ 2 * (n + 1) ≤ Fintype.card ι := by
    calc (d : ℝ) ^ 2 * (n + 1) = ∑ k, (d : ℝ) ^ 2 * ∑ i, ‖(b i : EuclideanSpace 𝕜 ι) k‖ ^ 2 := by
          rw [← mul_sum, hsum]
      _ ≤ ∑ _k : ι, 1 :=
        sum_le_sum fun k _ ↦ sq_mul_sum_norm_apply_sq_le b d.coe_nonneg (hcoord k)
      _ = Fintype.card ι := by simp
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact (Real.le_sqrt d.coe_nonneg (by positivity)).mpr <| (le_div_iff₀ (by positivity)).mpr hd

end ContinuousLinearMap
