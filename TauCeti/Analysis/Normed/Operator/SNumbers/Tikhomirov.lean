/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Bernstein
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
import TauCeti.Analysis.Normed.Operator.DistanceToNonunits
import TauCeti.Topology.BorsukUlam
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Semicontinuity.Michael

/-!
# Tikhomirov's theorem and Bernstein numbers

For real or complex operators, the Bernstein number `bₙ` is at most the Kolmogorov number `dₙ`.
In particular the unit ball of a subspace of dimension greater than `n` has Kolmogorov width
one even when the approximating subspaces may lie anywhere in the ambient space.

The comparison uses `HasOpenLowerSections.exists_continuous_selection` to avoid any uniqueness
assumption on best approximants. If an `n`-dimensional space approximated the image of the unit
sphere of an `(n + 1)`-dimensional space to strictly less than the gain there, we could choose
such approximants continuously. By `TauCeti.borsuk_ulam` two antipodal points would have the
same approximant, contradicting the gain bound.

In source dimension `n + 1`, the approximation number `aₙ` is already as small as `bₙ`:
`ContinuousLinearMap.exists_norm_eq_and_add_apply_eq_zero` gives a perturbation killing any
prescribed nonzero vector at a cost equal to the gain on that vector. Thus `dₙ = bₙ` as well.

## References

* A. Pinkus, *n-Widths in Approximation Theory*, Springer (1985), Chapter II, Theorem 1.5,
  Proposition 1.6 and Theorem 2.1 (pp. 12–16).
-/

public section

open Module Metric

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContinuousLinearMap

/-- **Bernstein numbers below Kolmogorov numbers.** The gain on a subspace of dimension
`n + 1` is bounded by the error of approximation by any subspace of dimension at most `n`. -/
theorem bernsteinNumber_le_kolmogorovNumber (T : E →L[𝕜] F) (n : ℕ) :
    T.bernsteinNumber n ≤ T.kolmogorovNumber n := by
  refine le_kolmogorovNumber_iff.mpr fun V hV ↦ bernsteinNumber_le_iff.mpr fun M hM d hd ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  by_contra! hlt
  have : FiniteDimensional 𝕜 V := rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have : IsScalarTower ℝ 𝕜 F := .restrictScalars ℝ 𝕜 F
  let : NormedSpace ℝ M := .restrictScalars ℝ 𝕜 M
  have hdim : finrank ℝ (Fin (finrank 𝕜 V) → 𝕜) < finrank ℝ M := by
    rw [← finrank_mul_finrank ℝ 𝕜, ← finrank_mul_finrank ℝ 𝕜 M, finrank_fin_fun]
    apply Nat.mul_lt_mul_of_pos_left _ finrank_pos
    rw [finrank_eq_of_rank_eq (M := M) (n := n + 1) (by simpa using hM)]
    exact Nat.lt_succ_of_le (finrank_le_of_rank_le hV)
  -- Select coordinates rather than vectors in `V`, since the target may only be seminormed.
  let e := (finBasis 𝕜 V).equivFun
  let A := (V.subtype.comp e.symm.toLinearMap).restrictScalars ℝ
  let S := fun x : sphere (0 : M) 1 ↦ A ⁻¹' ball (T (x : M)) (d : ℝ)
  have hopen : HasOpenLowerSections S := hasOpenLowerSections_iff_isOpen.mpr fun y ↦
    isOpen_lt (continuous_const.dist (T.continuous.comp
      (continuous_subtypeVal.comp continuous_subtypeVal))) continuous_const
  have hne (x : sphere (0 : M) 1) : (S x).Nonempty := by
    have h : infDist (T (x : M)) V ≤ ‖V.mkQL ∘L T‖ := by
      simpa only [comp_apply, V.norm_mkQL_apply, Submodule.norm_coe, norm_eq_of_mem_sphere,
        mul_one] using (V.mkQL ∘L T).le_opNorm (x : M)
    obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff ⟨0, V.zero_mem⟩).mp (h.trans_lt hlt)
    refine ⟨e ⟨y, hy⟩, mem_ball'.mpr ?_⟩
    simpa [A] using hxy
  obtain ⟨f, hf, hs⟩ := hopen.exists_continuous_selection hne fun x ↦
    (convex_ball _ _).linear_preimage A
  obtain ⟨x, hx⟩ := TauCeti.borsuk_ulam (fun _ ↦ hdim) zero_le_one hf
  -- Both the common approximant and its negative approximate `T x`, hence so does zero.
  have hneg : -A (f x) ∈ ball (T (x : M)) (d : ℝ) := by
    have h : A (f (-x)) ∈ ball (T ((-x : sphere (0 : M) 1) : M)) (d : ℝ) := hs (-x)
    rw [mem_ball, ← dist_neg_neg, neg_neg]
    simpa [hx, mem_ball] using h
  have hz := (convex_ball _ _).midpoint_mem (hs x) hneg
  rw [midpoint_self_neg, mem_ball, dist_zero_left] at hz
  apply hz.not_ge
  simpa [Submodule.norm_coe] using NNReal.coe_le_coe.mpr (hd _ (x : M).property)

/-- In source dimension `n + 1`, the `n`-th approximation number equals the Bernstein number. -/
theorem singularValue_eq_bernsteinNumber_of_finrank (T : E →L[𝕜] F) {n : ℕ}
    (hE : finrank 𝕜 E = n + 1) : T.singularValue n = T.bernsteinNumber n := by
  refine le_antisymm ?_ ((T.bernsteinNumber_le_kolmogorovNumber n).trans
    (T.kolmogorovNumber_le_singularValue n))
  rw [T.bernsteinNumber_eq_iInf_of_finrank hE]
  have : FiniteDimensional 𝕜 E := .of_finrank_eq_succ hE
  have : Nontrivial E := nontrivial_of_finrank_eq_succ hE
  have : Nonempty {x : E // x ≠ 0} := nonempty_subtype.mpr (exists_ne 0)
  refine le_ciInf fun x ↦ ?_
  obtain ⟨Δ, hΔ, hx⟩ := T.exists_norm_eq_and_add_apply_eq_zero x.property
  have hker : 1 ≤ finrank 𝕜 (LinearMap.ker (T + Δ).toLinearMap) :=
    Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨x, hx, x.property⟩)
  have hrank : (T + Δ).rank ≤ n := by
    rw [LinearMap.rank, ← finrank_eq_rank, Nat.cast_le]
    have := (T + Δ).toLinearMap.finrank_range_add_finrank_ker
    omega
  refine (T.singularValue_le_nnnorm_sub hrank).trans_eq ?_
  simp [← NNReal.coe_inj, hΔ]

/-- In source dimension `n + 1`, the `n`-th Kolmogorov number equals the Bernstein number. -/
theorem kolmogorovNumber_eq_bernsteinNumber_of_finrank (T : E →L[𝕜] F) {n : ℕ}
    (hE : finrank 𝕜 E = n + 1) : T.kolmogorovNumber n = T.bernsteinNumber n :=
  ((T.kolmogorovNumber_le_singularValue n).trans_eq
    (T.singularValue_eq_bernsteinNumber_of_finrank hE)).antisymm
      (T.bernsteinNumber_le_kolmogorovNumber n)

end ContinuousLinearMap

/-- **Tikhomirov's theorem.** Below the dimension of `M`, the Kolmogorov numbers of its
inclusion into the ambient space are one. This includes infinite-dimensional subspaces. -/
theorem Submodule.kolmogorovNumber_subtypeL_eq_one (M : Submodule 𝕜 E) {n : ℕ}
    (hn : (n : Cardinal) < Module.rank 𝕜 M) : M.subtypeL.kolmogorovNumber n = 1 := by
  refine le_antisymm ((M.subtypeL.kolmogorovNumber_le_nnnorm n).trans
    (by exact_mod_cast M.norm_subtypeL_le)) ?_
  have h := M.subtypeₗᵢ.bernsteinNumber_toContinuousLinearMap_comp
    (ContinuousLinearMap.id 𝕜 M) n
  rw [Submodule.subtypeₗᵢ_toContinuousLinearMap, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.bernsteinNumber_id hn] at h
  exact h.ge.trans (M.subtypeL.bernsteinNumber_le_kolmogorovNumber n)
