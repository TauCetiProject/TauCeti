/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Algebra.Star.Projection.Add
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.HilbertSum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Countable Hilbert sums of copies of a Hilbert space

A Hilbert space is isometrically isomorphic to the Hilbert sum of countably infinitely many
copies of itself precisely when it is zero or infinite-dimensional. Such an identification lets
one realize countable amplification as an endomorphism of the algebra of bounded operators.

The summands of such a Hilbert sum give a sequence of isometries `vₙ` of the space with pairwise
orthogonal ranges and `∑ₙ vₙ vₙ* k = k` in norm for every compact operator `k`
(`TauCeti.exists_orthogonal_isometries_hasSum`).
-/

public section

open Cardinal Filter
open scoped lp

namespace TauCeti

/-- A Hilbert space absorbs countable amplification exactly in dimension zero or infinite
dimension. No separability assumption is needed. -/
theorem nonempty_linearIsometryEquiv_lp_nat_self_iff {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Nonempty (H ≃ₗᵢ[𝕜] ℓ²(ℕ, H)) ↔ Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  let c := (b.tensorProduct (default : HilbertBasis ℕ 𝕜 ℓ²(ℕ, 𝕜))).mapₗᵢ
    (TensorProduct.lpTensorCompletionEquiv 𝕜 ℕ H)
  rw [b.nonempty_linearIsometryEquiv_iff_mk_eq c, mk_prod, mk_nat, eq_comm,
    b.subsingleton_iff_isEmpty, ← b.infinite_iff_not_finiteDimensional]
  simp [mul_eq_left_iff, aleph0_le_mk_iff, mk_eq_zero_iff, or_comm]

/-- A zero or infinite-dimensional Hilbert space `H` has isometries `vₙ` with pairwise orthogonal
ranges, such that `∑ₙ vₙ vₙ* k = k` in norm for every compact operator `k`. -/
theorem exists_orthogonal_isometries_hasSum {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (hH : Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H) :
    ∃ v : ℕ → H →L[𝕜] H, (∀ n, star (v n) * v n = 1) ∧
      (Pairwise fun m n ↦ star (v m) * v n = 0) ∧
      ∀ k : H →L[𝕜] H, IsCompactOperator k → HasSum (fun n ↦ v n * star (v n) * k) k := by
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_lp_nat_self_iff.mpr hH
  let v (n : ℕ) : H →L[𝕜] H := (e.symm : ℓ²(ℕ, H) →L[𝕜] H) ∘L
    lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ H) 2 n
  have hv (n : ℕ) (x : H) : v n x = e.symm (lp.single 2 n x) := by simp [v]
  have hv' (n : ℕ) (x : H) : star (v n) x = e x n := by
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hv,
      ← e.inner_map_eq_flip]
    exact lp.inner_single_right _ _ _
  have h1 (n : ℕ) : star (v n) * v n = 1 := by ext x; simp [hv, hv']
  have h0 : Pairwise fun m n ↦ star (v m) * v n = 0 := fun m n hmn ↦ by
    ext x; simp [hv, hv', hmn]
  refine ⟨v, h1, h0, fun k hk ↦ ?_⟩
  have hi (n : ℕ) : IsStarPartialIsometry (v n) := .of_star_mul_self_eq_one (h1 n)
  have hP (s : Finset ℕ) : IsStarProjection (∑ n ∈ s, v n * star (v n)) :=
    .sum_of_mul_eq_zero (fun n _ ↦ (hi n).isStarProjection_mul_star_self) fun m _ n _ hmn ↦
      ((hi m).star_mul_eq_zero_iff (hi n)).mp (h0 hmn)
  have hlim (x : H) : HasSum (fun n ↦ (v n * star (v n)) x) x := by
    simpa [hv, hv'] using (lp.hasSum_single ENNReal.ofNat_ne_top (e x)).mapL
      (e.symm : ℓ²(ℕ, H) →L[𝕜] H)
  have h := ContinuousLinearMap.tendsto_comp_of_isCompactOperator (l := atTop) (C := 1)
    (A := fun s : Finset ℕ ↦ ∑ n ∈ s, v n * star (v n)) (A₀ := .id 𝕜 H)
    (.of_forall fun s ↦ (hP s).norm_le) (fun x ↦ by simpa [HasSum] using hlim x) hk
  simpa only [HasSum, SummationFilter.unconditional_filter, ← ContinuousLinearMap.mul_def,
    Finset.sum_mul, ← ContinuousLinearMap.one_def, one_mul] using h

end TauCeti
