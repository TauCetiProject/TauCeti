/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BlockSum
public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Norm
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Spectrum
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Singular values and Ky Fan sums of a Hermitian dilation

The Hermitian dilation of a rectangular linear map `A` between finite-dimensional inner product
spaces has the singular values of the doubled block `A ⊕ A`: every nonzero singular value of `A`,
taken twice. Hence its Ky Fan `2k`-sum is twice the Ky Fan `k`-sum of `A`, while the sum of its `k`
largest eigenvalues is at most the Ky Fan `k`-sum of `A`. These relations transfer inequalities
between Ky Fan norms and eigenvalue sums from self-adjoint operators to rectangular ones.

## Main results

* `LinearMap.singularValues_hermitianDilation`: the dilation of `A` has the singular values of
  `A ⊕ A`.
* `LinearMap.sum_map_singularValues_hermitianDilation`: a sum `∑ᵢ f(σᵢ)` over the nonzero singular
  values of the dilation of `A` is twice the sum over the nonzero singular values of `A`.
* `LinearMap.kyFanSum_hermitianDilation`: `K₂ₖ` of the dilation of `A` is `2 Kₖ(A)`.
* `LinearMap.prefixSum_eigenvalues_hermitianDilation_le_kyFanSum`: the sum of the `k` largest
  eigenvalues of the dilation of `A` is at most `Kₖ(A)`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  §7.3.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The Hermitian dilation of `A` has the singular values of the doubled block `A ⊕ A`; by
`LinearMap.singularValues_prodMap_withLpMap_self` these are the singular values of `A`, each
repeated twice. -/
theorem singularValues_hermitianDilation (A : E →ₗ[𝕜] F) :
    A.hermitianDilation.singularValues = ((A.prodMap A).withLpMap 2).singularValues := by
  -- The dilation is `A ⊕ A†` followed by the exchange of the two summands.
  have hnorm (x : WithLp 2 (E × F)) :
      ‖A.hermitianDilation x‖ = ‖(A.prodMap (adjoint A)).withLpMap 2 x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_hermitianDilation_apply_sq,
      prodMap_withLpMap_apply, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [singularValues_eq_of_norm_apply_eq hnorm]
  refine Finsupp.eq_of_antitone_of_ncard_eq (singularValues_antitone _)
    (singularValues_antitone _) fun s _ ↦ ?_
  rw [ncard_ofPred_singularValues_prodMap_withLpMap,
    ncard_ofPred_singularValues_prodMap_withLpMap, singularValues_adjoint]

/-- A sum over the nonzero singular values of the Hermitian dilation of `A` is twice the sum over
the nonzero singular values of `A`, both counted with multiplicity. -/
theorem sum_map_singularValues_hermitianDilation {M : Type*} [AddCommMonoid M] (A : E →ₗ[𝕜] F)
    (f : ℝ → M) :
    (A.hermitianDilation.singularValues.sum fun _ s ↦ f s) =
      2 • A.singularValues.sum fun _ s ↦ f s := by
  -- Both sums run over nonzero singular values, so `f` may be replaced by `g` with `g 0 = 0`.
  obtain ⟨g, hg, hfg⟩ : ∃ g : ℝ → M, g 0 = 0 ∧ ∀ s ≠ 0, f s = g s :=
    ⟨Function.update f 0 0, Function.update_self .., fun s hs ↦ (Function.update_of_ne hs ..).symm⟩
  have hsum (σ : ℕ →₀ ℝ) : (σ.sum fun _ s ↦ f s) = σ.sum fun _ s ↦ g s :=
    Finsupp.sum_congr fun i hi ↦ hfg _ (Finsupp.mem_support_iff.1 hi)
  rw [hsum, hsum, singularValues_hermitianDilation, ← sum_fin_singularValues _ g hg,
    ← A.sum_fin_singularValues g hg]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ g (((A.prodMap A).withLpMap 2).singularValues i)),
    Fin.sum_univ_eq_sum_range (fun i ↦ g (A.singularValues i))]
  rw [WithLp.finrank_prod, ← two_mul, Finset.sum_range_two_mul, two_nsmul]
  have even (i : ℕ) : 2 * i / 2 = i := by omega
  have odd (i : ℕ) : (2 * i + 1) / 2 = i := by omega
  simp only [singularValues_prodMap_withLpMap_self, even, odd]

/-- **Ky Fan sums of a Hermitian dilation**: the sum of the `2k` largest singular values of the
dilation of `A` is twice the sum of the `k` largest singular values of `A`. -/
theorem kyFanSum_hermitianDilation (A : E →ₗ[𝕜] F) (k : ℕ) :
    A.hermitianDilation.kyFanSum (2 * k) = 2 * A.kyFanSum k := by
  rw [kyFanSum_def, singularValues_hermitianDilation, ← kyFanSum_def,
    kyFanSum_prodMap_withLpMap_self]

/-- The sum of the `k` largest eigenvalues of the Hermitian dilation of `A` is at most the Ky Fan
`k`-sum of `A`. -/
theorem prefixSum_eigenvalues_hermitianDilation_le_kyFanSum (A : E →ₗ[𝕜] F) {N : ℕ}
    (hN : Module.finrank 𝕜 (WithLp 2 (E × F)) = N) (k : ℕ) :
    TauCeti.prefixSum k (A.isSymmetric_hermitianDilation.eigenvalues hN) ≤ A.kyFanSum k := by
  calc TauCeti.prefixSum k (A.isSymmetric_hermitianDilation.eigenvalues hN)
      ≤ TauCeti.prefixSum k fun j : Fin N ↦ A.singularValues j :=
        TauCeti.prefixSum_mono k fun j ↦ by
          rw [A.eigenvalues_hermitianDilation hN j]
          linarith [A.singularValues_nonneg (N - 1 - j)]
    _ = A.kyFanSum (min k N) := by rw [TauCeti.prefixSum_eq_sum_range, kyFanSum_def]
    _ ≤ A.kyFanSum k := A.kyFanSum_mono (min_le_left k N)

end LinearMap
