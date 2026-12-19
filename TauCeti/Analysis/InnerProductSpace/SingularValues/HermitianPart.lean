/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Compression

/-!
# Singular values of the Hermitian part and Thompson's product majorization

For an endomorphism `T` of a finite-dimensional inner product space, its Hermitian part `H` is
given by `2 H = T + T†`. Its singular values, which are the absolute values of its eigenvalues in
decreasing order, are weakly majorized by those of `T`: by the Ky Fan triangle inequality and the
invariance of the Ky Fan sums under adjoints,
`2 Kₖ(H) = Kₖ(T + T†) ≤ Kₖ(T) + Kₖ(T†) = 2 Kₖ(T)`.

For `T = A B` this combines with the weak majorization of the singular values of a product,
`LinearMap.sum_singularValues_comp_le`, which follows from Horn's product inequality, into
Thompson's product majorization: the singular values of the Hermitian part of `A B` are weakly
majorized by `σⱼ(A) σⱼ(B)`.

## Main results

* `LinearMap.kyFanSum_le_of_two_smul_eq_add_adjoint`: if `2 H = T + T†`, then every Ky Fan sum
  of `H` is at most that of `T`.
* `LinearMap.sum_singularValues_le_of_two_smul_eq_comp`: **Thompson's product majorization**
  `∑_{j < k} σⱼ(H) ≤ ∑_{j < k} σⱼ(A) σⱼ(B)` when `2 H = A B + (A B)†`.

## References

* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 9.F.4.a and 9.F.4.b.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Singular values of the Hermitian part.** If `2 H = T + T†`, then for every `k` the sum of
the `k` largest singular values of `H` is at most that of `T`. -/
theorem kyFanSum_le_of_two_smul_eq_add_adjoint {T H : E →ₗ[𝕜] E}
    (hHT : (2 : 𝕜) • H = T + adjoint T) (k : ℕ) : H.kyFanSum k ≤ T.kyFanSum k := by
  have h := kyFanSum_add_le T (adjoint T) k
  rw [← hHT, kyFanSum_smul, kyFanSum_adjoint, RCLike.norm_ofNat] at h
  linarith

/-- **Thompson's product majorization.** For `A : F →ₗ[𝕜] E` and `B : E →ₗ[𝕜] F`, if
`2 H = A B + (A B)†`, then the singular values of `H` are weakly majorized by the products
`σⱼ(A) σⱼ(B)`: `∑_{j < k} σⱼ(H) ≤ ∑_{j < k} σⱼ(A) σⱼ(B)` for every `k`. -/
theorem sum_singularValues_le_of_two_smul_eq_comp {A : F →ₗ[𝕜] E} {B : E →ₗ[𝕜] F}
    {H : E →ₗ[𝕜] E} (hHAB : (2 : 𝕜) • H = A ∘ₗ B + adjoint (A ∘ₗ B)) (k : ℕ) :
    ∑ j ∈ Finset.range k, H.singularValues j ≤
      ∑ j ∈ Finset.range k, A.singularValues j * B.singularValues j := by
  rw [← kyFanSum_def]
  exact (kyFanSum_le_of_two_smul_eq_add_adjoint hHAB k).trans
    ((kyFanSum_def _ k).trans_le (sum_singularValues_comp_le A B k))

end LinearMap
