/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.KyFan
import TauCeti.Analysis.InnerProductSpace.SingularValues.Symmetric

/-!
# Schatten seminorms of symmetric operators and Hermitian dilations

Let `A : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces with singular
values `σᵢ(A)`, so that its Schatten seminorm satisfies `‖A‖_p ^ p = ∑ᵢ σᵢ(A) ^ p` for finite `p`
(`TauCeti.UnitarilyInvariantSeminorm.schatten_apply_rpow`). This file computes these
sums without the singular value decomposition.

* For a symmetric operator `T` the singular values are the absolute values of the eigenvalues, up
  to order (`LinearMap.IsSymmetric.exists_perm_singularValues_eq_abs_eigenvalues`), so
  `‖T‖_p ^ p = ∑ᵢ |λᵢ(T)| ^ p`.
* The Hermitian dilation `[[0, A†], [A, 0]]` has every nonzero singular value of `A` with twice its
  multiplicity, so its Schatten seminorm satisfies `‖·‖_p ^ p = 2 ‖A‖_p ^ p`.

## Main results

* `LinearMap.IsSymmetric.schatten_apply_rpow`.
* `LinearMap.schatten_hermitianDilation_rpow`.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, §§1.4 and 2.3.
* C. A. McCarthy, *cₚ*, Israel J. Math. **5** (1967), 249–271.
-/

public section

open Module (finrank)
open scoped ENNReal

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace LinearMap

/-! ### Symmetric operators -/

/-- For a symmetric operator and finite `p`, `‖T‖_p ^ p` is the sum of the `p`-th powers of the
absolute values of the eigenvalues. -/
theorem IsSymmetric.schatten_apply_rpow {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {n : ℕ} (hn : finrank 𝕜 E = n) :
    TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 E E p T ^ p.toReal =
      ∑ i, |hT.eigenvalues hn i| ^ p.toReal := by
  obtain ⟨π, hπ⟩ := hT.exists_perm_singularValues_eq_abs_eigenvalues hn
  rw [TauCeti.UnitarilyInvariantSeminorm.schatten_apply_rpow hp T hn,
    ← Equiv.sum_comp π fun i ↦ |hT.eigenvalues hn i| ^ p.toReal]
  simp only [hπ]

/-! ### Hermitian dilations -/

/-- **The Schatten seminorm of a Hermitian dilation**: `‖[[0, A†], [A, 0]]‖_p ^ p = 2 ‖A‖_p ^ p`
for finite `p`. -/
theorem schatten_hermitianDilation_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (A : E →ₗ[𝕜] F) :
    TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ p A.hermitianDilation ^ p.toReal =
      2 * TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 E F p A ^ p.toReal := by
  have hp0 : p.toReal ≠ 0 := (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp).ne'
  have hf : (0 : ℝ) ^ p.toReal = 0 := Real.zero_rpow hp0
  rw [TauCeti.UnitarilyInvariantSeminorm.schatten_apply_rpow hp _ rfl,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_rpow hp _ rfl,
    sum_fin_singularValues _ (· ^ p.toReal) hf, sum_fin_singularValues _ (· ^ p.toReal) hf,
    A.sum_map_singularValues_hermitianDilation (· ^ p.toReal), two_nsmul, two_mul]

end LinearMap
