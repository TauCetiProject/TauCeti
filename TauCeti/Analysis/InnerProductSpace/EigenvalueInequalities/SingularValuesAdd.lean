/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Convex.Monotone
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.RealPart
import TauCeti.Analysis.InnerProductSpace.Positive.Superadditive

/-!
# Rotfel'd's inequality for the singular values of a sum

For endomorphisms `A` and `B` of a finite-dimensional inner product space `E` over `ℝ` or `ℂ` and a
function `f` that is nonnegative and concave on `[0, ∞)`,

`∑ⱼ f(sⱼ(A + B)) ≤ ∑ⱼ f(sⱼ(A)) + ∑ⱼ f(sⱼ(B))`,

the sums running over `j < dim E`. For `f(t) = tᵖ` with `0 < p ≤ 1` this is the `p`-triangle
inequality `‖A + B‖ₚᵖ ≤ ‖A‖ₚᵖ + ‖B‖ₚᵖ` of the Schatten quasi-norms.

By Thompson's triangle inequality (`LinearMap.exists_unitary_operatorAbs_add_le`) there are
unitaries `U`, `V` with `|A + B| ≤ G + H` for `G = U|A|U⁻¹` and `H = V|B|V⁻¹`, so the singular
values of `A + B`, which are the eigenvalues of `|A + B|`, are dominated index by index by the
eigenvalues of `G + H` (`LinearMap.IsSymmetric.eigenvalue_mono`). A nonnegative concave `f` is
nondecreasing on `[0, ∞)` (`ConcaveOn.monotoneOn_of_bddBelow`), and the subadditivity of concave
eigenvalue sums for positive operators
(`LinearMap.IsPositive.sum_map_eigenvalues_add_le_sum_map_eigenvalues_add_sum_map_eigenvalues`)
bounds `∑ f(λⱼ(G + H))` by `∑ f(λⱼ(G)) + ∑ f(λⱼ(H))`, where `λ(G) = s(A)` and `λ(H) = s(B)`.

## Main results

* `LinearMap.sum_comp_singularValues_add_le`: **Rotfel'd's inequality**.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  Theorem IV.2.14, p. 98.
-/

public section

open Module Finset

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The sorted eigenvalues of a unitary conjugate `U |A| U⁻¹` of the modulus of `A` are the
singular values of `A`. -/
private theorem eigenvalues_conj_operatorAbs_eq_singularValues (A : E →ₗ[𝕜] E) (U : E ≃ₗᵢ[𝕜] E)
    (hG : ((U : E →ₗ[𝕜] E) ∘ₗ A.operatorAbs ∘ₗ (U.symm : E →ₗ[𝕜] E)).IsPositive) {n : ℕ}
    (hn : finrank 𝕜 E = n) (j : Fin n) :
    hG.isSymmetric.eigenvalues hn j = A.singularValues j := by
  rw [hG.eigenvalues_eq_singularValues, ← comp_assoc, singularValues_comp_linearIsometryEquiv,
    singularValues_linearIsometryEquiv_comp, singularValues_operatorAbs]

/-- **Rotfel'd's inequality.** For endomorphisms `A` and `B` of a finite-dimensional inner product
space and a function `f` that is nonnegative and concave on `[0, ∞)`,
`∑ⱼ f(sⱼ(A + B)) ≤ ∑ⱼ f(sⱼ(A)) + ∑ⱼ f(sⱼ(B))`, the sums running over `j < dim E`.
See Bhatia, *Matrix Analysis*, Theorem IV.2.14. -/
theorem sum_comp_singularValues_add_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hfn : ∀ t, 0 ≤ t → 0 ≤ f t) (A B : E →ₗ[𝕜] E) :
    ∑ j ∈ Finset.range (finrank 𝕜 E), f ((A + B).singularValues j) ≤
      ∑ j ∈ Finset.range (finrank 𝕜 E), f (A.singularValues j) +
        ∑ j ∈ Finset.range (finrank 𝕜 E), f (B.singularValues j) := by
  obtain ⟨U, V, hUV⟩ := exists_unitary_operatorAbs_add_le A B
  have hG : ((U : E →ₗ[𝕜] E) ∘ₗ A.operatorAbs ∘ₗ (U.symm : E →ₗ[𝕜] E)).IsPositive :=
    (isPositive_linearIsometryEquiv_conj_iff U).2 A.isPositive_operatorAbs
  have hH : ((V : E →ₗ[𝕜] E) ∘ₗ B.operatorAbs ∘ₗ (V.symm : E →ₗ[𝕜] E)).IsPositive :=
    (isPositive_linearIsometryEquiv_conj_iff V).2 B.isPositive_operatorAbs
  have hmono : MonotoneOn f (Set.Ici 0) :=
    hf.monotoneOn_of_bddBelow (not_bddAbove_Ici 0) ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hfn t ht⟩
  simp only [← Fin.sum_univ_eq_sum_range]
  calc ∑ j : Fin (finrank 𝕜 E), f ((A + B).singularValues j)
      ≤ ∑ j, f ((hG.add hH).isSymmetric.eigenvalues rfl j) := by
        -- `sⱼ(A + B) = λⱼ(|A + B|) ≤ λⱼ(U|A|U⁻¹ + V|B|V⁻¹)` by Thompson's inequality.
        refine sum_le_sum fun j _ ↦ hmono ((A + B).singularValues_nonneg j)
          ((hG.add hH).nonneg_eigenvalues rfl j) ?_
        rw [← singularValues_operatorAbs,
          ← (A + B).isPositive_operatorAbs.eigenvalues_eq_singularValues rfl j]
        refine (A + B).isSymmetric_operatorAbs.eigenvalue_mono (hG.add hH).isSymmetric rfl
          (fun x ↦ ?_) j
        simpa only [LinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] using
          hUV.re_inner_nonneg_left x
    _ ≤ ∑ j, f (hG.isSymmetric.eigenvalues rfl j) + ∑ j, f (hH.isSymmetric.eigenvalues rfl j) :=
        hG.sum_map_eigenvalues_add_le_sum_map_eigenvalues_add_sum_map_eigenvalues hH rfl hf
          (hfn 0 le_rfl)
    _ = _ := by
        simp only [eigenvalues_conj_operatorAbs_eq_singularValues A U hG,
          eigenvalues_conj_operatorAbs_eq_singularValues B V hH]

end LinearMap
