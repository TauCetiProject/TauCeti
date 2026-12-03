/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LogMajorization
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Compression
public import TauCeti.LinearAlgebra.Charpoly.EigenvalueModuli

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Triangularization

/-!
# Weyl's majorant theorem

For an endomorphism `T` of a finite-dimensional complex inner product space, the eigenvalue
moduli `|λ|₀(T) ≥ |λ|₁(T) ≥ ⋯` (`LinearMap.eigenvalueModuli`) are weakly log-majorized by the
singular values `s₀(T) ≥ s₁(T) ≥ ⋯`: `∏_{i<k} |λ|ᵢ(T) ≤ ∏_{i<k} sᵢ(T)` for every `k`, with
equality at `k = dim E`. Consequently `∑_{i<k} φ(|λ|ᵢ(T)) ≤ ∑_{i<k} φ(sᵢ(T))` for every `φ`
monotone on `[0, ∞)` with `φ ∘ exp` convex.

The proof restricts `T` to an invariant subspace `V` carrying `k` eigenvalues of largest modulus
(Schur triangularization, `LinearMap.exists_invariant_finrank_eq_roots_charpoly_restrict`). The
product of their moduli is `‖det (T|V)‖`, and in an orthonormal basis of `V` this determinant is
that of a `k × k` compression of `T`, bounded by `LinearMap.norm_det_compression_le`.

## Main results

* `LinearMap.norm_det_restrict_le`: the determinant of the restriction of `T` to an invariant
  subspace `V` has norm at most the product of the `dim V` largest singular values.
* `LinearMap.prod_eigenvalueModuli_le_prod_singularValues`: **Weyl's majorant theorem**.
* `LinearMap.isWeaklyLogMajorizedBy_eigenvalueModuli_singularValues`: the same as a weak
  log-majorization of `k`-tuples.
* `LinearMap.sum_comp_eigenvalueModuli_le`: **Weyl's inequalities**.

## References

* R. Bhatia, *Matrix Analysis*, Springer GTM 169 (1997), Theorem II.3.6, p. 42, and (II.24),
  (II.25), p. 43.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Theorem 3.3.2, p. 171, and Theorem 3.3.13, pp. 175–176.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 9.E.1, p. 317.
-/

public section

open Module Finset
open scoped InnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (T : E →ₗ[ℂ] E)

/-- The determinant of the restriction of `T` to an invariant subspace `V` has norm at most the
product of the `dim V` largest singular values of `T`. -/
theorem norm_det_restrict_le {V : Submodule ℂ E} (hV : ∀ x ∈ V, T x ∈ V) :
    ‖(T.restrict hV).det‖ ≤ ∏ i ∈ Finset.range (finrank ℂ V), T.singularValues i := by
  set b := stdOrthonormalBasis ℂ V
  have hb : Orthonormal ℂ fun i ↦ (b i : E) := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have hdet : (T.restrict hV).det = (Matrix.of fun i j ↦ ⟪(b i : E), T (b j)⟫_ℂ).det := by
    rw [← det_toMatrix b.toBasis]
    congr 1
    ext i j
    simp [toMatrix_apply, b.repr_apply_apply]
  exact hdet ▸ T.norm_det_compression_le hb hb

/-- For `k` at most the dimension, the product of the `k` largest eigenvalue moduli of `T` is the
norm of the determinant of the restriction of `T` to some invariant subspace of dimension `k`. -/
theorem exists_prod_eigenvalueModuli_eq_norm_det_restrict {k : ℕ} (hk : k ≤ finrank ℂ E) :
    ∃ (V : Submodule ℂ E) (hV : ∀ x ∈ V, T x ∈ V), finrank ℂ V = k ∧
      ∏ i ∈ Finset.range k, T.eigenvalueModuli i = ‖(T.restrict hV).det‖ := by
  obtain ⟨s, hs, hsm⟩ := T.exists_le_roots_charpoly_map_norm_eq hk
  obtain ⟨V, hV, hfin, hroots⟩ := T.exists_invariant_finrank_eq_roots_charpoly_restrict hs
  have hcard : Multiset.card s = k := by
    simpa using congrArg Multiset.card hsm
  refine ⟨V, hV, hfin.trans hcard, ?_⟩
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), hroots,
    Multiset.norm_prod, hsm, prod_eq_multiset_prod, Finset.range_val]

/-- **Weyl's majorant theorem.** The products of the `k` largest eigenvalue moduli of `T` are
bounded by the products of its `k` largest singular values, with equality at `k = dim E`. -/
theorem prod_eigenvalueModuli_le_prod_singularValues :
    (∀ k, ∏ i ∈ Finset.range k, T.eigenvalueModuli i ≤ ∏ i ∈ Finset.range k, T.singularValues i) ∧
      ∏ i ∈ Finset.range (finrank ℂ E), T.eigenvalueModuli i =
        ∏ i ∈ Finset.range (finrank ℂ E), T.singularValues i := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · rcases le_or_gt k (finrank ℂ E) with hk | hk
    · obtain ⟨V, hV, hfin, h⟩ := T.exists_prod_eigenvalueModuli_eq_norm_det_restrict hk
      exact h ▸ hfin ▸ T.norm_det_restrict_le hV
    · -- Past the dimension the left side has the factor `|λ|_{dim E} = 0`.
      rw [prod_eq_zero (Finset.mem_range.2 hk) (T.eigenvalueModuli_of_finrank_le le_rfl)]
      exact prod_nonneg fun i _ ↦ T.singularValues_nonneg i
  · -- At `k = dim E` the moduli are those of all the roots, and `|det T| = ∏ sᵢ(T)`.
    obtain ⟨s, hs, hsm⟩ := T.exists_le_roots_charpoly_map_norm_eq le_rfl
    have hcard : Multiset.card T.charpoly.roots ≤ Multiset.card s := by
      rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree]
      simpa using (congrArg Multiset.card hsm).ge
    rw [← normDet_eq_prod_singularValues, normDet_eq_norm_det,
      Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
      ← Multiset.eq_of_le_of_card_le hs hcard, Multiset.norm_prod, hsm, prod_eq_multiset_prod,
      Finset.range_val]

/-- **Weyl's majorant theorem**, as a weak log-majorization: for every `k`, the `k` largest
eigenvalue moduli of `T` are weakly log-majorized by its `k` largest singular values. -/
theorem isWeaklyLogMajorizedBy_eigenvalueModuli_singularValues (k : ℕ) :
    TauCeti.IsWeaklyLogMajorizedBy (fun i : Fin k ↦ T.eigenvalueModuli i)
      (fun i : Fin k ↦ T.singularValues i) := by
  have hprod (f : ℕ → ℝ) (j : ℕ) :
      ∏ i : Fin k with i.val < j, f i = ∏ i ∈ Finset.range (min j k), f i := by
    rw [prod_filter, Fin.prod_univ_eq_prod_range (fun i ↦ if i < j then f i else 1),
      ← prod_filter]
    congr 1
    ext i
    simp [lt_min_iff, and_comm]
  refine ⟨fun i i' h ↦ T.eigenvalueModuli_antitone h, fun i i' h ↦ T.singularValues_antitone h,
    fun i ↦ T.eigenvalueModuli_nonneg i, fun i ↦ T.singularValues_nonneg i, fun j ↦ ?_⟩
  rw [hprod, hprod]
  exact T.prod_eigenvalueModuli_le_prod_singularValues.1 _

/-- **Weyl's inequalities.** For `φ` monotone on `[0, ∞)` with `φ ∘ exp` convex,
`∑_{i<k} φ(|λ|ᵢ(T)) ≤ ∑_{i<k} φ(sᵢ(T))` for every `k`. -/
theorem sum_comp_eigenvalueModuli_le {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Set.Ici 0))
    (hφe : ConvexOn ℝ Set.univ (φ ∘ Real.exp)) (k : ℕ) :
    ∑ i ∈ Finset.range k, φ (T.eigenvalueModuli i) ≤
      ∑ i ∈ Finset.range k, φ (T.singularValues i) := by
  have h := (T.isWeaklyLogMajorizedBy_eigenvalueModuli_singularValues k).prefixSum_comp_le hφ hφe k
  rwa [Function.comp_def, Function.comp_def,
    TauCeti.prefixSum_eq_sum_range k fun i ↦ φ (T.eigenvalueModuli i),
    TauCeti.prefixSum_eq_sum_range k fun i ↦ φ (T.singularValues i), min_self] at h

end LinearMap
