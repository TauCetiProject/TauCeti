/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cuntz.Subequivalence
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix.ExtendByZero
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic
public import TauCeti.Analysis.CStarAlgebra.Matrix.Pinching
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Cuntz comparison of matrix representatives

Cuntz subequivalence `a ≼ b` (`TauCeti.CuntzLE`) is compared across the matrix algebras `M_n(A)`
over a C⋆-algebra `A`, where positive elements of `A` and of matrix algebras over `A` are
represented by matrices (Rørdam, §4.1; Kirchberg–Rørdam, §2).

* **Independence of the matrix size.** For an embedding `e : m ↪ n`, positive `a, b ∈ M_m(A)`
  satisfy `a ⊕ 0 ≼ b ⊕ 0` in `M_n(A)` iff `a ≼ b` in `M_m(A)`
  (`TauCeti.cuntzLE_extendByZero_iff`); here `a ⊕ 0` is the corner embedding along `e`
  (`CStarMatrix.extendByZeroNonUnitalStarAlgHom`). Likewise, `a ≼ b` in `A` iff
  `a eᵢᵢ ≼ b eᵢᵢ` in `M_n(A)` (`TauCeti.cuntzLE_single_iff`). Compressions in the large algebra
  restrict to compressions in the corner.
* **Direct sums.** If `aᵢ ≼ bᵢ` for every `i`, then
  `diag(a₁, …, aₙ) ≼ diag(b₁, …, bₙ)` (`TauCeti.CuntzLE.diagonal`), and the order of the
  summands does not matter: `diag(a_{σ 1}, …, a_{σ n})` and `diag(a₁, …, aₙ)` are mutually
  subequivalent for every permutation `σ` (`TauCeti.antisymmRel_cuntzLE_diagonal_comp_perm`).
* **A positive matrix lies below its diagonal**: `M ≼ diag(M₁₁, …, Mₙₙ)`
  (`TauCeti.cuntzLE_diagonal_diag`), by the pinching inequality
  `M ≤ n • diag(M₁₁, …, Mₙₙ)` (`CStarMatrix.le_card_smul_ofMatrix_diagonal`).
* **Sums and direct sums.** `(a₁ + ⋯ + aₙ) eᵢ₀ᵢ₀ ≼ diag(a₁, …, aₙ)`
  (`TauCeti.cuntzLE_single_sum_diagonal`), with mutual subequivalence when the `aᵢ` are pairwise
  orthogonal (`TauCeti.antisymmRel_cuntzLE_single_sum_diagonal`). For `n = 2` these are the
  relations `a + b ≼ a ⊕ b`, and `a + b ∼ a ⊕ b` when `a b = 0`. Writing `R` for the matrix whose
  row `i₀` is `(a₁^{1/2}, …, aₙ^{1/2})`, the sum is `R R⋆ ∼ R⋆ R`, and `R⋆ R` has diagonal
  `(a₁, …, aₙ)`; it is that diagonal when the `aᵢ` are orthogonal.

## References

* Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C*-Algebras. Entropy in Operator
  Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer, 2002, §4.1.
* E. Kirchberg and M. Rørdam, *Non-simple purely infinite C*-algebras*, Amer. J. Math. 122
  (2000), 637–666, §2.
-/

public section

open Filter Topology Matrix CStarMatrix

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {m n : Type*} [Fintype m] [Fintype n]

/-- **Cuntz comparison does not depend on the matrix size.** For an embedding `e : m ↪ n`,
positive matrices `a, b ∈ M_m(A)` satisfy `a ⊕ 0 ≼ b ⊕ 0` in `M_n(A)`, for the corner embedding
along `e`, exactly when `a ≼ b` in `M_m(A)`. -/
theorem cuntzLE_extendByZero_iff (e : m ↪ n) {a b : {a : CStarMatrix m m A // 0 ≤ a}} :
    CuntzLE ⟨extendByZeroNonUnitalStarAlgHom ℂ A e a, map_nonneg _ a.property⟩
      ⟨extendByZeroNonUnitalStarAlgHom ℂ A e b, map_nonneg _ b.property⟩ ↔ CuntzLE a b := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨x, hx⟩ := cuntzLE_iff_exists_tendsto.mp h
  -- Restricting `xₖ⋆ (b ⊕ 0) xₖ → a ⊕ 0` to the corner gives `yₖ⋆ b yₖ → a`, `yₖ = xₖ|_e`.
  let r : CStarMatrix n n A → CStarMatrix m m A := fun y =>
    ofMatrix ((ofMatrix.symm y).submatrix e e)
  -- `CStarMatrix` carries the topology of `Matrix`, so the entrywise continuity lemmas apply.
  have hr : Continuous r := continuous_id.matrix_submatrix e e
  refine cuntzLE_iff_exists_tendsto.mpr ⟨fun k => r (x k), ?_⟩
  have hlim := (hr.tendsto _).comp hx
  simp only [r, submatrix_extendByZeroNonUnitalStarAlgHom] at hlim
  refine hlim.congr fun k => ?_
  have hk : ofMatrix.symm (star (x k) * extendByZeroNonUnitalStarAlgHom ℂ A e b * x k) =
      (ofMatrix.symm (star (x k))).submatrix id e * ofMatrix.symm (b : CStarMatrix m m A) *
        (ofMatrix.symm (x k)).submatrix e id := by
    rw [ofMatrix_symm_mul, ofMatrix_symm_mul, extendByZeroNonUnitalStarAlgHom_apply,
      Equiv.symm_apply_apply, mul_extendByZero_mul]
  simp only [Function.comp_apply, r, hk]
  ext i j
  simp [Matrix.mul_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply]

/-- **Cuntz comparison in a corner.** For `i : n`, positive `a, b ∈ A` satisfy `a eᵢᵢ ≼ b eᵢᵢ`
in `M_n(A)` exactly when `a ≼ b` in `A`. -/
theorem cuntzLE_single_iff [DecidableEq n] (i : n) {a b : {a : A // 0 ≤ a}} :
    CuntzLE ⟨singleNonUnitalStarAlgHom A i a, map_nonneg _ a.property⟩
      ⟨singleNonUnitalStarAlgHom A i b, map_nonneg _ b.property⟩ ↔ CuntzLE a b := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨x, hx⟩ := cuntzLE_iff_exists_tendsto.mp h
  -- The `(i, i)` entry of `xₖ⋆ (b eᵢᵢ) xₖ` is `(xₖ)ᵢᵢ⋆ b (xₖ)ᵢᵢ`.
  refine cuntzLE_iff_exists_tendsto.mpr ⟨fun k => x k i i, ?_⟩
  have hlim : Tendsto (fun k => (star (x k) * singleNonUnitalStarAlgHom A i b * x k) i i) atTop
      (𝓝 (singleNonUnitalStarAlgHom A i a i i)) :=
    ((continuous_id.matrix_elem i i).tendsto _).comp hx
  simpa only [star_mul_singleNonUnitalStarAlgHom_mul_apply, singleNonUnitalStarAlgHom_apply_apply,
    and_self, ite_true] using hlim

variable [DecidableEq n]

/-- **Direct sums preserve Cuntz subequivalence.** If `aᵢ ≼ bᵢ` for every `i`, then
`diag(a₁, …, aₙ) ≼ diag(b₁, …, bₙ)` in `M_n(A)`. -/
theorem CuntzLE.diagonal {a b : n → {a : A // 0 ≤ a}} (h : ∀ i, CuntzLE (a i) (b i)) :
    CuntzLE ⟨ofMatrix (Matrix.diagonal fun i => (a i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a i).property⟩
      ⟨ofMatrix (Matrix.diagonal fun i => (b i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (b i).property⟩ := by
  choose x hx using fun i => cuntzLE_iff_exists_tendsto.mp (h i)
  -- Compress by the diagonal matrices `diag(x₁ₖ, …, xₙₖ)`.
  refine cuntzLE_iff_exists_tendsto.mpr ⟨fun k => ofMatrix (Matrix.diagonal fun i => x i k), ?_⟩
  have hlim : Tendsto (fun k => ofMatrix (Matrix.diagonal fun i =>
      star (x i k) * b i * x i k)) atTop (𝓝 (ofMatrix (Matrix.diagonal fun i => (a i : A)))) :=
    ((continuous_id.matrix_diagonal).tendsto _).comp (tendsto_pi_nhds.mpr hx)
  refine hlim.congr fun k => ?_
  apply ofMatrix.symm.injective
  simp [ofMatrix_symm_mul, ofMatrix_symm_star, diagonal_conjTranspose, diagonal_mul_diagonal]

/-- **A positive matrix lies below its diagonal**: `M ≼ diag(M₁₁, …, Mₙₙ)` for positive
`M ∈ M_n(A)`. -/
theorem cuntzLE_diagonal_diag (M : {M : CStarMatrix n n A // 0 ≤ M}) :
    CuntzLE M ⟨ofMatrix (Matrix.diagonal fun i => (M : CStarMatrix n n A) i i),
      ofMatrix_diagonal_nonneg_iff.mpr fun i => diag_nonneg_of_nonneg M.property i⟩ := by
  refine (CuntzLE.of_le ?_).trans (cuntzLE_smul _ (Nat.cast_nonneg (Fintype.card n)))
  exact le_card_smul_ofMatrix_diagonal M.property

/-- **A sum lies below the direct sum of its terms**: for positive `a₁, …, aₙ ∈ A` and `i₀ : n`,
`(a₁ + ⋯ + aₙ) eᵢ₀ᵢ₀ ≼ diag(a₁, …, aₙ)` in `M_n(A)`. For `n = 2` this is `a + b ≼ a ⊕ b`. -/
theorem cuntzLE_single_sum_diagonal (i₀ : n) (a : n → {a : A // 0 ≤ a}) :
    CuntzLE ⟨singleNonUnitalStarAlgHom A i₀ (∑ i, (a i : A)),
        map_nonneg _ (Finset.sum_nonneg fun i _ => (a i).property)⟩
      ⟨ofMatrix (Matrix.diagonal fun i => (a i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a i).property⟩ := by
  -- `R` has row `i₀` equal to `(√a₁, …, √aₙ)`; the sum is `R R⋆ ≼ R⋆ R ≼ diag(R⋆ R)`.
  set s : n → A := fun i => CFC.sqrt (a i : A)
  have hs (i : n) : star (s i) = s i := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hss (i : n) : s i * s i = a i := CFC.sqrt_mul_sqrt_self _ (a i).property
  set R : CStarMatrix n n A := ofMatrix (.of fun i j => if i = i₀ then s j else 0)
  have h := (cuntzLE_star_mul_self_mul_star_self (star R)).trans
    (cuntzLE_diagonal_diag ⟨star R * star (star R), mul_star_self_nonneg _⟩)
  convert h using 2
  · ext p q
    by_cases hp : p = i₀ <;> by_cases hq : q = i₀ <;>
      simp [R, hp, hq, hs, hss, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        singleNonUnitalStarAlgHom_apply_apply, eq_comm (a := i₀)]
  · ext p q
    simp [R, hs, hss, CStarMatrix.mul_apply, CStarMatrix.star_apply]

/-- **Orthogonal sums are direct sums**: if positive `a₁, …, aₙ ∈ A` are pairwise orthogonal,
`aᵢ aⱼ = 0` for `i ≠ j`, then `(a₁ + ⋯ + aₙ) eᵢ₀ᵢ₀` and `diag(a₁, …, aₙ)` are mutually Cuntz
subequivalent in `M_n(A)`. For `n = 2` this is `a + b ∼ a ⊕ b` when `a b = 0`. -/
theorem antisymmRel_cuntzLE_single_sum_diagonal (i₀ : n) {a : n → {a : A // 0 ≤ a}}
    (h : Pairwise fun i j => (a i : A) * a j = 0) :
    AntisymmRel CuntzLE
      (⟨singleNonUnitalStarAlgHom A i₀ (∑ i, (a i : A)),
        map_nonneg _ (Finset.sum_nonneg fun i _ => (a i).property)⟩ :
          {x : CStarMatrix n n A // 0 ≤ x})
      ⟨ofMatrix (Matrix.diagonal fun i => (a i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a i).property⟩ := by
  refine ⟨cuntzLE_single_sum_diagonal i₀ a, ?_⟩
  -- With `R` having row `i₀` equal to `(a₁, …, aₙ)`, orthogonality gives
  -- `diag(a) ∼ diag(a²) = R⋆ R ≼ R R⋆ = (∑ aᵢ)² eᵢ₀ᵢ₀ ∼ (∑ aᵢ) eᵢ₀ᵢ₀`.
  have ha (i : n) : star (a i : A) = a i := (a i).property.isSelfAdjoint.star_eq
  set R : CStarMatrix n n A := ofMatrix (.of fun i j => if i = i₀ then (a j : A) else 0)
  set b : {x : A // 0 ≤ x} := ⟨∑ i, (a i : A), Finset.sum_nonneg fun i _ => (a i).property⟩
  have hb : (b : A) * b = ∑ i, (a i : A) * a i := by
    simp only [b, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_eq_single i (fun j _ hji => h hji.symm)
      (by simp)
  have h1 := CuntzLE.diagonal (a := a)
    (b := fun i => ⟨(a i : A) * a i, (a i).property.isSelfAdjoint.mul_self_nonneg⟩)
    fun i => (antisymmRel_cuntzLE_mul_self (a i)).2
  have h2 := cuntzLE_star_mul_self_mul_star_self R
  have h3 := (antisymmRel_cuntzLE_mul_self b).1.map (singleNonUnitalStarAlgHom A i₀)
  refine h1.trans ((CuntzLE.trans ?_ h2).trans (CuntzLE.trans ?_ h3))
  · refine (CuntzLE.of_le (le_of_eq ?_))
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp [R, ha, CStarMatrix.mul_apply, CStarMatrix.star_apply]
    · simp [R, ha, hpq, h hpq, CStarMatrix.mul_apply, CStarMatrix.star_apply]
  · refine (CuntzLE.of_le (le_of_eq ?_))
    ext p q
    by_cases hp : p = i₀ <;> by_cases hq : q = i₀ <;>
      simp [R, ha, hp, hq, hb, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        singleNonUnitalStarAlgHom_apply_apply, eq_comm (a := i₀)]

/-- **Direct sums do not depend on the order of the summands**: for positive `a₁, …, aₙ ∈ A`
and a permutation `σ` of the indices, `diag(a_{σ 1}, …, a_{σ n})` and `diag(a₁, …, aₙ)` are
mutually Cuntz subequivalent in `M_n(A)`. For `n = 2` this is `a ⊕ b ∼ b ⊕ a`. -/
theorem antisymmRel_cuntzLE_diagonal_comp_perm (σ : Equiv.Perm n) (a : n → {a : A // 0 ≤ a}) :
    AntisymmRel CuntzLE
      (⟨ofMatrix (Matrix.diagonal fun i => (a (σ i) : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a (σ i)).property⟩ :
          {x : CStarMatrix n n A // 0 ≤ x})
      ⟨ofMatrix (Matrix.diagonal fun i => (a i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a i).property⟩ := by
  -- With `R` the matrix with entries `√a_{σ i}` at `(σ i, i)`, the two diagonals are `R⋆ R` and
  -- `R R⋆`.
  set s : n → A := fun i => CFC.sqrt (a i : A)
  have hs (i : n) : star (s i) = s i := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hss (i : n) : s i * s i = a i := CFC.sqrt_mul_sqrt_self _ (a i).property
  set R : CStarMatrix n n A := ofMatrix (.of fun l i => if l = σ i then s (σ i) else 0)
  have h := antisymmRel_cuntzLE_star_mul_self_mul_star_self R
  convert h using 2
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp [R, hs, hss, CStarMatrix.mul_apply, CStarMatrix.star_apply]
    · simp [R, hs, hij, Ne.symm hij, CStarMatrix.mul_apply, CStarMatrix.star_apply]
  · ext l l'
    rw [CStarMatrix.mul_apply, ← Equiv.sum_comp σ.symm]
    by_cases hll : l = l'
    · subst hll
      simp [R, hs, hss, CStarMatrix.star_apply]
    · simp [R, hs, hll, CStarMatrix.star_apply]

end TauCeti
