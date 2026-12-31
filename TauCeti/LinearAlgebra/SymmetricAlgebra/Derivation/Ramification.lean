/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Jacobian
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
public import TauCeti.RingTheory.Invariant.SemiInvariant
import TauCeti.LinearAlgebra.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Prime

/-!
# Hyperplane factors in Jacobians of invariant polynomials

Let `σ` be the identity modulo the span `K ∙ ℓ` of a vector `ℓ`, with determinant a primitive
`e`-th root of unity. The Jacobian of polynomials fixed by `σ` is divisible by `ℓ ^ (e - 1)`.

Indeed `σ` acts on `ℓ` by its determinant, is the identity modulo `(ℓ)` on the entire
symmetric algebra, and acts on the Jacobian by the inverse determinant character.
The vanishing-order argument for semi-invariants then gives the full power, including
when `e > 2`. Neither a choice of complementary coordinates nor a polynomial
presentation of the invariant algebra is required.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge (1990), Chapter 3.
* R. Kane, *Reflection Groups and Invariant Theory*, Springer (2001), §18.
-/

public section

namespace SymmetricAlgebra

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- If `σ` is the identity modulo `K ∙ ℓ` and its determinant is a primitive `e`-th
root of unity, then `ℓ ^ (e - 1)` divides the Jacobian of any family fixed by `σ`. -/
theorem ι_pow_sub_one_dvd_jacobian (b : Module.Basis n K M) {σ : M →ₗ[K] M}
    {ℓ : M} (hσ : ∀ m, m - σ m ∈ K ∙ ℓ)
    {e : ℕ} (hζ : IsPrimitiveRoot (LinearMap.det σ) e)
    {f : n → SymmetricAlgebra K M} (hf : ∀ i, map K σ (f i) = f i) :
    ι K M ℓ ^ (e - 1) ∣ jacobian b f := by
  have : FiniteDimensional K M := .of_basis b
  apply (map K σ).pow_sub_one_dvd_of_smul_apply_eq hζ (ι_dvd_sub_map hσ)
  · rw [map_apply_ι, σ.apply_eq_det_smul_of_sub_mem_span hσ, map_smul]
  · simpa only [Algebra.smul_def] using algebraMap_det_mul_map_jacobian b hf

open Module TauCeti.SymmetricAlgebra

/-- If `σ` moves every vector by a multiple of `ℓ` and acts nontrivially, then `ℓ` divides the
Jacobian of any family of invariants. No condition on the characteristic is needed. -/
theorem _root_.Module.Basis.ι_dvd_jacobian (b : Module.Basis n K M) {ℓ : M} {σ : M →ₗ[K] M}
    (hσ : ∀ m, m - σ m ∈ K ∙ ℓ) (hne : σ ≠ 1) {f : n → SymmetricAlgebra K M}
    (hf : ∀ i, map K σ (f i) = f i) : ι K M ℓ ∣ jacobian b f := by
  obtain ⟨i, hi⟩ : ∃ i, σ (b i) ≠ b i := by
    by_contra! h
    exact hne (b.ext h)
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    have h := hσ (b i)
    rw [Submodule.span_zero_singleton, Submodule.mem_bot, sub_eq_zero] at h
    exact hi h.symm
  -- Write `σ m = m + φ m • ℓ`.
  obtain ⟨ψ, hψ⟩ := Projective.exists_dual_eq_one K hℓ
  let φ : Dual K M := ψ ∘ₗ (σ - 1)
  have hφ (m : M) : σ m = m + φ m • ℓ := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hσ m)
    have h : σ m = m - c • ℓ := by rw [hc, sub_sub_cancel]
    simp [φ, h, hψ, sub_eq_add_neg]
  have hp : Prime (ι K M ℓ) := prime_ι hℓ
  have hdvd (k : n) : ι K M ℓ ∣ pderiv φ (f k) := by
    obtain ⟨y, hy⟩ := exists_map_eq_add_mul_pderiv_add hφ (f k)
    rw [hf, add_assoc, left_eq_add, sq, mul_assoc,
      ← mul_add, mul_eq_zero, or_iff_right hp.ne_zero] at hy
    exact ⟨-y, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hy⟩
  -- The nonzero vector of the `φ (b j)` is in the kernel of the Jacobian matrix modulo `ℓ`.
  let v : n → SymmetricAlgebra K M := fun j ↦ algebraMap K _ (φ (b j))
  have hv (k : n) : (jacobianMatrix b f).mulVec v k = pderiv φ (f k) := by
    simp [Matrix.mulVec, dotProduct, v, pderiv_eq_sum b φ, mul_comm]
  have hi' : φ (b i) ≠ 0 := fun h ↦ hi (by rw [hφ, h, zero_smul, add_zero])
  rw [← (hi'.isUnit.map (algebraMap K (SymmetricAlgebra K M))).dvd_mul_right, jacobian_def]
  choose w hw using hdvd
  have h : (jacobianMatrix b f).mulVec v = ι K M ℓ • w :=
    funext fun k ↦ (hv k).trans (hw k)
  exact ⟨_, Matrix.det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul (i := i) h⟩

end SymmetricAlgebra
