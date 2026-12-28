/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import TauCeti.NumberTheory.WeilNumber.Pure

/-!
# Purity for products of Frobenius polynomials with power substitutions

An orbit of length `d` in an induced representation contributes the characteristic
polynomial of its return operator evaluated at `X ^ d`. All the roots of this factor
have weight `w` relative to `q` exactly when the return operator has weight `w` relative
to `q ^ d`. Different orbits may have different residue degrees.
-/

public section

open Module Polynomial

namespace TauCeti

/-- If the characteristic polynomial of `F` is the product of the characteristic
polynomials of `A i` evaluated at `X ^ d i`, purity of `F` is equivalent to purity of
each `A i` at the same weight with residue size raised to `d i`. -/
theorem isPure_iff_of_charpoly_eq_prod_expand {K V : Type*} [Field K] [Algebra ℚ K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {F : End K V}
    {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)] {A : ∀ i, End K (W i)} {d : ι → ℕ}
    (hd : ∀ i, d i ≠ 0) {q : ℝ} (hq : 0 ≤ q) {w : ℤ}
    (h : F.charpoly = ∏ i, expand K (d i) (A i).charpoly) :
    IsPure q w F ↔ ∀ i, IsPure (q ^ d i) w (A i) := by
  have hroots (α : AlgebraicClosure K) :
      α ∈ F.charpoly.aroots (AlgebraicClosure K) ↔
        ∃ i, α ^ d i ∈ (A i).charpoly.aroots (AlgebraicClosure K) := by
    rw [LinearMap.mem_aroots_charpoly_iff, h]
    simp only [LinearMap.mem_aroots_charpoly_iff, map_prod, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, expand_aeval]
  simp only [isPure_iff_forall_mem_aroots (AlgebraicClosure K)]
  constructor
  · intro hF i β hβ
    obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq β (Nat.pos_of_ne_zero (hd i))
    exact (isWeilNumber_pow_iff (hd i) hq).mpr (hF α ((hroots α).mpr ⟨i, hβ⟩))
  · intro hA α hα
    obtain ⟨i, hi⟩ := (hroots α).mp hα
    exact (isWeilNumber_pow_iff (hd i) hq).mp (hA i _ hi)

end TauCeti
