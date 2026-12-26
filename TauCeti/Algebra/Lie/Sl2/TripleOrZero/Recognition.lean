/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.InnerAutomorphism
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Intertwiner

/-!
# Recognition of zero-inclusive triples in the special linear Lie algebra

Let `K` be an algebraically closed field of characteristic zero. The dimensions of the steps
of the weight filtration on the standard module determine a zero-inclusive triple in `sl(n, K)`
up to inner conjugacy. The standard-module intertwiner is an invertible matrix, and its
conjugation on trace-zero matrices is inner.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, proof of Lemma 10.9.
-/

public section

namespace TauCeti

open _root_.LieAlgebra LinearMap.GeneralLinearGroup _root_.Matrix _root_.Module

/-- Over an algebraically closed field of characteristic zero, two zero-inclusive triples in
`sl(n, K)` with equal weight filtration dimensions on the standard module are inner-conjugate. -/
theorem exists_innerAut_of_finrank_weightFiltration_sl
    {K n : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype n] [DecidableEq n]
    [LieAlgebra ℚ (SpecialLinear.sl n K)]
    {h e f h' e' f' : SpecialLinear.sl n K}
    (t : IsSl2TripleOrZero h e f) (t' : IsSl2TripleOrZero h' e' f')
    (hdim : ∀ i : ℤ, finrank K (weightFiltration K h (n → K) i) =
      finrank K (weightFiltration K h' (n → K) i)) :
    ∃ φ ∈ intLieAlgebra K (SpecialLinear.sl n K), φ • h = h' ∧ φ • e = e' ∧ φ • f = f' := by
  obtain ⟨u, hu⟩ := (t.finrank_weightFiltration_eq_iff_exists_intertwiner t').mp hdim
  let g : Matrix.GeneralLinearGroup n K := Matrix.GeneralLinearGroup.toLin.symm (ofLinearEquiv u)
  have hg (v : n → K) : (g : Matrix n n K) *ᵥ v = u v := by
    rw [← Matrix.mulVecLin_apply, ← Matrix.GeneralLinearGroup.toLin_apply]
    simp [g]
  obtain ⟨ψ, hψ, hconj⟩ := g.exists_mem_intLieAlgebra_smul_eq
  obtain ⟨φ, hφ, hres⟩ := exists_mem_intLieAlgebra_sl_smul_eq_of_mem_intLieAlgebra hψ
  have htransport (X Y : SpecialLinear.sl n K)
      (hXY : ∀ v : n → K, u ⁅X, v⁆ = ⁅Y, u v⁆) : φ • X = Y := by
    apply Subtype.ext
    rw [hres, hconj]
    have hmul : (g : Matrix n n K) * (X : Matrix n n K) =
        (Y : Matrix n n K) * (g : Matrix n n K) := by
      apply Matrix.mulVec_injective
      funext v
      simpa only [← Matrix.mulVec_mulVec, hg, LieSubalgebra.coe_bracket_of_module,
        Matrix.lie_apply] using hXY v
    rw [hmul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  exact ⟨φ, hφ, htransport h h' (fun v ↦ (hu v).1),
    htransport e e' (fun v ↦ (hu v).2.1), htransport f f' (fun v ↦ (hu v).2.2)⟩

end TauCeti
