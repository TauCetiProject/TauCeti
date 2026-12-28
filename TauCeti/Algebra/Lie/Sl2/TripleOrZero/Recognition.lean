/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Algebra.Lie.GeneralLinear.InnerAutomorphism
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Intertwiner
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Isometry
import TauCeti.Algebra.Lie.Symplectic.Automorphism.Inner
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Recognition of zero-inclusive triples in special linear and symplectic Lie algebras

Let `K` be an algebraically closed field of characteristic zero. The dimensions of the steps
of the weight filtration on the standard module determine a zero-inclusive triple in `sl(n, K)`
or `sp(2l, K)` up to inner conjugacy.

In both cases, triples with equal filtration dimensions are related by an intertwiner of the
standard module. For `sl(n, K)` it is an invertible matrix, and its conjugation on trace-zero
matrices is inner. For `sp(2l, K)` the intertwiner can be chosen to preserve the symplectic form,
and conjugation by an element of the symplectic group is inner.

## Main results

* `TauCeti.exists_innerAut_of_finrank_weightFiltration_sl`: recognition in `sl(n, K)`.
* `LinearMap.BilinForm.IsAlt.exists_innerAut_of_finrank_weightFiltration`: recognition in the
  Lie algebra of a nondegenerate alternating form.
* `TauCeti.exists_innerAut_of_finrank_weightFiltration_sp`: recognition in `sp(2l, K)`.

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

section Symplectic

open TauCeti LinearMap.GeneralLinearGroup Matrix Module

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over an algebraically closed field of characteristic zero, two zero-inclusive triples in the
symplectic Lie algebra of a nondegenerate alternating form `ω` on `V` with equal weight filtration
dimensions on `V` are inner-conjugate. -/
theorem LinearMap.BilinForm.IsAlt.exists_innerAut_of_finrank_weightFiltration
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ω : LinearMap.BilinForm K V}
    (hω : ω.IsAlt) (hnd : ω.Nondegenerate) [LieAlgebra ℚ (skewAdjointLieSubalgebra ω)]
    {h e f h' e' f' : skewAdjointLieSubalgebra ω}
    (t : IsSl2TripleOrZero h e f) (t' : IsSl2TripleOrZero h' e' f')
    (hdim : ∀ i : ℤ, finrank K (weightFiltration K h V i) =
      finrank K (weightFiltration K h' V i)) :
    ∃ φ ∈ intLieAlgebra K (skewAdjointLieSubalgebra ω), φ • h = h' ∧ φ • e = e' ∧ φ • f = f' := by
  obtain ⟨g, hg, hh, he, hf⟩ := (t.finrank_weightFiltration_eq_iff_exists_isometry hnd (ε := -1)
    (fun x y ↦ by rw [neg_one_mul, hω.neg_eq]) t').mp hdim
  obtain ⟨φ, hφ, hconj⟩ := hω.exists_mem_intLieAlgebra_smul_eq hnd hg
  exact ⟨φ, hφ, Subtype.ext ((hconj h).trans hh), Subtype.ext ((hconj e).trans he),
    Subtype.ext ((hconj f).trans hf)⟩

namespace TauCeti

/-- Over an algebraically closed field of characteristic zero, two zero-inclusive triples in
`sp(2l, K)` with equal weight filtration dimensions on the standard module `K^(l ⊕ l)` are
inner-conjugate. -/
theorem exists_innerAut_of_finrank_weightFiltration_sp {l : Type*} [Fintype l] [DecidableEq l]
    [LieAlgebra ℚ (LieAlgebra.Symplectic.sp l K)]
    {h e f h' e' f' : LieAlgebra.Symplectic.sp l K}
    (t : IsSl2TripleOrZero h e f) (t' : IsSl2TripleOrZero h' e' f')
    (hdim : ∀ i : ℤ, finrank K (weightFiltration K h (l ⊕ l → K) i) =
      finrank K (weightFiltration K h' (l ⊕ l → K) i)) :
    ∃ φ ∈ intLieAlgebra K (LieAlgebra.Symplectic.sp l K),
      φ • h = h' ∧ φ • e = e' ∧ φ • f = f' := by
  -- Identify `sp(2l, K)` with the Lie algebra of the standard symplectic form.
  let ω : LinearMap.BilinForm K (l ⊕ l → K) := Matrix.toBilin' (Matrix.J l K)
  let E : LieAlgebra.Symplectic.sp l K ≃ₗ⁅K⁆ skewAdjointLieSubalgebra ω :=
    skewAdjointLieEquivOfBasis (Pi.basisFun K (l ⊕ l)) ω
      (by rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin'])
  let := ratLieAlgebra K (skewAdjointLieSubalgebra ω)
  have hE (X : LieAlgebra.Symplectic.sp l K) (v : l ⊕ l → K) : ⁅X, v⁆ = ⁅E X, v⁆ := by
    have hEX : (E X : End K (l ⊕ l → K)) = Matrix.toLinAlgEquiv (Pi.basisFun K (l ⊕ l)) X :=
      coe_skewAdjointLieEquivOfBasis_apply _ _ _ X
    rw [LieSubalgebra.coe_bracket_of_module, LieSubalgebra.coe_bracket_of_module,
      Module.End.lie_apply, hEX, Matrix.lie_apply, Matrix.toLinAlgEquiv_apply,
      show ⇑((Pi.basisFun K (l ⊕ l)).repr v) = v from funext fun _ ↦ Pi.basisFun_repr ..]
    simpa only [Pi.basisFun_repr] using
      ((Pi.basisFun K (l ⊕ l)).sum_repr ((X : Matrix (l ⊕ l) (l ⊕ l) K) *ᵥ v)).symm
  have hEdim (X : LieAlgebra.Symplectic.sp l K) (i : ℤ) :
      finrank K (weightFiltration K X (l ⊕ l → K) i) =
        finrank K (weightFiltration K (E X) (l ⊕ l → K) i) :=
    finrank_weightFiltration_eq_of_intertwine (φ := .refl K _) (hE X) i
  obtain ⟨φ, hφ, hh, he, hf⟩ :=
    (Matrix.isAlt_toBilin'_J l K).exists_innerAut_of_finrank_weightFiltration
      (Matrix.nondegenerate_toBilin'_J l K) (t.map E.toLieHom) (t'.map E.toLieHom)
      fun i ↦ (hEdim h i).symm.trans ((hdim i).trans (hEdim h' i))
  refine ⟨(congrLinearEquiv E.toLinearEquiv).symm φ, ?_, ?_⟩
  · rwa [← E.congrLinearEquiv_mem_intLieAlgebra_iff, MulEquiv.apply_symm_apply]
  · have key {X Y : LieAlgebra.Symplectic.sp l K} (hXY : φ • E X = E Y) :
        (congrLinearEquiv E.toLinearEquiv).symm φ • X = Y := by
      apply E.toLinearEquiv.injective
      rw [← congrLinearEquiv_smul_apply, MulEquiv.apply_symm_apply]
      simpa only [LieEquiv.coe_toLinearEquiv] using hXY
    simp only [LieEquiv.coe_toLieHom] at hh he hf
    exact ⟨key hh, key he, key hf⟩

end TauCeti

end Symplectic
