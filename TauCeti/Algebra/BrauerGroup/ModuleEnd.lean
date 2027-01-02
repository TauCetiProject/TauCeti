/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Group
public import TauCeti.Algebra.CentralSimple.Index
import TauCeti.Algebra.Central.Matrix
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.RingTheory.Semisimple.EndAlgebra
import TauCeti.RingTheory.SimpleRing.FiniteDimensional

/-!
# Endomorphisms of a module over a central simple algebra

Let `M` be a nonzero finite-dimensional module over a finite-dimensional central simple `k`-algebra
`A`. Then `End_A M` is central over `k`, and its Brauer class is the inverse of the class of `A`.
If `M` is simple, then the degree of `End_A M` is the index of `A`.

## Main results

* `TauCeti.Algebra.finiteDimensional_moduleEnd`: `End_A M` is finite-dimensional.
* `TauCeti.Algebra.isCentral_moduleEnd`: `End_A M` is central.
* `TauCeti.Algebra.deg_moduleEnd_of_isSimpleModule`: its degree is the index of `A` if `M` is
  simple.
* `TauCeti.BrauerGroup.mk_moduleEnd`: the class of `End_A M` is the inverse of the class of `A`.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), arXiv:1401.5728.
-/

public section

/-! ### Modules over a central simple algebra -/

namespace TauCeti.Algebra

open Module

universe u v w

variable (k : Type u) (A : Type v) (M : Type w) [Field k] [Ring A] [_root_.Algebra k A]
  [IsSimpleRing A] [_root_.Algebra.IsCentral k A] [FiniteDimensional k A] [AddCommGroup M]
  [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]

omit [IsSimpleRing A] [_root_.Algebra.IsCentral k A] [FiniteDimensional k A] in
/-- The endomorphisms over `A` of a finite-dimensional module form a finite-dimensional space. -/
theorem finiteDimensional_moduleEnd : FiniteDimensional k (Module.End A M) :=
  FiniteDimensional.of_injective (LinearMap.restrictScalarsₗ k A M M k)
    (LinearMap.restrictScalars_injective k)

omit [FiniteDimensional k A] in
/-- The endomorphism algebra of a nonzero finite module over a central simple algebra is
central. -/
theorem isCentral_moduleEnd [Nontrivial M] : _root_.Algebra.IsCentral k (Module.End A M) := by
  have := IsSimpleRing.finiteDimensional_of_nontrivial k (R := A) (M := M)
  obtain ⟨e⟩ := IsSimpleRing.nonempty_algEquiv_matrix_mulOpposite_end k (R := A) (M := M)
  have : NeZero (finrank k M) := ⟨finrank_pos.ne'⟩
  have : NeZero (finrank k A) := ⟨finrank_pos.ne'⟩
  have h : _root_.Algebra.IsCentral k
      (Matrix (Fin (finrank k M)) (Fin (finrank k M)) A) := inferInstance
  have h' := _root_.Algebra.IsCentral.of_algEquiv' k e
  have : _root_.Algebra.IsCentral k (Module.End A M)ᵐᵒᵖ :=
    (_root_.Algebra.isCentral_matrix_iff (K := k) (ι := Fin (finrank k A))
      (D := (Module.End A M)ᵐᵒᵖ)).mp h'
  exact _root_.Algebra.IsCentral.of_algEquiv k _ _ (AlgEquiv.opOp k (Module.End A M)).symm

omit [FiniteDimensional k M] in
/-- The endomorphism algebra of a simple module over a central simple algebra `A` has the index of
`A` as its degree. -/
theorem deg_moduleEnd_of_isSimpleModule [IsSimpleModule A M] :
    deg k (Module.End A M) = index k A := by
  classical
  have : Nontrivial M := IsSimpleModule.nontrivial A M
  have : Module.Finite k M := Module.Finite.trans A M
  obtain ⟨e⟩ := IsSimpleRing.nonempty_algEquiv_matrix_mulOpposite_end k (R := A) (M := M)
  have : NeZero (finrank k M) := ⟨finrank_pos.ne'⟩
  have : NeZero (finrank k A) := ⟨finrank_pos.ne'⟩
  have := isCentral_moduleEnd k A M
  rw [← index_matrix (K := k) (A := A) (finrank k M), index_eq_deg_of_algEquiv_matrix e]
  exact deg_eq_of_finrank_eq (MulOpposite.opLinearEquiv k).finrank_eq

end TauCeti.Algebra

namespace TauCeti.BrauerGroup

universe u

variable (k A M : Type u) [Field k] [Ring A] [_root_.Algebra k A]
  [IsSimpleRing A] [_root_.Algebra.IsCentral k A] [FiniteDimensional k A] [AddCommGroup M]
  [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]

/-- The class of the endomorphism algebra of a nonzero finite-dimensional module
over `A` is the inverse of the class
of `A`. -/
theorem mk_moduleEnd [_root_.Algebra.IsCentral k (Module.End A M)]
    [IsSimpleRing (Module.End A M)] [FiniteDimensional k (Module.End A M)] :
    mk (CSA.of k (Module.End A M)) = (mk (CSA.of k A))⁻¹ := by
  have : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact one_ne_zero (α := Module.End A M) (Subsingleton.elim _ _)
  obtain ⟨e⟩ := IsSimpleRing.nonempty_algEquiv_matrix_mulOpposite_end k (R := A) (M := M)
  have : NeZero (Module.finrank k M) := ⟨Module.finrank_pos.ne'⟩
  have : NeZero (Module.finrank k A) := ⟨Module.finrank_pos.ne'⟩
  rw [← inv_inj, inv_inv, ← mk_op, ← mk_matrix (CSA.of k A) (Module.finrank k M),
    ← mk_matrix (CSA.op (CSA.of k (Module.End A M))) (Module.finrank k A)]
  exact (mk_eq_mk_of_algEquiv e).symm

end TauCeti.BrauerGroup
