/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.GroupTheory.Index.Two
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Trace and rigidity in Cartan normalizers of GL₂

Let `C` and `H` be subgroups of GL₂(R) over a commutative ring without zero divisors.
Suppose `C` is self-centralizing and `H ∩ C` has index two in `H`. Every element of
`H` outside `C` has trace zero. Indeed, every square in `H` belongs to `C`, and
Cayley–Hamilton shows that anything commuting with the square of a matrix of
nonzero trace also commutes with the matrix itself.

The centralizer of any nonscalar element of `H` of nonzero trace is therefore `C`.
`Diagonal/Rigidity.lean` uses this result for the split case of
J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*
(1972), §2.2, Proposition 14. For the nonsplit case see
`NonSplitTorus/Rigidity.lean`.

The scalar-square conclusion follows from
`Matrix.GeneralLinearGroup.mul_self_mem_center_of_trace_eq_zero` in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroTrace`.
-/

public section

open Matrix TauCeti

namespace Subgroup

variable {R : Type*} [CommRing R] [NoZeroDivisors R]
  {C H : Subgroup (GL (Fin 2) R)} {g : GL (Fin 2) R}

/-- An element outside a self-centralizing subgroup whose square lies in the subgroup
has trace zero. -/
theorem trace_eq_zero_of_sq_mem_of_notMem
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C) (hs : g ^ 2 ∈ C) (hn : g ∉ C) :
    trace (g : Matrix (Fin 2) (Fin 2) R) = 0 := by
  rw [← hC] at hs hn
  by_contra ht
  apply hn
  refine mem_centralizer_iff.mpr fun x hx ↦ Units.ext ?_
  have he := congrArg Units.val (mem_centralizer_iff.mp hs x hx)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val,
    sq_eq_trace_smul_sub_det_smul_one_fin_two, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, one_mul, sub_left_inj] at he
  exact smul_right_injective _ ht he

/-- Over a commutative ring without zero divisors, if `C` is self-centralizing and
`H ∩ C` has index two in `H`, every element of `H` outside `C` has trace zero. -/
theorem trace_eq_zero_of_relIndex_eq_two
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C) (hi : C.relIndex H = 2)
    (hg : g ∈ H) (hn : g ∉ C) : trace (g : Matrix (Fin 2) (Fin 2) R) = 0 := by
  apply trace_eq_zero_of_sq_mem_of_notMem hC _ hn
  rw [sq, mul_mem_iff_of_relIndex_eq_two hi hg hg]

/-- Over a commutative ring without zero divisors, let `C` be self-centralizing with
`H ∩ C` of index two in `H`. The full centralizer of any nonscalar element of `H`
of nonzero trace is `C`. -/
theorem centralizer_singleton_eq_of_relIndex_eq_two
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C) (hi : C.relIndex H = 2)
    (hg : g ∈ H) (ht : trace (g : Matrix (Fin 2) (Fin 2) R) ≠ 0)
    (hns : (g : Matrix (Fin 2) (Fin 2) R) ∉ Set.range (Matrix.scalar (Fin 2))) :
    centralizer {g} = C := by
  have hgC : g ∈ C := by
    by_contra hn
    exact ht (trace_eq_zero_of_relIndex_eq_two hC hi hg hn)
  have := isMulCommutative_centralizer_of_notMem_range_scalar hns
  apply eq_of_centralizer_eq_self_of_le_of_isMulCommutative hC
  exact hC.ge.trans (centralizer_le (Set.singleton_subset_iff.mpr hgC))

/-- Over a commutative ring without zero divisors, a change of basis
carries the centralizer of a nonscalar element of nonzero trace
onto the self-centralizing subgroup of relative index two as soon as the transformed
element belongs to the ambient subgroup. -/
theorem map_conj_centralizer_singleton_eq_of_relIndex_eq_two
    {b : GL (Fin 2) R}
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C) (hi : C.relIndex H = 2)
    {x : GL (Fin 2) R} (hx : MulAut.conj b x ∈ H)
    (ht : trace (x : Matrix (Fin 2) (Fin 2) R) ≠ 0)
    (hns : (x : Matrix (Fin 2) (Fin 2) R) ∉ Set.range (Matrix.scalar (Fin 2))) :
    (centralizer {x}).map (MulAut.conj b : GL (Fin 2) R →* _) = C := by
  rw [MulEquiv.map_centralizer, Set.image_singleton]
  apply centralizer_singleton_eq_of_relIndex_eq_two hC hi hx
  · rwa [MulAut.conj_apply, Units.val_mul, Units.val_mul, trace_units_conj]
  · rw [← GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hns ⊢
    exact mt (MulEquivClass.apply_mem_center_iff (MulAut.conj b)).mp hns

end Subgroup
