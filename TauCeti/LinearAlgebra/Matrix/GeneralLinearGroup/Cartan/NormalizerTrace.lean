/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus.Normalizer
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.GroupTheory.Index.Two
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.Algebra.Ring.Card
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Trace and rigidity in Cartan normalizers of GL₂

Let R be a commutative ring without zero divisors. In a subgroup of GL₂(R)
containing a self-centralizing subgroup of index two, the other coset
has trace zero. Indeed, every square belongs to the subgroup of index two, and
Cayley–Hamilton shows that anything commuting with the square of a matrix of
nonzero trace also commutes with the matrix itself.
Consequently any nonscalar element of nonzero trace determines the self-centralizing
subgroup as its centralizer. We use this to prove the Cartan rigidity result of
J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*
(1972), §2.2, Proposition 14.

The two `Subgroup.map_conj_*` rigidity theorems for tori cover arbitrary choices of basis.
For the split torus it suffices to test the half-Cartan fixing the second coordinate
pointwise. For the nonsplit torus separability supplies a nonscalar of nonzero trace.

We apply the trace criterion to the standard split and nonsplit tori over finite fields.
The scalar-square conclusion follows from
`Matrix.GeneralLinearGroup.mul_self_mem_center_of_trace_eq_zero` in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroTrace`.
-/

public section

open Matrix TauCeti

namespace Subgroup

variable {R : Type*} [CommRing R] [NoZeroDivisors R]
  {C H : Subgroup (GL (Fin 2) R)} {g : GL (Fin 2) R}

/-- Over a commutative ring without zero divisors, if `C` is self-centralizing and
`H ∩ C` has index two in `H`, every element of `H` outside `C` has trace zero. -/
theorem trace_eq_zero_of_relIndex_eq_two
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C) (hi : C.relIndex H = 2)
    (hg : g ∈ H) (hn : g ∉ C) : trace (g : Matrix (Fin 2) (Fin 2) R) = 0 := by
  have hs : g ^ 2 ∈ C := by
    rw [sq, mul_mem_iff_of_relIndex_eq_two hi hg hg]
  rw [← hC] at hs hn
  by_contra ht
  apply hn
  refine mem_centralizer_iff.mpr fun x hx ↦ Units.ext ?_
  have he := congrArg Units.val (mem_centralizer_iff.mp hs x hx)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val,
    sq_eq_trace_smul_sub_det_smul_one_fin_two, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, one_mul, sub_left_inj] at he
  exact smul_right_injective _ ht he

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
    rw [← map_center_eq (MulAut.conj b), ← MulEquiv.toMonoidHom_eq_coe,
      mem_map_equiv, MulEquiv.symm_apply_apply]
    exact hns

end Subgroup

namespace TauCeti

variable {F : Type*} [Field F] {g : GL (Fin 2) F}

/-- Over a finite field with more than two elements, elements normalizing the split
Cartan but outside it have trace zero. -/
theorem trace_eq_zero_of_mem_normalizer_diagonalTorus [Finite F] [Nontrivial Fˣ]
    (hg : g ∈ Subgroup.normalizer (diagonalTorus F 2 : Set (GL (Fin 2) F)))
    (hn : g ∉ diagonalTorus F 2) : trace (g : Matrix (Fin 2) (Fin 2) F) = 0 := by
  rw [normalizer_diagonalTorus_eq_monomialGL] at hg
  exact Subgroup.trace_eq_zero_of_relIndex_eq_two centralizer_diagonalTorus
    (relIndex_diagonalTorus_monomialGL F 2) hg hn

namespace GL2NonSplitTorus

variable {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- The multiplication group of a quadratic extension is self-centralizing in GL₂. -/
theorem centralizer_eq_self :
    Subgroup.centralizer (GL2NonSplitTorus F E : Set (GL (Fin 2) F)) = GL2NonSplitTorus F E := by
  obtain ⟨x, hx⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
  have hx0 : x ≠ 0 := fun h ↦ hx ⟨0, by rw [map_zero, h]⟩
  let u := Units.mk0 x hx0
  have hu : GL2NonSplitTorusHom F E u ∈ GL2NonSplitTorus F E := mem_iff.mpr ⟨u, rfl⟩
  refine le_antisymm ?_ (Subgroup.le_centralizer _)
  exact (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hu)).trans
    (centralizer_gl2NonSplitTorusHom (x := u) hx).le

/-- Over a finite field, elements normalizing the nonsplit Cartan but outside it
have trace zero, including in characteristic two. -/
theorem trace_eq_zero_of_mem_normalizer [Finite F]
    (hg : g ∈ Subgroup.normalizer (GL2NonSplitTorus F E : Set (GL (Fin 2) F)))
    (hn : g ∉ GL2NonSplitTorus F E) : trace (g : Matrix (Fin 2) (Fin 2) F) = 0 :=
  Subgroup.trace_eq_zero_of_relIndex_eq_two centralizer_eq_self relIndex_normalizer hg hn

end GL2NonSplitTorus

end TauCeti

namespace Subgroup

variable {F : Type*} [Field F] {C H : Subgroup (GL (Fin 2) F)}
  {b : GL (Fin 2) F}

/-- **Split Cartan rigidity** (Serre, Proposition 14). Over a field with at least four
elements, if the conjugates of all `diag(a, 1)` lie in an index-two extension of a
self-centralizing subgroup, the corresponding full split Cartan equals that subgroup.
In particular, containment of just the half-Cartan suffices. -/
theorem map_conj_diagonalTorus_eq_of_relIndex_eq_two
    (hC : centralizer (C : Set (GL (Fin 2) F)) = C) (hi : C.relIndex H = 2)
    (hF : 4 ≤ ENat.card F)
    (hhalf : ∀ a : Fˣ, MulAut.conj b (GeneralLinearGroup.diagonal ![a, 1]) ∈ H) :
    (diagonalTorus F 2).map (MulAut.conj b : GL (Fin 2) F →* _) = C := by
  obtain ⟨a, ha, ha2⟩ := exists_ne_zero_sq_ne_one_of_four_le_enatCard hF
  let t : Fin 2 → Fˣ := ![Units.mk0 a ha, 1]
  have hne : t 0 ≠ t 1 := fun h ↦ ha2 (sq_eq_one_iff.mpr (.inl (congrArg Units.val h)))
  rw [← centralizer_diagGL hne]
  apply map_conj_centralizer_singleton_eq_of_relIndex_eq_two hC hi
    (hhalf (Units.mk0 a ha)) _ (notMem_range_scalar_diagGL hne)
  rw [trace_diagGL, Fin.sum_univ_two]
  exact fun h ↦ ha2 (sq_eq_one_iff.mpr (.inr (eq_neg_of_add_eq_zero_left h)))

/-- **Nonsplit Cartan rigidity** (Serre, Proposition 14). A conjugate of the multiplication
group of a separable quadratic field extension contained in an index-two extension of
a self-centralizing subgroup equals that subgroup. -/
theorem map_conj_gl2NonSplitTorus_eq_of_relIndex_eq_two
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra.IsSeparable F E]
    (hC : centralizer (C : Set (GL (Fin 2) F)) = C) (hi : C.relIndex H = 2)
    (hle : (GL2NonSplitTorus F E).map (MulAut.conj b : GL (Fin 2) F →* _) ≤ H) :
    (GL2NonSplitTorus F E).map (MulAut.conj b : GL (Fin 2) F →* _) = C := by
  obtain ⟨x, hx, ht⟩ : ∃ x : E, x ∉ Set.range (algebraMap F E) ∧ Algebra.trace F E x ≠ 0 := by
    obtain ⟨x, hx⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
    by_cases h : Algebra.trace F E x = 0
    · obtain ⟨y, hy⟩ := Algebra.trace_surjective F E 1
      by_cases hy' : y ∈ Set.range (algebraMap F E)
      · obtain ⟨a, rfl⟩ := hy'
        refine ⟨x + algebraMap F E a, ?_, by rw [map_add, h, hy, zero_add]; exact one_ne_zero⟩
        rintro ⟨c, hc⟩
        exact hx ⟨c - a, by rw [map_sub, hc, add_sub_cancel_right]⟩
      · exact ⟨y, hy', hy.trans_ne one_ne_zero⟩
    · exact ⟨x, hx, h⟩
  let u := Units.mk0 x (fun h ↦ ht (by rw [h, map_zero]))
  have hm : GL2NonSplitTorusHom F E u ∈ GL2NonSplitTorus F E :=
    GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩
  rw [← GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom (x := u) hx]
  apply map_conj_centralizer_singleton_eq_of_relIndex_eq_two hC hi
    (hle (mem_map_of_mem _ hm)) _ (GL2NonSplitTorus.notMem_range_scalar_gl2NonSplitTorusHom hx)
  rwa [GL2NonSplitTorus.trace_gl2NonSplitTorusHom, Units.val_mk0]

end Subgroup
