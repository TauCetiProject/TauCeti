/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minkowski
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.IntegralLattice.Index
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Gram

/-!
# Short vectors in positive definite integral lattices

The cube inscribed in the unit ball gives a version of Minkowski's second theorem
with an integer constant. In rank `m`, the product of the squared minima is at most
`m ^ m * det L`. Integrality turns this into a bound on each minimum separately.

If the rational space also carries an action of a division ring `E` of characteristic zero,
`IsPosDef.exists_basis_mem_norm_le` extracts an `E`-basis from the vectors realizing the
minima. The extraction uses the same spanning-set argument as
`TauCeti.FramedHermitianSpace.exists_basis_traceCoords_sq_le_of_minima`.
`IsPosDef.relIndex_span_sq_le_prod_norm` then controls the index of the integral span
of a rational basis by Hadamard's inequality.

The application to Hermitian lattices follows the independent-vector step of Pila and Tsimerman,
*The André–Oort conjecture for the moduli space of Abelian surfaces*, Lemma 3.7.
-/

public section

open Module

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- A positive definite integral lattice contains a basis over any division ring of
characteristic zero acting on the ambient rational space, with squared lengths bounded in terms
of its rank and determinant. The lattice need not be stable under the action. -/
theorem IsPosDef.exists_basis_mem_norm_le (E : Type*) [DivisionRing E] [CharZero E] [Module E V]
    (hL : L.IsPosDef) :
    ∃ b : Basis (Fin (finrank E V)) E V, ∀ i, b i ∈ L.carrier ∧
      L.norm (b i) ≤ (finrank ℚ V : ℚ) ^ finrank ℚ V * L.determinant := by
  classical
  have := L.finiteDimensional
  have := Module.Finite.of_restrictScalars_finite ℚ E V
  obtain ⟨x, hx, hn⟩ := hL.isPosSemidef.exists_linearIndependent_integralNorm_eq_successiveMinimum
  have hQ : LinearIndependent ℚ (L.carrier.subtype ∘ x) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp (hx.map' _ (Submodule.ker_subtype _))
  have hs := Submodule.span_eq_top_of_span_eq_top ℚ E _
    (hQ.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, L.finrank_carrier]))
  let b := Basis.ofSpan hs.ge
  let e := b.indexEquiv (finBasis E V)
  refine ⟨b.reindex e, fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := Basis.ofSpan_subset hs.ge (Set.mem_range_self (e.symm i))
  rw [Basis.reindex_apply, ← hj, Function.comp_apply, Submodule.subtype_apply]
  refine ⟨(x j).property, ?_⟩
  rw [← L.integralNorm_cast, hn, ← L.finrank_carrier]
  exact_mod_cast hL.successiveMinimum_le_finrank_pow_mul_determinant j

/-- **Hadamard's bound for the index of a short family.** The square of the index
of the integral span of a rational basis in the lattice is at most the product of the
squared lengths. The index is finite since the basis spans the rational space. -/
theorem IsPosDef.relIndex_span_sq_le_prod_norm (hL : L.IsPosDef) {ι : Type*} [Fintype ι]
    (b : Basis ι ℚ V) (hb : ∀ i, b i ∈ L.carrier) :
    ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.carrier.toAddSubgroup : ℚ) ^ 2 ≤
      ∏ i, L.norm (b i) := by
  classical
  have hi (i j : ι) := L.form_mem_one ⟨b i, hb i⟩ ⟨b j, hb j⟩
  let M := ofBasis b L.form L.isSymm hi
  let c := ofBasis.basis b L.form L.isSymm hi
  have hf : M.form = L.form := ofBasis_form ..
  have hc : M.carrier = Submodule.span ℤ (Set.range b) := ofBasis_carrier ..
  have hM : M.IsPosDef := by rwa [IsPosDef, hf]
  have hle : M.carrier ≤ L.carrier := by
    rw [hc]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  have hd := M.determinant_eq_mul_relIndex_sq L hf hle
  rw [hc] at hd
  have hg := ((M.isPosDef_iff_posDef_map_gramMatrix (K := ℝ) c).mp hM).posSemidef.det_le_prod_diag
  have hdet : M.determinant ≤ ∏ i, M.gramMatrix c i i := by
    rw [M.determinant_eq_gramDet c, gramDet_def, ← Int.cast_le (R := ℝ), Int.cast_det,
      Int.cast_prod]
    exact hg
  have h := (le_mul_of_one_le_left (sq_nonneg _)
    (Int.add_one_le_of_lt hL.determinant_pos)).trans (hd.ge.trans hdet)
  have he (i : ι) : (M.gramMatrix c i i : ℚ) = L.norm (b i) := by
    rw [M.intCast_gramMatrix_apply, hf, norm_apply]
    exact congrArg₂ (fun x y ↦ L.form x y) (ofBasis.coe_basis b L.form L.isSymm hi i)
      (ofBasis.coe_basis b L.form L.isSymm hi i)
  simp_rw [← he]
  exact_mod_cast h

end TauCeti.IntegralLattice
