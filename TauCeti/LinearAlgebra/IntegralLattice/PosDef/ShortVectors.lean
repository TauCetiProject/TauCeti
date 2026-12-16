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
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Short vectors in positive definite integral lattices

The cube inscribed in the unit ball gives a version of Minkowski's second theorem
with an integer constant. In rank `m`, the product of the squared minima is at most
`m ^ m * det L`. Integrality turns this into a bound on each minimum separately.

If the rational space also carries an action of a field `E` extending the rational scalars,
`IsPosDef.exists_basis_mem_norm_le` extracts an `E`-basis from the vectors realizing the
minima. The extraction uses the same spanning-set argument as
`TauCeti.FramedHermitianSpace.exists_basis_traceCoords_sq_le_of_minima`.
`IsPosDef.relIndex_span_sq_le_prod_norm` then controls the index of the integral span
of a rational basis by Hadamard's inequality.

The application to Hermitian lattices follows the independent-vector step of Pila and Tsimerman,
*The André–Oort conjecture for the moduli space of Abelian surfaces*, Lemma 3.7.
-/

public section

open Module MeasureTheory

namespace TauCeti.IntegralLattice

private lemma four_pow_mul_Gamma_sq_le (m : ℕ) :
    (4 : ℝ) ^ m * Real.Gamma (m / 2 + 1) ^ 2 ≤ (m : ℝ) ^ m * Real.pi ^ m := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp [Real.Gamma_one]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hΓ : 0 < Real.Gamma (m / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h := EuclideanSpace.two_mul_div_sqrt_card_pow_le_volume_real_ball
    (0 : EuclideanSpace ℝ (Fin m)) zero_le_one
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity), mul_one, div_pow,
    div_le_div_iff₀ (by positivity) hΓ] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, pow_right_comm (2 : ℝ), pow_right_comm (√Real.pi),
    pow_right_comm (√(m : ℝ)), Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity),
    mul_comm (Real.pi ^ m)] at hs
  norm_num at hs
  exact hs

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- Minkowski's second theorem with the elementary constant from the inscribed cube.
The minima here are squared lengths. -/
theorem IsPosDef.prod_successiveMinimum_le_finrank_pow_mul_determinant (hL : L.IsPosDef) :
    (∏ i, (L.successiveMinimum i : ℤ)) ≤ (finrank ℤ L : ℤ) ^ finrank ℤ L * L.determinant := by
  have hd : (0 : ℝ) ≤ L.determinant := by exact_mod_cast hL.determinant_pos.le
  have h := hL.prod_successiveMinimum_mul_pi_pow_le.trans
    (mul_le_mul_of_nonneg_right (four_pow_mul_Gamma_sq_le (finrank ℤ L)) hd)
  rw [mul_right_comm _ (Real.pi ^ _)] at h
  exact_mod_cast le_of_mul_le_mul_right h (by positivity)

/-- Each squared minimum satisfies the product bound since all the other minima
are positive integers. -/
theorem IsPosDef.successiveMinimum_le_finrank_pow_mul_determinant (hL : L.IsPosDef)
    (i : Fin (finrank ℤ L)) :
    (L.successiveMinimum i : ℤ) ≤ (finrank ℤ L : ℤ) ^ finrank ℤ L * L.determinant := by
  refine le_trans ?_ hL.prod_successiveMinimum_le_finrank_pow_mul_determinant
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (by positivity)
    (Finset.one_le_prod₀ fun j _ ↦ by exact_mod_cast hL.successiveMinimum_pos j)

/-- A positive definite integral lattice contains a basis over any extension field acting
on the ambient rational space, with squared lengths bounded in terms of its rank and
determinant. No stability of the lattice under the field action is needed. -/
theorem IsPosDef.exists_basis_mem_norm_le (E : Type*) [Field E] [Module E V]
    [Algebra ℚ E] [IsScalarTower ℚ E V] (hL : L.IsPosDef) :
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
