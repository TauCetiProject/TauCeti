/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.TypeOne.Category

/-!
# Pivotal dimensions of positive-K representations

For a positive real parameter, all eigenvalues of K⁻¹ on a type-1 representation are positive
real numbers. Its pivotal dimension is their sum, and is positive for every nonzero object.
-/

public noncomputable section

namespace TauCeti.UqSl2

variable {q : ℂ} [Fact (q ≠ 0)] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V] [FiniteDimensional ℂ V]

omit [Fact (q ≠ 0)] in
/-- The trace of K⁻¹ on a finite type-1 representation is a sum of reciprocal integral powers
of q, indexed by a basis of the actual representation. -/
theorem IsTypeOne.exists_trace_kInv_eq_sum (hV : IsTypeOne q V) :
    ∃ n : Fin (Module.finrank ℂ V) → ℤ,
      LinearMap.trace ℂ V (Algebra.lsmul ℂ ℂ V (kInv q)) = ∑ i, q ^ (-n i) := by
  classical
  obtain ⟨b, wt, hb⟩ := hV.exists_basis_mem_weightSpace
  have hwt (i) : ∃ n : ℤ, q ^ n = wt i := hV.mem_of_mem_weightSpace (hb i) (b.ne_zero i)
  choose n hn using hwt
  refine ⟨n, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.repr (kInv q • b i) i = q ^ (-n i)
  rw [kInv_smul_of_mem_weightSpace (hb i), map_smul, Module.Basis.repr_self]
  simp [← hn i]

omit [Fact (q ≠ 0)] in
/-- Every nonzero finite type-1 representation at a positive real parameter has strictly
positive real trace of K⁻¹. No genericity or classification hypothesis is needed. -/
theorem IsTypeOne.exists_pos_trace_kInv [Nontrivial V] (hV : IsTypeOne q V)
    (hq : q.im = 0) (hpos : 0 < q.re) :
    ∃ d : ℝ, 0 < d ∧ LinearMap.trace ℂ V (Algebra.lsmul ℂ ℂ V (kInv q)) = (d : ℂ) := by
  classical
  obtain ⟨n, hn⟩ := hV.exists_trace_kInv_eq_sum
  let d : ℝ := ∑ i, q.re ^ (-n i)
  have hd : 0 < d := Finset.sum_pos (fun i _ => zpow_pos hpos (-n i))
    ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  have hreal : q = (q.re : ℂ) := by apply Complex.ext <;> simp [hq]
  refine ⟨d, hd, ?_⟩
  rw [hn]
  conv_lhs => rw [hreal]
  simp only [← Complex.ofReal_zpow, ← Complex.ofReal_sum]
  rfl

open CategoryTheory MonoidalCategory

/-- Every nonzero positive-K object at a positive real parameter has positive real pivotal
dimension in the inherited spherical category. -/
theorem TypeOne.exists_pos_quantumDim (X : TypeOne q) [Nontrivial X.obj]
    (hdenom : q - q⁻¹ ≠ 0) (hq : q.im = 0) (hpos : 0 < q.re) :
    letI := UqSl2.rigidCategory q
    letI := UqSl2.pivotalCategory q
    letI := UqSl2.sphericalCategory q hdenom
    letI := TypeOne.rigidCategory q
    letI := TypeOne.pivotalCategory q
    letI := TypeOne.sphericalCategory q hdenom
    ∃ d : ℝ, 0 < d ∧ quantumDim X = (d : ℂ) • 𝟙 (𝟙_ (TypeOne q)) := by
  let := UqSl2.rigidCategory q
  let := UqSl2.pivotalCategory q
  let := UqSl2.sphericalCategory q hdenom
  let := TypeOne.rigidCategory q
  let := TypeOne.pivotalCategory q
  let := TypeOne.sphericalCategory q hdenom
  obtain ⟨d, hd, htrace⟩ := IsTypeOne.exists_pos_trace_kInv (V := X.obj) X.property hq hpos
  refine ⟨d, hd, ?_⟩
  rw [quantumDim_eq_rightDim]
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.rightDim_hom]
  change rightDim X.obj = (d : ℂ) • 𝟙 (𝟙_ (FiniteHopfModuleCat ℂ (UqSl2 q)))
  rw [← rightTrace_id, UqSl2.rightTrace_eq_smul, FiniteHopfModuleCat.hom_hom_id,
    LinearMap.restrictScalars_id, LinearMap.comp_id, htrace]

end TauCeti.UqSl2
