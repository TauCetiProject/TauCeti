/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.NumberTheory.LocalField.GeneralLinear
import TauCeti.NumberTheory.LocalField.QuadraticForm.Compact
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.NumberTheory.LocalField.Units.Shell
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Compact.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Centralizers of elliptic elements of `GL₂` over a local field

Let `F` be a nonarchimedean local field and `γ ∈ GL₂(F)` an elliptic element, that is, one with
irreducible characteristic polynomial. The centralizer of `γ` is compact modulo the centre: the
determinant is an anisotropic quadratic form on the plane `F + F γ`, so its sublevel sets there are
compact. In particular the centralizer has finite volume modulo the powers of a scalar uniformizer.

## Main results

* `TauCeti.isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq`: the elements of the
  centralizer with determinant of a given valuation form a compact set.
* `TauCeti.exists_isCompact_centralizer_subset_zpowers_scalar_mul`: the centralizer is compact
  modulo the powers of a scalar uniformizer.
* `TauCeti.isFiniteMeasure_cutoffMeasure_centralizer`: it has finite volume modulo these powers.

## References

* H. Jacquet, R. P. Langlands, *Automorphic forms on GL(2)*, Lecture Notes in Mathematics 114,
  §15.
-/

public section

open Matrix Polynomial MeasureTheory Measure Set ValuativeRel
open Matrix.GeneralLinearGroup (scalar det)

open scoped Pointwise MatrixGroups

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {γ : GL (Fin 2) F}

/-- **The centralizer of an elliptic element of `GL₂(F)` is compact modulo the centre.** If the
characteristic polynomial of `γ` is irreducible, the elements of the centralizer of `γ` whose
determinant has a given valuation form a compact set. -/
theorem isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq
    (hγ : Irreducible γ.val.charpoly) (n : ℤ) :
    IsCompact {h : GL (Fin 2) F | h ∈ Subgroup.centralizer {γ} ∧
      normalizedValuation F (det h) = .ofAdd n} := by
  -- The determinant of `x + y γ` is an anisotropic quadratic form in `(x, y)`.
  let p (i : Fin 2) : (Fin 2 → F) →ₗ[F] F := LinearMap.proj i
  let Q : QuadraticForm F (Fin 2 → F) :=
    .linMulLin (p 0 + γ.val.trace • p 1) (p 0) + γ.val.det • .linMulLin (p 1) (p 1)
  have hQ_apply (z : Fin 2 → F) :
      Q z = (z 0 + γ.val.trace * z 1) * z 0 + γ.val.det * (z 1 * z 1) := by
    simp [Q, p, add_mul]
  have hQ : Q.Anisotropic := by
    intro z hz
    rw [hQ_apply] at hz
    have h1 : z 1 = 0 := by
      by_contra h1
      refine hγ.not_isRoot_of_natDegree_ne_one (by simp [charpoly_natDegree_eq_dim])
        (x := -(z 0 / z 1)) ?_
      simp only [charpoly_fin_two, IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul,
        eval_C]
      field_simp
      linear_combination hz
    have h0 : z 0 = 0 := by simpa [h1] using hz
    ext i
    fin_cases i <;> simp [h0, h1]
  have hdet (z : Fin 2 → F) : (Matrix.scalar (Fin 2) (z 0) + z 1 • γ.val).det = Q z := by
    rw [hQ_apply]
    simp [det_fin_two, trace_fin_two]
    ring
  have hA := hQ.isCompact_setOf_normalizedAbsoluteValue_apply_le ((Nat.card 𝓀[F] : ℝ) ^ (-n))
  refine (GeneralLinearGroup.isCompact_setOf_val_mem_and_det_mem
    (hA.image (f := fun z ↦ Matrix.scalar (Fin 2) (z 0) + z 1 • γ.val) ?_)
    (isCompact_valuationShell (K := F) n)).of_isClosed_subset ?_ ?_
  · simp only [Matrix.scalar_apply]
    fun_prop
  · exact (Set.isClosed_centralizer _).inter (isClosed_singleton.preimage
      ((TauCeti.continuous_normalizedValuation F).comp GeneralLinearGroup.continuous_det))
  · rintro h ⟨hh, hn⟩
    obtain ⟨x, y, hxy⟩ := (commute_fin_two_iff
      (notMem_range_scalar_of_irreducible_charpoly hγ)).1
      (mem_centralizer_singleton_iff_commute_val.1 hh)
    have hshell : det h ∈ valuationShell F n := by rw [mem_valuationShell, hn, toAdd_ofAdd]
    refine ⟨⟨![x, y], ?_, by simp [hxy]⟩, hshell⟩
    rw [mem_ofPred_eq, ← hdet, ← normalizedAbsoluteValue_of_mem_valuationShell hshell,
      GeneralLinearGroup.val_det_apply, hxy]
    simp

/-- The centralizer of an elliptic element of `GL₂(F)` is contained in the product of the powers of
the scalar matrix `ϖ` with one of its compact subsets. -/
theorem exists_isCompact_centralizer_subset_zpowers_scalar_mul (hγ : Irreducible γ.val.charpoly)
    {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    ∃ C ⊆ (Subgroup.centralizer {γ} : Set (GL (Fin 2) F)), IsCompact C ∧
      (Subgroup.centralizer {γ} : Set (GL (Fin 2) F)) ⊆
        (Subgroup.zpowers (scalar (Fin 2) ϖ) : Set (GL (Fin 2) F)) * C :=
  exists_isCompact_subset_zpowers_scalar_mul hϖ
    (fun _ ha _ hg ↦ mul_mem (zpowers_scalar_le_centralizer ϖ _ ha) hg)
    (isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ)

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

/-- **The centralizer of an elliptic element of `GL₂(F)` has finite volume modulo the
powers of a scalar uniformizer.** -/
theorem isFiniteMeasure_cutoffMeasure_centralizer (hγ : Irreducible γ.val.charpoly) {ϖ : Fˣ}
    (hϖ : IsUniformizer F ϖ) (ν : Measure (Subgroup.centralizer {γ})) [ν.IsHaarMeasure] :
    IsFiniteMeasure (((Subgroup.zpowers (scalar (Fin 2) ϖ)).subgroupOf
      (Subgroup.centralizer {γ})).cutoffMeasure ν) := by
  have := discreteTopology_zpowers_scalar (Fin 2) hϖ
  have hcl : IsClosed (Subgroup.centralizer {γ} : Set (GL (Fin 2) F)) := isClosed_centralizer _
  have := hcl.locallyCompactSpace
  have := Subgroup.discreteTopology_subgroupOf (Subgroup.zpowers (scalar (Fin 2) ϖ))
    (Subgroup.centralizer {γ})
  obtain ⟨C, hCT, hC, hTC⟩ := exists_isCompact_centralizer_subset_zpowers_scalar_mul hγ hϖ
  refine Subgroup.isFiniteMeasure_cutoffMeasure_of_isCompact _
    (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC) (eq_univ_iff_forall.2 fun h ↦ ?_)
  obtain ⟨g, hg, c, hc, hgc⟩ := hTC h.property
  exact ⟨⟨g, zpowers_scalar_le_centralizer ϖ _ hg⟩, hg, ⟨c, hCT hc⟩, hc, Subtype.ext hgc⟩

end TauCeti
