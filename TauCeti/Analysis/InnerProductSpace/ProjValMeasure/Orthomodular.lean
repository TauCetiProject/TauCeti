/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Orthomodular
public import TauCeti.Order.Orthomodular.Probability
import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional.CompletelyAdditive

/-!
# Orthomodular Borel measures induced by projection-valued measures

A real projection-valued measure `P : TauCeti.ProjValMeasure ℝ H` whose spectral projections all
lie in a concrete von Neumann algebra `M : VonNeumannAlgebra H` induces a normalized Borel measure
`TauCeti.ProjValMeasure.toOrthomodularBorelMeasure` valued in the σ-orthomodular poset
`M.Projection`.

## References

* G. W. Mackey, *Mathematical Foundations of Quantum Mechanics*, W. A. Benjamin, 1963.
* V. S. Varadarajan, *Geometry of Quantum Theory*, 2nd ed., Springer, 1985.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 2002.
-/

public section

open scoped InnerProductSpace

universe u

namespace TauCeti.ProjValMeasure

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def projOfMeasurable (P : ProjValMeasure ℝ H)
    {M : VonNeumannAlgebra H} (hP : ∀ E hE, P.proj E hE ∈ M)
    (E : Set ℝ) (hE : MeasurableSet E) : M.Projection :=
  ⟨P.proj E hE, P.isStarProjection_proj E hE, hP E hE⟩

private theorem coe_projOfMeasurable (P : ProjValMeasure ℝ H)
    {M : VonNeumannAlgebra H} (hP : ∀ E hE, P.proj E hE ∈ M)
    (E : Set ℝ) (hE : MeasurableSet E) :
    ((projOfMeasurable P hP E hE : M.Projection) : H →L[ℂ] H) = P.proj E hE :=
  (rfl)

private theorem projOfMeasurable_iUnion (P : ProjValMeasure ℝ H)
    {M : VonNeumannAlgebra H} (hP : ∀ E hE, P.proj E hE ∈ M)
    (E : ℕ → Set ℝ) (hE : ∀ n, MeasurableSet (E n))
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    projOfMeasurable P hP (⋃ n, E n) (MeasurableSet.iUnion hE) =
      ⨆ n, projOfMeasurable P hP (E n) (hE n) := by
  have hortho : Pairwise fun i j ↦
      ((projOfMeasurable P hP (E i) (hE i) : H →L[ℂ] H) *
        projOfMeasurable P hP (E j) (hE j)) = 0 := fun i j hij ↦ by
    simp only [coe_projOfMeasurable]
    exact P.proj_mul_eq_zero_of_disjoint (hE i) (hE j) (hdisj hij)
  refine VonNeumannAlgebra.Projection.ext (ContinuousLinearMap.ext fun ξ ↦
    ext_inner_left ℂ fun η ↦ ?_)
  have h1 := (P.hasSum_proj_of_pairwise_disjoint hE hdisj ξ).mapL (innerSL ℂ η)
  have h2 := (M.isNormalFunctional_innerLinearMap η ξ).hasSum_iSup hortho
  simp only [innerSL_apply_apply] at h1
  simp only [VonNeumannAlgebra.innerLinearMap_apply, coe_projOfMeasurable] at h2
  rw [coe_projOfMeasurable]
  exact h1.unique h2

/-- Convert a real projection-valued measure taking values in a concrete von Neumann algebra `M`
into an orthomodular Borel measure valued in the projection lattice `M.Projection`. -/
noncomputable def toOrthomodularBorelMeasure (P : ProjValMeasure ℝ H)
    {M : VonNeumannAlgebra H} (hP : ∀ E hE, P.proj E hE ∈ M) :
    OrthomodularBorelMeasure M.Projection where
  apply := projOfMeasurable P hP
  apply_empty' := VonNeumannAlgebra.Projection.ext
    (P.proj_empty.trans VonNeumannAlgebra.Projection.coe_bot.symm)
  apply_univ' := VonNeumannAlgebra.Projection.ext
    (P.proj_univ.trans VonNeumannAlgebra.Projection.coe_top.symm)
  isOrtho_of_disjoint' hE hF hEF :=
    isOrtho_def.2 (VonNeumannAlgebra.Projection.le_compl_iff_mul_eq_zero.2
      (P.proj_mul_eq_zero_of_disjoint hE hF hEF))
  isLUB_iUnion' E hE hdisj := by
    rw [projOfMeasurable_iUnion P hP E hE hdisj]
    exact isLUB_iSup

@[simp]
theorem coe_toOrthomodularBorelMeasure_apply (P : ProjValMeasure ℝ H)
    {M : VonNeumannAlgebra H} (hP : ∀ E hE, P.proj E hE ∈ M)
    (E : Set ℝ) (hE : MeasurableSet E) :
    ((P.toOrthomodularBorelMeasure hP |>.apply E hE : M.Projection) : H →L[ℂ] H) = P.proj E hE :=
  (rfl)

end TauCeti.ProjValMeasure
