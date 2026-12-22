/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Grading
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Nonequivariant
import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
import TauCeti.Algebra.Module.GradedModule.Span

/-!
# Rectangular Schur generators over the equivariant coefficient ring

The Schur classes indexed by diagrams in the `a × (N-a)` rectangle generate the circle
algebra over `R[e₁, …, e_N]`, for every commutative ring `R` and `a ≤ N`.
In particular the algebra is finite over its equivariant coefficient ring.

The zero-parameter Schur basis supplies generators modulo the positive-degree parameters.
Graded Nakayama lifts these generators: the Chern grading is bounded below and the Schur
classes are homogeneous. The argument proves generation without assuming freeness or
flatness of the equivariant algebra. Linear independence and the trace pairing are separate
questions.

The Chern presentation and rectangular Schur classes follow H. Wu, *Equivariant colored
sl(N)-homology for links*, arXiv:1002.2662v2, §2.3. The lifting argument uses the bounded-below
graded Nakayama theorem in `TauCeti.Algebra.Module.GradedModule.Nakayama.Basic`.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial

variable (R : Type*) [CommRing R] (N a : ℕ)

private def zeroProjection : CircleAlgebra R N a →ₐ[R] Nonequivariant R N a :=
  (Ideal.Quotient.mkₐ R (specializationIdeal a (fun _ : Fin N ↦ (0 : R)))).comp
    (polynomialEquiv R N a).toAlgHom

@[simp] private theorem zeroProjection_schur (μ : YoungDiagram) :
    zeroProjection R N a (schur R N a μ) =
      Specialization.schur a (fun _ : Fin N ↦ (0 : R)) μ := by
  simp [zeroProjection, Specialization.schur_eq_mk]

private theorem symm_specializationRelation (i : Fin N) :
    (polynomialEquiv R N a).symm (specializationRelation a (fun _ : Fin N ↦ (0 : R)) i) =
      e (R := R) (a := a) i := by
  apply (polynomialEquiv R N a).injective
  simp [specializationRelation_def, parameterMap_X]

/-- Killing the equivariant parameters kills only positive-degree scalar multiples. -/
private theorem mem_positive_smul_top_of_zeroProjection_eq_zero {z : CircleAlgebra R N a}
    (hz : zeroProjection R N a z = 0) :
    z ∈ (⨆ (i : ℤ) (_ : 0 < i), coefficientGrading R N i) •
      (⊤ : Submodule R (CircleAlgebra R N a)) := by
  classical
  have hp : polynomialEquiv R N a z ∈ specializationIdeal a (fun _ : Fin N ↦ (0 : R)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [specializationIdeal_eq_span] at hp
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
  rw [← (polynomialEquiv R N a).symm_apply_apply z, ← hq, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [smul_eq_mul, map_mul, symm_specializationRelation]
  have hi : (X i : MvPolynomial (Fin N) R) ∈
      ⨆ (d : ℤ) (_ : 0 < d), coefficientGrading R N d :=
    Submodule.mem_iSup_of_mem (2 * (i.val + 1 : ℤ))
      (Submodule.mem_iSup_of_mem (by omega : 0 < 2 * (i.val + 1 : ℤ))
        (isWeightedHomogeneous_X R _ i))
  have hm : (X i : MvPolynomial (Fin N) R) • (polynomialEquiv R N a).symm (q i) =
      (polynomialEquiv R N a).symm (q i) * e (R := R) (a := a) i := by
    rw [e_def]
    exact (Algebra.smul_def (A := CircleAlgebra R N a) (X i) _).trans
      (mul_comm (algebraMap (MvPolynomial (Fin N) R) (CircleAlgebra R N a) (X i))
        ((polynomialEquiv R N a).symm (q i)))
  rw [← hm]
  exact Submodule.smul_mem_smul hi Submodule.mem_top

private theorem mem_span_sup_positive_smul_top (ha : a ≤ N) (z : CircleAlgebra R N a) :
    z ∈ (Submodule.span (MvPolynomial (Fin N) R)
      (Set.range fun μ : Set.Iic (YoungDiagram.rect a (N - a)) ↦ schur R N a μ)).restrictScalars R ⊔
      (⨆ (i : ℤ) (_ : 0 < i), coefficientGrading R N i) •
        (⊤ : Submodule R (CircleAlgebra R N a)) := by
  classical
  let b := Nonequivariant.schurBasis R N a ha
  let q := b.repr (zeroProjection R N a z)
  let y : CircleAlgebra R N a := ∑ μ, q μ • schur R N a μ
  have hy : y ∈ Submodule.span (MvPolynomial (Fin N) R)
      (Set.range fun μ : Set.Iic (YoungDiagram.rect a (N - a)) ↦ schur R N a μ) := by
    exact Submodule.sum_mem _ fun μ _ ↦
      Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
  have hzy : zeroProjection R N a (z - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa only [y, map_sum, map_smul, zeroProjection_schur,
      ← Nonequivariant.schurBasis_apply R N a ha] using (b.sum_repr _).symm
  exact Submodule.mem_sup.mpr ⟨y, hy, z - y,
    mem_positive_smul_top_of_zeroProjection_eq_zero R N a hzy, by abel⟩

/-- The prescribed rectangular Schur classes span the equivariant circle algebra over
its full polynomial coefficient ring. No field, characteristic or flatness assumption is needed. -/
theorem span_range_schur_eq_top (ha : a ≤ N) :
    Submodule.span (MvPolynomial (Fin N) R)
      (Set.range fun μ : Set.Iic (YoungDiagram.rect a (N - a)) ↦ schur R N a μ) = ⊤ := by
  have : SetLike.GradedSMul (coefficientGrading R N)
      (InternalGrading.ofDecomposition (grading R N a)).piece := by
    simpa only [InternalGrading.ofDecomposition_piece] using
      (inferInstance : SetLike.GradedSMul (coefficientGrading R N) (grading R N a))
  apply InternalGrading.eq_top_of_piece_le_sup_positive_smul_top
    (coefficientGrading R N) _ (G := InternalGrading.ofDecomposition (grading R N a))
    (b := 0)
  · apply InternalGrading.isHomogeneous_span_of_gradedSMul (coefficientGrading R N)
    rintro _ ⟨μ, rfl⟩
    refine ⟨2 * μ.val.card, ?_⟩
    rw [InternalGrading.ofDecomposition_piece]
    exact schur_mem_grading R N a μ
      (YoungDiagram.le_rect_iff.mp μ.property).2
  · simpa only [InternalGrading.ofDecomposition_piece] using
      (fun p hp ↦ grading_eq_bot_of_neg R N a (d := p) hp)
  · exact fun _ _ _ ↦ mem_span_sup_positive_smul_top R N a ha _

/-- The equivariant circle algebra is finite over the polynomial coefficient ring. -/
instance [ha : Fact (a ≤ N)] :
    Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N a) :=
  Module.Finite.of_fg_top (Submodule.fg_def.mpr
    ⟨_, Set.finite_range _, span_range_schur_eq_top R N a ha.out⟩)

end TauCeti.CircleAlgebra
