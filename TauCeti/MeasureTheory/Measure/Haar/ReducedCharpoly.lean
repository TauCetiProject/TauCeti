/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Algebra.CentralSimple.MaximalEtale.Representatives
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.CentralSimple.ReducedCharpoly.Separable
import TauCeti.MeasureTheory.Measure.Haar.ZeroLocus
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Almost every element has separable reduced characteristic polynomial

Let `K` be a locally compact, second countable, nondiscrete topological field and `A` a central
simple algebra over `K`. For additive Haar measure, almost every `a : A` has separable reduced
characteristic polynomial (`MeasureTheory.Measure.ae_separable_reducedCharpoly`). In other words,
the elements of `A` that are not regular semisimple are a null set. It follows that almost every
element of `A` is conjugate into exactly one member of a set of representatives of the conjugacy
classes of maximal étale subalgebras (`TauCeti.Algebra.IsMaximalEtaleTransversal.ae_existsUnique`).

The elements whose reduced characteristic polynomial is not separable are those at which the
discriminant of the matrix in a splitting of `A` vanishes. A `K`-linear functional of this
discriminant is a polynomial over `K` in linear coordinates on `A`
(`Matrix.exists_eval_eq_linearMap_discr`). It can be chosen to be nonzero, because some element of
`A` has separable reduced characteristic polynomial, and the zero locus of a nonzero polynomial is
null (`MvPolynomial.measure_setOf_eval_eq_zero`).
-/

public section

open Module TauCeti.Algebra

open scoped TensorProduct Topology

open MeasureTheory

variable {K A : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] [SecondCountableTopology K] [T1Space K] [(𝓝[≠] (0 : K)).NeBot]
  [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
  [TopologicalSpace A] [IsModuleTopology K A] [MeasurableSpace A] [BorelSpace A]

namespace MeasureTheory.Measure

variable (K) in
/-- **The elements that are not regular semisimple are a null set.** Almost every element of a
central simple algebra over a nondiscrete locally compact field, for additive Haar measure, has
separable reduced characteristic polynomial. -/
theorem ae_separable_reducedCharpoly (μ : Measure A) [μ.IsAddHaarMeasure] :
    ∀ᵐ a ∂μ, (reducedCharpoly K A a).Separable := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : IsTopologicalAddGroup A := IsModuleTopology.isTopologicalAddGroup K A
  let L := SeparableClosure K
  let e : L ⊗[K] A ≃ₐ[L] _ := sepClosureSplitting K A
  -- A functional `f` of the discriminant is a nonzero polynomial `q` in the coordinates of `A`.
  obtain ⟨a₀, ha₀⟩ := exists_separable_reducedCharpoly K A
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K
    ((discr_ne_zero_iff_separable_reducedCharpoly e a₀).2 ha₀)
  let b := finBasis K A
  obtain ⟨q, hq⟩ := Matrix.exists_eval_eq_linearMap_discr (R := K)
    (0 : Matrix (Fin (deg K A)) (Fin (deg K A)) L)
    ((e.toLinearMap.restrictScalars K) ∘ₗ
      (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).toLinearMap ∘ₗ
      b.equivFun.symm.toLinearMap) f
  have hq' (a : A) : MvPolynomial.eval (b.equivFun a) q = f (e (1 ⊗ₜ a)).discr := by
    rw [hq]
    simp
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hf (by rw [← hq', map_zero])
  -- Transport the zero locus of `q` from the coordinate space to `A`.
  let E : A ≃L[K] (_ → K) := b.equivFun.toContinuousLinearEquivOfIsModuleTopology
  have hE (a : A) : E a = b.equivFun a := by simp [E]
  have : (μ.map E).IsAddHaarMeasure := E.isAddHaarMeasure_map μ
  have h0 := MvPolynomial.measure_setOf_eval_eq_zero (μ.map E) q hq0
  rw [Measure.map_apply E.continuous.measurable
    (isClosed_eq (MvPolynomial.continuous_eval q) continuous_const).measurableSet] at h0
  refine ae_iff.2 (measure_mono_null (fun a ha ↦ ?_) h0)
  have hdiscr := not_imp_comm.1 (discr_ne_zero_iff_separable_reducedCharpoly e a).1 ha
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hE, hq', hdiscr, map_zero]

end MeasureTheory.Measure

/-- Let `S` be a transversal for the maximal étale subalgebras of a central simple algebra `A` over
a nondiscrete locally compact field. Almost every element of `A`, for additive Haar measure, is
conjugate, by a unit of `A`, to an element of exactly one member of `S`. -/
theorem TauCeti.Algebra.IsMaximalEtaleTransversal.ae_existsUnique {S : Set (Subalgebra K A)}
    (hS : IsMaximalEtaleTransversal S) (μ : Measure A) [μ.IsAddHaarMeasure] :
    ∀ᵐ a ∂μ, ∃! F, F ∈ S ∧ ∃ u : ConjAct Aˣ, u • a ∈ F :=
  (Measure.ae_separable_reducedCharpoly K μ).mono fun _ ha ↦ hS.existsUnique_smul_mem ha
