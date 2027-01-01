/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Algebra.CentralSimple.MaximalEtale.Representatives
import TauCeti.Algebra.CentralSimple.ReducedCharpoly.Separable
import TauCeti.MeasureTheory.Measure.Matrix.Charpoly.Discriminant

/-!
# Almost every element has separable reduced characteristic polynomial

Let `K` be a locally compact, second countable, nondiscrete topological field and `A` a central
simple algebra over `K`. For additive Haar measure, almost every `a : A` has separable reduced
characteristic polynomial (`MeasureTheory.Measure.ae_separable_reducedCharpoly`). In other words,
the elements of `A` that are not regular semisimple are a null set. It follows that almost every
element of `A` is conjugate into exactly one member of a set of representatives of the conjugacy
classes of maximal étale subalgebras
(`TauCeti.Algebra.IsMaximalEtaleTransversal.ae_existsUnique_smul_mem`).

The elements whose reduced characteristic polynomial is not separable are those at which the
discriminant of the matrix in a splitting of `A` vanishes. This matrix is a `K`-linear function of
the element, and some element of `A` has separable reduced characteristic polynomial, so the
discriminant is nonzero almost everywhere
(`MeasureTheory.Measure.ae_discr_affineMap_apply_ne_zero`).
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
central simple algebra over a nondiscrete, locally compact, second countable field, for additive
Haar measure, has separable reduced characteristic polynomial. -/
theorem ae_separable_reducedCharpoly (μ : Measure A) [μ.IsAddHaarMeasure] :
    ∀ᵐ a ∂μ, (reducedCharpoly K A a).Separable := by
  let L := SeparableClosure K
  let e : L ⊗[K] A ≃ₐ[L] _ := sepClosureSplitting K A
  -- The matrix of `a` in the splitting `e` is a `K`-linear function of `a`.
  let F : A →ₗ[K] Matrix (Fin (deg K A)) (Fin (deg K A)) L :=
    e.toLinearMap.restrictScalars K ∘ₗ
      (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).toLinearMap
  have hF (a : A) : (F.toAffineMap a).discr ≠ 0 ↔ (reducedCharpoly K A a).Separable := by
    have hFa : F.toAffineMap a = e (1 ⊗ₜ a) := by simp [F]
    rw [hFa, discr_ne_zero_iff_separable_reducedCharpoly]
  obtain ⟨a₀, ha₀⟩ := exists_separable_reducedCharpoly K A
  exact (ae_discr_affineMap_apply_ne_zero μ .rfl F.toAffineMap ((hF a₀).2 ha₀)).mono
    fun a ↦ (hF a).1

end MeasureTheory.Measure

/-- Let `S` be a transversal for the maximal étale subalgebras of a central simple algebra `A` over
a nondiscrete, locally compact, second countable field. Almost every element of `A`, for additive
Haar measure, is conjugate, by a unit of `A`, to an element of exactly one member of `S`. -/
theorem TauCeti.Algebra.IsMaximalEtaleTransversal.ae_existsUnique_smul_mem
    {S : Set (Subalgebra K A)} (hS : IsMaximalEtaleTransversal S) (μ : Measure A)
    [μ.IsAddHaarMeasure] :
    ∀ᵐ a ∂μ, ∃! F, F ∈ S ∧ ∃ u : ConjAct Aˣ, u • a ∈ F :=
  (Measure.ae_separable_reducedCharpoly K μ).mono fun _ ha ↦ hS.existsUnique_smul_mem ha
