/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Negative.TensorSections
public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
import TauCeti.AlgebraicGeometry.WeilDivisor.Sigma
import Mathlib.Data.Finsupp.Multiset

/-!
# Negative tensor twists with varying rank

On a disjoint union of preconnected curves, a bundle can have a different model fibre on
each summand. Suppose its holomorphic section space on each summand is finite-dimensional.
For an effective Weil divisor of positive degree on each summand, sufficiently high negative
twists then have only the zero family of holomorphic sections. The bound is independent of
the order in which the divisor points are listed.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold TensorProduct Topology

namespace TauCeti

open AlgebraicGeometry WeilDivisor

/-- Suppose each bundle on a disjoint union of preconnected curves has a finite-dimensional
space of holomorphic sections on its summand. Then high negative twists by an effective
divisor of positive degree on every summand have only the zero section. The ranks may vary.
For compact Hausdorff curves and holomorphic bundles, finite-dimensionality of the section
spaces follows from `ContMDiffSection.instFiniteDimensionalHolomorphic`. -/
theorem eventually_subsingleton_negDivisorTwist_sigma
    {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
    [∀ i, PreconnectedSpace (X i)] [∀ i, DecidableEq (X i)]
    (F : ι → Type*) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    [∀ i, FiniteDimensional ℂ (F i)] (E : ∀ i, X i → Type*)
    [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] [∀ i z, TopologicalSpace (E i z)]
    [∀ i, FiberBundle (F i) (E i)] [∀ i z, AddCommGroup (E i z)] [∀ i z, Module ℂ (E i z)]
    [∀ i, VectorBundle ℂ (F i) (E i)]
    [∀ i, FiniteDimensional ℂ Cₛ^ω⟮𝓘(ℂ); F i, E i⟯]
    {D : WeilDivisor (Σ i, X i)} (hD : 0 ≤ D)
    (hpos : ∀ i, 0 < WeilDivisor.degree
      (WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective D)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ∀ i, List (X i),
      (∀ i z, ((↑(d i) : Multiset (X i)).count z : ℤ) = WeilDivisor.coeff (n • D) ⟨i, z⟩) →
      ∀ [∀ i z, TopologicalSpace (E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, false))).Fiber z)]
        [∀ i z, IsModuleTopology ℂ
          (E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, false))).Fiber z)],
        Subsingleton (∀ i, Cₛ^ω⟮𝓘(ℂ); ProjectiveTensor ℂ (F i) ℂ,
          fun z ↦ E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, false))).Fiber z⟯) := by
  let R (i : ι) := pullback (f := Sigma.mk i) sigma_mk_injective D
  have hr (i : ι) : 0 ≤ R i := by
    exact (map_zero (pullback (f := Sigma.mk i) sigma_mk_injective)).symm.le.trans
      (pullback_mono sigma_mk_injective hD)
  have hne (i : ι) : R i ≠ 0 := fun he ↦
    (hpos i).ne' ((congrArg degree he).trans (map_zero _))
  have : Finite ι := finite_index_of_pullback_sigmaMk_ne_zero (D := D) hne
  let M (i : ι) := Finsupp.toMultiset (nonnegEquivFinsupp ⟨R i, hr i⟩)
  have count (i : ι) (z : X i) : ((M i).count z : ℤ) = coeff (R i) z := by
    simp only [M, Finsupp.count_toMultiset, nonnegEquivFinsupp_apply,
      Int.toNat_of_nonneg (coeff_nonneg (hr i) z)]
  have meets (i : ι) (x : X i) : ∃ z ∈ connectedComponent x, z ∈ M i := by
    obtain ⟨z, hz⟩ := exists_pos_coeff_of_ne_zero (hr i) (hne i)
    rw [← count] at hz
    exact ⟨z, by simp [PreconnectedSpace.connectedComponent_eq_univ],
      Multiset.count_pos.mp (by exact_mod_cast hz)⟩
  filter_upwards [eventually_all.mpr fun i ↦
    eventually_subsingleton_negDivisorTwist (F i) (E i) (meets i)] with n hn d hd _ _
  refine ⟨fun s t ↦ funext fun i ↦ ?_⟩
  apply (hn i (d i) ?_).elim
  apply Multiset.ext.mpr
  intro z
  apply Int.ofNat_inj.mp
  rw [hd, coeff_nsmul, Multiset.count_nsmul, Nat.cast_mul, count]
  simp only [R, coeff_pullback]

end TauCeti
