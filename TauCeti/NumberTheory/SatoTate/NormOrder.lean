/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerProduct.Determinant
public import TauCeti.RepresentationTheory.Compact.WeylCriterion

/-!
# Equidistribution in norm order from determinant Euler products

Under the continuation hypotheses of K. S. Kedlaya, *Notes on analytic number theory*,
§§24.1–24.3, with a simple pole at one for the scalar Euler product, consider a sequence
in nondecreasing norm order with bounded norm multiplicities. By the character asymptotics
and the compact-group Weyl criterion, the classes are Haar-equidistributed if and only if
the determinant Euler product of every nontrivial irreducible representation has order
zero at one.
-/

public section

open Filter MeasureTheory Finset TauCeti
open scoped Topology BigOperators

variable {N : ℕ → ℕ} {B : ℕ} {M₀ : ℂ → ℂ}

/-- **Equidistribution from L-functions in norm order.** Suppose the scalar Euler product has
a simple pole at one and every nontrivial irreducible determinant product has order `-c m`
there, with the remaining factors analytic and nonvanishing on `1 ≤ re s`. For a nondecreasing
sequence of norms, `hB` says that at most `B` indices share a norm. The conjugacy classes
then equidistribute for Haar probability exactly when all these orders vanish. -/
theorem Monotone.tendsto_expect_conjClasses_iff_of_hasProd_det
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {x : ℕ → G}
    (hmono : Monotone N) (hB : ∀ i, N i < N (i + B)) (hN : ∀ i, N i ≠ 0)
    (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s) (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s))
    {c : IrrepModel ℂ G → ℤ}
    (hprod : ∀ m : IrrepModel ℂ G, m.rep.toRepresentation ≠ Representation.trivial ℂ G _ →
      ∃ M : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) ∧
        (∀ s : ℂ, 1 ≤ s.re → M s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
          HasProd (fun i ↦ (LinearMap.det
            (1 - (N i : ℂ) ^ (-s) • (m.rep (x i)).toLinearMap))⁻¹) ((s - 1) ^ (-c m) * M s)) :
    (∀ f : C(ConjClasses G, ℂ),
      Tendsto (fun n ↦ 𝔼 i ∈ range n, f (ConjClasses.mk (x i))) atTop
        (𝓝 (∫ a, f a ∂(conjLaw G : Measure (ConjClasses G))))) ↔
    ∀ m : IrrepModel ℂ G, m.rep.toRepresentation ≠ Representation.trivial ℂ G _ → c m = 0 := by
  rw [tendsto_expect_conjClasses_iff range x
    ((eventually_gt_atTop 0).mono fun _ hn ↦ nonempty_range_iff.mpr hn.ne')]
  refine forall_congr' fun m ↦ forall_congr' fun hm ↦ ?_
  obtain ⟨M, hM, hM0, hp⟩ := hprod m hm
  have ht := m.rep.tendsto_expect_character_of_hasProd_det
    m.continuous_rep m.isUnitary hmono hB hN hM₀ hM₀0 hprod₀ hM hM0 hp
  exact ⟨fun h ↦ Int.cast_eq_zero.mp (tendsto_nhds_unique ht h), fun h ↦ by simpa [h] using ht⟩
