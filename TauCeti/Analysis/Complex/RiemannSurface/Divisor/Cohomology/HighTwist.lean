/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
public import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sheaf.Sigma
import TauCeti.Topology.Sheaves.Cech.DisjointUnion

/-!
# High twists of a divisor sheaf on a disjoint union

On a disjoint union of compact connected Riemann surfaces, the first Čech cohomology of
`𝒪(A + nD)` vanishes for all sufficiently large `n` if `D` has positive degree on every
summand. This follows from the degree bound on each summand. The support of `D` already
forces the index type to be finite, so one threshold works for all the summands.
-/

public section

open CategoryTheory Filter
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]

/-- If the restriction of a divisor to each summand has vanishing first cohomology,
so does the divisor on the disjoint union. -/
theorem subsingleton_divisorCechCohomology_one_sigma {A : WeilDivisor (Σ i, X i)}
    (h : ∀ i, Subsingleton (divisorCechCohomology
      (WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective A) 1)) :
    Subsingleton (divisorCechCohomology A 1) :=
  ModuleCat.isZero_iff_subsingleton.mp <|
    isZero_cechCohomology_one_sigma (divisorSheaf A) fun i ↦
      (ModuleCat.isZero_iff_subsingleton.mpr (h i)).of_iso
        ((cechCohomology (TopCat.of (X i)) (ModuleCat.{0} ℂ) 1).mapIso
          (divisorSheafSigmaRestrictIso A i))

variable [∀ i, IsManifold 𝓘(ℂ) 1 (X i)] [∀ i, CompactSpace (X i)]
  [∀ i, T2Space (X i)] [∀ i, PreconnectedSpace (X i)]

/-- Vanishing of first cohomology for a divisor of degree greater than `2g - 2`
on every summand, with the genus computed on that summand. -/
theorem subsingleton_divisorCechCohomology_one_sigma_of_degree_gt
    {A : WeilDivisor (Σ i, X i)}
    (hA : ∀ i, 2 * (analyticGenus (X i) : ℤ) - 2 <
      WeilDivisor.degree (WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective A)) :
    Subsingleton (divisorCechCohomology A 1) := by
  apply subsingleton_divisorCechCohomology_one_sigma
  intro i
  rcases isEmpty_or_nonempty (X i) with he | hn
  · -- The carrier of TopCat.of (X i) is definitionally X i.
    have : IsEmpty (TopCat.of (X i)) := he
    exact ModuleCat.isZero_iff_subsingleton.mp (isZero_cechCohomology_obj_of_isEmpty _ _ 1 _)
  · have : ConnectedSpace (X i) := ⟨hn⟩
    exact subsingleton_divisorCechCohomology_one_of_degree_gt (hA i)

/-- Twisting by a divisor of positive degree on every summand eventually kills first
cohomology. Neither divisor needs to be effective. -/
theorem eventually_subsingleton_divisorCechCohomology_one_sigma_add_nsmul
    (A : WeilDivisor (Σ i, X i)) {D : WeilDivisor (Σ i, X i)}
    (hD : ∀ i, 0 < WeilDivisor.degree
      (WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective D)) :
    ∀ᶠ n : ℕ in atTop, Subsingleton (divisorCechCohomology (A + n • D) 1) := by
  -- The support of D meets every summand.
  have : Finite ι := by
    apply Finite.of_surjective (fun p : D.support ↦ p.val.fst)
    intro i
    have hne : WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective D ≠ 0 := by
      intro he
      have hp := hD i
      rw [he, map_zero] at hp
      exact hp.false
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hne
    exact ⟨⟨⟨i, x⟩, (WeilDivisor.mem_support_pullback sigma_mk_injective).mp hx⟩, rfl⟩
  refine Eventually.mono ?_ fun _ h ↦ subsingleton_divisorCechCohomology_one_sigma_of_degree_gt h
  refine eventually_all.mpr fun i ↦ ?_
  let R := WeilDivisor.pullback (X := X i) (f := Sigma.mk i) sigma_mk_injective
  filter_upwards [eventually_gt_atTop (2 * (analyticGenus (X i) : ℤ) - 2 -
    WeilDivisor.degree (R A)).toNat] with n hn
  have hle : (n : ℤ) ≤ n * WeilDivisor.degree (R D) :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) (hD i)
  rw [map_add, map_nsmul, map_add, map_nsmul, nsmul_eq_mul]
  dsimp only [R] at hn hle
  omega

end TauCeti.RiemannSurface
