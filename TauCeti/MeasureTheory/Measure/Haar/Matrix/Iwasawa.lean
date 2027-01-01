/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.MaximalCompact
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.UpperUnitriangular
public import TauCeti.Topology.MetricSpace.Polish.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.MeasureTheory.Group.OrbitCutoff.Iwasawa

/-!
# The Haar measure of `GL₂(ℝ)` in Iwasawa coordinates

Let `N` be the group of the matrices `!![1, x; 0, 1]`, `T` the diagonal torus and `K = SO(2)`. For a
homomorphism `i` from a group `M` onto `T` and Haar measures `dm`, `dn` and `dk` on `M`, `N` and
`K`, the measure `dm dn dk` in the coordinates `i(m) n k` is `d` times the Haar measure of `GL₂(ℝ)`
for some constant `d ∈ [0, ∞]`.

## Main results

* `TauCeti.GL2.exists_lintegral_iwasawa_real`: integration in Iwasawa coordinates, for a
  parametrisation of the diagonal torus.

## References

* A. W. Knapp, *Lie groups beyond an introduction*, second edition, Birkhäuser, 2002, Proposition
  8.43.
-/

public section

open MeasureTheory Measure Matrix TauCeti.UpperUnitriangularGroup
open scoped ENNReal

namespace TauCeti.GL2

/-- **The Iwasawa integration formula for `GL₂(ℝ)`** in the coordinates `i(m) n k`, for a
parametrisation `i : M → GL₂(ℝ)` of the diagonal torus, up to a constant `d ∈ [0, ∞]`. The constant
is infinite for instance if `i` is the projection from the product of the torus with a noncompact
group. -/
theorem exists_lintegral_iwasawa_real (μ : Measure (GL (Fin 2) ℝ)) [μ.IsHaarMeasure]
    (lam : Measure ℝ) [lam.IsAddHaarMeasure]
    (κ : Measure (GLSpecialOrthogonal (Fin 2) ℝ)) [κ.IsHaarMeasure]
    {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (ν : Measure M)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {i : M →* GL (Fin 2) ℝ}
    (hi : Continuous i) (hiT : i.range = diagonalTorus ℝ 2) :
    ∃ d : ℝ≥0∞, ∀ f : GL (Fin 2) ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ k : GLSpecialOrthogonal (Fin 2) ℝ, ∫⁻ m, ∫⁻ n : upperUnitriangularGroup (Fin 2) ℝ,
        f (i m * n * k) ∂finTwoMeasure lam ∂ν ∂κ = d * ∫⁻ g, f g ∂μ := by
  have := (modularCharacter_eq_one_iff_isMulRightInvariant μ).1
    GeneralLinearGroup.modularCharacter_eq_one
  have := (modularCharacter_eq_one_iff_isMulRightInvariant (finTwoMeasure lam)).1
    UpperUnitriangularGroup.modularCharacter_eq_one
  have hs (m : M) := mem_diagonalTorus_iff_exists_diagGL.1 (hiT.le ⟨m, rfl⟩)
  choose s hs using hs
  refine exists_lintegral_iwasawa_eq_mul (w := fun m ↦ (distribHaarChar ℝ (s m 1 / s m 0) : ℝ)) μ
    (isClosed_upperUnitriangularGroup _ _) (fun m ↦ distribHaarChar_pos) hi (fun g ↦ ?_)
    fun m f _ ↦ ?_
  · obtain ⟨n, t, ⟨k, hk⟩, rfl⟩ := g.exists_eq_mul_diagonal_mul_specialUnitary
    obtain ⟨m, hm⟩ := hiT.ge (mem_diagonalTorus_iff_exists_diagGL.2 ⟨t, rfl⟩)
    exact ⟨n, m, ⟨k, GLSpecialOrthogonal.eq_GLSpecialUnitary.ge hk⟩, by rw [hm]⟩
  · rw [← hs m, lintegral_finTwoMeasure_diagonal_conj, ENNReal.ofReal_coe_nnreal]

end TauCeti.GL2
