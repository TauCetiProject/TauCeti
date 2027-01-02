/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Etale.Pi
import TauCeti.Algebra.QuadraticAlgebra.Etale
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglySheafy.Etale
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglySheafy.RationalLocalization
import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.Huber.Restricted.Noetherian

/-!
# Tests for strong sheafiness of étale algebras and rational localisations

The finite products `Aⁿ` of a strongly sheafy ring are strongly sheafy. So is the Kummer algebra
`B = A[S] / (S² - T)` over the annulus `A = ℚ_p⟨T, T⁻¹⟩`, the rational localisation of `ℚ_p⟨T⟩` at
the inequality `1 ≤ |T|`.
-/

open UniformSpace

namespace TauCeti.Huber

section Pi

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A]

/-- *stronglySheafy_pi*: the finite product `Aⁿ` of a strongly sheafy ring is strongly sheafy. -/
example (hA : IsStronglySheafy A) (n : ℕ) [IsHuberRing (Fin n → A)] :
    IsStronglySheafy (Fin n → A) :=
  hA.finiteEtale _

/-- The Kummer algebra `A[S] / (S² - t)` of a unit `t` over a strongly sheafy ring in which `2` is
invertible is strongly sheafy. -/
theorem isStronglySheafy_kummer (hA : IsStronglySheafy A) (h2 : IsUnit (2 : A)) {t : A}
    (ht : IsUnit t) [TopologicalSpace (QuadraticAlgebra A t 0)]
    [IsModuleTopology A (QuadraticAlgebra A t 0)] [IsTopologicalRing (QuadraticAlgebra A t 0)]
    [IsHuberRing (QuadraticAlgebra A t 0)] : IsStronglySheafy (QuadraticAlgebra A t 0) := by
  have h4 : IsUnit (4 * t) := by
    convert (h2.mul h2).mul ht using 1
    norm_num
  have : Algebra.Etale A (QuadraticAlgebra A t 0) :=
    QuadraticAlgebra.etale_iff_isUnit_discr.mpr <| by simpa [QuadraticAlgebra.discr_def] using h4
  exact hA.finiteEtale _

end Pi

section Annulus

variable (p : ℕ) [Fact p.Prime]

/-- The coordinate `T` of `ℚ_p⟨T⟩`. -/
local notation "𝐓" => tateSeries.X 1 ℚ_[p] 0

/-- *stronglySheafy_kummer*: the Kummer algebra `A[S] / (S² - T)` over the annulus
`A = ℚ_p⟨T, T⁻¹⟩` is strongly sheafy, for every pair of definition used to form the topology
of `A` as a rational localisation of `ℚ_p⟨T⟩`. -/
example (P : PairOfDefinition (tateSeries 1 ℚ_[p]))
    (hden : P.HasDenominatorPower ({1} : Finset (tateSeries 1 ℚ_[p])) 𝐓 (Localization.Away 𝐓)) :
    letI := P.locUniformSpace ({1} : Finset (tateSeries 1 ℚ_[p])) 𝐓 (Localization.Away 𝐓) hden
    letI := P.isUniformAddGroup_locUniformSpace _ 𝐓 _ hden
    letI := P.isTopologicalRing_locUniformSpace _ 𝐓 _ hden
    letI A := Completion (Localization.Away 𝐓)
    letI T : A := P.toCompletionLoc _ 𝐓 _ hden 𝐓
    ∀ [TopologicalSpace (QuadraticAlgebra A T 0)] [IsModuleTopology A (QuadraticAlgebra A T 0)]
      [IsTopologicalRing (QuadraticAlgebra A T 0)] [IsHuberRing (QuadraticAlgebra A T 0)],
      IsStronglySheafy (QuadraticAlgebra A T 0) := by
  let _ := P.locUniformSpace ({1} : Finset (tateSeries 1 ℚ_[p])) 𝐓 (Localization.Away 𝐓) hden
  have _ := P.isUniformAddGroup_locUniformSpace _ 𝐓 _ hden
  have _ := P.isTopologicalRing_locUniformSpace _ 𝐓 _ hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing _ 𝐓 _ hden
  intro _ _ _ _
  refine isStronglySheafy_kummer ?_ ?_ (P.isUnit_toCompletionLoc_of_dvd _ 𝐓 _ hden dvd_rfl)
  · refine P.isStronglySheafy_completion_locTopology _ 𝐓 _ hden ?_ .of_isStronglyNoetherian
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one]
    exact isOpen_univ
  · have h2 := ((isUnit_iff_ne_zero.mpr (two_ne_zero' ℚ_[p])).map
      (algebraMap ℚ_[p] (tateSeries 1 ℚ_[p]))).map (P.toCompletionLoc _ 𝐓 _ hden)
    rwa [map_ofNat, map_ofNat] at h2

end Annulus

end TauCeti.Huber
