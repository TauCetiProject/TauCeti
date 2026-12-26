/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Uniqueness

/-!
# Developments of the compressible Euler equations are determined by their domains

A development of initial data agrees with every classical solution with the same data on a larger
domain. Hence the order of the developments of given data is the inclusion of their domains, and a
development is determined by its domain.

## Main results

* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.eqOn_of_subset`: agreement with a
  solution on a larger domain, and `IsDevelopment.eqOn_of_domain_subset`, agreement of two
  developments with nested domains.
* `TauCeti.CompressibleEuler.EquationOfState.Development.le_iff_domain_subset`: developments of the
  same data are ordered by their domains.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: developments of initial data.
* F. C. Eperon, H. S. Reall and J. J. Sbierski, *Predictability of subluminal and superluminal wave
  equations*, Comm. Math. Phys. 368 (2019), arXiv:1802.03020: the analogous theory for quasilinear
  wave equations.
-/

public section

open Set

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {D D₁ D₂ O : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

namespace IsDevelopment

/-- **A development agrees with every solution with the same data on a larger domain.** Let `(D, U)`
be a development, and let `U'` be a classical solution on a set `O ⊇ D` which attains the data. Then
`U = U'` on `D`. -/
theorem eqOn_of_subset (h : e.IsDevelopment t₀ Λ S Ubar D U)
    {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU' : e.IsSolution O U') (hDO : D ⊆ O)
    (hdata : ∀ x ∈ S, U' (t₀, x) = Ubar x) : EqOn U U' D := fun _ hp ↦
  h.isSolution.eqOn_causalPast (hU'.mono h.isHalfSpaceDomain.uniqueDiffOn hDO)
    h.isHalfSpaceDomain h.isHalfSpaceDomain h.isInitialData.isOpen
    (fun x hx _ ↦ (h.apply_initial x hx).trans (hdata x hx).symm)
    (h.mem_futureDomainOfDependence hp)
    CompressibleEuler.causalPast_subset (self_mem_causalPast.2 hp)

/-- Two developments of the same data, one of which has the larger domain, agree on the smaller
domain. -/
theorem eqOn_of_domain_subset (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) (h : D₁ ⊆ D₂) : EqOn U₁ U₂ D₁ :=
  h₁.eqOn_of_subset h₂.isSolution h h₂.apply_initial

end IsDevelopment

namespace Development

variable {d₁ d₂ : e.Development t₀ Λ S Ubar}

/-- **Developments of the same data are ordered by their domains.** -/
theorem le_iff_domain_subset : d₁ ≤ d₂ ↔ d₁.domain ⊆ d₂.domain :=
  ⟨fun h ↦ (le_iff.1 h).1, fun h ↦
    le_iff.2 ⟨h, (d₁.isDevelopment.eqOn_of_domain_subset d₂.isDevelopment h).symm⟩⟩

/-- The domain of a development determines it. -/
theorem domain_injective :
    Function.Injective (domain : e.Development t₀ Λ S Ubar → Set (ℝ × EuclideanSpace ℝ (Fin n))) :=
  fun _ _ h ↦ (le_iff_domain_subset.2 h.subset).antisymm (le_iff_domain_subset.2 h.superset)

end Development

end TauCeti.CompressibleEuler.EquationOfState
