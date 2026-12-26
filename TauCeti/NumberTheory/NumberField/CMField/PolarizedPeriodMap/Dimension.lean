/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme

/-!
# The relative dimension of an abelian scheme uniformised by a polarized period map

The parameter space `V` of a polarized period map has complex dimension `n·f`, where `f` is the
number of embeddings in the CM type `Φ` (`TauCeti.PolarizedPeriodMap.finrank_eq`). An abelian
scheme over `ℂ` that is smooth of relative dimension `d` and uniformised by `V` therefore has
`d = n·f`.

## Main results

* `TauCeti.PolarizedPeriodMap.relativeDimension_eq_of_isUniformization`: the relative
  dimension of an abelian scheme uniformised by `V` is `n·f`.

## References

The dimension clause of `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily` in
`src/Lib/Shimura/Uniformisation/TorusModel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/
public section

open AlgebraicGeometry IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  TauCeti.GlobalNumberFields TauCeti.AlgebraicGeometry TauCeti.SchemePointTopology
open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The relative dimension is `n·f`.** An abelian scheme over `ℂ` that is smooth of relative
dimension `d` and uniformised by the parameter space of a polarized period map has `d = n·f`. -/
theorem relativeDimension_eq_of_isUniformization (x : PolarizedPeriodMap D g ℓ V)
    (A : AbelianScheme (Spec (.of ℂ))) {d : ℕ} [SmoothOfRelativeDimension d A.toOver.hom]
    {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)} (he : IsUniformization e) :
    d = Nat.card Φ * Fintype.card n := by
  have := x.finiteDimensional
  obtain ⟨u, hu⟩ := A.exists_isUniformization_of_smoothOfRelativeDimension d
  rw [← x.finrank_eq, ← he.finrank_eq hu, Module.finrank_fin_fun]

end TauCeti.PolarizedPeriodMap
