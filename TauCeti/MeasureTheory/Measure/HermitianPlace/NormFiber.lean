/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.HyperbolicBasis
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Complex
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Disintegration
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Disintegration
import TauCeti.MeasureTheory.Measure.HermitianPlace.SphereFibres
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Fibre measures of the standard hermitian form

Let `A` be a place (`TauCeti.HermitianPlace`). The **norm fibre measures** on `A^κ` are the measures
`dx / d(x*x)`: the disintegration of the Haar measure along the standard form `x ↦ x*x`, indexed by
the skew elements `β = δ x*x` (`TauCeti.HermitianPlace.normFiberMeasure`). A disintegration is
unique, so they are determined once one exists. It exists when `#κ ≥ 2` and `-1 = star c * c` for
some `c`: the standard form then splits off a hyperbolic plane, and the fibre measures are images
of the quadric measures of that plane plus an orthonormal part. At the complex place `-1` is not of
this form, but the disintegration by spheres exists for `#κ ≥ 2`.

The members of any disintegration along a form are carried by its quadrics, for every parameter and
not only for almost every one
(`TauCeti.HermitianPlace.IsDisintegration.ae_star_dotProduct_mulVec`). So the norm fibre measure of
`β` is carried by the sphere `x*x = δ⁻¹β`, and that of `δr`, for a self-adjoint `r`, by the sphere
`x*x = r`.

## Main definitions

* `TauCeti.HermitianPlace.normFiberMeasure`: the fibre measures of `x ↦ x*x` on `A^κ`.

## Main results

* `TauCeti.HermitianPlace.isDisintegration_normFiberMeasure`,
  `TauCeti.HermitianPlace.isDisintegration_normFiberMeasure_complex`: the norm fibre measures
  disintegrate the Haar measure.
* `TauCeti.HyperbolicBasis.normFiberMeasure_eq_map`: the norm fibre measures in a hyperbolic basis.
* `TauCeti.HyperbolicBasis.exists_kernel_isDisintegration_one`: if the standard form has a
  hyperbolic basis, some s-finite kernel disintegrates the Haar measure along it. By uniqueness the
  norm fibre measures are then this kernel.
* `TauCeti.HermitianPlace.ae_normFiberMeasure`,
  `TauCeti.HermitianPlace.ae_normFiberMeasure_quadricIndex`: the norm fibre measures are carried by
  the spheres `x*x = δ⁻¹β`, or `x*x = r` for a self-adjoint `r`.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87: measures on the fibres of a form over a local field.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), files `src/New/Spanning/Frames/FiberMeasures.lean`, declarations
`New.Floors.Place.normFiberMeasure`, `New.Floors.IntegralPlace.isDisintegration_normFiberMeasure`,
`New.Floors.IntegralPlace.normFiberMeasure_eq_map` and
`New.Floors.IntegralPlace.ae_normFiberMeasure_dotProduct_eq`, and
`src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean`, declaration
`New.Floors.IntegralPlace.isDisintegration_of_hyperbolic_basis`. That project descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There
`A` is a finite place; here only the element `c` is used, and the statement about the carrier is
proved for all disintegrations.
-/

public section

open MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) [ContinuousStar A]
  [T2Space A] [SecondCountableTopology A] [BorelSpace A]

namespace HermitianPlace

variable (κ : Type*) [Fintype κ] [DecidableEq κ]

open Classical in
/-- The **norm fibre measures** `dx / d(x*x)` on `A^κ`: the disintegration of the Haar measure along
the standard form `x ↦ x*x`, indexed by the skew elements `β = δ x*x`, if there is one, and `0`
otherwise. There is at most one (`TauCeti.HermitianPlace.IsDisintegration.normFiberMeasure_eq`). -/
noncomputable def normFiberMeasure : skewAdjoint A → Measure (κ → A) :=
  if h : ∃ l, P.IsDisintegration (1 : Matrix κ κ A) volume l then h.choose else 0

variable {P κ}

omit [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] in
/-- The norm fibre measures are `0` when the Haar measure of `A^κ` has no disintegration along the
standard form. -/
theorem normFiberMeasure_of_not_exists
    (h : ¬ ∃ l, P.IsDisintegration (1 : Matrix κ κ A) volume l) : P.normFiberMeasure κ = 0 := by
  rw [normFiberMeasure, dite_eq_right h]

omit [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] in
/-- If the Haar measure of `A^κ` has a disintegration along the standard form, then the norm fibre
measures are one. -/
theorem IsDisintegration.isDisintegration_normFiberMeasure {l : skewAdjoint A → Measure (κ → A)}
    (hl : P.IsDisintegration (1 : Matrix κ κ A) volume l) :
    P.IsDisintegration (1 : Matrix κ κ A) volume (P.normFiberMeasure κ) := by
  have h : ∃ l, P.IsDisintegration (1 : Matrix κ κ A) volume l := ⟨l, hl⟩
  rw [normFiberMeasure, dite_eq_left h]
  exact h.choose_spec

/-- Every disintegration of the Haar measure of `A^κ` along the standard form is given by the norm
fibre measures. -/
theorem IsDisintegration.normFiberMeasure_eq {l : skewAdjoint A → Measure (κ → A)}
    (hl : P.IsDisintegration (1 : Matrix κ κ A) volume l) : P.normFiberMeasure κ = l :=
  have := polishSpace_of_weaklyLocallyCompactSpace A
  hl.isDisintegration_normFiberMeasure.unique P hl

/-- In a hyperbolic basis of `A^κ` for the standard form, the norm fibre measures are the quadric
measures of the first hyperbolic plane plus the other basis vectors. -/
theorem _root_.TauCeti.HyperbolicBasis.normFiberMeasure_eq_map {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (F : HyperbolicBasis (1 : Matrix κ κ A) ι m) (β : skewAdjoint A) :
    P.normFiberMeasure κ β =
      (P.quadricMeasure (splitGram m (1 : Matrix ι ι A)) β).map F.basisMatrix.mulVec :=
  congrFun (F.isDisintegration_map_quadricMeasure P (u := 1) (by simp)
    (map_one _)).normFiberMeasure_eq β

variable (P) in
/-- When the standard form on `A^κ` has a hyperbolic basis, some s-finite kernel disintegrates the
Haar measure of `A^κ` along it. The norm fibre measures are this kernel, by
`TauCeti.HermitianPlace.IsDisintegration.normFiberMeasure_eq`. -/
theorem _root_.TauCeti.HyperbolicBasis.exists_kernel_isDisintegration_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (F : HyperbolicBasis (1 : Matrix κ κ A) ι m) :
    ∃ l : Kernel (skewAdjoint A) (κ → A), IsSFiniteKernel l ∧
      P.IsDisintegration (1 : Matrix κ κ A) volume l := by
  have := polishSpace_of_weaklyLocallyCompactSpace A
  obtain ⟨q, _, hq⟩ := P.exists_kernel_eq_quadricMeasure (splitGram m (1 : Matrix ι ι A))
  refine ⟨q.map F.basisMatrix.mulVec, inferInstance, ?_⟩
  have h : ⇑(q.map F.basisMatrix.mulVec) = fun β ↦
      (P.quadricMeasure (splitGram m (1 : Matrix ι ι A)) β).map F.basisMatrix.mulVec :=
    funext fun β ↦ by rw [Kernel.map_apply _ (by fun_prop), hq]
  rw [h]
  exact F.isDisintegration_map_quadricMeasure P (u := 1) (by simp) (map_one _)

variable (P) in
/-- If `#κ ≥ 2` and `-1 = star c * c`, then the norm fibre measures disintegrate the Haar measure of
`A^κ` along the standard form. -/
theorem isDisintegration_normFiberMeasure (hκ : 2 ≤ Fintype.card κ) {c : A}
    (hc : star c * c = -1) :
    P.IsDisintegration (1 : Matrix κ κ A) volume (P.normFiberMeasure κ) :=
  have ⟨F⟩ := nonempty_hyperbolicBasis_one hκ hc P.τ_add_star
  (F.isDisintegration_map_quadricMeasure P (u := 1) (by simp)
    (map_one _)).isDisintegration_normFiberMeasure

/-- At the complex place the norm fibre measures disintegrate the Haar measure of `ℂ^κ` along the
standard form when `#κ ≥ 2`. -/
theorem isDisintegration_normFiberMeasure_complex (hκ : 2 ≤ Fintype.card κ) :
    complex.IsDisintegration (1 : Matrix κ κ ℂ) volume (complex.normFiberMeasure κ) :=
  have ⟨_, _, hl, _⟩ := exists_isDisintegration_complex_one hκ
  hl.isDisintegration_normFiberMeasure

variable (P κ) in
/-- The norm fibre measure of `β` is carried by the sphere `x*x = δ⁻¹β`. -/
theorem ae_normFiberMeasure (β : skewAdjoint A) :
    ∀ᵐ x : κ → A ∂P.normFiberMeasure κ β, star x ⬝ᵥ x = ↑P.δ⁻¹ * β := by
  by_cases h : ∃ l, P.IsDisintegration (1 : Matrix κ κ A) volume l
  · simpa using h.choose_spec.isDisintegration_normFiberMeasure.ae_star_dotProduct_mulVec P β
  · simp [normFiberMeasure_of_not_exists h]

variable (P κ) in
/-- For a self-adjoint `r`, the norm fibre measure of the skew element `δr` is carried by the sphere
`x*x = r`. -/
theorem ae_normFiberMeasure_quadricIndex {r : A} (hr : IsSelfAdjoint r) :
    ∀ᵐ x : κ → A ∂P.normFiberMeasure κ (P.quadricIndex r), star x ⬝ᵥ x = r := by
  simpa [P.coe_quadricIndex_of_isSelfAdjoint hr] using P.ae_normFiberMeasure κ (P.quadricIndex r)

end HermitianPlace

end TauCeti
