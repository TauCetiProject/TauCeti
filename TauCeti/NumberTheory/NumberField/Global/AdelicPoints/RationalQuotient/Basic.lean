/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NormOne
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# Fundamental domains and invariant measures for the rational points

Let `K` be a number field and `G = Spec H` an affine group of finite type over `K`. The rational
points `G(K)` are a discrete subgroup of the adelic points `G(𝔸_K)` and of the norm-one group
`G(𝔸_K)^1`. So they have a Borel fundamental domain for left multiplication on each of these groups.

Both `G(K)\G(𝔸_K)` and `G(K)\G(𝔸_K)^1` have an invariant measure, without any hypothesis on `G`. The
modular character of `G(𝔸_K)` is the modulus `‖det Ad‖`, which is trivial on `G(K)` by the product
formula, and trivial on `G(𝔸_K)^1`. A right Haar measure `μ` on `G(𝔸_K)` is therefore invariant
under left multiplication by `G(K)`, even if `G(𝔸_K)` is not unimodular. Its quotient measure
`Measure.count.quotientMeasure μ` on `G(K)\G(𝔸_K)` is invariant under right translation, and it is
the image of the restriction of `μ` to any fundamental domain
(`MeasureTheory.IsFundamentalDomain.projection_respects_measure`). If `G(𝔸_K)` is unimodular, for
instance if `G` is connected reductive
(`TauCeti.AdelicPoints.modularCharacter_adelicPoints_eq_one`), then left and right Haar measures are
the same. The group `G(𝔸_K)^1` is always unimodular.

The quotient `G(K)\G(𝔸_K)` is the orbit space of the image of `G(K)` in `G(𝔸_K)`, acting by left
multiplication, and right translation by `g` is the action of `MulOpposite.op g`.

## Main results

* `TauCeti.AdelicPoints.exists_isFundamentalDomain_range_diagonal`,
  `TauCeti.AdelicPoints.exists_isFundamentalDomain_rationalSubgroupOfNormOne`: Borel fundamental
  domains for `G(K)` on `G(𝔸_K)` and on `G(𝔸_K)^1`.
* `TauCeti.AdelicPoints.smulInvariantMeasure_range_diagonal`: right Haar measures on `G(𝔸_K)` are
  invariant under left multiplication by `G(K)`.
* `TauCeti.AdelicPoints.exists_unique_measure_range_diagonal`,
  `TauCeti.AdelicPoints.exists_unique_measure_rationalSubgroupOfNormOne`: the invariant measures on
  `G(K)\G(𝔸_K)` and `G(K)\G(𝔸_K)^1`, characterized by unfolding and equal to the image of Haar
  measure on any fundamental domain.

## References

* A. Weil, *Adeles and algebraic groups*, Progress in Mathematics 23, Birkhäuser, 1982, Chapter II.
-/

public section

open MeasureTheory Measure MulAction NumberField

universe u

namespace TauCeti.AdelicPoints

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H]

/-! ### The adelic points -/

section Adelic

variable [MeasurableSpace (AdelicPoints (𝓞 K) K H)] [BorelSpace (AdelicPoints (𝓞 K) K H)]
  (μ : Measure (AdelicPoints (𝓞 K) K H))

/-- **A fundamental domain for the rational points.** The action of `G(K)` on `G(𝔸_K)` by left
multiplication has a Borel fundamental domain, for every measure on `G(𝔸_K)`. -/
theorem exists_isFundamentalDomain_range_diagonal :
    ∃ D, MeasurableSet D ∧ IsFundamentalDomain (diagonal (𝓞 K) K H).range D μ :=
  (diagonal (𝓞 K) K H).range.exists_isFundamentalDomain_mul_left μ

variable [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]

/-- A right Haar measure on `G(𝔸_K)` is invariant under left multiplication by `G(K)`, whether or
not `G(𝔸_K)` is unimodular. -/
instance smulInvariantMeasure_range_diagonal :
    SMulInvariantMeasure (diagonal (𝓞 K) K H).range (AdelicPoints (𝓞 K) K H) μ :=
  Subgroup.smulInvariantMeasure_of_le_ker_modularCharacter range_diagonal_le_ker_modularCharacter μ

/-- The quotient measure on `G(K)\G(𝔸_K)` of a right Haar measure on `G(𝔸_K)` is invariant under
right translation. -/
instance smulInvariantMeasure_quotientMeasure_range_diagonal :
    SMulInvariantMeasure (AdelicPoints (𝓞 K) K H)ᵐᵒᵖ
      (orbitRel.Quotient (diagonal (𝓞 K) K H).range (AdelicPoints (𝓞 K) K H))
      ((count : Measure (diagonal (𝓞 K) K H).range).quotientMeasure μ) :=
  Subgroup.smulInvariantMeasure_quotientMeasure_count μ range_diagonal_le_ker_modularCharacter

/-- **The invariant measure on `G(K)\G(𝔸_K)`**, for an affine group `G` of finite type over a number
field `K` and a right Haar measure `μ` on `G(𝔸_K)`. There is exactly one right invariant measure `ρ`
on `G(K)\G(𝔸_K)`, finite on compact sets, with `∫ f dμ = ∫_{G(K)\G(𝔸_K)} ∑_{γ ∈ G(K)} f(γ g) dρ` for
every compactly supported continuous `f`. It is the image of the restriction of `μ` to any
fundamental domain, by `MeasureTheory.IsFundamentalDomain.projection_respects_measure`. -/
theorem exists_unique_measure_range_diagonal :
    ∃! ρ : Measure (orbitRel.Quotient (diagonal (𝓞 K) K H).range (AdelicPoints (𝓞 K) K H)),
      IsFiniteMeasureOnCompacts ρ ∧
      SMulInvariantMeasure (AdelicPoints (𝓞 K) K H)ᵐᵒᵖ
        (orbitRel.Quotient (diagonal (𝓞 K) K H).range (AdelicPoints (𝓞 K) K H)) ρ ∧
      ∀ f : AdelicPoints (𝓞 K) K H → ℝ, Continuous f → HasCompactSupport f →
        ∫ g, f g ∂μ = ∫ q, ∑' γ : (diagonal (𝓞 K) K H).range, f (γ * q.out) ∂ρ :=
  Subgroup.exists_unique_quotientMeasure_count μ range_diagonal_le_ker_modularCharacter

end Adelic

/-! ### The norm-one group -/

section NormOne

variable [MeasurableSpace (normOne K H)] [BorelSpace (normOne K H)] (μ : Measure (normOne K H))

/-- **A fundamental domain for the rational points in the norm-one group.** The action of `G(K)` on
`G(𝔸_K)^1` by left multiplication has a Borel fundamental domain, for every measure on
`G(𝔸_K)^1`. -/
theorem exists_isFundamentalDomain_rationalSubgroupOfNormOne :
    ∃ D, MeasurableSet D ∧ IsFundamentalDomain (rationalSubgroupOfNormOne K H) D μ :=
  (rationalSubgroupOfNormOne K H).exists_isFundamentalDomain_mul_left μ

variable [μ.IsHaarMeasure]

/-- The quotient measure on `G(K)\G(𝔸_K)^1` of a Haar measure on `G(𝔸_K)^1` is invariant under right
translation. -/
instance smulInvariantMeasure_quotientMeasure_rationalSubgroupOfNormOne :
    SMulInvariantMeasure (normOne K H)ᵐᵒᵖ
      (orbitRel.Quotient (rationalSubgroupOfNormOne K H) (normOne K H))
      ((count : Measure (rationalSubgroupOfNormOne K H)).quotientMeasure μ) :=
  Subgroup.smulInvariantMeasure_quotientMeasure_count μ fun γ _ ↦
    MonoidHom.mem_ker.2 (modularCharacter_normOne_eq_one γ)

/-- **The invariant measure on `G(K)\G(𝔸_K)^1`**, for an affine group `G` of finite type over a
number field `K` and a Haar measure `μ` on `G(𝔸_K)^1`. There is exactly one right invariant measure
`ρ` on `G(K)\G(𝔸_K)^1`, finite on compact sets, with
`∫ f dμ = ∫_{G(K)\G(𝔸_K)^1} ∑_{γ ∈ G(K)} f(γ g) dρ` for every compactly supported continuous `f`. It
is the image of the restriction of `μ` to any fundamental domain, by
`MeasureTheory.IsFundamentalDomain.projection_respects_measure`. -/
theorem exists_unique_measure_rationalSubgroupOfNormOne :
    ∃! ρ : Measure (orbitRel.Quotient (rationalSubgroupOfNormOne K H) (normOne K H)),
      IsFiniteMeasureOnCompacts ρ ∧
      SMulInvariantMeasure (normOne K H)ᵐᵒᵖ
        (orbitRel.Quotient (rationalSubgroupOfNormOne K H) (normOne K H)) ρ ∧
      ∀ f : normOne K H → ℝ, Continuous f → HasCompactSupport f →
        ∫ g, f g ∂μ = ∫ q, ∑' γ : rationalSubgroupOfNormOne K H, f (γ * q.out) ∂ρ :=
  Subgroup.exists_unique_quotientMeasure_count μ fun γ _ ↦
    MonoidHom.mem_ker.2 (modularCharacter_normOne_eq_one γ)

end NormOne

end TauCeti.AdelicPoints
