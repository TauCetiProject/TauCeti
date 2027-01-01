/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NormalSubgroup
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# The invariant measure modulo a central subgroup and the rational points

Let `K` be a number field, `G = Spec H` an affine group of finite type over `K`, and `Z` a central
closed subgroup of `G`, for instance the centre of `G` or the trivial group. Then
`Z(𝔸_K)G(K)\G(𝔸_K)` has a nonzero right invariant measure that is finite on compact sets, and such a
measure is unique up to scaling. Functions on `G(K)\G(𝔸_K)` with a unitary central character have
absolute values on this quotient, and it is there that their `L²` norms are taken.

The subgroup `Z(𝔸_K)G(K)` is closed, so the invariant measure exists once the modular characters of
`G(𝔸_K)` and of `Z(𝔸_K)G(K)` agree on `Z(𝔸_K)G(K)`. Both are trivial there. For `G(𝔸_K)` this is the
product formula on `G(K)`, and centrality on `Z(𝔸_K)`. For `Z(𝔸_K)G(K)` it holds because `Z(𝔸_K)` is
an open central subgroup. No hypothesis on `G` is needed beyond finite type: it need not be
reductive, and `G(𝔸_K)` need not be unimodular.

The subgroup `Z(𝔸_K)G(K)` is `TauCeti.AdelicPoints.quotientPointsSupRange I`, where `I` is the Hopf
ideal cutting out `Z`. For the centre of `G`, `I` is `TauCeti.CommHopfAlgCat.centerDefiningIdeal H`,
which is central by `TauCeti.CommHopfAlgCat.isCentral_centerDefiningIdeal`.

## Main results

* `TauCeti.AdelicPoints.modularCharacter_quotientPointsSupRange_eq_one`: `Z(𝔸_K)G(K)` is unimodular.
* `TauCeti.AdelicPoints.modularCharacter_coe_quotientPointsSupRange`: its modular character is the
  restriction of that of `G(𝔸_K)`.
* `TauCeti.AdelicPoints.exists_unique_quotientMeasure_quotientPointsSupRange`: existence and
  uniqueness of the invariant measure on `Z(𝔸_K)G(K)\G(𝔸_K)` that satisfies the unfolding formula.

## References

* A. Weil, *Adeles and algebraic groups*, Progress in Mathematics 23, Birkhäuser, 1982, Chapter II.
-/

public section

open MeasureTheory Measure MulAction NumberField TauCeti.CommHopfAlgCat

universe u

namespace TauCeti.AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {H : _root_.CommHopfAlgCat.{u} K}
  [Algebra.FiniteType K H] {I : HopfIdeal K H}

/-- **The subgroup `Z(𝔸_K)G(K)` is unimodular**, for `Z` a central closed subgroup. -/
theorem modularCharacter_quotientPointsSupRange_eq_one
    [LocallyCompactSpace (quotientPointsSupRange I)] (hI : I.IsCentral)
    (x : quotientPointsSupRange I) : modularCharacter x = 1 := by
  refine modularCharacter_eq_one_of_eventually_commute ?_
  filter_upwards [(isOpen_subgroupOf_quotientPointsSupRange hI.isNormal).mem_nhds (one_mem _)]
    with y hy
  have hy' : (y : AdelicPoints (𝓞 K) K H) ∈ Subgroup.center _ :=
    HopfAlgebra.center_le_center <|
      quotientPointsSubgroup_le_center H I hI _ (Subgroup.mem_subgroupOf.1 hy)
  rw [commute_iff_eq, Subtype.ext_iff, Subgroup.coe_mul, Subgroup.coe_mul]
  exact Subgroup.mem_center_iff.1 hy' x

/-- The modular character of `G(𝔸_K)` restricts to that of `Z(𝔸_K)G(K)`, for `Z` a central closed
subgroup. This is the hypothesis of the results on `Measure.quotientMeasure` in
`TauCeti/MeasureTheory/Group/QuotientMeasure/Subgroup.lean`. -/
theorem modularCharacter_coe_quotientPointsSupRange
    [LocallyCompactSpace (quotientPointsSupRange I)] (hI : I.IsCentral)
    (x : quotientPointsSupRange I) :
    modularCharacter (x : AdelicPoints (𝓞 K) K H) = modularCharacter x := by
  have h : quotientPointsSupRange I ≤ (modularCharacter (G := AdelicPoints (𝓞 K) K H)).ker := by
    rw [quotientPointsSupRange_def]
    exact sup_le (((quotientPointsSubgroup_le_center H I hI _).trans
      HopfAlgebra.center_le_center).trans center_le_ker_modularCharacter)
      range_diagonal_le_ker_modularCharacter
  rw [modularCharacter_quotientPointsSupRange_eq_one hI, MonoidHom.mem_ker.1 (h x.property)]

/-- **The invariant measure on `Z(𝔸_K)G(K)\G(𝔸_K)`**, for `Z` a central closed subgroup of an affine
group `G` of finite type over a number field `K`. Let `μ` and `ν` be right Haar measures on `G(𝔸_K)`
and on `Z(𝔸_K)G(K)`. There is exactly one right invariant measure `ρ` on the quotient, finite on
compact sets, with `∫ f dμ = ∫_{Z(𝔸_K)G(K)\G(𝔸_K)} ∫_{Z(𝔸_K)G(K)} f(h g) dν(h) dρ` for every
compactly supported continuous `f`. The proof takes `ρ = ν.quotientMeasure μ`. -/
theorem exists_unique_quotientMeasure_quotientPointsSupRange (hI : I.IsCentral)
    [MeasurableSpace (AdelicPoints (𝓞 K) K H)] [BorelSpace (AdelicPoints (𝓞 K) K H)]
    (μ : Measure (AdelicPoints (𝓞 K) K H)) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (ν : Measure (quotientPointsSupRange I)) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν]
    [ν.IsOpenPosMeasure] :
    ∃! ρ : Measure (orbitRel.Quotient (quotientPointsSupRange I) (AdelicPoints (𝓞 K) K H)),
      IsFiniteMeasureOnCompacts ρ ∧
      SMulInvariantMeasure (AdelicPoints (𝓞 K) K H)ᵐᵒᵖ
        (orbitRel.Quotient (quotientPointsSupRange I) (AdelicPoints (𝓞 K) K H)) ρ ∧
      ∀ f : AdelicPoints (𝓞 K) K H → ℝ, Continuous f → HasCompactSupport f →
        ∫ g, f g ∂μ = ∫ q, ∫ h : quotientPointsSupRange I, f (h * q.out) ∂ν ∂ρ :=
  have := isClosed_quotientPointsSupRange hI.isNormal
  have := locallyCompactSpace_quotientPointsSupRange hI.isNormal
  (quotientPointsSupRange I).exists_unique_quotientMeasure μ ν
    (modularCharacter_coe_quotientPointsSupRange hI)

end TauCeti.AdelicPoints
