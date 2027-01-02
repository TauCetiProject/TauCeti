/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Basic
public import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Normal
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.MeasureTheory.Measure.Haar.Complement
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Complement
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# The modulus of a parabolic subgroup over the adeles

Let `G` be an affine group of finite type over a number field `K` and let `P = N ⋊ M` be a closed
subgroup with a Levi decomposition, for instance a parabolic subgroup of a connected reductive
group. Here `P(𝔸_K)` is a subgroup of `G(𝔸_K)`, as needed for integration over `G(𝔸_K)`. Its modular
character is the modulus `δ_P(p) = ‖det(Ad(p) | Lie P)‖`, by
`TauCeti.AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_adjointModulus`. This file shows
that `δ_P` is the factor by which conjugation scales the Haar measures of `N(𝔸_K)`, that it is
trivial on `N(𝔸_K)`, and that it equals `‖det(Ad(p) | Lie N)‖`.

`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Complement` has the corresponding
results for a semidirect product `P = N ⋊ M` which is the whole affine group.

## Main results

* `TauCeti.HopfIdeal.IsLeviDecomposition.conjHaarChar_inclusion_eq_modularCharacter`,
  `TauCeti.HopfIdeal.IsLeviDecomposition.conjHaarChar_inclusion_right_eq_modularCharacter`:
  conjugation by `p ∈ P(𝔸_K)`, and in particular by `m ∈ M(𝔸_K)`, scales the Haar measures of
  `N(𝔸_K)` by `δ_P(p)`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.modularCharacter_inclusion_left_eq_one`: `δ_P` is trivial
  on `N(𝔸_K)`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.adjointModulus_map_mkQuotient_eq_modularCharacter`:
  `δ_P` is the modulus `‖det(Ad(p) | Lie N)‖` on `N`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 21.
-/

public section

open CategoryTheory MeasureTheory NumberField TauCeti.CommHopfAlgCat TauCeti.GlobalNumberFields
open MeasureTheory.Measure (modularCharacter)
open scoped NNReal TauCeti.PointTopology

universe u

namespace TauCeti.HopfIdeal.IsLeviDecomposition

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  {P N M : HopfIdeal K G}

local notation "𝔸" => CommAlgCat.of K (AdeleRing (𝓞 K) K)

/-- **The modulus of a parabolic subgroup is the Haar character of conjugation on the unipotent
radical.** Let `P = N ⋊ M` be a Levi decomposition. Conjugation by `p ∈ P(𝔸_K)` scales the Haar
measures of `N(𝔸_K)` by the modular character `δ_P(p)` of `P(𝔸_K)`. -/
theorem conjHaarChar_inclusion_eq_modularCharacter (h : P.IsLeviDecomposition N M)
    (p : quotientPointsSubgroup G.obj P 𝔸) :
    Subgroup.conjHaarChar (G := AdelicPoints (𝓞 K) K G) (quotientPointsSubgroup G.obj N 𝔸)
        (Subgroup.inclusion (h.quotientPointsSubgroup_le_normalizer 𝔸) p) = modularCharacter p :=
  (h.isLocalComplement_quotientPointsSubgroup 𝔸).conjHaarChar_inclusion_eq_modularCharacter
    (G := AdelicPoints (𝓞 K) K G) _
    (AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive h.reductive) p

/-- Let `P = N ⋊ M` be a Levi decomposition. Conjugation by `m ∈ M(𝔸_K)` scales the Haar measures
of `N(𝔸_K)` by the modular character `δ_P(m)` of `P(𝔸_K)`. Here `M(𝔸_K)` is included directly in the
normalizer of `N(𝔸_K)`, as in `Subgroup.IsLocalComplement.isHaarMeasure_map_mul_mul`. -/
theorem conjHaarChar_inclusion_right_eq_modularCharacter (h : P.IsLeviDecomposition N M)
    (m : quotientPointsSubgroup G.obj M 𝔸) :
    Subgroup.conjHaarChar (G := AdelicPoints (𝓞 K) K G) (quotientPointsSubgroup G.obj N 𝔸)
        (Subgroup.inclusion ((quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸).trans
          (h.quotientPointsSubgroup_le_normalizer 𝔸)) m) =
      modularCharacter
        (Subgroup.inclusion (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) := by
  rw [← h.conjHaarChar_inclusion_eq_modularCharacter]
  exact congrArg _ <| Subtype.ext <| by simp only [Subgroup.coe_inclusion]

/-- For a Levi decomposition `P = N ⋊ M`, the modular character `δ_P` of `P(𝔸_K)` is trivial on
`N(𝔸_K)`. So `δ_P(n m) = δ_P(m)` for `n ∈ N(𝔸_K)` and `m ∈ M(𝔸_K)`. -/
theorem modularCharacter_inclusion_left_eq_one (h : P.IsLeviDecomposition N M)
    (n : quotientPointsSubgroup G.obj N 𝔸) :
    modularCharacter
      (Subgroup.inclusion (quotientPointsSubgroup_le_of_le G.obj h.le_left 𝔸) n) = 1 := by
  have hc := h.isLocalComplement_quotientPointsSubgroup 𝔸
  have hn := hc.modularCharacter_mul (G := AdelicPoints (𝓞 K) K G)
    (hc.right_le.trans (h.quotientPointsSubgroup_le_normalizer 𝔸)) n 1
  rwa [map_one, map_one, map_one, map_one, mul_one, mul_one, mul_one,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent
      ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).1 h.smoothUnipotent).2,
    one_apply] at hn

/-- **The modulus of a parabolic subgroup is the modulus on its unipotent radical.** Let `P = N ⋊ M`
be a Levi decomposition. Then `δ_P(p) = ‖det(Ad(p) | Lie N)‖`, because `Lie P / Lie N` is the Lie
algebra of the reductive group `M`, on which the adjoint action has determinant one. -/
theorem adjointModulus_map_mkQuotient_eq_modularCharacter (h : P.IsLeviDecomposition N M)
    (p : quotientPointsSubgroup G.obj P 𝔸) :
    (h.isNormal_map_mkQuotient.adjointModulus
      ((PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) G.obj P).symm
        p) : ℝ≥0) = modularCharacter p := by
  have : Algebra.FiniteType K (CommHopfAlgCat.quotient G.obj P) :=
    (FiniteTypeCommHopfAlgCat.quotient G P).property
  let r := CommHopfAlgCat.mkQuotient G.obj P
  -- As a subgroup of the affine group `P`, `M` is reductive.
  have hM : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.quotient G P) (M.map r.hom)) :=
    (reductiveCommHopfAlgProperty K).prop_of_iso
      (ObjectProperty.isoMk _ (r.quotientIsoQuotientQuotient rfl h.le_right)) h.reductive
  rw [AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_adjointModulus,
    h.isComplement_map_mkQuotient.adjointModulus_eq_of_reductive h.isNormal_map_mkQuotient hM]

end TauCeti.HopfIdeal.IsLeviDecomposition
