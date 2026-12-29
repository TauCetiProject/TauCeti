/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Curve
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.QuasiFiniteSubscheme
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Length

/-!
# Relative degree of effective Cartier divisors on curves

The rank of a divisor subscheme over a field equals the sum of its local colengths weighted
by the residue degrees. This also computes the relative degree of the resulting Weil divisor.
In particular, a closed subscheme of a smooth curve supported at a rational point `x` is cut out by
the power of the ideal sheaf of `x` whose exponent is its rank over the field
(`AlgebraicGeometry.Scheme.IdealSheafData.eq_ker_pow_finrank_of_support_subset_range`). For any
locally quasi-finite closed subscheme, the same holds in the local ring at `x`, the exponent being
the local length
(`AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_section_eq_stalkIdeal_ker_pow`).
-/

public section

open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EffectiveCartierDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [RelativeDimensionLE 1 f] [QuasiCompact f]

/-- The rank of the subscheme of a divisor is its residue-degree-weighted multiplicity sum. -/
theorem finrank_eq_weight_multiplicities {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (s : Spec (.of k)) :
    (I.subschemeι ≫ f).finrank s =
      Finsupp.weight (fun x : CodimensionOnePoint X ↦ f.residueDegree x) (multiplicities f hI) := by
  have : IsFinite (I.subschemeι ≫ f) :=
    hI.isFinite_subschemeι_comp_of_relativeDimensionLE_one f
  have hdim := (relativeDimensionLE_iff_of_field f).mp (inferInstance : RelativeDimensionLE 1 f)
  rw [Scheme.Hom.finrank_comp_eq_finsum_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
  rw [← TauCeti.finsum_comp_eq_of_injective (g := Subtype.val (p := fun x : X ↦ coheight x = 1))
    Subtype.val_injective _ (fun x hx ↦ by
      have hout : x ∉ I.support := fun h ↦ hx ⟨⟨x, hI.coheight_eq_one_of_mem_support hdim h⟩, rfl⟩
      simp [I.stalkIdeal_eq_top_of_notMem_support hout])]
  simp_rw [← multiplicities_apply f hI]
  simp only [Finsupp.weight_apply, smul_eq_mul, mul_comm, Finsupp.sum]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  exact Finsupp.mem_support_iff.mpr fun hzero ↦ hx (by simp [hzero])

/-- The effective Weil divisor with these multiplicities has degree equal to the rank of the
divisor subscheme over the field. -/
theorem relativeDegree_ofFinsupp_multiplicities {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (s : Spec (.of k)) :
    SchemeWeilDivisor.relativeDegree f (WeilDivisor.ofFinsupp (multiplicities f hI)) =
      ((I.subschemeι ≫ f).finrank s : ℤ) := by
  rw [SchemeWeilDivisor.relativeDegree_ofFinsupp, finrank_eq_weight_multiplicities f hI,
    Finsupp.weight_apply]
  simp [Finsupp.sum, mul_comm]

end TauCeti.AlgebraicGeometry.EffectiveCartierDivisor

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [SmoothOfRelativeDimension 1 f] {I : X.IdealSheafData}

/-- **The multiplicity of a rational point in a subscheme of a curve.** Let `x` be a rational point
of a smooth curve `X` over a field `k`, and `V(I)` a closed subscheme of `X` which is locally
quasi-finite over `k`, that is, contains no component of `X`. In the local ring of `X` at `x`, the
ideal of `V(I)` is the `n`-th power of the ideal of `x`, where `n` is the length of the quotient by
the ideal of `V(I)`. -/
theorem stalkIdeal_section_eq_stalkIdeal_ker_pow {x : Spec (.of k) ⟶ X} (hx : x ≫ f = 𝟙 _)
    [LocallyQuasiFinite (I.subschemeι ≫ f)] (y : Spec (.of k)) :
    I.stalkIdeal (x y) = x.ker.stalkIdeal (x y) ^ (Module.length (X.presheaf.stalk (x y))
      (X.presheaf.stalk (x y) ⧸ I.stalkIdeal (x y))).toNat := by
  obtain rfl : IsLocalRing.closedPoint k = y := Subsingleton.elim _ _
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hC : I.IsEffectiveCartier := isEffectiveCartier_of_locallyQuasiFinite_of_field f
  have := isClosedImmersion_of_comp_eq_id f x hx
  set P : X := x (IsLocalRing.closedPoint k)
  have hrange : Set.range x = {P} :=
    Set.range_eq_singleton fun y ↦ congrArg x (Subsingleton.elim y _)
  have := isRegularLocalRing_stalk_of_smooth f P
  have : IsDiscreteValuationRing (X.presheaf.stalk P) :=
    isDiscreteValuationRing_stalk_of_isClosed_of_smoothOfRelativeDimension f
      (isClosed_singleton_of_section hx)
  rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range, hrange]
  exact (Ideal.eq_maximalIdeal_pow_length_quotient _ (hC.stalkIdeal_ne_bot P)).trans
    (congrArg (· ^ _) (stalkIdeal_vanishingIdeal_closure_singleton_self P).symm)

/-- **A closed subscheme of a curve supported at a rational point is a multiple of the point.**
Let `x` be a rational point of a smooth curve `X` over a field `k`, and `I` the ideal sheaf of a
closed subscheme of `X` which has no point other than `x`. Then `I` is the `n`-th power of the ideal
sheaf of `x`, where `n` is the rank of the subscheme over `k`. -/
theorem eq_ker_pow_finrank_of_support_subset_range {x : Spec (.of k) ⟶ X} (hx : x ≫ f = 𝟙 _)
    (hI : (I.support : Set X) ⊆ Set.range x) (s : Spec (.of k)) :
    I = x.ker ^ (I.subschemeι ≫ f).finrank s := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
  have : IsFinite (I.subschemeι ≫ f) :=
    I.isFinite_subschemeι_comp_of_finite_support k ((Set.finite_range x).subset hI)
  have := isClosedImmersion_of_comp_eq_id f x hx
  set P : X := x (IsLocalRing.closedPoint k)
  have hrange : Set.range x = {P} :=
    Set.range_eq_singleton fun y ↦ congrArg x (Subsingleton.elim y _)
  have hdeg : f.residueDegree P = 1 := residueDegree_eq_one_of_section hx _
  -- `V(I)` has no point other than `P`, so its rank is the length of its local ring at `P`
  have hrank : (I.subschemeι ≫ f).finrank s =
      (Module.length (X.presheaf.stalk P) (X.presheaf.stalk P ⧸ I.stalkIdeal P)).toNat := by
    rw [Scheme.Hom.finrank_comp_eq_finsum_of_isClosedImmersion, ker_subschemeι,
      finsum_eq_single _ P fun y hy ↦ ?_, hdeg, one_mul]
    simp [I.stalkIdeal_eq_top_of_notMem_support fun h ↦ hy (hrange.le (hI h))]
  -- compare the two ideal sheaves on stalks
  have hstalk (y : X) : I.stalkIdeal y = (x.ker ^ (I.subschemeι ≫ f).finrank s).stalkIdeal y := by
    rw [stalkIdeal_pow]
    by_cases hy : y = P
    · subst hy
      rw [hrank]
      exact stalkIdeal_section_eq_stalkIdeal_ker_pow hx _
    · rw [I.stalkIdeal_eq_top_of_notMem_support fun h ↦ hy (hrange.le (hI h)),
        x.stalkIdeal_ker_eq_top_of_notMem_range (hrange ▸ hy), Ideal.top_pow]
  exact le_antisymm (le_iff_forall_stalkIdeal_le.mpr fun y ↦ (hstalk y).le)
    (le_iff_forall_stalkIdeal_le.mpr fun y ↦ (hstalk y).ge)

end AlgebraicGeometry.Scheme.IdealSheafData
