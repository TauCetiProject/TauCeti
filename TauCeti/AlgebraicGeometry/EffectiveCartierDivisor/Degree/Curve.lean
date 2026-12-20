/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Curve
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank

/-!
# Relative degree of effective Cartier divisors on curves

The rank of a divisor subscheme over a field equals the sum of its local colengths weighted
by the residue degrees. This also computes the relative degree of the resulting Weil divisor.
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
  have hdim :=
    (relativeDimensionLE_iff_of_subsingleton f).mp (inferInstance : RelativeDimensionLE 1 f)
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
