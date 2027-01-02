/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Twist

/-!
# The twist of the braided F-symbol model

Let `Q` be R-symbols for F-symbols `P`, and give the model of `P` the braiding of `Q` and a pivotal
structure. The twist acts on `simple a` by a scalar `θ_a`, and
`θ_a d_a = ∑_c tr((R^{aa}_c)⁻¹) d_c`, where `R^{aa}_c` are the matrices of `Q` and `d` are the right
dimensions of the simple objects. If the labels have duals, this gives `θ_a` in terms of `P`, `Q`
and the scalars of the pivotal structure. The inverse twist satisfies
`θ_a⁻¹ d'_a = ∑_c tr(R^{aa}_c) d'_c`, where `d'` are the left dimensions. For a spherical structure
the left and the right dimensions agree.

## Main results

* `TauCeti.RSymbols.twistScalar_smul_rightDim_simple` and
  `TauCeti.RSymbols.twistScalar_inv_smul_leftDim_simple`: the formulas for `θ_a d_a` with the right
  dimensions `d`, and for `θ_a⁻¹ d'_a` with the left dimensions `d'`.
* `TauCeti.RSymbols.twistScalar_simple_eq_sum` and
  `TauCeti.RSymbols.twistScalar_inv_simple_eq_sum`: the twist and its inverse as elements of `R`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, eq. (211) and (213), pp. 82-83.
-/

public section

open CategoryTheory MonoidalCategory

universe u v

namespace TauCeti.RSymbols

open FSymbols Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}
  {P : FSymbols R N} (Q : RSymbols P)

section Dimension

variable [RigidCategory (Model P.toPreFSymbols)] [PivotalCategory (Model P.toPreFSymbols)]

/-- **The formula for the twist of the model.** `θ_a d_a = ∑_c tr((R^{aa}_c)⁻¹) d_c`, where `d` are
the right dimensions of the simple objects. -/
theorem twistScalar_smul_rightDim_simple (a : ι) :
    letI := Q.braidedCategory
    letI := balancedOfBraidedPivotal (Model P.toPreFSymbols)
    (BalancedCategory.twistScalar (bijective_algebraMap_simple (P := P.toPreFSymbols) a) : R) •
        rightDim (simple P.toPreFSymbols a) =
      ∑ c, (Q.Rinv a a c).trace • rightDim (simple P.toPreFSymbols c) := by
  let := Q.braidedCategory
  simpa only [Q.standardFusionBasis_rSymbols_Rinv] using
    P.standardFusionBasis.twistScalar_smul_rightDim_eq_sum_rSymbols isSplitSimpleFamily_simple a

/-- **The formula for the inverse twist of the model.** `θ_a⁻¹ d_a = ∑_c tr(R^{aa}_c) d_c`, where
`d` are the left dimensions of the simple objects. -/
theorem twistScalar_inv_smul_leftDim_simple (a : ι) :
    letI := Q.braidedCategory
    letI := balancedOfBraidedPivotal (Model P.toPreFSymbols)
    (↑(BalancedCategory.twistScalar
        (bijective_algebraMap_simple (P := P.toPreFSymbols) a))⁻¹ : R) •
        leftDim (simple P.toPreFSymbols a) =
      ∑ c, (Q.R a a c).trace • leftDim (simple P.toPreFSymbols c) := by
  let := Q.braidedCategory
  simpa only [Q.standardFusionBasis_rSymbols_R] using
    P.standardFusionBasis.twistScalar_inv_smul_leftDim_eq_sum_rSymbols isSplitSimpleFamily_simple a

end Dimension

variable {bar : ι → ι} (h : P.IsDuality bar)

/-- **The twist of the model is determined by the data.** With the zigzag scalars `s` of `P` and the
scalars `t` of the pivotal structure, `θ_a = t_a⁻¹ s_a ∑_c tr((R^{aa}_c)⁻¹) t_c s_c⁻¹`. -/
theorem twistScalar_simple_eq_sum :
    letI := h.rigidCategory
    letI := Q.braidedCategory
    ∀ (T : PivotalCategory (Model P.toPreFSymbols)) (a : ι),
      letI := balancedOfBraidedPivotal (Model P.toPreFSymbols)
      (BalancedCategory.twistScalar (bijective_algebraMap_simple (P := P.toPreFSymbols) a) : R) =
        ↑(((h.modelPivotalEquiv T).val a)⁻¹ * h.scalar a) *
          ∑ c, (Q.Rinv a a c).trace * ↑((h.modelPivotalEquiv T).val c * (h.scalar c)⁻¹) := by
  let := h.rigidCategory
  let := Q.braidedCategory
  intro T a
  rw [h.modelPivotalEquiv_eq]
  simpa only [Q.standardFusionBasis_rSymbols_Rinv] using
    h.twistScalar_eq_sum_rSymbols P.standardFusionBasis isSplitSimpleFamily_simple
      P.standardFusionBasis_fSymbols a

/-- **The inverse twist of the model is determined by the data.** With the zigzag scalars `s` of `P`
and the scalars `t` of the pivotal structure,
`θ_a⁻¹ = t_a s_ā ∑_c tr(R^{aa}_c) (t_c s_{bar c})⁻¹`. -/
theorem twistScalar_inv_simple_eq_sum :
    letI := h.rigidCategory
    letI := Q.braidedCategory
    ∀ (T : PivotalCategory (Model P.toPreFSymbols)) (a : ι),
      letI := balancedOfBraidedPivotal (Model P.toPreFSymbols)
      (↑(BalancedCategory.twistScalar
          (bijective_algebraMap_simple (P := P.toPreFSymbols) a))⁻¹ : R) =
        ↑((h.modelPivotalEquiv T).val a * h.scalar (bar a)) *
          ∑ c, (Q.R a a c).trace * ↑((h.modelPivotalEquiv T).val c * h.scalar (bar c))⁻¹ := by
  let := h.rigidCategory
  let := Q.braidedCategory
  intro T a
  rw [h.modelPivotalEquiv_eq]
  simpa only [Q.standardFusionBasis_rSymbols_R] using
    h.twistScalar_inv_eq_sum_rSymbols P.standardFusionBasis isSplitSimpleFamily_simple
      P.standardFusionBasis_fSymbols a

end TauCeti.RSymbols
