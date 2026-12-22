/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ProjectionFormula
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Normalization.Modification

/-!
# Orders of a regular function on the finite normalization

Let `M` be an integral scheme, locally of finite type over a field, and `ν : M^ν ⟶ M` its
normalization in its function field, which is a finite modification. For a rational function `x`
regular at a point `q` of `M`, the order of `x` at `q` is nonzero exactly when the order of `ν^* x`
is nonzero at some point of `M^ν` over `q`. By the projection formula for `ν`, of topological degree
one, the order of `x` at a codimension-one `q` is the sum of the nonnegative orders
`[κ(w) : κ(q)] ord_w(ν^* x)`, and `ν` preserves codimension one.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.ord_ne_zero_iff_exists_ord_fromNormalization_ne_zero`: at a
  point where `x` is regular, `x` has nonzero order exactly when `ν^* x` has nonzero order at some
  point over it.
-/

public section

open AlgebraicGeometry Order CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Scheme

variable {M : Scheme.{u}} [IsIntegral M] [IsLocallyNoetherian M]
  [IsLocallyNoetherian (M.fromSpecStalk (genericPoint M)).normalization]

/-- Over a field, at a point `q` where `x` is regular, `x` has nonzero order exactly when its
pullback has nonzero order at some point of the normalization over `q`: by the projection formula
for the finite birational normalization, the order of `x` at a codimension-one `q` is the sum of
the nonnegative orders `[κ(w) : κ(q)] ord_w(ν^* x)`, and the normalization preserves codimension
one. -/
theorem ord_ne_zero_iff_exists_ord_fromNormalization_ne_zero
    {k : Type u} [Field k] (s : M ⟶ Spec (.of k)) [LocallyOfFiniteType s] {x : M.functionField}
    {q : M} (a : M.presheaf.stalk q) (ha : algebraMap _ M.functionField a = x) :
    M.ord x q ≠ 0 ↔ ∃ w, (M.fromSpecStalk (genericPoint M)).fromNormalization w = q ∧
      (M.fromSpecStalk (genericPoint M)).normalization.ord
        ((M.fromSpecStalk (genericPoint M)).fromNormalization.functionFieldMap.hom x) w ≠ 0 := by
  set ν := (M.fromSpecStalk (genericPoint M)).fromNormalization with hν
  have : IsSchemeTheoreticallyDominant (M.fromSpecStalk (genericPoint M)) := .of_isDominant _
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType s
  have hnonneg (w) (hw : ν w = q) :
      0 ≤ (M.fromSpecStalk (genericPoint M)).normalization.ord (ν.functionFieldMap.hom x) w := by
    subst hw
    rw [← ha, Scheme.Hom.functionFieldMap_algebraMap_stalk]
    rcases eq_or_ne (ν.stalkMap w a) 0 with h0 | h0
    · simp [h0]
    · exact Scheme.ord_algebraMap_nonneg h0
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  by_cases hq1 : coheight q = 1
  · -- The projection formula for `ν`, a modification, so of topological degree one.
    let : Fintype {w // ν w = q} := (ν.finite_preimage_singleton q).fintype
    have H := ν.finsum_residueDegree_mul_ord_functionFieldMap hq1 (Units.mk0 x hx)
    rw [IsModification.topologicalDegree_toRationalMap ν, Nat.cast_one, one_mul, Units.val_mk0,
      finsum_eq_sum_of_fintype] at H
    rw [← H, Ne, Finset.sum_eq_zero_iff_of_nonneg fun (w : {w // ν w = q}) _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hnonneg w w.property)]
    simp only [Finset.mem_univ, true_implies, not_forall, mul_eq_zero, Nat.cast_eq_zero,
      (ν.residueDegree_ne_zero_iff _).mpr (ν.finite_residueField _), false_or, Subtype.exists,
      exists_prop, ← hν]
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hq1, ne_self_iff_false, false_iff]
    rintro ⟨w, rfl, hw0⟩
    have hw1 : coheight w = 1 := by
      by_contra h
      exact hw0 (Scheme.ord_eq_zero_of_coheight_neq_one h _)
    exact hq1 (ν.coheight_apply_eq_one k s w hw1)

end TauCeti.AlgebraicGeometry.Scheme
