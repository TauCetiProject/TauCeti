/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Subquotient
public import TauCeti.Order.HarderNarasimhan.Basic

/-!
# The degree of saturated subbundles

Let `X` be a proper normal integral curve over a field `k` and `E` a vector bundle on `X`. The
saturated subbundles `E_A` of `E` are indexed by the subspaces `A` of its generic fiber; see
`TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic`. Their degree is supermodular on the
lattice of these subspaces, because `E_A / E_{A ∩ B} ⟶ E_{A + B} / E_B` is a monomorphism of bundles
of the same rank, along which the degree can only grow. With the dimension as rank, this makes the
subspaces a modular lattice with a rank and a degree (`TauCeti.RankDegree`), to which the
lattice-theoretic Harder–Narasimhan theorem applies.

## Main declarations

* `FiniteLocallyFreeSheaf.degree_subquotient`: `deg (E_B / E_A) = deg E_B - deg E_A`.
* `FiniteLocallyFreeSheaf.degree_quotientSaturatedSubbundle`: `deg (E / E_A) = deg E - deg E_A`.
* `FiniteLocallyFreeSheaf.degree_saturatedSubbundle_add_le`: the degree is supermodular.
* `FiniteLocallyFreeSheaf.rankDegree`: the rank and the degree on the subspaces of the generic
  fiber.

## References

* G. Harder and M. S. Narasimhan, *On the cohomology groups of moduli spaces of vector bundles on
  curves*, Math. Ann. 212 (1975), 215–248.
-/

public section

open CategoryTheory Module
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-! ### The degree on subspaces of the generic fiber -/

section Degree

variable [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [IsLocallyNoetherian X] [IsNormalScheme X]
  (hX : topologicalKrullDim X ≤ 1) (E : FiniteLocallyFreeSheaf X)
  {A B : Submodule X.functionField ((genericFiber X).obj E).obj}

/-- For `A ≤ B`, the degree of the subquotient `E_B / E_A` is `deg E_B - deg E_A`. -/
@[simp]
theorem degree_subquotient (h : A ≤ B) :
    degree k (E.subquotient hX A B) =
      degree k (E.saturatedSubbundle B hX) - degree k (E.saturatedSubbundle A hX) := by
  rw [degree_add_of_shortExact k hX (E.shortExact_subquotient hX h)]
  ring

/-- The degree of the quotient `E / E_A` by a saturated subbundle is `deg E - deg E_A`. -/
@[simp]
theorem degree_quotientSaturatedSubbundle
    (A : Submodule X.functionField ((genericFiber X).obj E).obj) :
    degree k (E.quotientSaturatedSubbundle A hX) =
      degree k E - degree k (E.saturatedSubbundle A hX) := by
  rw [degree_add_of_shortExact k hX (E.shortExact_quotientSaturatedSubbundle A hX),
    add_sub_cancel_left]

/-- **The degree of saturated subbundles is supermodular**:
`deg E_A + deg E_B ≤ deg E_{A + B} + deg E_{A ∩ B}`. The map `E_A / E_{A ∩ B} ⟶ E_{A + B} / E_B` is
a monomorphism of vector bundles of the same rank. -/
theorem degree_saturatedSubbundle_add_le
    (A B : Submodule X.functionField ((genericFiber X).obj E).obj) :
    degree k (E.saturatedSubbundle A hX) + degree k (E.saturatedSubbundle B hX) ≤
      degree k (E.saturatedSubbundle (A ⊔ B) hX) + degree k (E.saturatedSubbundle (A ⊓ B) hX) := by
  have := E.mono_subquotientMap hX (A := A ⊓ B) (B := A) (A' := B) (B' := A ⊔ B)
    (inf_le_left.trans inf_le_right) le_sup_left (inf_comm B A).le
  have hle := degree_le_of_mono k hX (E.subquotientMap hX (A := A ⊓ B) (B := A) (A' := B)
    (B' := A ⊔ B) (inf_le_left.trans inf_le_right) le_sup_left) (by
      have := Submodule.finrank_sup_add_finrank_inf_eq A B
      rw [rank_subquotient _ _ inf_le_left, rank_subquotient _ _ le_sup_right]
      omega)
  rw [degree_subquotient _ _ _ inf_le_left, degree_subquotient _ _ _ le_sup_right] at hle
  linarith

omit [IsProper (X ↘ Spec (.of k))] in
/-- The saturated subbundle of the zero subspace has degree zero. -/
@[simp]
theorem degree_saturatedSubbundle_bot : degree k (E.saturatedSubbundle ⊥ hX) = 0 := by
  have hZ : Limits.IsZero (E.saturatedSubbundle ⊥ hX).obj :=
    (E.saturatedSubsheaf ⊥).isZero_sheaf_of_bot E.submodule_saturatedSubsheaf_bot
  have hF : Limits.IsZero (FixedRank.free X 0).obj.obj := by
    rw [FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]
    exact TauCeti.SheafOfModules.isZero_free _
  rw [degree_congr k (hZ.iso hF), degree_obj, FixedRank.vectorBundleDegree_free]

omit [IsProper (X ↘ Spec (.of k))] in
/-- The saturated subbundle of the whole generic fiber has the degree of `E`. -/
@[simp]
theorem degree_saturatedSubbundle_top :
    degree k (E.saturatedSubbundle ⊤ hX) = degree k E := by
  have : IsIso (E.saturatedSubbundleι ⊤ hX).hom := by
    rw [saturatedSubbundleι_hom]
    exact (E.saturatedSubsheaf ⊤).isIso_ι_of_top E.submodule_saturatedSubsheaf_top
  exact degree_congr k (asIso (E.saturatedSubbundleι ⊤ hX).hom)

end Degree

/-! ### The rank and degree on subspaces -/

variable (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [X.IsCurveOver k]
  [IsLocallyNoetherian X] [IsNormalScheme X] (E : FiniteLocallyFreeSheaf X)

/-- **The rank and degree of the saturated subbundles of a vector bundle on a normal curve.** The
saturated subbundles of `E` form the modular lattice of subspaces of its generic fiber, with the
rank and the supermodular degree of vector bundles. -/
def rankDegree : RankDegree (Submodule X.functionField ((genericFiber X).obj E).obj) 𝕜 where
  rank W := finrank X.functionField W
  degree W := degree k (E.saturatedSubbundle W (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le)
  rank_strictMono := Submodule.finrank_strictMono
  rank_sup_add_rank_inf A B := Submodule.finrank_sup_add_finrank_inf_eq A B
  isSubmodular_neg_degree := (isSubmodular_def _).2 fun A B ↦ by
    have := (Int.cast_le (R := 𝕜)).mpr (E.degree_saturatedSubbundle_add_le k
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le A B)
    push_cast at this
    linarith

/-- The rank of a subspace is its dimension, the rank of the saturated subbundle. -/
@[simp]
theorem rank_rankDegree (W : Submodule X.functionField ((genericFiber X).obj E).obj) :
    (E.rankDegree k 𝕜).rank W = finrank X.functionField W :=
  (rfl)

/-- The degree of a subspace is the degree of the saturated subbundle. -/
@[simp]
theorem degree_rankDegree (W : Submodule X.functionField ((genericFiber X).obj E).obj) :
    (E.rankDegree k 𝕜).degree W =
      degree k (E.saturatedSubbundle W (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le) :=
  (rfl)

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
