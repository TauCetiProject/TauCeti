/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# The wedge product of continuous covectors

A finite tuple of continuous scalar-valued linear maps on a normed vector space has a wedge
product whose value on a tuple of vectors is the determinant of the matrix of pairings.
Bundled as a continuous alternating map of the family of covectors, the construction has
continuity, multilinearity and alternation in the covectors themselves. It applies over every
nontrivially normed field. The evaluation and pullback formulas are `wedgeCovectors_apply` and
`wedgeCovectors_compContinuousLinearMap`.

The coordinate expansion `eq_sum_wedgeCovectors` expresses a continuous alternating form on
a finite product `I → 𝕜` as the sum over subsets of size `n`, ordered increasingly, of its
values on the corresponding standard basis vectors times the wedges of the matching
coordinate projections. It holds in every characteristic and supplies the coordinate
description of differential forms. For three-forms, `sum_wedgeCovectors_smulRight_apply` evaluates
the sums `∑ j k l, c j k l dxʲ ∧ dxᵏ ∧ dxˡ` over all triples of indices that are common in
differential geometry and physics.

The determinant argument is adapted from HodgeConjecture's
`HodgeConjecture/Mathlib/Analysis/NormedSpace/WedgeCovectors.lean`
(<https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/Analysis/NormedSpace/WedgeCovectors.lean>).
-/

public noncomputable section

namespace ContinuousAlternatingMap

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Fintype ι] [DecidableEq ι]

private def wedgeCovectorsMultilinear :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E →L[𝕜] 𝕜) (E [⋀^ι]→L[𝕜] 𝕜) :=
  ContinuousMultilinearMap.alternatizationL.compContinuousMultilinearMap
    (ContinuousLinearMap.compContinuousMultilinearMap
      (ContinuousLinearMap.apply 𝕜 _ (ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜))
      (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear 𝕜
        (fun _ : ι ↦ E) (fun _ : ι ↦ 𝕜) 𝕜))

private theorem wedgeCovectorsMultilinear_apply (L : ι → E →L[𝕜] 𝕜) (v : ι → E) :
    wedgeCovectorsMultilinear L v = (Matrix.of fun i j ↦ L i (v j)).det := by
  unfold wedgeCovectorsMultilinear
  -- Evaluating the composed multilinear maps first inserts the covectors into the
  -- multilinear product, then applies the bundled alternatization.
  change ContinuousMultilinearMap.alternatizationL
    ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compContinuousLinearMap L) v = _
  rw [ContinuousMultilinearMap.alternatizationL_apply, ← Matrix.det_transpose,
    Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp

/-- Wedge product of a finite family of continuous covectors, as a continuous alternating map
in the covectors. Its evaluation is the determinant of the matrix of pairings
(`wedgeCovectors_apply`). -/
def wedgeCovectors : (E →L[𝕜] 𝕜) [⋀^ι]→L[𝕜] (E [⋀^ι]→L[𝕜] 𝕜) where
  toContinuousMultilinearMap := wedgeCovectorsMultilinear
  map_eq_zero_of_eq' L i j h hij := by
    ext v
    -- The underlying multilinear map is evaluated on the covectors and the zero form on v.
    change wedgeCovectorsMultilinear L v = 0
    rw [wedgeCovectorsMultilinear_apply]
    exact Matrix.det_zero_of_row_eq hij (funext fun k ↦ by simp [h])

/-- The value of a wedge of covectors is the determinant of their pairing matrix. -/
@[simp]
theorem wedgeCovectors_apply (L : ι → E →L[𝕜] 𝕜) (v : ι → E) :
    wedgeCovectors L v = (Matrix.of fun i j ↦ L i (v j)).det :=
  wedgeCovectorsMultilinear_apply L v

/-- Pulling back every covector commutes with their wedge product. -/
theorem wedgeCovectors_compContinuousLinearMap {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (L : ι → F →L[𝕜] 𝕜) (T : E →L[𝕜] F) :
    wedgeCovectors (fun i ↦ (L i).comp T) =
      (wedgeCovectors L).compContinuousLinearMap T := by
  ext v
  simp [wedgeCovectors_apply]

end ContinuousAlternatingMap

namespace ContinuousAlternatingMap

variable {𝕜 I : Type*} [NontriviallyNormedField 𝕜] [Fintype I] [LinearOrder I] {n : ℕ}

/-- A continuous alternating form on a finite product expands in wedges of the coordinate
covectors. The coefficient for a subset of size `n` is its value on the corresponding standard
basis vectors in increasing order. The expansion holds in every characteristic. -/
theorem eq_sum_wedgeCovectors (ω : (I → 𝕜) [⋀^Fin n]→L[𝕜] 𝕜) :
    ω = ∑ s : Set.powersetCard I n,
      ω (fun a ↦ Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s a) 1) •
        wedgeCovectors
          (fun a ↦ ContinuousLinearMap.proj (Set.powersetCard.ofFinEmbEquiv.symm s a)) := by
  ext v
  simp only [sum_apply, smul_apply, smul_eq_mul, wedgeCovectors_apply]
  let X : Matrix I (Fin n) 𝕜 := Matrix.of fun i j ↦ v j i
  have hv : (fun a ↦ X.col a) = v := by
    funext a i
    simp [X, Matrix.col]
  have h := ω.toAlternatingMap.map_col_eq_sum_det_submatrix X
  rw [hv] at h
  rw [← coe_toAlternatingMap, h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, mul_comm, coe_toAlternatingMap]
  have hm : X.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id =
      Matrix.of (fun i j ↦ ContinuousLinearMap.proj (R := 𝕜)
        (Set.powersetCard.ofFinEmbEquiv.symm s i) (v j)) := by
    ext i j
    simp [X]
  rw [hm]

section ThreeForms

variable {𝕜 E F W ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
  [Fintype ι]

/-- **A three-form given by a sum over all triples of indices.** Let `xʲ` be the coordinates of a
basis `b`. The three-form `∑ j k l, T(b_j, b_k, b_l) dxʲ ∧ dxᵏ ∧ dxˡ`, for a trilinear
`T(u, v, w) = a(u)(C(v, w))`, takes on `(u, v, w)` the signed sum of the values of `T` over the six
orderings of `u, v, w`. -/
theorem sum_wedgeCovectors_smulRight_apply (b : Module.Basis ι 𝕜 E) (a : E →L[𝕜] F →L[𝕜] W)
    (C : E →L[𝕜] E →L[𝕜] F) (u v w : E) :
    (∑ j, ∑ k, ∑ l, (wedgeCovectors ![LinearMap.toContinuousLinearMap (b.coord j),
        LinearMap.toContinuousLinearMap (b.coord k),
        LinearMap.toContinuousLinearMap (b.coord l)]).smulRight (a (b j) (C (b k) (b l))))
        ![u, v, w] =
      a u (C v w - C w v) - a v (C u w - C w u) + a w (C u v - C v u) := by
  -- The expansion of `a(u)(C(v, w))` in the basis.
  have hsum (u v w : E) : a u (C v w) = ∑ j, ∑ k, ∑ l,
      (b.repr u j * b.repr v k * b.repr w l) • a (b j) (C (b k) (b l)) := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [_root_.map_sum, _root_.map_smul, _root_.sum_apply, _root_.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [← b.sum_repr v]
    simp only [_root_.map_sum, _root_.map_smul, _root_.sum_apply, _root_.smul_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← b.sum_repr w]
    simp only [_root_.map_sum, _root_.map_smul, Finset.smul_sum, smul_smul, mul_assoc]
  simp only [_root_.map_sub, _root_.sum_apply, smulRight_apply, wedgeCovectors_apply]
  rw [hsum u v w, hsum u w v, hsum v u w, hsum v w u, hsum w u v, hsum w v u]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  module

end ThreeForms

end ContinuousAlternatingMap
