/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.HopfModification
public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Retract
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Zeta
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Orientation
import TauCeti.Data.SignType.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Lefschetz–Hopf theorem

Let `k` be a field. The **Lefschetz–Hopf theorem** says that the fixed-point index of a continuous
self-map `φ` of a compact Euclidean neighbourhood retract `X`, such as a finite polyhedron or a
compact boundaryless smooth manifold, is its Lefschetz number
(`ContinuousMap.`
`intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract`):

`i(φ) = L(φ) = ∑ₙ (-1) ^ n tr (φ_* | Hₙ(X; k))`.

No hypothesis is made on the fixed points of `φ`. Applied to the iterates of `φ`, it identifies the
fixed-point index zeta function `exp (∑ₙ i(φⁿ) tⁿ / n)` with the Lefschetz zeta function
`exp (∑ₙ L(φⁿ) tⁿ / n)` over a field of characteristic zero
(`ContinuousMap.fixedPointIndexZeta_eq_lefschetzZeta`).

The theorem is first proved for a simplicial self-map `f : K → K` of a complex on a finite,
linearly ordered vertex type
(`PreAbstractSimplicialComplex.SimplicialMap.`
`intCast_globalFixedPointIndex_realizationMap_eq_lefschetzNumber`), then for a continuous self-map
of a space homeomorphic to a finite polyhedron
(`ContinuousMap.intCast_globalFixedPointIndex_eq_lefschetzNumber`), and then for a retract of a
finite polyhedron, by commutativity of the index
(`ContinuousMap.globalFixedPointIndex_comp_comm`) and of the Lefschetz number.

The proof is Hopf's. The realization `|f|` preserves the skeleta, so its Hopf modification `ψ`
(`AbstractSimplicialComplex.hopfModification`) is homotopic to it and has fixed-point index
`∑_σ i_σ(ψ)`, the sum of its indices on the open simplices of `K`
(`AbstractSimplicialComplex.globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex`). On
the open simplex of an ordered `q`-simplex the index `i_σ(ψ)` is `(-1) ^ q` times the local degree
at the barycentre of `|f|` read in the affine chart of the open simplex
(`AbstractSimplicialComplex.hopfSimplexIndex_eq_neg_one_pow_mul_localDegree`). This file computes
that local degree, the *unit local contribution*.

**Simplicial maps read through a linear homeomorphism.** The computation is done in the generality
needed for a continuous self-map `φ` of `|K|`, which is homotopic to `|a| ∘ h⁻¹` for a simplicial
approximation `a : sd^r K → K` and the canonical homeomorphism `h : |sd^r K| ≃ₜ |K|`. Let
`h : |L| ≃ₜ |K|` be any homeomorphism linear in barycentric coordinates on the closed simplices of
`L`, and `a : L → K` a simplicial map. Then `h` does not lower the number of barycentric
coordinates (`AbstractSimplicialComplex.card_support_le_card_support_linearExtension`), so
`|a| ∘ h⁻¹` preserves the skeleta. For a `q`-cell `c` of `K`:

* **The fibre of the barycentre.** A point of the open simplex of `c` which `|a| ∘ h⁻¹` sends to
  the barycentre of `c` is the image under `h` of the barycentre of a `q`-cell `d` of `L`, with `h`
  mapping the vertices of `d` into the closed simplex of `c` and `a` mapping them onto those of `c`,
  `a (d i) = c (π i)`; conversely each such `d` gives such a point, and distinct cells give
  distinct points.
* **The local index.** Near such a point, `|a| ∘ h⁻¹` is affine on the open simplex of `c`. In
  barycentric coordinates `h` is the matrix `H_d` of the coordinates, with respect to the vertices
  of `c`, of the images of the vertices of `d`, and `|a|` permutes the coordinates by `π`. Read in
  the chart of the open simplex, the linear part has the same determinant `sign π / det H_d` as
  this affine self-map of the simplex, and `det H_d ≠ 0` because `h` is injective
  (`AbstractSimplicialComplex.linearIndependent_of_injective_linearExtension`). So the local index
  is `sign (det H_d) · sign π`.

Summing over the fibre, the index of the Hopf modification of `|a| ∘ h⁻¹` on the open simplex of `c`
is `(-1) ^ q ∑_d sign (det H_d) · (a_#)_(c, d)`, the sum over the `q`-cells `d` of `L` which `h`
maps into the closed simplex of `c`, where `(a_#)_(c, d)` is the coefficient of `c` in the image of
`d` under the induced map of ordered chains
(`AbstractSimplicialComplex.intCast_hopfSimplexIndex_realizationMap_comp_symm`). For the iterated
barycentric subdivision, the signs `sign (det H_d)` are the coefficients of the subdivision
operator `Sd^r` (`TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_apply_eq_sign_det`),
and the cells occurring in `Sd^r c` are exactly those which `h` maps into the closed simplex of `c`
(`TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_eq_sum`), so the sum is the diagonal
entry `(a_# ∘ Sd^r)_(c, c)`.

**Simplicial self-maps.** For `L = K` and `h = id`, the only cell in the closed simplex of `c` is
`c`, with identity coordinate matrix, so the interior index of the Hopf modification of `|f|` is
`(-1) ^ q (f_#)_(c, c)` (`AbstractSimplicialComplex.intCast_hopfSimplexIndex_realizationMap`). For
the reflection of a `1`-simplex this is `(-1) ^ 1 · (-1) = 1`. Summing over the simplices, the
index of `|f|` is the alternating sum of the traces of `f_#` over every commutative ring
(`PreAbstractSimplicialComplex.SimplicialMap.`
`intCast_globalFixedPointIndex_realizationMap_eq_finsum_neg_one_pow_trace`), and the Hopf trace
formula, with `f` as a simplicial approximation of `|f|`, identifies this sum with the Lefschetz
number (`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`finsum_neg_one_pow_trace_eq_lefschetzNumber`).

**Continuous self-maps of finite polyhedra.** A continuous self-map `φ` of `|K|` is homotopic to
`|a| ∘ b_r⁻¹` for a simplicial approximation `a : sd^r K → K` of `φ ∘ b_r`. By the above, the index
of `|a| ∘ b_r⁻¹` is the alternating sum of the traces of the chain map `a_# ∘ Sd^r`, which is the
Lefschetz number of `φ` (`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`finsum_neg_one_pow_trace_iteratedSubdivision_eq_lefschetzNumber`).

## Main results

* `AbstractSimplicialComplex.intCast_hopfSimplexIndex_realizationMap_comp_symm`: the index of the
  Hopf modification of `|a| ∘ h⁻¹` on the open simplex of a `q`-cell `c` is
  `(-1) ^ q ∑_d sign (det H_d) · (a_#)_(c, d)`.
* `AbstractSimplicialComplex.intCast_hopfSimplexIndex_realizationMap`: the index of the Hopf
  modification of `|f|` on the open simplex of a `q`-cell `c` is `(-1) ^ q (f_#)_(c, c)`.
* `PreAbstractSimplicialComplex.SimplicialMap.`
  `intCast_globalFixedPointIndex_realizationMap_eq_finsum_neg_one_pow_trace`:
  `i(|f|) = ∑ₙ (-1) ^ n tr (f_# : Cₙ(K; R) → Cₙ(K; R))` over every commutative ring `R`.
* `PreAbstractSimplicialComplex.SimplicialMap.`
  `intCast_globalFixedPointIndex_realizationMap_eq_lefschetzNumber`:
  `i(|f|) = L(|f|)` over every field.
* `ContinuousMap.intCast_globalFixedPointIndex_eq_lefschetzNumber`: the Lefschetz–Hopf theorem for
  spaces homeomorphic to finite polyhedra.
* `ContinuousMap.`
  `intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract`: the
  Lefschetz–Hopf theorem for compact Euclidean neighbourhood retracts.
* `ContinuousMap.fixedPointIndexZeta_eq_lefschetzZeta`: on a compact Euclidean neighbourhood
  retract, the fixed-point index zeta function is the Lefschetz zeta function.

## References

* H. Hopf, *Über die algebraische Anzahl von Fixpunkten*, Math. Z. 29 (1929), 493–524.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §6 (the Lefschetz–Hopf
  fixed point theorem).
* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley 1984, §22.
-/

public section

noncomputable section

universe u

open Set Topology TopologicalSpace

open scoped Matrix

namespace AbstractSimplicialComplex

/-! ### The chart reading of an affine map of an open simplex -/

section ChartMatrix

variable {q : ℕ}

/-- The matrix of the linear part of the affine map `z ↦ ((1 - ∑ z, z) ᵥ* N) ∘ succ` of `ℝ^q`, the
chart reading of the affine self-map of the standard `q`-simplex with barycentric matrix `N`: the
transpose of the differences `N (l + 1) (k + 1) - N 0 (k + 1)` of the rows of `N` with its first
row. If every row of `N` sums to `1`, it has the determinant of `N`
(`Matrix.det_eq_det_of_sum_row_eq_one`). -/
private def chartMatrix (N : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  (Matrix.of fun l k ↦ N l.succ k.succ - N 0 k.succ)ᵀ

/-- The affine map `z ↦ ((1 - ∑ z, z) ᵥ* N) ∘ succ` of `ℝ^q`. -/
private def chartMap (N : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (z : Fin q → ℝ) : Fin q → ℝ :=
  fun k ↦ ((Fin.cons (1 - ∑ i, z i) z : Fin (q + 1) → ℝ) ᵥ* N) k.succ

private theorem chartMap_eq (N : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (z : Fin q → ℝ) :
    chartMap N z = (fun k ↦ N 0 k.succ) + chartMatrix N *ᵥ z := by
  rw [chartMatrix, Matrix.mulVec_transpose]
  funext k
  -- Both sides are affine in the sums `∑ zₗ N (l + 1) (k + 1)` and `∑ zₗ N 0 (k + 1)`.
  simp only [chartMap, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.add_apply, Matrix.of_apply, sub_mul, mul_sub, Finset.sum_mul, Finset.sum_sub_distrib]
  ring

/-- The affine map `chartMap N` has derivative `chartMatrix N` everywhere. -/
private theorem hasFDerivAt_chartMap (N : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (z : Fin q → ℝ) :
    HasFDerivAt (chartMap N)
      (LinearMap.toContinuousLinearMap (chartMatrix N).mulVecLin) z := by
  have : chartMap N = fun z ↦ (fun k ↦ N 0 k.succ) +
      LinearMap.toContinuousLinearMap (chartMatrix N).mulVecLin z := by
    funext z
    rw [chartMap_eq, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
  rw [this]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add _

end ChartMatrix

/-! ### Simplicial maps read through a homeomorphism linear on simplices -/

section LinearHomeomorph

variable {ι β : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex β}
  {h : Realization L ≃ₜ Realization K}
  (hh : ∀ x : Realization L, (h x : ι →₀ ℝ) =
    Finsupp.linearCombination ℝ (fun w ↦ (h (vertex L w) : ι →₀ ℝ)) x.val)

include hh

/-- A homeomorphism linear on simplices is the linear extension of its values at the vertices. -/
private theorem linearExtension_eq_apply (x : Realization L) :
    L.linearExtension (fun w ↦ (h (vertex L w) : ι →₀ ℝ)) x = h x := by
  rw [linearExtension_apply, hh]

private theorem injective_linearExtension :
    Function.Injective (L.linearExtension fun w ↦ (h (vertex L w) : ι →₀ ℝ)) := fun x y hxy ↦
  h.injective <| Subtype.ext <| by
    rwa [linearExtension_eq_apply hh, linearExtension_eq_apply hh] at hxy

/-- A homeomorphism linear on simplices does not lower the number of barycentric coordinates. -/
private theorem card_support_le_card_support_apply (x : Realization L) :
    x.val.support.card ≤ (h x).val.support.card := by
  simpa only [linearExtension_eq_apply hh] using
    card_support_le_card_support_linearExtension (injective_linearExtension hh) x

private theorem support_vertex_subset {x : Realization L} {w : β} (hw : w ∈ x.val.support) :
    (h (vertex L w)).val.support ⊆ (h x).val.support := by
  simpa only [linearExtension_eq_apply hh] using
    support_subset_support_linearExtension (fun w ↦ h (vertex L w)) hw

variable [DecidableEq ι]
  (a : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex)

/-- The composite `|a| ∘ h⁻¹` preserves the skeleta. -/
private theorem card_support_realizationMap_symm_le (y : Realization K) :
    (a.realizationMap (h.symm y)).val.support.card ≤ y.val.support.card :=
  (a.card_support_realizationMap_le _).trans <|
    (card_support_le_card_support_apply hh _).trans_eq (by rw [h.apply_symm_apply])

end LinearHomeomorph

section CellReading

variable {ι β : Type*} [LinearOrder ι] [LinearOrder β] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex β} {h : Realization L ≃ₜ Realization K}
  (hh : ∀ x : Realization L, (h x : ι →₀ ℝ) =
    Finsupp.linearCombination ℝ (fun w ↦ (h (vertex L w) : ι →₀ ℝ)) x.val)
  (a : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex)
  {q : ℕ} (c : RealizationCell K q)

/-- The matrix of the barycentric coordinates, with respect to the vertices `c₀ < ⋯ < c_q` of `c`,
of the images under `h` of the vertices `d₀ < ⋯ < d_q` of `d`. -/
private def coordMatrix (h : Realization L ≃ₜ Realization K) (d : RealizationCell L q) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun i j ↦ (h (vertex L (d.vertexEmbedding i)) : ι →₀ ℝ) (c.vertexEmbedding j)

variable {c} {d : RealizationCell L q}
  (hd : ∀ i, (h (vertex L (d.vertexEmbedding i))).val.support ⊆ c.val.val)

include hh

omit [LinearOrder ι] in
/-- On the closed simplex of `d`, `h` is linear with matrix `coordMatrix c h d`. -/
private theorem apply_eq_sum_mul {x : Realization L} (hx : x.val.support ⊆ d.val.val) (v : ι) :
    (h x).val v = ∑ i, x.val (d.vertexEmbedding i) * (h (vertex L (d.vertexEmbedding i))).val v :=
  (hh x).symm ▸ RealizationCell.linearCombination_apply_eq_sum_vertexEmbedding hx _ v

include hd in
/-- If `h` maps the vertices of `d` into the closed simplex of `c`, it maps the closed simplex of
`d` into it. -/
private theorem support_apply_subset {x : Realization L} (hx : x.val.support ⊆ d.val.val) :
    (h x).val.support ⊆ c.val.val := fun v hv ↦ by
  by_contra hvc
  refine Finsupp.mem_support_iff.1 hv ?_
  rw [apply_eq_sum_mul hh hx]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Finsupp.notMem_support_iff.1 fun h ↦ hvc (hd i h), mul_zero]

include hd in
/-- If `h` maps the vertices of `d` into the closed simplex of `c`, it maps the open simplex of `d`
into the open simplex of `c`. -/
private theorem support_apply_eq {x : Realization L} (hx : x.val.support = d.val.val) :
    (h x).val.support = c.val.val :=
  Finset.eq_of_subset_of_card_le (support_apply_subset hh hd hx.subset) <| by
    rw [c.property, ← d.property, ← hx]
    exact card_support_le_card_support_apply hh x

omit hh in
include hd in
/-- The rows of `coordMatrix c h d` sum to `1`. -/
private theorem sum_coordMatrix (i : Fin (q + 1)) : ∑ j, coordMatrix c h d i j = 1 :=
  c.sum_apply_vertexEmbedding_eq_one (hd i)

include hd in
/-- **The coordinate matrix is invertible**: `h` is injective on the closed simplex of `d`. -/
private theorem det_coordMatrix_ne_zero : (coordMatrix c h d).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hvH⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  -- `∑ vᵢ h(dᵢ) = 0`, contradicting the linear independence of the `h(dᵢ)`.
  have hli := (linearIndependent_of_injective_linearExtension (injective_linearExtension hh)
    d.val.property).comp (fun i ↦ ⟨d.vertexEmbedding i, d.vertexEmbedding_mem i⟩)
    fun i j hij ↦ d.vertexEmbedding.injective (congrArg Subtype.val hij)
  refine hv (funext (Fintype.linearIndependent_iff.1 hli v ?_))
  ext u
  simp only [Function.comp_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hu : u ∈ c.val.val
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (c.image_vertexEmbedding ▸ hu)
    exact congrFun hvH j
  · exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Finsupp.notMem_support_iff.1 fun h ↦ hu (hd i h), mul_zero]

end CellReading

/-! ### The interior indices of `|a| ∘ h⁻¹` -/

section ChartReading

variable {ι β : Type*} [LinearOrder ι] [LinearOrder β] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex β} {h : Realization L ≃ₜ Realization K}
  (hh : ∀ x : Realization L, (h x : ι →₀ ℝ) =
    Finsupp.linearCombination ℝ (fun w ↦ (h (vertex L w) : ι →₀ ℝ)) x.val)
  (a : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex)
  {q : ℕ} {c : RealizationCell K q} {d : RealizationCell L q}

/-- The chart coordinates `(y (c 1), …, y (c q))` of the image `y` under `h` of the barycentre of
`d`. -/
private def chartBarycenter (h : Realization L ≃ₜ Realization K) (c : RealizationCell K q)
    (d : RealizationCell L q) : Fin q → ℝ :=
  fun i ↦ (h d.barycenter).val (c.vertexEmbedding i.succ)

/-- If `a` maps the vertices of `d` to those of `c`, by `a (d i) = c (π i)`, then on the closed
simplex of `d` the coordinate of `|a|` at `c j` is the coordinate at `d (π⁻¹ j)`. -/
private theorem realizationMap_apply_vertexEmbedding {π : Equiv.Perm (Fin (q + 1))}
    (hπ : ∀ i, a (d.vertexEmbedding i) = c.vertexEmbedding (π i)) {x : Realization L}
    (hx : x.val.support ⊆ d.val.val) (j : Fin (q + 1)) :
    (a.realizationMap x).val (c.vertexEmbedding j) = x.val (d.vertexEmbedding (π.symm j)) := by
  have hinj : Set.InjOn a ↑d.val.val := by
    intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (d.image_vertexEmbedding ▸ hu)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (d.image_vertexEmbedding ▸ hv)
    rw [hπ, hπ] at huv
    rw [π.injective (c.vertexEmbedding.injective huv)]
  have hj : c.vertexEmbedding j = a (d.vertexEmbedding (π.symm j)) := by
    rw [hπ, Equiv.apply_symm_apply]
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, hj,
    Finsupp.mapDomain_apply' _ _ (Finset.coe_subset.2 hx) hinj (d.vertexEmbedding_mem _)]

variable (hσ : Finset.univ.map c.vertexEmbedding ∈ K)
  (hd : ∀ i, (h (vertex L (d.vertexEmbedding i))).val.support ⊆ c.val.val)

include hh hd

/-- The inverse chart of the open simplex of `c` sends `chartBarycenter h c d` to the image under
`h` of the barycentre of `d`, which lies in that open simplex. -/
private theorem openSimplexChart_symm_chartBarycenter :
    chartBarycenter h c d ∈ (openSimplexChart hσ).target ∧
      ((openSimplexChart hσ).symm (chartBarycenter h c d) : Realization K) =
        h d.barycenter := by
  have hsupp := support_apply_eq hh hd d.support_barycenter
  let y : {x : Realization K | x.val.support.card ≤ q + 1} :=
    ⟨h d.barycenter, by simp only [Set.mem_ofPred_eq, hsupp, c.property, le_rfl]⟩
  have hy : y ∈ (openSimplexChart hσ).source := by
    rw [mem_openSimplexChart_source_iff_support_eq, c.map_vertexEmbedding]
    exact hsupp
  have hey : openSimplexChart hσ y = chartBarycenter h c d :=
    funext fun i ↦ openSimplexChart_apply hσ y i
  exact ⟨hey ▸ (openSimplexChart hσ).map_source hy,
    congrArg Subtype.val (hey ▸ (openSimplexChart hσ).left_inv hy)⟩

/-- Distinct cells mapped by `h` into the closed simplex of `c` have distinct chart barycentres:
`h` is injective. -/
private theorem eq_of_chartBarycenter_eq {d' : RealizationCell L q}
    (hd' : ∀ i, (h (vertex L (d'.vertexEmbedding i))).val.support ⊆ c.val.val)
    (heq : chartBarycenter h c d = chartBarycenter h c d') : d = d' := by
  have hsub (e : RealizationCell L q)
      (he : ∀ i, (h (vertex L (e.vertexEmbedding i))).val.support ⊆ c.val.val) :
      (h e.barycenter).val.support ⊆ Finset.univ.map c.vertexEmbedding := by
    rw [c.map_vertexEmbedding]
    exact support_apply_subset hh he e.support_barycenter.subset
  have hbar := h.injective (Realization.eq_of_forall_apply_succ_eq (hsub d hd) (hsub d' hd')
    fun i ↦ congrFun heq i)
  refine RealizationCell.ext ?_
  rw [← d.support_barycenter, ← d'.support_barycenter, hbar]

end ChartReading

section Fibre

/-! The chart reading `G` of `|a| ∘ h⁻¹` on the open set `W` of the chart of the open simplex of
`c`, as in `AbstractSimplicialComplex.hopfSimplexIndex_eq_neg_one_pow_mul_localDegree`. -/

variable {ι β : Type*} [LinearOrder ι] [LinearOrder β] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex β} {h : Realization L ≃ₜ Realization K}
  (hh : ∀ x : Realization L, (h x : ι →₀ ℝ) =
    Finsupp.linearCombination ℝ (fun w ↦ (h (vertex L w) : ι →₀ ℝ)) x.val)
  (a : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex)
  {q : ℕ} {c : RealizationCell K q} (hσ : Finset.univ.map c.vertexEmbedding ∈ K)
  {W : Opens (Fin q → ℝ)}
  (hW : (W : Set (Fin q → ℝ)) = (openSimplexChart hσ).target ∩
    {z | ∀ j, 0 < (a.realizationMap (h.symm ((openSimplexChart hσ).symm z))).val
      (c.vertexEmbedding j)})
  {G : C(W, Fin q → ℝ)}
  (hG : ∀ z : W, G z = fun i ↦
    (a.realizationMap (h.symm ((openSimplexChart hσ).symm z))).val (c.vertexEmbedding i.succ))

include hh hW hG in
/-- **The fibre of the barycentre.** Let `d` be a `q`-cell of `L` whose vertices `h` maps into the
closed simplex of `c` and `a` maps onto the vertices of `c`. Then the chart barycentre of `d` lies
in `W`, and the chart reading of `|a| ∘ h⁻¹` sends it to the barycentre of the open simplex. -/
private theorem chartBarycenter_mem_and_apply {d : RealizationCell L q}
    (hd : ∀ i, (h (vertex L (d.vertexEmbedding i))).val.support ⊆ c.val.val)
    {π : Equiv.Perm (Fin (q + 1))} (hπ : ∀ i, a (d.vertexEmbedding i) = c.vertexEmbedding (π i)) :
    ∃ hz : chartBarycenter h c d ∈ W, G ⟨_, hz⟩ = fun _ ↦ ((q : ℝ) + 1)⁻¹ := by
  obtain ⟨hzt, hze⟩ := openSimplexChart_symm_chartBarycenter hh hσ hd
  have happ (j : Fin (q + 1)) : (a.realizationMap (h.symm
      ((openSimplexChart hσ).symm (chartBarycenter h c d)))).val (c.vertexEmbedding j) =
      ((q : ℝ) + 1)⁻¹ := by
    rw [hze, h.symm_apply_apply, realizationMap_apply_vertexEmbedding a hπ
      d.support_barycenter.subset, RealizationCell.barycenter_apply_vertexEmbedding]
  have hz : chartBarycenter h c d ∈ W := by
    rw [← SetLike.mem_coe, hW]
    exact ⟨hzt, fun j ↦ by rw [happ]; positivity⟩
  exact ⟨hz, by rw [hG]; exact funext fun i ↦ happ i.succ⟩

omit [LinearOrder β] in
include hh hW in
/-- For `z` in `W`, the point `x = h⁻¹ z` has `q + 1` barycentric coordinates, and `a` maps its
support bijectively onto the vertices of `c`: the coordinates of `|a| x` at the vertices of `c` are
positive, and `h` does not lower the number of coordinates. -/
private theorem card_support_symm_and_image_eq (z : W) :
    (h.symm ((openSimplexChart hσ).symm z)).val.support.card = q + 1 ∧
      (h.symm ((openSimplexChart hσ).symm z)).val.support.image a = c.val.val := by
  classical
  obtain ⟨hzt, hpos⟩ := hW.subset z.property
  set x := h.symm ((openSimplexChart hσ).symm z)
  have hhx : (h x).val.support = c.val.val := by
    rw [h.apply_symm_apply, support_openSimplexChart_symm hσ hzt, c.map_vertexEmbedding]
  have hsub : c.val.val ⊆ x.val.support.image a := fun v hv ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (c.image_vertexEmbedding ▸ hv)
    rw [← TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    exact Finsupp.mem_support_iff.2 (hpos j).ne'
  have hcx : x.val.support.card ≤ q + 1 :=
    c.property ▸ hhx ▸ card_support_le_card_support_apply hh x
  have hcard : x.val.support.card = q + 1 := le_antisymm hcx <|
    c.property ▸ (Finset.card_le_card hsub).trans Finset.card_image_le
  exact ⟨hcard, (Finset.eq_of_subset_of_card_le hsub
    (Finset.card_image_le.trans (hcard.trans c.property.symm).le)).symm⟩

include hh hW hG in
/-- **Every point of the fibre of the barycentre is a chart barycentre.** If the chart reading of
`|a| ∘ h⁻¹` sends `z` to the barycentre, then `x = h⁻¹ z` is the barycentre of the cell `d` of `L`
spanned by its support: `h` maps the vertices of `d` into the closed simplex of `c`, `a` maps them
bijectively onto the vertices of `c`, and `z` is the chart barycentre of `d`. -/
private theorem exists_eq_chartBarycenter (z : W) (hz : G z = fun _ ↦ ((q : ℝ) + 1)⁻¹) :
    ∃ d : RealizationCell L q, ((∀ i, (h (vertex L (d.vertexEmbedding i))).val.support ⊆
      c.val.val) ∧ ∃ π : Equiv.Perm (Fin (q + 1)),
        ∀ i, a (d.vertexEmbedding i) = c.vertexEmbedding (π i)) ∧
      (z : Fin q → ℝ) = chartBarycenter h c d := by
  classical
  have hzt := (hW.subset z.property).1
  set x := h.symm ((openSimplexChart hσ).symm z)
  obtain ⟨hcard, himg⟩ := card_support_symm_and_image_eq hh a hσ hW z
  let d : RealizationCell L q := ⟨⟨x.val.support, support_mem L x⟩, hcard⟩
  have hd : ∀ i, (h (vertex L (d.vertexEmbedding i))).val.support ⊆ c.val.val := fun i ↦ by
    have := support_vertex_subset hh (d.vertexEmbedding_mem i)
    rwa [h.apply_symm_apply, support_openSimplexChart_symm hσ hzt, c.map_vertexEmbedding] at this
  -- The vertices of `d` go to those of `c` by a permutation.
  have himg' : Finset.univ.image (a ∘ d.vertexEmbedding) = c.val.val := by
    rw [← Finset.image_image, d.image_vertexEmbedding]
    exact himg
  obtain ⟨π, hπ⟩ := RealizationCell.exists_perm_of_image_eq (g := a ∘ d.vertexEmbedding) himg'
  -- All coordinates of `|a| x` on the vertices of `c` are `(q + 1)⁻¹`, so `x` is the barycentre.
  have hax (j : Fin (q + 1)) : (a.realizationMap x).val (c.vertexEmbedding j) =
      ((q : ℝ) + 1)⁻¹ := by
    have hsucc (k : Fin q) : (a.realizationMap x).val (c.vertexEmbedding k.succ) =
        ((q : ℝ) + 1)⁻¹ := by
      rw [← congrFun ((hG z).symm.trans hz) k]
    have hS : (a.realizationMap x).val.support ⊆ Finset.univ.map c.vertexEmbedding := by
      rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap, himg,
        c.map_vertexEmbedding]
    simpa using Realization.apply_eq_of_forall_apply_succ_eq (t := 0) hS hS
      (fun k ↦ by simpa using hsucc k) j
  have hxd : x = d.barycenter := by
    refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
    by_cases hv : v ∈ d.val.val
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (d.image_vertexEmbedding ▸ hv)
      rw [d.barycenter_apply_vertexEmbedding, ← hax (π i), realizationMap_apply_vertexEmbedding a hπ
        (Finset.Subset.refl _), Equiv.symm_apply_apply]
    · rw [Finsupp.notMem_support_iff.1 hv, Finsupp.notMem_support_iff.1
        (by rwa [RealizationCell.support_barycenter])]
  refine ⟨d, ⟨hd, π, hπ⟩, funext fun i ↦ ?_⟩
  rw [chartBarycenter, ← hxd, h.apply_symm_apply, ← openSimplexChart_symm_apply_succ hσ hzt]

include hh in
/-- A point `x = h⁻¹ z` over the open simplex of `c` with positive coordinates at the vertices of a
`q`-cell `d` lies in the open simplex of `d`: `h` does not lower the number of coordinates. -/
private theorem support_symm_eq_of_pos {d : RealizationCell L q} {z : Fin q → ℝ}
    (hzt : z ∈ (openSimplexChart hσ).target)
    (hpos : ∀ i, 0 < (h.symm ((openSimplexChart hσ).symm z)).val (d.vertexEmbedding i)) :
    (h.symm ((openSimplexChart hσ).symm z)).val.support = d.val.val := by
  refine (Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_).symm
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (d.image_vertexEmbedding ▸ hv)
    exact Finsupp.mem_support_iff.2 (hpos i).ne'
  · have h₁ := card_support_le_card_support_apply hh (h.symm ((openSimplexChart hσ).symm z))
    rw [h.apply_symm_apply, support_openSimplexChart_symm hσ hzt, Finset.card_map,
      Finset.card_univ, Fintype.card_fin] at h₁
    rw [d.property]
    exact h₁

include hh hW hG in
/-- **Near a chart barycentre, the chart reading is affine.** Let `d` be as in
`chartBarycenter_mem_and_apply`, with `a (d i) = c (π i)`, and let `H` be the coordinate matrix of
`h` on `d`. Near the chart barycentre of `d`, the chart reading of `|a| ∘ h⁻¹` is the affine map
`chartMap (H⁻¹ P)`, where `P` permutes the columns by `π`: the point `h⁻¹ z` lies in the open
simplex of `d`, its coordinates are `ξ = Y H⁻¹` for the barycentric coordinates `Y` of `z`, and `a`
permutes them. -/
private theorem eventually_chartMap_eq {d : RealizationCell L q}
    (hd : ∀ i, (h (vertex L (d.vertexEmbedding i))).val.support ⊆ c.val.val)
    {π : Equiv.Perm (Fin (q + 1))} (hπ : ∀ i, a (d.vertexEmbedding i) = c.vertexEmbedding (π i))
    (hz : chartBarycenter h c d ∈ W) :
    ∀ᶠ z : W in 𝓝 ⟨_, hz⟩,
      chartMap ((coordMatrix c h d)⁻¹.submatrix id π.symm) (z : Fin q → ℝ) = G z := by
  set H := coordMatrix c h d
  have hunit : IsUnit H.det := isUnit_iff_ne_zero.2 (det_coordMatrix_ne_zero hh hd)
  -- The point `h⁻¹ z` depends continuously on `z` and is the barycentre of `d` at the centre.
  let X : W → Realization L := fun z ↦ h.symm ((openSimplexChart hσ).symm z)
  have hX : Continuous X := h.symm.continuous.comp (continuous_subtypeVal.comp
    ((openSimplexChart hσ).continuousOn_symm.comp_continuous continuous_subtypeVal
      fun z ↦ (hW.subset z.property).1))
  have hX₀ : X ⟨_, hz⟩ = d.barycenter := by
    rw [← h.symm_apply_apply d.barycenter,
      ← (openSimplexChart_symm_chartBarycenter hh hσ hd).2]
  have hev : ∀ᶠ z in 𝓝 (⟨_, hz⟩ : W), ∀ i, 0 < (X z).val (d.vertexEmbedding i) :=
    Filter.eventually_all.2 fun i ↦ continuousAt_const.eventually_lt
      ((continuous_apply _).comp ((continuous_realization_coe L).comp hX)).continuousAt
      (by simp only [hX₀, RealizationCell.barycenter_apply_vertexEmbedding]; positivity)
  filter_upwards [hev] with z hzpos
  have hzt := (hW.subset z.property).1
  have hsupp := support_symm_eq_of_pos hh hσ hzt hzpos
  -- The barycentric coordinates `Y` of `z` are `ξ H`, for the coordinates `ξ` of `h⁻¹ z`.
  have hY : (Fin.cons (1 - ∑ i, (z : Fin q → ℝ) i) (z : Fin q → ℝ) : Fin (q + 1) → ℝ) =
      (fun i ↦ (X z).val (d.vertexEmbedding i)) ᵥ* H := by
    funext j
    have hj : ((openSimplexChart hσ).symm z : Realization K).val (c.vertexEmbedding j) =
        (Fin.cons (1 - ∑ i, (z : Fin q → ℝ) i) (z : Fin q → ℝ) : Fin (q + 1) → ℝ) j := by
      induction j using Fin.cases with
      | zero => exact openSimplexChart_symm_apply_zero hσ hzt
      | succ k => exact openSimplexChart_symm_apply_succ hσ hzt k
    rw [← hj, ← h.apply_symm_apply ((openSimplexChart hσ).symm z : Realization K),
      apply_eq_sum_mul hh hsupp.subset]
    simp only [Matrix.vecMul, dotProduct, H, coordMatrix, Matrix.of_apply, X]
  have hHN : H * H⁻¹.submatrix id π.symm =
      (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).submatrix id π.symm := by
    rw [← Matrix.mul_nonsing_inv H hunit, Matrix.submatrix_mul H H⁻¹ id id π.symm
      Function.bijective_id, Matrix.submatrix_id_id]
  funext k
  rw [hG, chartMap, hY, Matrix.vecMul_vecMul, hHN]
  refine Eq.trans ?_ (realizationMap_apply_vertexEmbedding a hπ hsupp.subset k.succ).symm
  simp [X, Matrix.vecMul, dotProduct, Matrix.one_apply]

include hh hW hG in
/-- **The local index at a chart barycentre** of the chart reading of `|a| ∘ h⁻¹` is
`sign (det H) · sign π`, where `H` is the coordinate matrix of `h` on `d` and `a (d i) = c (π i)`:
near that point the chart reading is affine with linear part of determinant `sign π / det H`. -/
private theorem localIndex_chartBarycenter
    (o : TauCeti.HomologicalOrientation (Fin q → ℝ) (Fin q → ℝ) q) {d : RealizationCell L q}
    (hd : ∀ i, (h (vertex L (d.vertexEmbedding i))).val.support ⊆ c.val.val)
    {π : Equiv.Perm (Fin (q + 1))} (hπ : ∀ i, a (d.vertexEmbedding i) = c.vertexEmbedding (π i))
    (hz : chartBarycenter h c d ∈ W) :
    (o.comap W.isOpenEmbedding').localIndex o G ⟨_, hz⟩ =
      SignType.sign (coordMatrix c h d).det * Equiv.Perm.sign π := by
  set H := coordMatrix c h d
  set N := H⁻¹.submatrix id π.symm
  have hH := det_coordMatrix_ne_zero hh hd
  -- The rows of `N` sum to `1`, as those of `H` do.
  have hN (j : Fin (q + 1)) : ∑ m, N j m = 1 := by
    have h1 : H *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 :=
      funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using sum_coordMatrix hd i
    have h2 := congrArg (H⁻¹ *ᵥ ·) h1
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.2 hH),
      Matrix.one_mulVec] at h2
    simpa [N, Matrix.mulVec, dotProduct, Equiv.sum_comp π.symm (fun m ↦ H⁻¹ j m)] using
      (congrFun h2 j).symm
  have hdetN : (chartMatrix N).det = Equiv.Perm.sign π * H.det⁻¹ := by
    rw [chartMatrix, Matrix.det_transpose, ← Matrix.det_eq_det_of_sum_row_eq_one N hN,
      Matrix.det_permute', Matrix.det_nonsing_inv, Equiv.Perm.sign_symm,
      Ring.inverse_eq_inv']
  set Λ : (Fin q → ℝ) →L[ℝ] Fin q → ℝ := LinearMap.toContinuousLinearMap (chartMatrix N).mulVecLin
  have hΛ : Λ.det = (chartMatrix N).det := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, Matrix.det_mulVecLin]
  have hΛ₀ : Λ.det ≠ 0 := by
    rw [hΛ, hdetN]
    exact mul_ne_zero (by simp) (inv_ne_zero hH)
  have hindex := o.localIndex_comap_eq_sign_det (Module.finrank_fin_fun ℝ) W.isOpenEmbedding'
    IsOpenEmbedding.id (f := G) (x := ⟨_, hz⟩)
    (eventually_chartMap_eq hh a hσ hW hG hd hπ hz) (hasFDerivAt_chartMap N _) hΛ₀
  rw [TauCeti.HomologicalOrientation.comap_id] at hindex
  rw [hindex, hΛ, hdetN, sign_mul, TauCeti.sign_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs, mul_comm]

include hh hW hG in
/-- **The local degree at the barycentre** of the chart reading of `|a| ∘ h⁻¹` is the sum, over
the `q`-cells `d` of `L` which `h` maps into the closed simplex of `c` and `a` maps onto `c` by
`a (d i) = c (π i)`, of `sign (det H_d) · sign π`. The fibre of the barycentre consists of their
chart barycentres, at which the local indices are these signs. -/
private theorem localDegree_chartReading [Fintype (RealizationCell L q)]
    (o : TauCeti.HomologicalOrientation (Fin q → ℝ) (Fin q → ℝ) q) :
    (o.comap W.isOpenEmbedding').localDegree o (Module.finrank_fin_fun ℝ) G
        (fun _ ↦ ((q : ℝ) + 1)⁻¹) =
      ∑ d ∈ Finset.univ.filter fun d : RealizationCell L q ↦
          ∀ i, (h (vertex L (d.vertexEmbedding i))).val.support ⊆ c.val.val,
        (SignType.sign (coordMatrix c h d).det : ℤ) *
          if hπ : ∃ π : Equiv.Perm (Fin (q + 1)),
              ∀ i, a (d.vertexEmbedding i) = c.vertexEmbedding (π i) then
            (Equiv.Perm.sign hπ.choose : ℤ) else 0 := by
  classical
  have hfin : (G ⁻¹' {fun _ ↦ ((q : ℝ) + 1)⁻¹}).Finite := by
    refine ((Set.finite_range (chartBarycenter h c)).preimage
      Subtype.val_injective.injOn).subset fun z hz ↦ ?_
    obtain ⟨d, -, hzd⟩ := exists_eq_chartBarycenter hh a hσ hW hG z hz
    exact ⟨d, hzd.symm⟩
  rw [(o.comap W.isOpenEmbedding').localDegree_eq_sum_localIndex o (Module.finrank_fin_fun ℝ)
    (Module.finrank_fin_fun ℝ) G hfin]
  -- Only the cells which `a` maps onto `c` contribute.
  rw [← Finset.sum_filter_of_ne (p := fun d : RealizationCell L q ↦
      ∃ π : Equiv.Perm (Fin (q + 1)), ∀ i, a (d.vertexEmbedding i) = c.vertexEmbedding (π i))
      fun d _ hne ↦ by_contra fun hπ ↦ hne (by rw [dite_eq_right hπ, mul_zero]),
    Finset.filter_filter]
  -- They correspond to the points of the fibre through their chart barycentres.
  symm
  refine Finset.sum_bij (fun d hd ↦ ⟨chartBarycenter h c d,
      (chartBarycenter_mem_and_apply hh a hσ hW hG (Finset.mem_filter.1 hd).2.1
        (Finset.mem_filter.1 hd).2.2.choose_spec).1⟩) (fun d hd ↦ ?_)
    (fun d₁ hd₁ d₂ hd₂ heq ↦ eq_of_chartBarycenter_eq hh (Finset.mem_filter.1 hd₁).2.1
      (Finset.mem_filter.1 hd₂).2.1 (congrArg Subtype.val heq)) (fun z hz ↦ ?_) fun d hd ↦ ?_
  · rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
    exact (chartBarycenter_mem_and_apply hh a hσ hW hG (Finset.mem_filter.1 hd).2.1
      (Finset.mem_filter.1 hd).2.2.choose_spec).2
  · obtain ⟨d, hd, hzd⟩ := exists_eq_chartBarycenter hh a hσ hW hG z
      ((Set.Finite.mem_toFinset _).1 hz)
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, Subtype.ext hzd.symm⟩
  · obtain ⟨-, hdσ, hπ⟩ := Finset.mem_filter.1 hd
    rw [dite_eq_left hπ, localIndex_chartBarycenter hh a hσ hW hG o hdσ hπ.choose_spec]

end Fibre

section SimplicialMap

variable {ι β : Type*} [LinearOrder ι] [LinearOrder β] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex β} {h : Realization L ≃ₜ Realization K}
  (hh : ∀ x : Realization L, (h x : ι →₀ ℝ) =
    Finsupp.linearCombination ℝ (fun w ↦ (h (vertex L w) : ι →₀ ℝ)) x.val)
  (a : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex)
  {ε : ℝ} (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)

include hh in
/-- **The interior index of a simplicial map read through a linear homeomorphism.** Let
`h : |L| ≃ₜ |K|` be a homeomorphism linear in barycentric coordinates on every closed simplex of
`L`, such as the canonical homeomorphism `|sd^r K| ≃ₜ |K|`, and let `a : L → K` be a simplicial
map, with `K` on a finite vertex type. For every `q`-cell `c` of `K`, the fixed-point index of the
Hopf modification of `|a| ∘ h⁻¹` on the open simplex of `c` is, over any ring `R`,

`i_c(ψ) = (-1) ^ q ∑_d sign (det H_d) · (a_#)_(c, d)`,

the sum over the `q`-cells `d` of `L` which `h` maps into the closed simplex of `c`. Here `H_d` is
the matrix of the barycentric coordinates, with respect to the vertices `c₀ < ⋯ < c_q` of `c`, of
the images under `h` of the vertices `d₀ < ⋯ < d_q` of `d`, and `(a_#)_(c, d)` is the coefficient
of `c` in the image of `d` under the induced map of ordered chains: `sign π` when
`a (d i) = c (π i)`, and `0` when `a` does not map the vertices of `d` onto those of `c`.

Geometrically, the barycentre of the open simplex of `c` has one preimage under `|a| ∘ h⁻¹` in the
image of each cell `d` mapped onto `c`, and near it `|a| ∘ h⁻¹` is affine with determinant of the
sign `sign (det H_d) · sign π`. -/
theorem intCast_hopfSimplexIndex_realizationMap_comp_symm [Finite ι]
    [Fintype (RealizationCell L q)] {R : Type*} [Ring R] (c : RealizationCell K q) :
    (hopfSimplexIndex hε₀ hε (a.realizationMap.comp h.symm.toContinuousMap)
        c.val.val : R) =
      (-1) ^ q * ∑ d ∈ Finset.univ.filter fun d : RealizationCell L q ↦
          ∀ i, (h (vertex L (d.vertexEmbedding i)) : ι →₀ ℝ).support ⊆ c.val.val,
        (SignType.sign (Matrix.of fun i j ↦
          (h (vertex L (d.vertexEmbedding i)) : ι →₀ ℝ) (c.vertexEmbedding j)).det : R) *
          TauCeti.OrderedSimplicialChain.map R a q (Finsupp.single d 1) c := by
  set p := c.vertexEmbedding
  have hσ : Finset.univ.map p ∈ K := c.map_vertexEmbedding.symm ▸ c.val.property
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Fin q → ℝ) (E := Fin q → ℝ) (Module.finrank_fin_fun ℝ)
  set e := openSimplexChart hσ
  set g := a.realizationMap.comp h.symm.toContinuousMap
  -- The open set `W` of the chart on which the chart reading `G` of `g` is defined.
  obtain ⟨W, hW⟩ : ∃ W : Opens (Fin q → ℝ), (W : Set (Fin q → ℝ)) = e.target ∩
      {z | ∀ j, 0 < (g (e.symm z)).val (p j)} := by
    have hopen : IsOpen {x : {x : Realization K | x.val.support.card ≤ q + 1} |
        ∀ j, 0 < (g x).val (p j)} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
        ((continuous_apply (p j)).comp
          ((continuous_realization_coe K).comp (g.continuous.comp continuous_subtypeVal)))
    exact ⟨⟨_, e.isOpen_inter_preimage_symm hopen⟩, rfl⟩
  let G : C(W, Fin q → ℝ) := ⟨fun z i ↦ (g (e.symm z)).val (p i.succ),
    continuous_pi fun i ↦ (continuous_apply _).comp ((continuous_realization_coe K).comp
      (g.continuous.comp (continuous_subtypeVal.comp (e.continuousOn_symm.comp_continuous
        continuous_subtypeVal fun z ↦ (hW.subset z.property).1))))⟩
  conv_lhs => rw [← c.map_vertexEmbedding]
  rw [hopfSimplexIndex_eq_neg_one_pow_mul_localDegree hε₀ hε
      (card_support_realizationMap_symm_le hh a) hσ o hW (G := G) fun _ ↦ rfl,
    localDegree_chartReading hh a hσ hW (fun _ ↦ rfl) o]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [TauCeti.OrderedSimplicialChain.map_single, one_smul,
    TauCeti.OrderedSimplicialChain.tupleChain_apply_eq_dite]
  simp only [Function.comp_apply]
  split_ifs <;> simp [coordMatrix, p]

end SimplicialMap

section IteratedSubdivision

variable {ι : Type*} [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι} {r : ℕ}
  (a : PreAbstractSimplicialComplex.SimplicialMap
    (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex)
  {ε : ℝ} (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)

/-- **The interior index of a subdivided simplicial map is a diagonal chain entry.** Let
`a : sd^r K → K` be a simplicial map, with `K` on a finite vertex type, and let
`b_r : |sd^r K| ≃ₜ |K|` be the canonical homeomorphism. For every `q`-cell `c` of `K`, the
fixed-point index of the Hopf modification of `|a| ∘ b_r⁻¹` on the open simplex of `c` is, over any
ring `R`, `(-1) ^ q` times the coefficient of `c` in the image of `c` under the chain map
`a_# ∘ Sd^r`:

`i_c(ψ) = (-1) ^ q (a_# ∘ Sd^r)_(c, c)`.

This is `AbstractSimplicialComplex.intCast_hopfSimplexIndex_realizationMap_comp_symm` for
`h = b_r`, since `Sd^r c = ∑_d sign (det H_d) • d` over the `q`-cells `d` of `sd^r K` which `b_r`
maps into the closed simplex of `c`
(`TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_eq_sum`). -/
theorem intCast_hopfSimplexIndex_realizationMap_comp_symm_iteratedSubdivision {R : Type*} [Ring R]
    {q : ℕ} (c : RealizationCell K q) :
    (hopfSimplexIndex hε₀ hε (a.realizationMap.comp
        (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r).symm.toContinuousMap)
        c.val.val : R) =
      (-1) ^ q * TauCeti.OrderedSimplicialChain.map R a q
        (TauCeti.OrderedSimplicialChain.iteratedSubdivision K R q r (Finsupp.single c 1)) c := by
  classical
  set b := K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
  -- `sd^r K` has finitely many vertices, since its realization `|K|` is compact.
  have : Finite (K.orderedIteratedBarycentricSubdivision r).1 :=
    (compactSpace_realization_iff_finite _).1 b.symm.compactSpace
  have := Fintype.ofFinite (RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 q)
  rw [intCast_hopfSimplexIndex_realizationMap_comp_symm
      (orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply K r) a hε₀ hε c,
    TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_eq_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun d _ ↦ ?_)
  rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end IteratedSubdivision


/-! ### The interior indices of a simplicial self-map -/

section SelfMap

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex)
  {ε : ℝ} (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)

/-- **The interior index of a simplicial self-map is its diagonal chain entry.** Let `f` be a
simplicial self-map of a complex on a finite vertex type and `ψ` the Hopf modification of its
realization. For every `q`-cell `c` of `K`, the fixed-point index of `ψ` on the open simplex of
`c` is `(-1) ^ q` times the coefficient of `c` in the image `f_# c` of `c` under the induced map of
ordered chains, over any ring `R`:

`i_c(ψ) = (-1) ^ q (f_#)_(c, c)`.

This is the case `h = id` of
`AbstractSimplicialComplex.intCast_hopfSimplexIndex_realizationMap_comp_symm`: the only `q`-cell
in the closed simplex of `c` is `c`, with the identity as coordinate matrix. When `f` permutes the
vertices of `c` by `π`, both sides are `(-1) ^ q sign π`; otherwise both sides vanish. -/
theorem intCast_hopfSimplexIndex_realizationMap [Finite ι] {R : Type*} [Ring R] {q : ℕ}
    (c : RealizationCell K q) :
    (hopfSimplexIndex hε₀ hε f.realizationMap c.val.val : R) =
      (-1) ^ q * TauCeti.OrderedSimplicialChain.map R f q (Finsupp.single c 1) c := by
  have := Fintype.ofFinite (RealizationCell K q)
  set e := Homeomorph.refl (Realization K)
  have hh (x : Realization K) : (e x : ι →₀ ℝ) =
      Finsupp.linearCombination ℝ (fun w ↦ (e (vertex K w) : ι →₀ ℝ)) x.val := by
    simp [e, Finsupp.linearCombination_apply]
  have hf : f.realizationMap.comp e.symm.toContinuousMap = f.realizationMap :=
    ContinuousMap.ext fun _ ↦ rfl
  -- The only `q`-cell in the closed simplex of `c` is `c`.
  have hfilter : (Finset.univ.filter fun d : RealizationCell K q ↦
      ∀ i, (e (vertex K (d.vertexEmbedding i)) : ι →₀ ℝ).support ⊆ c.val.val) = {c} := by
    ext d
    simp only [e, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Homeomorph.refl_apply, id_eq, support_vertex, Finset.singleton_subset_iff]
    refine ⟨fun hd ↦ RealizationCell.ext (Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
      (by rw [c.property, d.property])), fun hd ↦ hd ▸ c.vertexEmbedding_mem⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (d.image_vertexEmbedding ▸ hv)
    exact hd i
  have hone : (Matrix.of fun i j ↦ (e (vertex K (c.vertexEmbedding i)) : ι →₀ ℝ)
      (c.vertexEmbedding j)) = 1 := by
    ext i j
    simp [e, Matrix.one_apply, Finsupp.single_apply, c.vertexEmbedding.injective.eq_iff]
  rw [← hf, intCast_hopfSimplexIndex_realizationMap_comp_symm hh f hε₀ hε c, hfilter,
    Finset.sum_singleton, hone, Matrix.det_one, sign_one, SignType.coe_one, one_mul]

end SelfMap

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.SimplicialMap

open AbstractSimplicialComplex CategoryTheory

variable {ι : Type*} [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι}
  (f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)

/-- The fixed-point index of a skeleton-preserving self-map `g` of `|K|`, for `K` on a finite vertex
type, is the alternating sum of the traces of a chain endomorphism `T` of the ordered chains of `K`
whose diagonal entry at every `n`-cell `c` is `(-1) ^ n` times the index of the Hopf modification of
`g` on the open simplex of `c`. -/
private theorem intCast_globalFixedPointIndex_eq_finsum_neg_one_pow_trace_of_hopfSimplexIndex
    (R : Type*) [CommRing R] {g : C(Realization K, Realization K)}
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card)
    (T : TauCeti.orderedSimplicialChainComplex K R ⟶ TauCeti.orderedSimplicialChainComplex K R)
    (hT : ∀ {ε : ℝ} (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1) {n : ℕ}
      (c : RealizationCell K n), (hopfSimplexIndex hε₀ hε g c.val.val : R) = (-1) ^ n *
        (eqToHom (TauCeti.orderedSimplicialChainComplex_X R n).symm ≫ T.f n ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X R n)).hom (Finsupp.single c 1) c) :
    (g.globalFixedPointIndex : R) = ∑ᶠ n : ℕ, (-1 : R) ^ n * LinearMap.trace R _ (T.f n).hom := by
  classical
  have := Fintype.ofFinite ι
  -- A Hopf modification of `g`, for `ε = (#ι + 1)⁻¹`.
  set ε : ℝ := ((Fintype.card ι : ℝ) + 1)⁻¹
  have hε₀ : 0 < ε := by positivity
  have hε : ∀ σ ∈ K, ε * σ.card < 1 := fun σ _ ↦ by
    have h : (σ.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ σ
    rw [← div_eq_inv_mul, div_lt_one (by positivity)]
    linarith
  rw [ContinuousMap.globalFixedPointIndex_eq_of_homotopic
      ⟨hopfModificationHomotopy hε₀ hε g⟩,
    globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex hε₀ hε hg, Int.cast_sum,
    sum_finset_eq_sum_range_sum_realizationCell _ fun σ hσ ↦ by
      rw [hopfSimplexIndex_eq_zero_of_notMem hε₀ hε hσ, Int.cast_zero]]
  -- Above the number of vertices there are no cells, and both sides vanish.
  have hempty (n : ℕ) (hn : Fintype.card ι ≤ n) : IsEmpty (RealizationCell K n) :=
    ⟨fun c ↦ by have := c.property; have := Finset.card_le_univ c.val.val; omega⟩
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (Fintype.card ι)) fun n hn ↦ ?_]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [TauCeti.trace_hom_orderedSimplicialChainComplex_X_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ hT hε₀ hε c
  · rw [Function.mem_support] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    have := hempty n (not_lt.1 h)
    exact hn (by rw [TauCeti.trace_hom_orderedSimplicialChainComplex_X_eq_sum]; simp)

/-- **The fixed-point index of a simplicial self-map is a chain-level trace.** For a simplicial
self-map `f` of a complex `K` on a finite vertex type, the fixed-point index of its realization
`|f|` is the alternating sum of the traces of the induced maps `f_#` of ordered chains, over every
commutative ring `R`:

`i(|f|) = ∑ₙ (-1) ^ n tr (f_# : Cₙ(K; R) → Cₙ(K; R))`.

The index of `|f|` is that of its Hopf modification `ψ`, which is homotopic to it, and the index
of `ψ` is the sum of its indices on the open simplices
(`AbstractSimplicialComplex.globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex`). On
the open simplex of an `n`-cell `c` that index is `(-1) ^ n` times the diagonal entry of `f_#` at
`c` (`AbstractSimplicialComplex.intCast_hopfSimplexIndex_realizationMap`), and the trace is the sum
of the diagonal entries (`TauCeti.trace_hom_orderedSimplicialChainComplex_X_eq_sum`). -/
theorem intCast_globalFixedPointIndex_realizationMap_eq_finsum_neg_one_pow_trace (R : Type*)
    [CommRing R] :
    (f.realizationMap.globalFixedPointIndex : R) = ∑ᶠ n : ℕ, (-1 : R) ^ n *
      LinearMap.trace R _ ((TauCeti.orderedSimplicialChainComplexMap R f).f n).hom := by
  refine intCast_globalFixedPointIndex_eq_finsum_neg_one_pow_trace_of_hopfSimplexIndex R
    f.card_support_realizationMap_le _ fun hε₀ hε n c ↦ ?_
  rw [intCast_hopfSimplexIndex_realizationMap f hε₀ hε c]
  simp [TauCeti.orderedSimplicialChainComplexMap_f]

/-- **The Lefschetz–Hopf theorem for simplicial self-maps.** For a simplicial self-map `f` of a
complex `K` on a finite vertex type, the fixed-point index of its realization `|f|` is its
Lefschetz number, over every field `k`:

`i(|f|) = L(|f|)`.

The index is the alternating sum of the traces of `f_#` on ordered chains
(`PreAbstractSimplicialComplex.SimplicialMap.`
`intCast_globalFixedPointIndex_realizationMap_eq_finsum_neg_one_pow_trace`),
and by the Hopf trace formula that sum is the Lefschetz number, `f` being a simplicial
approximation of `|f|`
(`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`finsum_neg_one_pow_trace_eq_lefschetzNumber`). -/
theorem intCast_globalFixedPointIndex_realizationMap_eq_lefschetzNumber {ι : Type u}
    [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (k : Type u) [Field k] :
    (f.realizationMap.globalFixedPointIndex : k) = f.realizationMap.lefschetzNumber k := by
  have hl : (SimplicialMap.id K.toPreAbstractSimplicialComplex).IsSimplicialApproximation
      (Homeomorph.refl (Realization K)).toContinuousMap :=
    isSimplicialApproximation_iff.2 fun x ↦ by simp
  have hS : 𝟙 _ ≫ TauCeti.orderedSimplicialChainComplexMap k
      (SimplicialMap.id K.toPreAbstractSimplicialComplex) = 𝟙 _ := by
    rw [TauCeti.orderedSimplicialChainComplexMap_id, Category.comp_id]
  have ha : f.IsSimplicialApproximation
      (f.realizationMap.comp (Homeomorph.refl (Realization K)).toContinuousMap) := by
    have hcomp : f.realizationMap.comp (Homeomorph.refl (Realization K)).toContinuousMap =
        f.realizationMap := ContinuousMap.ext fun x ↦ by simp
    rw [hcomp]
    exact isSimplicialApproximation_realizationMap_iff.2 rfl
  rw [← hl.finsum_neg_one_pow_trace_eq_lefschetzNumber k hS ha, Category.id_comp,
    intCast_globalFixedPointIndex_realizationMap_eq_finsum_neg_one_pow_trace]

end PreAbstractSimplicialComplex.SimplicialMap

/-! ### Continuous self-maps of finite polyhedra -/

namespace ContinuousMap

open AbstractSimplicialComplex PreAbstractSimplicialComplex CategoryTheory TauCeti

/-- The Lefschetz–Hopf theorem `i(φ) = L(φ)` for a self-map `φ` of the realization of a complex on
a finite, linearly ordered vertex type. -/
private theorem intCast_globalFixedPointIndex_realization_eq_lefschetzNumber {ι : Type u}
    [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι} (k : Type u) [Field k]
    (φ : C(Realization K, Realization K)) :
    (φ.globalFixedPointIndex : k) = φ.lefschetzNumber k := by
  have hfin : K.faces.Finite := Set.toFinite _
  have : Finite (TauCeti.SetLike.Face K) := hfin.to_subtype
  obtain ⟨r, a, ha⟩ :=
    (eventually_exists_isSimplicialApproximation_orderedIterated K hfin φ.continuous).exists
  set b := K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
  -- `φ` is homotopic to `|a| ∘ b_r⁻¹`.
  have hφ : (a.realizationMap.comp b.symm.toContinuousMap).Homotopic φ := by
    have h := (ha.homotopic (φ := φ.comp b.toContinuousMap)).comp
      (Homotopic.refl b.symm.toContinuousMap)
    rwa [comp_assoc, show b.toContinuousMap.comp b.symm.toContinuousMap = ContinuousMap.id _ from
      ContinuousMap.ext fun x ↦ b.apply_symm_apply x, comp_id] at h
  -- Its index is the alternating trace of `a_# ∘ Sd^r`, which is the Lefschetz number of `φ`.
  rw [← globalFixedPointIndex_eq_of_homotopic hφ,
    ← ha.finsum_neg_one_pow_trace_iteratedSubdivision_eq_lefschetzNumber k]
  refine SimplicialMap.intCast_globalFixedPointIndex_eq_finsum_neg_one_pow_trace_of_hopfSimplexIndex
    k (card_support_realizationMap_symm_le
      (orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply K r) a) _
    fun hε₀ hε n c ↦ ?_
  rw [intCast_hopfSimplexIndex_realizationMap_comp_symm_iteratedSubdivision a hε₀ hε c]
  simp [iteratedSubdivisionHomotopyEquiv_hom_f, orderedSimplicialChainComplexMap_f]

variable (k : Type u) [Field k] {X : Type u} [TopologicalSpace X] {ι : Type u}
  {K : AbstractSimplicialComplex ι}

/-- **The Lefschetz–Hopf theorem for finite polyhedra.** Let `X` be homeomorphic to the realization
of a simplicial complex `K` with finitely many faces. The fixed-point index of every continuous
self-map `φ` of `X` is its Lefschetz number over every field `k`:

`i(φ) = L(φ)`.

Conjugating by the homeomorphism changes neither side
(`ContinuousMap.globalFixedPointIndex_homeomorph_conj`,
`ContinuousMap.lefschetzNumber_homeomorph_conj`). On `|K|`, the index of `φ` is that of the Hopf
modification of `|a| ∘ b_r⁻¹`, for a simplicial approximation `a : sd^r K → K` of `φ ∘ b_r` and the
canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|`. Its index on the open simplex of an `n`-cell `c`
is `(-1) ^ n` times the diagonal entry at `c` of the chain map `a_# ∘ Sd^r`, and the alternating
sum of the traces of `a_# ∘ Sd^r` is the Lefschetz number of `φ`. -/
theorem intCast_globalFixedPointIndex_eq_lefschetzNumber (hfin : K.faces.Finite)
    (e : Realization K ≃ₜ X) (φ : C(X, X)) :
    (φ.globalFixedPointIndex : k) = φ.lefschetzNumber k := by
  -- Order the vertices, to compute with ordered simplicial chains.
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have : Finite ι :=
    (compactSpace_realization_iff_finite K).1 (K.compactSpace_realization_of_finite_faces hfin)
  have hφ : φ = e.toContinuousMap.comp
      ((e.symm.toContinuousMap.comp (φ.comp e.toContinuousMap)).comp e.symm.toContinuousMap) := by
    ext; simp
  rw [hφ, globalFixedPointIndex_homeomorph_conj, lefschetzNumber_homeomorph_conj]
  exact intCast_globalFixedPointIndex_realization_eq_lefschetzNumber k _

variable [CompactSpace X] [IsEuclideanNeighborhoodRetract X]

/-- **The Lefschetz–Hopf theorem for compact Euclidean neighbourhood retracts.** The fixed-point
index of every continuous self-map `φ` of a compact Euclidean neighbourhood retract `X`, such as a
compact boundaryless smooth manifold, is its Lefschetz number over every field `k`:

`i(φ) = L(φ)`.

The space `X` is a retract of a finite polyhedron `|L|`, by maps `i : X → |L|` and `r : |L| → X`
with `r ∘ i = id` (`TauCeti.IsEuclideanNeighborhoodRetract.exists_realization_retract`). The
self-map `i ∘ φ ∘ r` of `|L|` has the fixed-point index of `φ ∘ r ∘ i = φ`, by commutativity of the
index (`ContinuousMap.globalFixedPointIndex_comp_comm`), and the Lefschetz number of `φ`
(`ContinuousMap.lefschetzNumber_comp_comp_of_comp_eq_id`), and the theorem holds on `|L|`
(`ContinuousMap.intCast_globalFixedPointIndex_eq_lefschetzNumber`). -/
theorem intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract
    (φ : C(X, X)) : (φ.globalFixedPointIndex : k) = φ.lefschetzNumber k := by
  obtain ⟨κ, L, hfin, i, r, hri⟩ := IsEuclideanNeighborhoodRetract.exists_realization_retract.{u} X
  have : Finite κ :=
    (compactSpace_realization_iff_finite L).1 (L.compactSpace_realization_of_finite_faces hfin)
  have hi : (i.comp (φ.comp r)).globalFixedPointIndex = φ.globalFixedPointIndex := by
    rw [← globalFixedPointIndex_comp_comm i (φ.comp r), comp_assoc, hri, comp_id]
  rw [← hi, ← lefschetzNumber_comp_comp_of_comp_eq_id k hfin i r hri φ]
  exact intCast_globalFixedPointIndex_eq_lefschetzNumber k hfin (Homeomorph.refl _) _

variable {k} in
/-- **The fixed-point index zeta function is the Lefschetz zeta function** on a compact Euclidean
neighbourhood retract `X`, such as a compact boundaryless smooth manifold: over a field `k` of
characteristic zero, `exp (∑ₙ i(φⁿ) tⁿ / n) = exp (∑ₙ L(φⁿ) tⁿ / n)` for every continuous self-map
`φ` of `X`, since `i(φⁿ) = L(φⁿ)` for every iterate. When all fixed points of every iterate of a
self-map of a compact manifold are nondegenerate, the left side is the dynamical zeta function
counting the periodic points with their signs `sgn det (1 - d(φⁿ)_x)`. -/
theorem fixedPointIndexZeta_eq_lefschetzZeta [Algebra ℚ k] (φ : C(X, X)) :
    φ.fixedPointIndexZeta k = φ.lefschetzZeta k := by
  rw [fixedPointIndexZeta_def, lefschetzZeta_def]
  simp_rw [intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract]

end ContinuousMap
