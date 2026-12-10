/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.HopfModification
public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.FixedPoint
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Orientation

/-!
# The Lefschetz–Hopf theorem for simplicial self-maps

Let `K` be a simplicial complex on a finite, linearly ordered vertex type and `f : K → K` a
simplicial map. This file proves that the fixed-point index of the realization `|f|` of `f` is its
Lefschetz number over every field `k`
(`PreAbstractSimplicialComplex.SimplicialMap.`
`intCast_globalFixedPointIndex_realizationMap_eq_lefschetzNumber`):

`i(|f|) = L(|f|)`.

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
so for the cells `d` occurring in `Sd^r c` the summand is a term of the diagonal entry
`(a_# ∘ Sd^r)_(c, c)`.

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
chart reading of the affine self-map of the standard `q`-simplex with barycentric matrix `N`. -/
private def chartMatrix (N : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun k l ↦ N l.succ k.succ - N 0 k.succ

/-- **The chart reading of an affine self-map of a simplex has the same determinant.** If every row
of `N` sums to `1`, so that `x ↦ x ᵥ* N` preserves the hyperplane of coordinate sum `1`, the
determinant of its chart reading is the determinant of `N`. -/
private theorem det_chartMatrix {N : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hN : ∀ j, ∑ m, N j m = 1) : (chartMatrix N).det = N.det := by
  -- Subtracting row `0` from the other rows gives `B`, whose rows `1, …, q` sum to `0`.
  set B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
    Matrix.of fun i m ↦ Fin.cases (N 0 m) (fun l ↦ N l.succ m - N 0 m) i
  have hNB : N.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cases 0 fun _ ↦ 1) 0 rfl
      fun i m ↦ ?_
    induction i using Fin.cases <;> simp [B]
  -- Replacing column `0` of `B` by the sum of all columns, the row sums `(1, 0, …, 0)` of `B`,
  -- leaves the transpose of the chart matrix as the minor at `(0, 0)`.
  have hcol : (fun k ↦ ∑ i, (1 : ℝ) • B k i) = Pi.single 0 1 := by
    funext k
    induction k using Fin.cases with
    | zero => simp [B, hN]
    | succ l => simp [B, Finset.sum_sub_distrib, hN]
  have hT := Matrix.det_updateCol_sum B 0 fun _ ↦ 1
  rw [hcol, one_smul] at hT
  rw [hNB, ← hT, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.updateCol_self, Pi.single_eq_same, Fin.val_zero, pow_zero, one_mul,
    Fin.succAbove_zero, Pi.single_apply, Fin.succ_ne_zero, ite_false, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [← Matrix.det_transpose]
  congr 1

/-- The affine map `z ↦ ((1 - ∑ z, z) ᵥ* N) ∘ succ` of `ℝ^q`. -/
private def chartMap (N : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (z : Fin q → ℝ) : Fin q → ℝ :=
  fun k ↦ ((Fin.cons (1 - ∑ i, z i) z : Fin (q + 1) → ℝ) ᵥ* N) k.succ

private theorem chartMap_eq (N : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (z : Fin q → ℝ) :
    chartMap N z = (fun k ↦ N 0 k.succ) + chartMatrix N *ᵥ z := by
  funext k
  simp only [chartMap, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.add_apply, Matrix.mulVec, chartMatrix, Matrix.of_apply, sub_mul, Finset.sum_mul,
    Finset.sum_sub_distrib]
  ring_nf
  simp only [mul_comm]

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

/-- The barycentre of a cell, as a point of the realization. -/
private def cellBarycenter (d : RealizationCell L q) : Realization L :=
  ⟨faceBarycenter L d.val, mem_realization_iff.2 ⟨_, d.val.property, faceBarycenter_mem L d.val⟩⟩

omit [LinearOrder β] in
private theorem support_cellBarycenter (d : RealizationCell L q) :
    (cellBarycenter d).val.support = d.val.val :=
  support_faceBarycenter L d.val

private theorem cellBarycenter_apply (d : RealizationCell L q) (i : Fin (q + 1)) :
    (cellBarycenter d).val (d.vertexEmbedding i) = ((q : ℝ) + 1)⁻¹ := by
  simp [cellBarycenter, d.property]

/-- The coordinates of a point supported on the vertices of `c`, summed over those vertices, give
`1`. -/
private theorem sum_apply_vertexEmbedding {y : Realization K} (hy : y.val.support ⊆ c.val.val) :
    ∑ j, y.val (c.vertexEmbedding j) = 1 := by
  rw [← Realization.sum_eq_one_of_support_subset K y hy, ← c.image_vertexEmbedding,
    Finset.sum_image fun _ _ _ _ h ↦ c.vertexEmbedding.injective h]

private theorem map_vertexEmbedding : Finset.univ.map c.vertexEmbedding = c.val.val := by
  rw [Finset.map_eq_image, c.image_vertexEmbedding]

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
  sum_apply_vertexEmbedding c (hd i)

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
  fun i ↦ (h (cellBarycenter d)).val (c.vertexEmbedding i.succ)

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
        h (cellBarycenter d) := by
  have hsupp := support_apply_eq hh hd (support_cellBarycenter d)
  let y : {x : Realization K | x.val.support.card ≤ q + 1} :=
    ⟨h (cellBarycenter d), by simp only [Set.mem_ofPred_eq, hsupp, c.property, le_rfl]⟩
  have hy : y ∈ (openSimplexChart hσ).source := by
    rw [mem_openSimplexChart_source_iff_support_eq, map_vertexEmbedding]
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
      (h (cellBarycenter e)).val.support ⊆ Finset.univ.map c.vertexEmbedding := by
    rw [map_vertexEmbedding]
    exact support_apply_subset hh he (support_cellBarycenter e).subset
  have hbar := h.injective (Realization.eq_of_forall_apply_succ_eq (hsub d hd) (hsub d' hd')
    fun i ↦ congrFun heq i)
  refine RealizationCell.ext ?_
  rw [← support_cellBarycenter d, ← support_cellBarycenter d', hbar]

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

/-- The coordinates of the barycentre of the open `q`-simplex sum to `1`. -/
private theorem one_sub_sum_inv_succ : 1 - ∑ _i : Fin q, ((q : ℝ) + 1)⁻¹ = ((q : ℝ) + 1)⁻¹ := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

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
      (support_cellBarycenter d).subset, cellBarycenter_apply]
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
    rw [h.apply_symm_apply, support_openSimplexChart_symm hσ hzt, map_vertexEmbedding]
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
    rwa [h.apply_symm_apply, support_openSimplexChart_symm hσ hzt, map_vertexEmbedding] at this
  -- The vertices of `d` go to those of `c` by a permutation.
  have hinj : Set.InjOn a ↑x.val.support :=
    Finset.card_image_iff.1 ((congrArg Finset.card himg).trans (c.property.trans hcard.symm))
  have himg' : Finset.univ.image (a ∘ d.vertexEmbedding) = c.val.val := by
    rw [← Finset.image_image, d.image_vertexEmbedding]
    exact himg
  obtain ⟨c', π, hc'⟩ := RealizationCell.exists_eq_vertexEmbedding_comp
    (g := a ∘ d.vertexEmbedding) (fun i k hik ↦ d.vertexEmbedding.injective
      (hinj (d.vertexEmbedding_mem i) (d.vertexEmbedding_mem k) hik)) (himg' ▸ c.val.property)
  obtain rfl : c' = c := RealizationCell.ext <| by
    rw [← c'.image_vertexEmbedding, ← himg', hc', ← Finset.image_image,
      Finset.image_univ_equiv]
  have hπ (i : Fin (q + 1)) : a (d.vertexEmbedding i) = c'.vertexEmbedding (π i) :=
    congrFun hc' i
  -- All coordinates of `|a| x` on the vertices of `c` are `(q + 1)⁻¹`, so `x` is the barycentre.
  have hax (j : Fin (q + 1)) : (a.realizationMap x).val (c'.vertexEmbedding j) =
      ((q : ℝ) + 1)⁻¹ := by
    have hsucc (k : Fin q) : (a.realizationMap x).val (c'.vertexEmbedding k.succ) =
        ((q : ℝ) + 1)⁻¹ := by
      rw [← congrFun ((hG z).symm.trans hz) k]
    induction j using Fin.cases with
    | zero =>
      rw [Realization.apply_zero_eq_one_sub_sum (by
          rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap, himg,
            map_vertexEmbedding]), Finset.sum_congr rfl fun k _ ↦ hsucc k, one_sub_sum_inv_succ]
    | succ k => exact hsucc k
  have hxd : x = cellBarycenter d := by
    refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
    by_cases hv : v ∈ d.val.val
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (d.image_vertexEmbedding ▸ hv)
      rw [cellBarycenter_apply, ← hax (π i), realizationMap_apply_vertexEmbedding a hπ
        (Finset.Subset.refl _), Equiv.symm_apply_apply]
    · rw [Finsupp.notMem_support_iff.1 hv, Finsupp.notMem_support_iff.1
        (by rwa [support_cellBarycenter])]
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
  have hX₀ : X ⟨_, hz⟩ = cellBarycenter d := by
    rw [← h.symm_apply_apply (cellBarycenter d),
      ← (openSimplexChart_symm_chartBarycenter hh hσ hd).2]
  have hev : ∀ᶠ z in 𝓝 (⟨_, hz⟩ : W), ∀ i, 0 < (X z).val (d.vertexEmbedding i) :=
    Filter.eventually_all.2 fun i ↦ continuousAt_const.eventually_lt
      ((continuous_apply _).comp ((continuous_realization_coe L).comp hX)).continuousAt
      (by simp only [hX₀, cellBarycenter_apply]; positivity)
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
    rfl
  have hHN : H * H⁻¹.submatrix id π.symm =
      (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).submatrix id π.symm := by
    rw [← Matrix.mul_nonsing_inv H hunit]
    rfl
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
    rw [det_chartMatrix hN, Matrix.det_permute', Matrix.det_nonsing_inv, Equiv.Perm.sign_symm,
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
  have hsinv : SignType.sign H.det⁻¹ = SignType.sign H.det := by
    rcases hH.lt_or_gt with hneg | hpos
    · rw [sign_neg hneg, sign_neg (inv_lt_zero.2 hneg)]
    · rw [sign_pos hpos, sign_pos (inv_pos.2 hpos)]
  rw [hindex, hΛ, hdetN, sign_mul, hsinv]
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

omit [LinearOrder β] in
/-- The coefficient of `c` in the chain of the tuple `a ∘ d` is `sign π` if `a (d i) = c (π i)`,
and `0` if `a` does not map the vertices of `d` onto those of `c`. -/
private theorem tupleChain_comp_vertexEmbedding_apply [LinearOrder β] (R : Type*) [Ring R]
    (d : RealizationCell L q) :
    TauCeti.OrderedSimplicialChain.tupleChain R (a ∘ d.vertexEmbedding) c =
      if hπ : ∃ π : Equiv.Perm (Fin (q + 1)),
          ∀ i, a (d.vertexEmbedding i) = c.vertexEmbedding (π i) then
        ((Equiv.Perm.sign hπ.choose : ℤ) : R) else 0 := by
  split_ifs with hπ
  · have hfun : a ∘ d.vertexEmbedding = c.vertexEmbedding ∘ hπ.choose := funext hπ.choose_spec
    rw [hfun, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Finsupp.smul_apply,
      Finsupp.single_eq_same, Units.smul_def, zsmul_one]
  · by_contra hne
    have hc := TauCeti.OrderedSimplicialChain.val_eq_image_of_mem_support_tupleChain
      (Finsupp.mem_support_iff.2 hne)
    have hinj : Function.Injective (a ∘ d.vertexEmbedding) := by
      by_contra hinj
      rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj] at hne
      exact hne rfl
    obtain ⟨c', π, hc'⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj
      (hc ▸ c.val.property)
    obtain rfl : c' = c := RealizationCell.ext <| by
      rw [hc, hc', ← Finset.image_image, Finset.image_univ_equiv, c'.image_vertexEmbedding]
    exact hπ ⟨π, congrFun hc'⟩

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
  have hσ : Finset.univ.map p ∈ K := (map_vertexEmbedding c).symm ▸ c.val.property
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
  conv_lhs => rw [← map_vertexEmbedding c]
  rw [hopfSimplexIndex_eq_neg_one_pow_mul_localDegree hε₀ hε
      (card_support_realizationMap_symm_le hh a) hσ o hW (G := G) fun _ ↦ rfl,
    localDegree_chartReading hh a hσ hW (fun _ ↦ rfl) o]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [TauCeti.OrderedSimplicialChain.map_single, one_smul, tupleChain_comp_vertexEmbedding_apply]
  split_ifs <;> simp [coordMatrix, p]

end SimplicialMap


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
  classical
  have := Fintype.ofFinite ι
  -- A Hopf modification of `|f|`, for `ε = (#ι + 1)⁻¹`.
  set ε : ℝ := ((Fintype.card ι : ℝ) + 1)⁻¹
  have hε₀ : 0 < ε := by positivity
  have hε : ∀ σ ∈ K, ε * σ.card < 1 := fun σ _ ↦ by
    have h : (σ.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ σ
    rw [← div_eq_inv_mul, div_lt_one (by positivity)]
    linarith
  rw [ContinuousMap.globalFixedPointIndex_eq_of_homotopic
      ⟨hopfModificationHomotopy hε₀ hε f.realizationMap⟩,
    globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex hε₀ hε
      f.card_support_realizationMap_le, Int.cast_sum,
    sum_finset_eq_sum_range_sum_realizationCell _ fun σ hσ ↦ by
      rw [hopfSimplexIndex_eq_zero_of_notMem hε₀ hε hσ, Int.cast_zero]]
  -- Above the number of vertices there are no cells, and both sides vanish.
  have hempty (n : ℕ) (hn : Fintype.card ι ≤ n) : IsEmpty (RealizationCell K n) :=
    ⟨fun c ↦ by have := c.property; have := Finset.card_le_univ c.val.val; omega⟩
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (Fintype.card ι)) fun n hn ↦ ?_]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [TauCeti.trace_hom_orderedSimplicialChainComplex_X_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [intCast_hopfSimplexIndex_realizationMap f hε₀ hε c]
    simp [TauCeti.orderedSimplicialChainComplexMap_f]
  · rw [Function.mem_support] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    have := hempty n (not_lt.1 h)
    exact hn (by rw [TauCeti.trace_hom_orderedSimplicialChainComplex_X_eq_sum]; simp)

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
