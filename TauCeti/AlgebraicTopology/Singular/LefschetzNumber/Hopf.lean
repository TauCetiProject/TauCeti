/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.HopfModification
public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.FixedPoint
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue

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

* **Vertex permutations.** If `f` permutes the vertices `p 0, …, p q` of the simplex by `π`,
  `f (p j) = p (π j)`, then the chart reading of `|f|` is the affine map of the open standard
  simplex sending a point to the point whose coordinate `i + 1` is its barycentric coordinate
  `π⁻¹ (i + 1)`. Its linear part has determinant `sign π`, so its local degree at the barycentre,
  which it fixes, is `sign π`. For the reflection of a `1`-simplex this is `-1`, and the interior
  index is `(-1) ^ 1 · (-1) = 1`.
* **Other simplices.** If `f` does not permute the vertices of the simplex, no point of its open
  simplex is mapped to a point with positive coordinates at all its vertices, so the local degree
  is `0`.

In both cases this is `(-1) ^ q` times the diagonal entry of the induced map `f_#` of ordered
chains at the cell (`AbstractSimplicialComplex.hopfSimplexIndex_realizationMap`), which is
`sign π` or `0` (`TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp`). Summing over
the simplices, the index of `|f|` is the alternating sum of the traces of `f_#` over every
commutative ring
(`PreAbstractSimplicialComplex.SimplicialMap.`
`intCast_globalFixedPointIndex_realizationMap_eq_finsum_trace`), and the Hopf trace formula, with
`f` as a simplicial approximation of `|f|`, identifies this sum with the Lefschetz number
(`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`finsum_neg_one_pow_trace_eq_lefschetzNumber`).

For a general continuous self-map `φ` of `|K|`, the same argument applies to the endomorphism
`a_# ∘ Sd^r` of the chains of `K` given by a simplicial approximation `a : sd^r K → K` of `φ`; there
the local contributions of the simplices of the subdivision also involve the orientation signs of
the subdivision operator `Sd^r`, which are not treated here.

## Main results

* `AbstractSimplicialComplex.hopfSimplexIndex_realizationMap`: the index of the Hopf modification
  of `|f|` on the open simplex of a `q`-cell `c` is `(-1) ^ q (f_#)_(c, c)`.
* `PreAbstractSimplicialComplex.SimplicialMap.`
  `intCast_globalFixedPointIndex_realizationMap_eq_finsum_trace`:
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

/-! ### The affine map of an open simplex permuting its vertices -/

section Permutation

variable {q : ℕ}

/-- The matrix of the barycentric coordinates `(1 - ∑ z, z₀, …, z_(q-1))` of a point `z` of the
coordinate simplex: its column `0` holds the constant terms and its column `k + 1` the coefficients
of `z k`. -/
private def baryMatrix (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  fun l m ↦ Fin.cases (Fin.cases 1 (fun _ ↦ -1) m)
    (fun l' ↦ Fin.cases 0 (fun m' ↦ if l' = m' then 1 else 0) m) l

private theorem det_baryMatrix : (baryMatrix q).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun l _ ↦ ?_
    induction l using Fin.cases <;> simp [baryMatrix]
  · intro l m hlm
    induction l using Fin.cases with
    | zero => exact absurd hlm (by simp)
    | succ l' =>
      induction m using Fin.cases with
      | zero => simp [baryMatrix]
      | succ m' =>
        have : m' ≠ l' := fun h ↦ (lt_irrefl _) (h ▸ hlm)
        simp [baryMatrix, Ne.symm this]

/-- The matrix that adds up all rows into row `0` and keeps the other rows. -/
private def sumRowMatrix (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  fun j l ↦ Fin.cases 1 (fun j' ↦ if j'.succ = l then 1 else 0) j

private theorem det_sumRowMatrix : (sumRowMatrix q).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun l _ ↦ ?_
    induction l using Fin.cases <;> simp [sumRowMatrix]
  · intro j l hjl
    induction j using Fin.cases with
    | zero => exact absurd hjl (by simp)
    | succ j' =>
      simp only [sumRowMatrix, Fin.cases_succ, ite_eq_right_iff]
      rintro rfl
      exact absurd hjl (lt_irrefl _)

/-- The linear part of the chart reading of the affine map permuting the vertices of an open
simplex by `π`: its row `i` holds the coefficients of the barycentric coordinate `π⁻¹ (i + 1)`. -/
private def permChartMatrix (π : Equiv.Perm (Fin (q + 1))) : Matrix (Fin q) (Fin q) ℝ :=
  fun i k ↦ baryMatrix q (π.symm i.succ) k.succ

/-- **The vertex permutation of a simplex has Jacobian determinant its sign.** -/
private theorem det_permChartMatrix (π : Equiv.Perm (Fin (q + 1))) :
    (permChartMatrix π).det = Equiv.Perm.sign π := by
  set X := (baryMatrix q).submatrix π.symm id
  have hX : X.det = Equiv.Perm.sign π := by
    rw [Matrix.det_permute, det_baryMatrix, mul_one, Equiv.Perm.sign_symm]
  set Y := sumRowMatrix q * X
  have hY : Y.det = Equiv.Perm.sign π := by
    rw [Matrix.det_mul, det_sumRowMatrix, one_mul, hX]
  -- Row `0` of `Y` is the sum of the rows of `X`, which is `(1, 0, …, 0)`.
  have hY0 (m : Fin (q + 1)) : Y 0 m = if m = 0 then 1 else 0 := by
    simp only [Y, Matrix.mul_apply, sumRowMatrix, Fin.cases_zero, one_mul, X,
      Matrix.submatrix_apply, id]
    rw [Equiv.sum_comp π.symm (fun l ↦ baryMatrix q l m), Fin.sum_univ_succ]
    induction m using Fin.cases with
    | zero => simp [baryMatrix]
    | succ m' =>
      simp [baryMatrix, Finset.sum_ite_eq']
  -- The other rows of `Y` are those of `X`.
  have hYs (i : Fin q) (m : Fin (q + 1)) : Y i.succ m = X i.succ m := by
    simp only [Y, Matrix.mul_apply, sumRowMatrix, Fin.cases_succ]
    simp [ite_mul, Finset.sum_ite_eq]
  rw [← hY, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hY0, ↓reduceIte, Fin.succ_ne_zero, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1
  ext i k
  rw [Matrix.submatrix_apply, hYs]
  simp [X, permChartMatrix]

/-- The barycentric coordinates of a point `z` of the coordinate simplex are affine in `z`, with
the matrix `baryMatrix`. -/
private theorem baryMatrix_zero_add_sum (z : Fin q → ℝ) (l : Fin (q + 1)) :
    baryMatrix q l 0 + ∑ k, baryMatrix q l k.succ * z k =
      (Fin.cons (1 - ∑ k, z k) z : Fin (q + 1) → ℝ) l := by
  induction l using Fin.cases with
  | zero => simp [baryMatrix, sub_eq_add_neg, Finset.sum_neg_distrib]
  | succ l' => simp [baryMatrix]

/-- The chart reading of the affine self-map of an open simplex permuting its vertices by `π`:
the point `z` goes to the point whose coordinate `i + 1` is the barycentric coordinate
`π⁻¹ (i + 1)` of `z`. -/
private def permChartMap (π : Equiv.Perm (Fin (q + 1))) : C(Fin q → ℝ, Fin q → ℝ) where
  toFun z := (fun i ↦ baryMatrix q (π.symm i.succ) 0) + permChartMatrix π *ᵥ z
  continuous_toFun := continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id)

private theorem permChartMap_apply (π : Equiv.Perm (Fin (q + 1))) (z : Fin q → ℝ) (i : Fin q) :
    permChartMap π z i = (Fin.cons (1 - ∑ k, z k) z : Fin (q + 1) → ℝ) (π.symm i.succ) := by
  rw [← baryMatrix_zero_add_sum]
  simp [permChartMap, Matrix.mulVec, dotProduct, permChartMatrix]

/-- The barycentre `((q + 1)⁻¹, …, (q + 1)⁻¹)` of the coordinate simplex has all its barycentric
coordinates equal to `(q + 1)⁻¹`. -/
private theorem cons_barycentre :
    (Fin.cons (1 - ∑ _k : Fin q, ((q : ℝ) + 1)⁻¹) (fun _ ↦ ((q : ℝ) + 1)⁻¹) :
      Fin (q + 1) → ℝ) = fun _ ↦ ((q : ℝ) + 1)⁻¹ := by
  funext l
  induction l using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  | succ l' => simp

/-- The affine map permuting the vertices fixes the barycentre. -/
private theorem permChartMap_barycentre (π : Equiv.Perm (Fin (q + 1))) :
    permChartMap π (fun _ ↦ ((q : ℝ) + 1)⁻¹) = fun _ ↦ ((q : ℝ) + 1)⁻¹ := by
  funext i
  rw [permChartMap_apply, cons_barycentre]

/-- **The local degree of the vertex permutation of an open simplex is its sign.** Let `G` be
the restriction of the chart reading of the affine map permuting the vertices of an open
`q`-simplex by `π` to an open set `W` containing the barycentre `c`. Then the local degree of `G`
at `c` is the sign of `π`, in any orientation of `ℝ^q`. -/
private theorem localDegree_permChartMap (π : Equiv.Perm (Fin (q + 1)))
    (o : TauCeti.HomologicalOrientation (Fin q → ℝ) (Fin q → ℝ) q) {W : Opens (Fin q → ℝ)}
    (hcW : (fun _ ↦ ((q : ℝ) + 1)⁻¹) ∈ W) {G : C(W, Fin q → ℝ)}
    (hG : ∀ z : W, G z = permChartMap π z) :
    (o.comap W.isOpenEmbedding').localDegree o (Module.finrank_fin_fun ℝ) G
      (fun _ ↦ ((q : ℝ) + 1)⁻¹) = Equiv.Perm.sign π := by
  set c : Fin q → ℝ := fun _ ↦ ((q : ℝ) + 1)⁻¹
  have hn := Module.finrank_fin_fun ℝ (n := q)
  set A := permChartMap π
  set L : (Fin q → ℝ) →L[ℝ] Fin q → ℝ := LinearMap.toContinuousLinearMap
    (permChartMatrix π).mulVecLin
  have hdet : L.det = Equiv.Perm.sign π := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, Matrix.det_mulVecLin,
      det_permChartMatrix]
  have hdet0 : L.det ≠ 0 := by
    rw [hdet]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  -- `A` is affine with linear part `L`, and its only point over `c` is `c`.
  have hA : HasFDerivAt A L c := by
    have : (A : (Fin q → ℝ) → Fin q → ℝ) =
        fun z ↦ (fun i ↦ baryMatrix q (π.symm i.succ) 0) + L z := by
      funext z
      simp [A, L, permChartMap]
    rw [this]
    exact L.hasFDerivAt.const_add _
  have hfib : A ⁻¹' {c} = {c} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; exact permChartMap_barycentre π⟩
    have hsub : permChartMatrix π *ᵥ (z - c) = 0 := by
      have h := hz.trans (permChartMap_barycentre π).symm
      simp only [A, permChartMap, ContinuousMap.coe_mk, add_right_inj] at h
      rw [Matrix.mulVec_sub, h, sub_self]
    have hdetM : (permChartMatrix π).det ≠ 0 := by
      rw [det_permChartMatrix]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hdetM hsub)
  -- `G` is `A` restricted to `W`, which contains the fibre of `A` over `c`.
  have hGA : G = A.comp ⟨((↑) : W → Fin q → ℝ), continuous_subtypeVal⟩ :=
    ContinuousMap.ext hG
  rw [hGA, o.localDegree_comap o hn hn (j := ⟨((↑) : W → Fin q → ℝ), continuous_subtypeVal⟩)
      W.isOpenEmbedding' A (by rw [hfib]; exact singleton_subset_iff.2 ⟨⟨c, hcW⟩, rfl⟩),
    o.localDegree_eq_localIndex o hn hn A hfib, o.localIndex_eq_sign_det hn hA hdet0, hdet]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

end Permutation

/-! ### The interior indices of a simplicial self-map -/

section SimplicialMap

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- If the images under `g` of the vertices of an ordered simplex `p` contain all its vertices,
then `g` permutes them: `g (p j) = p (π j)` for a permutation `π`. -/
private theorem exists_perm_of_subset_image {q : ℕ} (p : Fin (q + 1) ↪ ι) (g : ι → ι)
    (h : Finset.univ.map p ⊆ (Finset.univ.map p).image g) :
    ∃ π : Equiv.Perm (Fin (q + 1)), ∀ j, g (p j) = p (π j) := by
  have hτ (j : Fin (q + 1)) : ∃ k, g (p k) = p j := by
    obtain ⟨v, hv, hvj⟩ := Finset.mem_image.1 (h (Finset.mem_map_of_mem p (Finset.mem_univ j)))
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hv
    exact ⟨k, hvj⟩
  choose τ hτ using hτ
  have hinj : Function.Injective τ := fun j j' hjj' ↦
    p.injective (by rw [← hτ j, ← hτ j', hjj'])
  set e := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨e.symm, fun k ↦ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective k
  rw [Equiv.symm_apply_apply]
  exact hτ j

variable (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
  K.toPreAbstractSimplicialComplex)

/-- The coordinates of the image under a simplicial map permuting the vertices of an ordered
simplex `p` by `π` of a point of its open simplex, read in the chart of the open simplex: the
coordinate at `p j` is the barycentric coordinate `π⁻¹ j` of the point. -/
private theorem realizationMap_openSimplexChart_symm_apply {q : ℕ} {p : Fin (q + 1) ↪ ι}
    (hσ : Finset.univ.map p ∈ K) {π : Equiv.Perm (Fin (q + 1))} (hπ : ∀ j, f (p j) = p (π j))
    {z : Fin q → ℝ} (hz : z ∈ (openSimplexChart hσ).target) (j : Fin (q + 1)) :
    (f.realizationMap ((openSimplexChart hσ).symm z)).val (p j) =
      (Fin.cons (1 - ∑ k, z k) z : Fin (q + 1) → ℝ) (π.symm j) := by
  have hS : ((((openSimplexChart hσ).symm z : Realization K).val.support : Set ι)) ⊆
      ↑(Finset.univ.map p) := Finset.coe_subset.2 (support_openSimplexChart_symm hσ hz).le
  have hinj : Set.InjOn f ↑(Finset.univ.map p) := by
    rintro _ ha _ hb hab
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hb
    rw [hπ, hπ] at hab
    rw [π.injective (p.injective hab)]
  have hj : p j = f (p (π.symm j)) := by rw [hπ, Equiv.apply_symm_apply]
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, hj,
    Finsupp.mapDomain_apply' _ _ hS hinj (Finset.mem_map_of_mem p (Finset.mem_univ _))]
  generalize π.symm j = l
  induction l using Fin.cases with
  | zero => exact openSimplexChart_symm_apply_zero hσ hz
  | succ l' => exact openSimplexChart_symm_apply_succ hσ hz l'

section ChartReading

/-! The chart reading `G` of the realization of `f` on the open set `W` of the chart of the open
simplex of an ordered simplex `p`, as in
`AbstractSimplicialComplex.hopfSimplexIndex_eq_neg_one_pow_mul_localDegree`. -/

variable {q : ℕ} {p : Fin (q + 1) ↪ ι} (hσ : Finset.univ.map p ∈ K)
  (o : TauCeti.HomologicalOrientation (Fin q → ℝ) (Fin q → ℝ) q) {W : Opens (Fin q → ℝ)}
  (hW : (W : Set (Fin q → ℝ)) = (openSimplexChart hσ).target ∩
    {z | ∀ j, 0 < (f.realizationMap ((openSimplexChart hσ).symm z)).val (p j)})
  {G : C(W, Fin q → ℝ)}
  (hG : ∀ z : W, G z = fun i ↦ (f.realizationMap ((openSimplexChart hσ).symm z)).val (p i.succ))

include hW hG in
/-- If `f` permutes the vertices of `p` by `π`, its chart reading has local degree `sign π` at the
barycentre: on `W` it is the affine map permuting the vertices of the open simplex. -/
private theorem localDegree_chartReading_of_perm {π : Equiv.Perm (Fin (q + 1))}
    (hπ : ∀ j, f (p j) = p (π j)) :
    (o.comap W.isOpenEmbedding').localDegree o (Module.finrank_fin_fun ℝ) G
      (fun _ ↦ ((q : ℝ) + 1)⁻¹) = Equiv.Perm.sign π := by
  have hct : (fun _ ↦ ((q : ℝ) + 1)⁻¹ : Fin q → ℝ) ∈ (openSimplexChart hσ).target := by
    rw [mem_openSimplexChart_target]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hcW : (fun _ ↦ ((q : ℝ) + 1)⁻¹) ∈ W := by
    rw [← SetLike.mem_coe, hW]
    refine ⟨hct, fun j ↦ ?_⟩
    rw [realizationMap_openSimplexChart_symm_apply f hσ hπ hct, cons_barycentre]
    positivity
  exact localDegree_permChartMap π o hcW fun z ↦ (hG z).trans <| funext fun i ↦
    (realizationMap_openSimplexChart_symm_apply f hσ hπ (hW.subset z.property).1 i.succ).trans
      (permChartMap_apply π z i).symm

include hW in
/-- If `f` does not permute the vertices of `p`, its chart reading has local degree `0` at the
barycentre: `W` is empty, since at a point of `W` all the coordinates of the image at the vertices
of `p` are positive. -/
private theorem localDegree_chartReading_eq_zero
    (hπ : ¬∃ π : Equiv.Perm (Fin (q + 1)), ∀ j, f (p j) = p (π j)) :
    (o.comap W.isOpenEmbedding').localDegree o (Module.finrank_fin_fun ℝ) G
      (fun _ ↦ ((q : ℝ) + 1)⁻¹) = 0 := by
  refine (o.comap W.isOpenEmbedding').localDegree_eq_zero_of_notMem_range o _
    (Module.finrank_fin_fun ℝ) G fun ⟨z, _⟩ ↦ ?_
  obtain ⟨hz, hpos⟩ := hW.subset z.property
  refine hπ (exists_perm_of_subset_image p f fun v hv ↦ ?_)
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hv
  have hmem : p j ∈ (f.realizationMap ((openSimplexChart hσ).symm z)).val.support :=
    Finsupp.mem_support_iff.2 (hpos j).ne'
  rwa [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    support_openSimplexChart_symm hσ hz] at hmem

end ChartReading

/-- If `f` does not permute the vertices of a cell `c`, the chain `f_# c` has no component along
`c`. -/
private theorem tupleChain_apply_self_eq_zero {R : Type*} [Ring R] {q : ℕ}
    (c : RealizationCell K q)
    (hπ : ¬∃ π : Equiv.Perm (Fin (q + 1)), ∀ j, f (c.vertexEmbedding j) = c.vertexEmbedding (π j)) :
    TauCeti.OrderedSimplicialChain.tupleChain R (f ∘ c.vertexEmbedding) c = 0 := by
  by_contra h
  have himage := TauCeti.OrderedSimplicialChain.val_eq_image_of_mem_support_tupleChain
    (Finsupp.mem_support_iff.2 h)
  refine hπ (exists_perm_of_subset_image c.vertexEmbedding f (le_of_eq ?_))
  calc Finset.univ.map c.vertexEmbedding = c.val.val := by
        rw [Finset.map_eq_image, c.image_vertexEmbedding]
    _ = Finset.univ.image (f ∘ c.vertexEmbedding) := himage
    _ = (Finset.univ.image c.vertexEmbedding).image f := Finset.image_image.symm
    _ = (Finset.univ.map c.vertexEmbedding).image f := by rw [Finset.map_eq_image]

variable {ε : ℝ} (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)

/-- **The interior index of a simplicial self-map is its diagonal chain entry.** Let `f` be a
simplicial self-map of a complex on a finite vertex type and `ψ` the Hopf modification of its
realization. For every `q`-cell `c` of `K`, the fixed-point index of `ψ` on the open simplex of
`c` is `(-1) ^ q` times the coefficient of `c` in the image `f_# c` of `c` under the induced map of
ordered chains, over any ring `R`:

`i_c(ψ) = (-1) ^ q (f_#)_(c, c)`.

When `f` permutes the vertices of `c` by `π`, both sides are `(-1) ^ q sign π`: the chart reading
of `f` on the open simplex is the affine map permuting its vertices, of local degree `sign π` at
the barycentre. Otherwise both sides vanish. -/
theorem hopfSimplexIndex_realizationMap [Finite ι] {R : Type*} [Ring R] {q : ℕ}
    (c : RealizationCell K q) :
    (hopfSimplexIndex hε₀ hε f.realizationMap c.val.val : R) =
      (-1) ^ q * TauCeti.OrderedSimplicialChain.map R f q (Finsupp.single c 1) c := by
  set p := c.vertexEmbedding
  have hcp : c.val.val = Finset.univ.map p := by
    rw [Finset.map_eq_image, ← c.image_vertexEmbedding]
  have hσ : Finset.univ.map p ∈ K := hcp ▸ c.val.property
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Fin q → ℝ) (E := Fin q → ℝ) (Module.finrank_fin_fun ℝ)
  set e := openSimplexChart hσ
  set g := f.realizationMap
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
  rw [hcp, hopfSimplexIndex_eq_neg_one_pow_mul_localDegree hε₀ hε
      f.card_support_realizationMap_le hσ o hW (G := G) fun _ ↦ rfl,
    TauCeti.OrderedSimplicialChain.map_single, one_smul]
  by_cases hπ : ∃ π : Equiv.Perm (Fin (q + 1)), ∀ j, f (p j) = p (π j)
  · -- `f` permutes the vertices of `c` by `π`: both sides are `(-1) ^ q sign π`.
    obtain ⟨π, hπ⟩ := hπ
    have hfp : (f ∘ c.vertexEmbedding : Fin (q + 1) → ι) = c.vertexEmbedding ∘ π := funext hπ
    rw [localDegree_chartReading_of_perm f hσ o hW (fun _ ↦ rfl) hπ, hfp,
      TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Finsupp.smul_apply,
      Finsupp.single_eq_same, Units.smul_def, zsmul_one]
    simp
  · -- Otherwise both sides vanish.
    rw [localDegree_chartReading_eq_zero f hσ o hW hπ, tupleChain_apply_self_eq_zero f c hπ]
    simp

end SimplicialMap

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.SimplicialMap

open AbstractSimplicialComplex CategoryTheory

/-- A sum over the subsets of a finite vertex type of a function vanishing off the faces of `K` is
the sum, over the dimensions `n` below the number of vertices, of its values on the `n`-cells. -/
private theorem sum_finset_eq_sum_range_sum_realizationCell {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} [∀ n, Fintype (RealizationCell K n)]
    {M : Type*} [AddCommMonoid M] (F : Finset ι → M) (hF : ∀ σ, σ ∉ K → F σ = 0) :
    ∑ σ, F σ = ∑ n ∈ Finset.range (Fintype.card ι), ∑ c : RealizationCell K n, F c.val.val := by
  classical
  rw [← Finset.sum_filter_of_ne (p := (· ∈ K)) fun σ _ h ↦ by_contra fun hσ ↦ h (hF σ hσ),
    ← Finset.sum_fiberwise_of_maps_to (g := fun σ ↦ σ.card - 1) (t := Finset.range _)
      fun σ hσ ↦ ?_]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    refine (Finset.sum_bij (fun (c : RealizationCell K n) _ ↦ c.val.val) (fun c _ ↦ ?_)
      (fun c _ d _ h ↦ RealizationCell.ext h) (fun σ hσ ↦ ?_) fun _ _ ↦ rfl).symm
    · simp [c.val.property, c.property]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hne := (K.isRelLowerSet_faces hσ.1).1
      have hcard : σ.card = n + 1 := by have := hne.card_pos; omega
      exact ⟨⟨⟨σ, hσ.1⟩, hcard⟩, Finset.mem_univ _, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hne := (K.isRelLowerSet_faces hσ).1
    have := Finset.card_le_univ σ
    simp only [Finset.mem_range]
    have := hne.card_pos
    omega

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
`c` (`AbstractSimplicialComplex.hopfSimplexIndex_realizationMap`), and the trace is the sum of the
diagonal entries (`TauCeti.trace_hom_orderedSimplicialChainComplex_X_eq_sum`). -/
theorem intCast_globalFixedPointIndex_realizationMap_eq_finsum_trace (R : Type*) [CommRing R] :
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
    rw [hopfSimplexIndex_realizationMap f hε₀ hε c]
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
`intCast_globalFixedPointIndex_realizationMap_eq_finsum_trace`),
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
    intCast_globalFixedPointIndex_realizationMap_eq_finsum_trace]

end PreAbstractSimplicialComplex.SimplicialMap
