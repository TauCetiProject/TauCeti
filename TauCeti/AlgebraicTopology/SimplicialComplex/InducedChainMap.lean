/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Category.Basic
import TauCeti.Algebra.Category.ModuleCat.Basic

/-!
# Chain maps induced by simplicial maps

A tuple `[v₀, ..., vₙ]` of vertices of a simplicial complex with linearly ordered vertices
determines an ordered simplicial `n`-chain `TauCeti.OrderedSimplicialChain.tupleChain`. It is
`0` when the tuple repeats a vertex, and otherwise it is the cell spanned by the tuple, with the
sign of the permutation sorting the tuple into increasing order. Its boundary is the alternating
sum of the chains of the tuples obtained by deleting one entry, for every tuple spanning a face,
including tuples that repeat a vertex.

An arbitrary simplicial map `f : K → L` therefore induces a chain map of ordered simplicial chain
complexes, sending an increasingly enumerated cell `[v₀, ..., vₙ]` to the chain of
`[f v₀, ..., f vₙ]`. A cell on which `f` is not injective goes to `0`, and a cell on which `f`
reverses the vertex order picks up the sign of the reordering. The map is functorial, so
simplicial maps that are not monotone, such as simplicial approximations, can be computed on
ordered chains.

The inclusion of a subcomplex is monotone, so it sends each cell to the cell with the same
vertices, without a sign. Its chain map is therefore injective in every degree, and surjective in
each degree in which the larger complex has no new face.

## Main definitions

* `TauCeti.OrderedSimplicialChain.tupleChain`: the ordered chain of a vertex tuple.
* `TauCeti.OrderedSimplicialChain.map`: the map on ordered chains induced by a simplicial map.
* `TauCeti.orderedSimplicialChainComplexMap`: the induced map of ordered chain complexes.

## Main results

* `TauCeti.OrderedSimplicialChain.tupleChain_comp_perm`: permuting a tuple multiplies its chain
  by the sign of the permutation.
* `TauCeti.OrderedSimplicialChain.tupleChain_apply_eq_dite`: the coefficient of a cell in the
  chain of a tuple is the sign of the permutation by which the tuple enumerates the cell, or `0`.
* `TauCeti.OrderedSimplicialChain.boundary_tupleChain`: the boundary of the chain of a tuple is
  the alternating sum of the chains of its deleted-entry tuples.
* `TauCeti.OrderedSimplicialChain.map_inclusion_eq_lmapDomain`: the inclusion of a subcomplex
  sends each cell to the cell with the same vertices.
* `TauCeti.orderedSimplicialChainComplexMap_inclusion_f_injective`,
  `TauCeti.orderedSimplicialChainComplexMap_inclusion_f_surjective`: the chain map of the
  inclusion of a subcomplex is injective, and surjective in degrees without new faces.
* `TauCeti.orderedSimplicialChainComplexMap_id`, `TauCeti.orderedSimplicialChainComplexMap_comp`:
  functoriality of the induced chain maps, packaged as the functor
  `TauCeti.OrderedSimplicialComplexCat.chains` on `TauCeti.OrderedSimplicialComplexCat`.

## Implementation notes

The coefficient of a cell in the chain of a tuple is the determinant of the `0`/`1` incidence
matrix between the tuple and the increasing enumeration of the cell. This single formula is the
sign of the sorting permutation on tuples of distinct vertices and vanishes on tuples with
repeated vertices, so the boundary formula follows from the Laplace expansion along an adjoined
column of ones, without a case analysis on the shape of the tuple.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, §§5 and 12 (oriented simplices and the chain
  map of a simplicial map).
* A. Hatcher, *Algebraic Topology*, Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u v

open AbstractSimplicialComplex

namespace TauCeti

namespace OrderedSimplicialChain

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {n : ℕ}

section Tuple

/-- The `0`/`1` incidence matrix between a vertex tuple and the increasing enumeration of a
cell. -/
private def incidence {m : ℕ} (g : Fin m → ι) (c : RealizationCell K n) :
    Matrix (Fin m) (Fin (n + 1)) ℤ :=
  Matrix.of fun i k ↦ if g i = c.vertexEmbedding k then 1 else 0

private theorem incidence_comp_perm (g : Fin (n + 1) → ι) (σ : Equiv.Perm (Fin (n + 1)))
    (c : RealizationCell K n) :
    incidence (g ∘ σ) c = (incidence g c).submatrix σ id := by
  ext i k
  simp [incidence]

private theorem injective_of_det_incidence_ne_zero {g : Fin (n + 1) → ι}
    {c : RealizationCell K n} (h : (incidence g c).det ≠ 0) : Function.Injective g := by
  intro i j hij
  by_contra hne
  exact h (Matrix.det_zero_of_row_eq hne (funext fun k ↦ by simp [incidence, hij]))

/-- A tuple with nonzero incidence determinant against a cell enumerates exactly the vertices of
that cell. -/
private theorem image_eq_of_det_incidence_ne_zero {g : Fin (n + 1) → ι}
    {c : RealizationCell K n} (h : (incidence g c).det ≠ 0) : Finset.univ.image g = c.val.val := by
  have hmem : ∀ i, g i ∈ c.val.val := fun i ↦ by
    by_contra hi
    refine h (Matrix.det_eq_zero_of_row_eq_zero i fun k ↦ ?_)
    have hk : g i ≠ c.vertexEmbedding k := fun hk ↦ hi (hk ▸ c.vertexEmbedding_mem k)
    simp [incidence, hk]
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i
  · rw [c.property, Finset.card_image_of_injective _ (injective_of_det_incidence_ne_zero h),
      Finset.card_univ, Fintype.card_fin]

private theorem det_incidence_vertexEmbedding (c d : RealizationCell K n) :
    (incidence c.vertexEmbedding d).det = if c = d then 1 else 0 := by
  split_ifs with hcd
  · subst hcd
    have h1 : incidence c.vertexEmbedding c = 1 := by
      ext i k
      simp [incidence, Matrix.one_apply, c.vertexEmbedding.injective.eq_iff]
    rw [h1, Matrix.det_one]
  · by_contra h
    exact hcd (RealizationCell.ext ((c.image_vertexEmbedding).symm.trans
      (image_eq_of_det_incidence_ne_zero h)))

variable (R : Type v) [Ring R]

/-- The ordered simplicial chain of a tuple `[g 0, ..., g n]` of vertices. It is `0` when the
tuple repeats a vertex or does not span a face; otherwise it is the cell spanned by the tuple,
multiplied by the sign of the permutation that sorts the tuple increasingly
(`tupleChain_vertexEmbedding_comp`). -/
def tupleChain (g : Fin (n + 1) → ι) : OrderedSimplicialChain K R n :=
  ofSupportFinite (fun c ↦ ((incidence g c).det : R)) <| by
    refine Set.Subsingleton.finite fun c hc d hd ↦ RealizationCell.ext ?_
    have hc' : (incidence g c).det ≠ 0 := fun h ↦ hc (by simp [h])
    have hd' : (incidence g d).det ≠ 0 := fun h ↦ hd (by simp [h])
    exact (image_eq_of_det_incidence_ne_zero hc').symm.trans
      (image_eq_of_det_incidence_ne_zero hd')

variable {R}

private theorem tupleChain_apply (g : Fin (n + 1) → ι) (c : RealizationCell K n) :
    tupleChain R g c = ((incidence g c).det : R) :=
  congrFun ofSupportFinite_coe c

/-- The chain of the increasing enumeration of a cell is that cell. -/
@[simp]
theorem tupleChain_vertexEmbedding (c : RealizationCell K n) :
    tupleChain R c.vertexEmbedding = single c 1 := by
  ext d
  rw [tupleChain_apply, det_incidence_vertexEmbedding, single_apply]
  split_ifs <;> simp

/-- **Permuting a vertex tuple multiplies its chain by the sign of the permutation.** -/
theorem tupleChain_comp_perm (g : Fin (n + 1) → ι) (σ : Equiv.Perm (Fin (n + 1))) :
    tupleChain (K := K) R (g ∘ σ) = Equiv.Perm.sign σ • tupleChain R g := by
  ext c
  simp [tupleChain_apply, incidence_comp_perm, Matrix.det_permute, Units.smul_def]

/-- The chain of a permuted increasing enumeration of a cell is that cell with the sign of the
permutation. -/
theorem tupleChain_vertexEmbedding_comp (c : RealizationCell K n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    tupleChain R (c.vertexEmbedding ∘ σ) = Equiv.Perm.sign σ • single c 1 := by
  rw [tupleChain_comp_perm, tupleChain_vertexEmbedding]

/-- The chain of a tuple with a repeated vertex vanishes. -/
@[simp]
theorem tupleChain_eq_zero_of_not_injective {g : Fin (n + 1) → ι} (hg : ¬Function.Injective g) :
    tupleChain (K := K) R g = 0 := by
  ext c
  rw [tupleChain_apply, Finsupp.zero_apply]
  by_contra h
  exact hg (injective_of_det_incidence_ne_zero fun h' ↦ h (by rw [h', Int.cast_zero]))

/-- The chain of a tuple whose vertices do not span a face vanishes. -/
@[simp]
theorem tupleChain_eq_zero_of_image_notMem {g : Fin (n + 1) → ι} (hg : Finset.univ.image g ∉ K) :
    tupleChain (K := K) R g = 0 := by
  ext c
  rw [tupleChain_apply, Finsupp.zero_apply]
  by_contra h
  exact hg ((image_eq_of_det_incidence_ne_zero fun h' ↦ h (by rw [h',
      Int.cast_zero])) ▸ c.val.property)

/-- Every cell in the support of the chain of a vertex tuple is spanned by the entries of the
tuple. -/
theorem val_eq_image_of_mem_support_tupleChain {g : Fin (n + 1) → ι} {c : RealizationCell K n}
    (hc : c ∈ (tupleChain R g).support) : c.val.val = Finset.univ.image g := by
  rw [Finsupp.mem_support_iff, tupleChain_apply] at hc
  exact (image_eq_of_det_incidence_ne_zero fun h ↦ hc (by rw [h, Int.cast_zero])).symm

/-- **The coefficient of a cell in the chain of a vertex tuple.** It is `sign π` if the tuple `g`
enumerates the vertices of the cell `c` as `g i = c (π i)` for a permutation `π`, and `0`
otherwise. -/
theorem tupleChain_apply_eq_dite (g : Fin (n + 1) → ι) (c : RealizationCell K n) :
    tupleChain R g c =
      if hπ : ∃ π : Equiv.Perm (Fin (n + 1)), ∀ i, g i = c.vertexEmbedding (π i) then
        ((Equiv.Perm.sign hπ.choose : ℤ) : R) else 0 := by
  split_ifs with hπ
  · have hg : tupleChain (K := K) R g = tupleChain R (c.vertexEmbedding ∘ hπ.choose) :=
      congrArg _ (funext hπ.choose_spec)
    rw [hg, tupleChain_vertexEmbedding_comp, Finsupp.smul_apply, single_eq_same, Units.smul_def,
      zsmul_one]
  · by_contra hne
    have hinj : Function.Injective g := by
      by_contra hinj
      exact hne (by rw [tupleChain_eq_zero_of_not_injective hinj, Finsupp.zero_apply])
    exact hπ (RealizationCell.exists_perm_of_image_eq hinj
      (val_eq_image_of_mem_support_tupleChain (Finsupp.mem_support_iff.2 hne)).symm)

/-- The integer matrix obtained by adjoining a column of ones to the incidence matrix of a
tuple of `n + 2` vertices against an `n`-cell. Its Laplace expansion along the column of ones
is the coefficient of the alternating deleted-entry sum. -/
private def boundaryIncidence (g : Fin (n + 2) → ι) (d : RealizationCell K n) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  Matrix.of fun i ↦ (Fin.cons 1 fun k ↦ incidence g d i k : Fin (n + 2) → ℤ)

private theorem det_boundaryIncidence (g : Fin (n + 2) → ι) (d : RealizationCell K n) :
    (boundaryIncidence g d).det =
      ∑ j : Fin (n + 2), (-1) ^ (j : ℕ) * (incidence (g ∘ j.succAbove) d).det := by
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (boundaryIncidence g d).submatrix j.succAbove Fin.succ =
      incidence (g ∘ j.succAbove) d := by
    ext a k
    simp [boundaryIncidence, incidence]
  rw [h]
  simp [boundaryIncidence]

private theorem det_boundaryIncidence_comp_perm (g : Fin (n + 2) → ι)
    (σ : Equiv.Perm (Fin (n + 2))) (d : RealizationCell K n) :
    (boundaryIncidence (g ∘ σ) d).det = Equiv.Perm.sign σ * (boundaryIncidence g d).det := by
  have h : boundaryIncidence (g ∘ σ) d = (boundaryIncidence g d).submatrix σ id := by
    ext i k
    simp [boundaryIncidence, incidence]
  rw [h, Matrix.det_permute, Int.cast_id]

private theorem det_boundaryIncidence_of_not_injective {g : Fin (n + 2) → ι}
    (hg : ¬Function.Injective g) (d : RealizationCell K n) :
    (boundaryIncidence g d).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, g i = g j ∧ i ≠ j := by
    simpa [Function.Injective] using hg
  exact Matrix.det_zero_of_row_eq hne (funext fun k ↦ by simp [boundaryIncidence, incidence, hij])

private theorem sum_tupleChain_comp_succAbove_apply (g : Fin (n + 2) → ι)
    (d : RealizationCell K n) :
    (∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • tupleChain R (g ∘ j.succAbove)) d =
      ((boundaryIncidence g d).det : R) := by
  simp [det_boundaryIncidence, Finset.sum_apply', tupleChain_apply]

/-- **The boundary of the chain of a vertex tuple.** For a tuple of vertices spanning a face,
the boundary of its chain is the alternating sum of the chains of the tuples obtained by
deleting one entry. Both sides vanish when the tuple repeats a vertex. -/
theorem boundary_tupleChain {g : Fin (n + 2) → ι} (hg : Finset.univ.image g ∈ K) :
    boundary R n (tupleChain (K := K) R g) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • tupleChain R (g ∘ j.succAbove) := by
  by_cases hinj : Function.Injective g
  · -- Reduce to the increasing enumeration of a cell, where this is the definition of the
    -- boundary; both sides change by the sign of the sorting permutation.
    obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hg
    have hc : boundary R n (single c 1) = ∑ j : Fin (n + 2),
        (-1 : R) ^ (j : ℕ) • tupleChain R (c.vertexEmbedding ∘ j.succAbove) := by
      rw [boundary_single]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← RealizationCell.vertexEmbedding_face, tupleChain_vertexEmbedding]
    ext d
    rw [tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul, hc, Finsupp.smul_apply,
      sum_tupleChain_comp_succAbove_apply, sum_tupleChain_comp_succAbove_apply,
      det_boundaryIncidence_comp_perm]
    simp
  · ext d
    simp [tupleChain_eq_zero_of_not_injective hinj, sum_tupleChain_comp_succAbove_apply,
      det_boundaryIncidence_of_not_injective hinj]

end Tuple

section Map

variable {κ τ : Type*} [LinearOrder κ] [LinearOrder τ]
  {L : AbstractSimplicialComplex κ} {P : AbstractSimplicialComplex τ}
  (R : Type v) [Ring R]
  (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)

/-- The map on ordered chains induced by a simplicial map. A cell with increasing vertices
`[v₀, ..., vₙ]` goes to the chain of the tuple `[f v₀, ..., f vₙ]`: it vanishes when `f`
identifies two vertices of the cell, and otherwise it is the image cell with the sign of the
permutation sorting the image vertices. -/
def map (n : ℕ) : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n :=
  linearCombination R fun c ↦ tupleChain R (f ∘ c.vertexEmbedding)

variable {R}

/-- A multiple of a cell goes to that multiple of the chain of the image of its increasing
vertex enumeration. -/
@[simp]
theorem map_single (c : RealizationCell K n) (r : R) :
    map R f n (single c r) = r • tupleChain R (f ∘ c.vertexEmbedding) :=
  linearCombination_single R r c

/-- Every cell in the support of the image of a multiple of a cell under a simplicial map is
spanned by the images of the vertices of that cell. -/
theorem val_eq_image_of_mem_support_map_single {c : RealizationCell K n} {r : R}
    {d : RealizationCell L n} (hd : d ∈ (map R f n (single c r)).support) :
    d.val.val = c.val.val.image f := by
  rw [map_single] at hd
  rw [val_eq_image_of_mem_support_tupleChain (Finsupp.support_smul hd), ← Finset.image_image,
    RealizationCell.image_vertexEmbedding]

/-- A simplicial map increasing on a cell sends a multiple of that cell to the same multiple of
its image cell, without a change of sign. -/
theorem map_single_of_strictMonoOn (c : RealizationCell K n)
    (hc : StrictMonoOn f (↑c.val.val : Set ι)) (r : R) :
    map R f n (single c r) = single (c.map f hc.injOn) r := by
  rw [map_single, ← RealizationCell.vertexEmbedding_map c f hc, tupleChain_vertexEmbedding,
    smul_single, smul_eq_mul, mul_one]

/-- A simplicial map not injective on a cell sends every multiple of that cell to `0`. -/
theorem map_single_eq_zero_of_not_injOn (c : RealizationCell K n)
    (hc : ¬Set.InjOn f (↑c.val.val : Set ι)) (r : R) :
    map R f n (single c r) = 0 := by
  have hinj : ¬Function.Injective (f ∘ c.vertexEmbedding) := fun h ↦ hc fun x hx y hy hxy ↦ by
    rw [Finset.mem_coe, ← c.image_vertexEmbedding] at hx hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg _ (h hxy)
  rw [map_single, tupleChain_eq_zero_of_not_injective hinj, smul_zero]

/-- A simplicial map injective on a cell sends a multiple of that cell to a multiple of its image
cell. -/
theorem map_single_eq_single_map_of_injOn (c : RealizationCell K n)
    (hc : Set.InjOn f (↑c.val.val : Set ι)) (r : R) :
    map R f n (single c r) = single (c.map f hc) (map R f n (single c r) (c.map f hc)) :=
  eq_single_of_forall_mem_support_subset fun d hd ↦ by
    rw [val_eq_image_of_mem_support_map_single f hd, RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]

/-- The induced map on `0`-chains preserves the augmentation, the sum of the coefficients. -/
theorem augmentation_comp_map_zero :
    linearCombination R (fun _ : RealizationCell L 0 ↦ (1 : R)) ∘ₗ map R f 0 =
      linearCombination R fun _ : RealizationCell K 0 ↦ (1 : R) := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  have hc : (↑c.val.val : Set ι).Subsingleton :=
    Finset.card_le_one_iff_subsingleton.mp c.property.le
  simp [map_single_of_strictMonoOn f c (hc.strictMonoOn f)]

/-- The induced map sends the chain of a vertex tuple to the chain of its image tuple. -/
@[simp]
theorem map_tupleChain {g : Fin (n + 1) → ι} (hg : Finset.univ.image g ∈ K) :
    map R f n (tupleChain R g) = tupleChain R (f ∘ g) := by
  by_cases hinj : Function.Injective g
  · obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hg
    rw [tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul, map_single, one_smul,
      ← Function.comp_assoc, tupleChain_comp_perm, Units.smul_def]
  · rw [tupleChain_eq_zero_of_not_injective hinj, map_zero,
      tupleChain_eq_zero_of_not_injective fun h ↦ hinj h.of_comp]

/-- The identity simplicial map induces the identity on ordered chains. -/
@[simp]
theorem map_id (n : ℕ) :
    map R (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) n =
      LinearMap.id := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp

/-- The map induced by a composite of simplicial maps is the composite of the induced maps. -/
theorem map_comp
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex) (n : ℕ) :
    map R (g.comp f) n = map R g n ∘ₗ map R f n := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  have hc : Finset.univ.image c.vertexEmbedding ∈ K := c.image_vertexEmbedding ▸ c.val.property
  simp only [LinearMap.comp_apply, lsingle_apply, map_single, one_smul,
    map_tupleChain g (f.image_comp_mem hc),
    PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_assoc]

/-- The induced maps commute with the alternating boundary. -/
theorem boundary_comp_map (n : ℕ) :
    boundary R n ∘ₗ map R f (n + 1) = map R f n ∘ₗ boundary R n := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  have hc : Finset.univ.image c.vertexEmbedding ∈ K := c.image_vertexEmbedding ▸ c.val.property
  simp only [LinearMap.comp_apply, lsingle_apply, map_single, one_smul,
    boundary_tupleChain (f.image_comp_mem hc), boundary_single, map_sum, map_smul,
    RealizationCell.vertexEmbedding_face, Function.comp_assoc]

end Map

/-- The inclusion of a subcomplex sends each cell to the cell with the same vertices. -/
theorem map_inclusion_eq_lmapDomain (R : Type v) [Ring R] {L : AbstractSimplicialComplex ι}
    (h : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex) (n : ℕ) :
    map R (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) n =
      lmapDomain R R fun c : RealizationCell K n ↦
        c.map (PreAbstractSimplicialComplex.SimplicialMap.inclusion h)
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion_injective h).injOn := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single]
  refine map_single_of_strictMonoOn _ c ?_ 1
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion]
  exact strictMono_id.strictMonoOn _

end OrderedSimplicialChain

variable {ι κ τ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  {P : AbstractSimplicialComplex τ}
  (R : Type v) [Ring R]
  (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)

/-- The map of ordered simplicial chain complexes induced by a simplicial map. It sends an
oriented simplex to the oriented image simplex, with the sign of the reordering of its vertices,
and to `0` when the simplicial map collapses it. -/
def orderedSimplicialChainComplexMap :
    orderedSimplicialChainComplex K R ⟶ orderedSimplicialChainComplex L R :=
  orderedSimplicialChainComplexHomOfLinear R (OrderedSimplicialChain.map R f)
    (OrderedSimplicialChain.boundary_comp_map f)

/-- The induced map of ordered chain complexes is built from the induced maps of chains. -/
theorem orderedSimplicialChainComplexMap_def :
    orderedSimplicialChainComplexMap R f =
      orderedSimplicialChainComplexHomOfLinear R (OrderedSimplicialChain.map R f)
        (OrderedSimplicialChain.boundary_comp_map f) :=
  (rfl)

/-- The degreewise map is the linear extension of the map on cells. -/
@[simp]
theorem orderedSimplicialChainComplexMap_f (n : ℕ) :
    (orderedSimplicialChainComplexMap R f).f n =
      eqToHom (orderedSimplicialChainComplex_X R n) ≫
        ModuleCat.ofHom (OrderedSimplicialChain.map R f n) ≫
          eqToHom (orderedSimplicialChainComplex_X R n).symm :=
  (orderedSimplicialChainComplexHomOfLinear_f R _ _ n).trans
    (orderedSimplicialChainComplexXHomOfLinearMap_def R _)

/-- The identity simplicial map induces the identity chain map. -/
@[simp]
theorem orderedSimplicialChainComplexMap_id :
    orderedSimplicialChainComplexMap R
        (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) =
      𝟙 _ := by
  ext n : 1
  simp [OrderedSimplicialChain.map_id]

/-- Composing simplicial maps composes their induced chain maps. -/
theorem orderedSimplicialChainComplexMap_comp
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex) :
    orderedSimplicialChainComplexMap R (g.comp f) =
      orderedSimplicialChainComplexMap R f ≫ orderedSimplicialChainComplexMap R g := by
  simp only [orderedSimplicialChainComplexMap_def, orderedSimplicialChainComplexHomOfLinear_comp,
    ← OrderedSimplicialChain.map_comp]

section Inclusion

variable {K' : AbstractSimplicialComplex ι}
  (h : K.toPreAbstractSimplicialComplex ≤ K'.toPreAbstractSimplicialComplex)

/-- The chain map induced by the inclusion of a subcomplex is injective in every degree. -/
theorem orderedSimplicialChainComplexMap_inclusion_f_injective (n : ℕ) :
    Function.Injective ((orderedSimplicialChainComplexMap R
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion h)).f n).hom := by
  rw [orderedSimplicialChainComplexMap_f]
  refine (ModuleCat.hom_eqToHom_comp_ofHom_comp_eqToHom_injective_iff _ _ _).2 ?_
  rw [OrderedSimplicialChain.map_inclusion_eq_lmapDomain]
  refine mapDomain_injective fun c d hcd ↦ RealizationCell.ext ?_
  rw [← c.val_val_map_inclusion h, ← d.val_val_map_inclusion h,
    hcd]

/-- The chain map induced by the inclusion of a subcomplex is surjective in each degree `n` in
which every face of the larger complex with `n + 1` vertices is a face of the subcomplex. -/
theorem orderedSimplicialChainComplexMap_inclusion_f_surjective {n : ℕ}
    (hn : ∀ σ ∈ K', σ.card = n + 1 → σ ∈ K) :
    Function.Surjective ((orderedSimplicialChainComplexMap R
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion h)).f n).hom := by
  rw [orderedSimplicialChainComplexMap_f]
  refine (ModuleCat.hom_eqToHom_comp_ofHom_comp_eqToHom_surjective_iff _ _ _).2 ?_
  rw [OrderedSimplicialChain.map_inclusion_eq_lmapDomain]
  refine mapDomain_surjective fun d ↦
    ⟨⟨⟨d.val.val, hn _ d.val.property d.property⟩, d.property⟩, RealizationCell.ext ?_⟩
  exact RealizationCell.val_val_map_inclusion _ h

end Inclusion

namespace OrderedSimplicialComplexCat

/-- Ordered simplicial chains as a functor on simplicial complexes with ordered vertices. A
simplicial map acts by `TauCeti.orderedSimplicialChainComplexMap`, which need not preserve the
vertex orders. -/
@[expose]
def chains : OrderedSimplicialComplexCat.{u} ⥤ ChainComplex (ModuleCat.{max u v} R) ℕ where
  obj X := orderedSimplicialChainComplex X.complex R
  map f := orderedSimplicialChainComplexMap R f.hom
  map_id _ := orderedSimplicialChainComplexMap_id R
  map_comp f g := orderedSimplicialChainComplexMap_comp R f.hom g.hom

/-- The chains functor sends a complex to its ordered simplicial chain complex. -/
@[simp]
theorem chains_obj (X : OrderedSimplicialComplexCat.{u}) :
    (chains R).obj X = orderedSimplicialChainComplex X.complex R :=
  rfl

/-- The chains functor acts on a morphism by the induced map of ordered chain complexes. -/
@[simp]
theorem chains_map {X Y : OrderedSimplicialComplexCat.{u}} (f : X ⟶ Y) :
    (chains R).map f = orderedSimplicialChainComplexMap R f.hom :=
  rfl

end OrderedSimplicialComplexCat

end TauCeti
