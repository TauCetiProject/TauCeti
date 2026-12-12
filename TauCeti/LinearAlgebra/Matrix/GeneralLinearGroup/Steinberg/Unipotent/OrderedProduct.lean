/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Unipotent

/-!
# Ordered coordinates on the upper unipotent subgroup of the Steinberg group

Let `R` be a ring and `ι` a finite linearly ordered index type. Every element of the upper
unipotent subgroup `T_ι(R)` of the Steinberg group `St_ι(R)`
(`TauCeti.IndexedSteinbergGroup.upperUnipotentSubgroup`) is an **ordered product**
`∏_{i < j} x_{ij}(a_{ij})`, with the factors in lexicographic order of `(i, j)`
(`TauCeti.IndexedSteinbergGroup.orderedProd`), for a unique family `(a_{ij})`: the ordered
coordinates of Milnor's Lemma 9.14 (`TauCeti.IndexedSteinbergGroup.upperUnipotentEquivFun`).

The key computation (`TauCeti.IndexedSteinbergGroup.toGL_orderedProd`) is that the inverse of
`∏_{i < j} x_{ij}(a_{ij})` maps to the upper-unitriangular matrix with entries `-a_{ij}` above the
diagonal. Indeed, this inverse is the product of the rows `∏_{j > i} x_{ij}(-a_{ij})` in decreasing
order of `i`, and in that order the products of the matrices of two different rows vanish. So the
projection `φ : St_ι(R) → GL ι R` determines the family `a`, and every upper-unitriangular matrix
`u` is `φ` of the ordered product with `a_{ij} = -(u⁻¹)_{ij}`. As `φ` is injective on `T_ι(R)`
(`TauCeti.IndexedSteinbergGroup.injOn_toGL_upperUnipotentSubgroup`), every element of `T_ι(R)` is
the ordered product of the coordinates read off its matrix.

For a covering pair `i ⋖ j`, such as `(i, i + 1)` in `Fin n`, the coordinate `a_{ij}` is the
`(i, j)` entry of the matrix, and the factorization `t = x_{ij}(a) t′` with `t′ ∈ T′_{ij}`
(`TauCeti.IndexedSteinbergGroup.exists_x_mul_eq_of_mem_upperUnipotentSubgroup`) has unique
factors.

None of this needs `R` to be commutative.

## Main definitions

* `TauCeti.IndexedSteinbergGroup.orderedProd a`: the ordered product `∏_{i < j} x_{ij}(a_{ij})`.
* `TauCeti.IndexedSteinbergGroup.upperUnipotentEquivFun`: the ordered coordinates on `T_ι(R)`.

## Main results

* `TauCeti.IndexedSteinbergGroup.orderedProd_def`: the ordered product as a product of row
  elements `TauCeti.IndexedSteinbergGroup.rowHom`.
* `TauCeti.IndexedSteinbergGroup.orderedProd_single`,
  `TauCeti.IndexedSteinbergGroup.upperUnipotentEquivFun_x`: the generator `x_{ij}(r)` is the
  ordered product of the family that is `r` at `(i, j)` and `0` elsewhere.
* `TauCeti.IndexedSteinbergGroup.exists_orderedProd_eq`,
  `TauCeti.IndexedSteinbergGroup.orderedProd_injective`: every element of `T_ι(R)` is an ordered
  product, of a unique family.
* `TauCeti.IndexedSteinbergGroup.toGL_orderedProd`: the matrix of an ordered product.
* `TauCeti.IndexedSteinbergGroup.map_orderedProd`: ring homomorphisms map ordered coordinates to
  their images.
* `TauCeti.IndexedSteinbergGroup.toGL_orderedProd_apply_of_covBy`: for a covering pair `i ⋖ j`,
  the coordinate `a_{ij}` is the `(i, j)` entry of the matrix.
* `TauCeti.IndexedSteinbergGroup.eq_and_eq_of_x_mul_eq_x_mul`: for a covering pair `i ⋖ j`, the
  factors of `t = x_{ij}(a) t′` with `t′ ∈ T′_{ij}` are unique.

## References

* J. Milnor, *Introduction to algebraic K-theory*, Annals of Mathematics Studies 72, Princeton
  University Press (1971), Lemma 9.14, pp. 78–79.
-/

public section

namespace TauCeti.IndexedSteinbergGroup

variable {ι R S : Type*} [LinearOrder ι] [Ring R] [Ring S]

/-! ### Rows of a family indexed by the pairs `i < j` -/

/-- The row `i` of a family indexed by the pairs `i < j`, as a vector on the indices `j ≠ i` that
vanishes at the indices `j < i`. -/
private def rowVec (a : {p : ι × ι // p.1 < p.2} → R) (i : ι) : {j : ι // j ≠ i} → R :=
  fun j ↦ if h : i < j then a ⟨(i, j), h⟩ else 0

/-- A family of row vectors in which the row `i` vanishes at the indices `j < i`. -/
private def RowSupported (F : (i : ι) → {j : ι // j ≠ i} → R) : Prop :=
  ∀ i (j : {j : ι // j ≠ i}), ¬i < j → F i j = 0

private theorem rowSupported_rowVec (a : {p : ι × ι // p.1 < p.2} → R) :
    RowSupported (rowVec a) :=
  fun i j h ↦ by simp [rowVec, h]

private theorem rowVec_neg (a : {p : ι × ι // p.1 < p.2} → R) (i : ι) :
    rowVec (-a) i = -rowVec a i := by
  funext j
  by_cases h : i < j <;> simp [rowVec, h]

private theorem rowVec_comp (f : R →+* S) (a : {p : ι × ι // p.1 < p.2} → R) (i : ι) :
    rowVec (f ∘ a) i = fun j ↦ f (rowVec a i j) := by
  funext j
  by_cases h : i < j <;> simp [rowVec, h]

/-- A generator `x_{ij}(a_{ij})` of the row `i`, read off the row vector of `a`, lies in a subgroup
containing the generators `x_{ij}(a_{ij})`, `i < j`; at the indices `j < i` it is `1`. -/
private theorem x_rowVec_mem {H : Subgroup (IndexedSteinbergGroup ι R)}
    (a : {p : ι × ι // p.1 < p.2} → R) (i : ι) (j : {j : ι // j ≠ i})
    (h : ∀ hij : i < j, x hij.ne (a ⟨(i, j), hij⟩) ∈ H) : x j.property.symm (rowVec a i j) ∈ H := by
  by_cases hij : i < j
  · simpa [rowVec, hij] using h hij
  · simp [rowVec, hij, one_mem]

section Fintype

variable [Fintype ι]

/-! ### Ordered products -/

/-- A row element whose generators lie in a subgroup `H` lies in `H`. -/
private theorem rowHom_mem {H : Subgroup (IndexedSteinbergGroup ι R)} {i : ι}
    {v : {j : ι // j ≠ i} → R} (h : ∀ j : {j : ι // j ≠ i}, x j.property.symm (v j) ∈ H) :
    rowHom i (.ofAdd v) ∈ H := by
  rw [rowHom_ofAdd_eq_noncommProd]
  exact Subgroup.noncommProd_mem _ _ fun j _ ↦ h j

/-- The product of the row elements `rowHom i (F i)` over the indices `i` of a list `L`, in
order. -/
private noncomputable def rowsProd (L : List ι) (F : (i : ι) → {j : ι // j ≠ i} → R) :
    IndexedSteinbergGroup ι R :=
  (L.map fun i ↦ rowHom i (.ofAdd (F i))).prod

private theorem rowsProd_cons (i : ι) (L : List ι) (F : (i : ι) → {j : ι // j ≠ i} → R) :
    rowsProd (i :: L) F = rowHom i (.ofAdd (F i)) * rowsProd L F := by
  rw [rowsProd, rowsProd, List.map_cons, List.prod_cons]

/-- The **ordered product** `∏_{i < j} x_{ij}(a_{ij})` of a family indexed by the pairs `i < j`: the
product of the row elements `∏_{j > i} x_{ij}(a_{ij})` in increasing order of `i`. The factors of a
row commute, so this is the product of the `x_{ij}(a_{ij})` in lexicographic order of `(i, j)`. -/
noncomputable def orderedProd (a : {p : ι × ι // p.1 < p.2} → R) : IndexedSteinbergGroup ι R :=
  rowsProd Finset.univ.sort (rowVec a)

/-- The ordered product of `a` is the product, in increasing order of `i`, of the row elements
`rowHom i v`, where the row vector `v` carries the coordinates `a_{ij}` at the indices `j > i` and
vanishes at the indices `j < i`. Each row element is the product of its generators `x_{ij}(v j)`
(`TauCeti.IndexedSteinbergGroup.rowHom_ofAdd_eq_noncommProd`). -/
theorem orderedProd_def (a : {p : ι × ι // p.1 < p.2} → R) :
    orderedProd a = (Finset.univ.sort.map fun i ↦
      rowHom i (.ofAdd fun j ↦ if h : i < (j : ι) then a ⟨(i, j), h⟩ else 0)).prod := by
  unfold orderedProd rowsProd rowVec
  rfl

private theorem pairwise_sort_univ : (Finset.univ.sort : List ι).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _)

/-- The ordered product of the zero family is `1`. -/
@[simp]
theorem orderedProd_zero : orderedProd (0 : {p : ι × ι // p.1 < p.2} → R) = 1 := by
  rw [orderedProd, rowsProd]
  refine List.prod_eq_one fun g hg ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
  have h : rowVec (0 : {p : ι × ι // p.1 < p.2} → R) i = 0 := by
    funext j
    simp [rowVec]
  rw [h, ofAdd_zero, map_one]

/-- An ordered product lies in every subgroup containing its factors `x_{ij}(a_{ij})`. -/
theorem orderedProd_mem_of_x_mem {H : Subgroup (IndexedSteinbergGroup ι R)}
    {a : {p : ι × ι // p.1 < p.2} → R}
    (h : ∀ ⦃i j : ι⦄ (hij : i < j), x hij.ne (a ⟨(i, j), hij⟩) ∈ H) : orderedProd a ∈ H := by
  rw [orderedProd, rowsProd]
  refine list_prod_mem fun g hg ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
  exact rowHom_mem fun j ↦ x_rowVec_mem a i j fun hij ↦ h hij

/-- Ordered products lie in the upper unipotent subgroup. -/
@[simp]
theorem orderedProd_mem (a : {p : ι × ι // p.1 < p.2} → R) :
    orderedProd a ∈ upperUnipotentSubgroup ι R :=
  orderedProd_mem_of_x_mem fun _ _ hij ↦ x_mem_upperUnipotentSubgroup hij _

/-- A ring homomorphism maps the ordered product of `a` to the ordered product of the image of
`a`: it maps ordered coordinates to their images. -/
@[simp]
theorem map_orderedProd (f : R →+* S) (a : {p : ι × ι // p.1 < p.2} → R) :
    map f (orderedProd a) = orderedProd (f ∘ a) := by
  rw [orderedProd, orderedProd, rowsProd, rowsProd, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [Function.comp_apply, map_rowHom, rowVec_comp]

/-! ### The matrix of an ordered product -/

/-- The product of the matrices of the rows `i` and `r ≤ i` vanishes when the row `i` vanishes at
the indices `j < i`: its entries lie in the columns `j > i ≥ r`, while those of the row `r` lie in
the row `r`. -/
private theorem rowMatrix_mul_rowMatrix {i r : ι} (h : r ≤ i) {v : {j : ι // j ≠ i} → R}
    (hv : ∀ j : {j : ι // j ≠ i}, ¬i < j → v j = 0) (w : {j : ι // j ≠ r} → R) :
    (∑ j : {j : ι // j ≠ i}, Matrix.single i (j : ι) (v j)) *
      ∑ j : {j : ι // j ≠ r}, Matrix.single r (j : ι) (w j) = 0 := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
  by_cases hj : (j : ι) = r
  · rw [hv j (by rw [hj]; exact h.not_gt), Matrix.single_zero, zero_mul]
  · exact Matrix.single_mul_single_of_ne (h := hj) ..

/-- A product of rows over a strictly decreasing list, each row `i` vanishing at the indices
`j < i`, has matrix `1` plus the sum of the matrices of the rows: the products of the matrices of
two different rows in this order vanish. -/
private theorem coe_toGL_rowsProd {L : List ι} (hL : L.Pairwise (· > ·))
    {F : (i : ι) → {j : ι // j ≠ i} → R} (hF : RowSupported F) :
    (toGL (rowsProd L F) : Matrix ι ι R) =
      1 + (L.map fun i ↦ ∑ j : {j : ι // j ≠ i}, Matrix.single i (j : ι) (F i j)).sum := by
  induction L with
  | nil => simp [rowsProd]
  | cons i L ih =>
    rw [List.pairwise_cons] at hL
    have h : (∑ j : {j : ι // j ≠ i}, Matrix.single i (j : ι) (F i j)) *
        (L.map fun r ↦ ∑ j : {j : ι // j ≠ r}, Matrix.single r (j : ι) (F r j)).sum = 0 := by
      rw [← List.sum_map_mul_left, List.map_congr_left fun r hr ↦
        rowMatrix_mul_rowMatrix (hL.1 r hr).le (hF i) (F r)]
      simp
    rw [rowsProd_cons, map_mul, Units.val_mul, ih hL.2, coe_toGL_rowHom, List.map_cons,
      List.sum_cons]
    -- `(1 + A) * (1 + B) = 1 + B + (A + A * B)`, and `A * B = 0` by `h`.
    rw [one_add_mul, mul_one_add, h, add_zero]
    abel

/-- The entry `(r, c)` of a sum of row matrices is the entry `c` of the row `r`. -/
private theorem sum_rowMatrix_apply (v : (i : ι) → {j : ι // j ≠ i} → R) (r c : ι) :
    (∑ i, ∑ j : {j : ι // j ≠ i}, Matrix.single i (j : ι) (v i j)) r c =
      if h : c = r then 0 else v r ⟨c, h⟩ := by
  rw [Matrix.sum_apply, Finset.sum_eq_single r (fun i _ hi ↦ ?_) (by simp), Matrix.sum_apply]
  · split_ifs with h
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [h, j.property]
    · rw [Finset.sum_eq_single ⟨c, h⟩ (fun j _ hj ↦ ?_) (by simp)]
      · simp
      · have hjc : (j : ι) ≠ c := fun h' ↦ hj (Subtype.ext h')
        simp [hjc]
  · rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]

/-- The inverse of an ordered product is the product of the rows of `-a` in decreasing order. -/
private theorem orderedProd_inv (a : {p : ι × ι // p.1 < p.2} → R) :
    (orderedProd a)⁻¹ = rowsProd Finset.univ.sort.reverse (rowVec (-a)) := by
  rw [orderedProd, rowsProd, rowsProd, List.prod_inv_reverse, List.map_map, List.map_reverse]
  congr 2
  refine List.map_congr_left fun i _ ↦ ?_
  rw [Function.comp_apply, ← map_inv, ← ofAdd_neg, rowVec_neg]

/-- **The matrix of an ordered product.** `φ(∏_{i < j} x_{ij}(a_{ij}))` is the inverse of the
upper-unitriangular matrix with entries `-a_{ij}` above the diagonal. -/
theorem toGL_orderedProd (a : {p : ι × ι // p.1 < p.2} → R) :
    toGL (orderedProd a) =
      ((upperUnitriangularOfEntries (-a) : upperUnitriangularGroup ι R) : GL ι R)⁻¹ := by
  rw [← inv_inv (toGL (orderedProd a)), ← map_inv, orderedProd_inv]
  congr 1
  ext r c
  have hsum : ((Finset.univ.sort.reverse : List ι).map fun i ↦
      ∑ j : {j : ι // j ≠ i}, Matrix.single i (j : ι) (rowVec (-a) i j)).sum =
      ∑ i, ∑ j : {j : ι // j ≠ i}, Matrix.single i (j : ι) (rowVec (-a) i j) := by
    rw [List.map_reverse, List.sum_reverse, ← List.sum_toFinset _ (Finset.sort_nodup _ _),
      Finset.sort_toFinset]
  rw [coe_toGL_rowsProd (List.pairwise_reverse.2 pairwise_sort_univ) (rowSupported_rowVec _),
    hsum, Matrix.add_apply, sum_rowMatrix_apply, coe_upperUnitriangularOfEntries_apply,
    unitDiagonalMatrixOfEntries_apply]
  rcases lt_trichotomy r c with h | rfl | h
  · simp [rowVec, h, h.ne, h.ne', Matrix.one_apply_ne h.ne]
  · simp
  · simp [rowVec, h.not_gt, h.ne, h.ne', Matrix.one_apply_ne h.ne']

private theorem toGL_comp_orderedProd_injective :
    Function.Injective (toGL ∘ orderedProd (ι := ι) (R := R)) := by
  intro a b h
  rw [Function.comp_apply, Function.comp_apply, toGL_orderedProd, toGL_orderedProd, inv_inj] at h
  refine neg_injective (funext fun p ↦ ?_)
  simpa using congrFun (congrArg upperUnitriangularEntries (Subtype.ext h)) p

/-- **Uniqueness of ordered coordinates**: the ordered product determines the family. -/
theorem orderedProd_injective : Function.Injective (orderedProd (ι := ι) (R := R)) :=
  toGL_comp_orderedProd_injective.of_comp

/-- Every upper-unitriangular matrix `u` is the matrix of the ordered product of the family
`-(u⁻¹)_{ij}`. -/
private theorem toGL_orderedProd_neg_upperUnitriangularEntries_inv
    (u : upperUnitriangularGroup ι R) :
    toGL (orderedProd (-upperUnitriangularEntries u⁻¹)) = u := by
  rw [toGL_orderedProd, neg_neg, upperUnitriangularOfEntries_upperUnitriangularEntries,
    Subgroup.coe_inv, inv_inv]

/-! ### Ordered coordinates -/

/-- **Ordered coordinates** on the upper unipotent subgroup (Milnor, Lemma 9.14): every
`t ∈ T_ι(R)` is the ordered product `∏_{i < j} x_{ij}(a_{ij})` of a unique family `a`, namely
`a_{ij} = -(φ(t)⁻¹)_{ij}`. -/
noncomputable def upperUnipotentEquivFun :
    upperUnipotentSubgroup ι R ≃ ({p : ι × ι // p.1 < p.2} → R) where
  toFun t := -upperUnitriangularEntries (upperUnipotentEquiv ι R t)⁻¹
  invFun a := ⟨orderedProd a, orderedProd_mem a⟩
  left_inv t := (upperUnipotentEquiv ι R).injective (Subtype.ext (by
    rw [coe_upperUnipotentEquiv_apply, toGL_orderedProd_neg_upperUnitriangularEntries_inv]))
  right_inv a := by
    have h : (upperUnipotentEquiv ι R ⟨orderedProd a, orderedProd_mem a⟩)⁻¹ =
        upperUnitriangularOfEntries (-a) :=
      Subtype.ext (by simp [toGL_orderedProd])
    funext p
    simp [h]

/-- The ordered coordinates of `t` are the negated entries above the diagonal of `φ(t)⁻¹`. -/
theorem upperUnipotentEquivFun_apply (t : upperUnipotentSubgroup ι R) :
    upperUnipotentEquivFun t = -upperUnitriangularEntries (upperUnipotentEquiv ι R t)⁻¹ := by
  rw [upperUnipotentEquivFun, Equiv.coe_fn_mk]

/-- The element with ordered coordinates `a` is the ordered product of `a`. -/
@[simp]
theorem coe_upperUnipotentEquivFun_symm_apply (a : {p : ι × ι // p.1 < p.2} → R) :
    ((upperUnipotentEquivFun.symm a : upperUnipotentSubgroup ι R) : IndexedSteinbergGroup ι R) =
      orderedProd a := by
  rw [upperUnipotentEquivFun, Equiv.coe_fn_symm_mk]

/-- The ordered coordinates of an ordered product are its family. -/
@[simp]
theorem upperUnipotentEquivFun_orderedProd (a : {p : ι × ι // p.1 < p.2} → R) :
    upperUnipotentEquivFun ⟨orderedProd a, orderedProd_mem a⟩ = a := by
  have h : (⟨orderedProd a, orderedProd_mem a⟩ : upperUnipotentSubgroup ι R) =
      upperUnipotentEquivFun.symm a :=
    Subtype.ext (coe_upperUnipotentEquivFun_symm_apply a).symm
  rw [h, Equiv.apply_symm_apply]

/-- An element of the upper unipotent subgroup is the ordered product of its ordered
coordinates. -/
@[simp]
theorem orderedProd_upperUnipotentEquivFun (t : upperUnipotentSubgroup ι R) :
    orderedProd (upperUnipotentEquivFun t) = t := by
  rw [← coe_upperUnipotentEquivFun_symm_apply, Equiv.symm_apply_apply]

/-- **Every element of the upper unipotent subgroup is an ordered product**
`∏_{i < j} x_{ij}(a_{ij})`, of a unique family
(`TauCeti.IndexedSteinbergGroup.orderedProd_injective`). -/
theorem exists_orderedProd_eq {t : IndexedSteinbergGroup ι R}
    (ht : t ∈ upperUnipotentSubgroup ι R) : ∃ a, orderedProd a = t :=
  ⟨upperUnipotentEquivFun ⟨t, ht⟩, orderedProd_upperUnipotentEquivFun ⟨t, ht⟩⟩

/-- The ordered coordinates of a generator `x_{ij}(r)`, `i < j`, are `r` at `(i, j)` and `0` at
every other pair. -/
@[simp]
theorem upperUnipotentEquivFun_x {i j : ι} (hij : i < j) (r : R) :
    upperUnipotentEquivFun ⟨x hij.ne r, x_mem_upperUnipotentSubgroup hij r⟩ =
      Pi.single ⟨(i, j), hij⟩ r := by
  ext ⟨⟨k, l⟩, hkl⟩
  rw [upperUnipotentEquivFun_apply, upperUnipotentEquiv_x hij,
    UpperUnitriangularGroup.transvection_inv, Pi.neg_apply, upperUnitriangularEntries_apply]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    rw [UpperUnitriangularGroup.coe_transvection_apply_same, neg_neg, Pi.single_eq_same]
  · have hne : (⟨(k, l), hkl⟩ : {p : ι × ι // p.1 < p.2}) ≠ ⟨(i, j), hij⟩ := by
      rintro ⟨⟩
      exact h ⟨rfl, rfl⟩
    rw [UpperUnitriangularGroup.coe_transvection_apply_of_ne hij _ h, Matrix.one_apply_ne hkl.ne,
      neg_zero, Pi.single_eq_of_ne hne]

/-- The ordered product of the family that is `r` at `(i, j)` and `0` at every other pair is the
generator `x_{ij}(r)`. -/
@[simp]
theorem orderedProd_single {i j : ι} (hij : i < j) (r : R) :
    orderedProd (Pi.single ⟨(i, j), hij⟩ r) = x hij.ne r := by
  rw [← upperUnipotentEquivFun_x hij r, orderedProd_upperUnipotentEquivFun]

/-! ### Covering pairs -/

/-- For a covering pair `i ⋖ j`, the `(i, j)` entry of the matrix of the ordered product of `a` is
the coordinate `a_{ij}`: it is the negative of the `(i, j)` entry of the inverse matrix, which is
`-a_{ij}`. -/
theorem toGL_orderedProd_apply_of_covBy {i j : ι} (hij : i ⋖ j)
    (a : {p : ι × ι // p.1 < p.2} → R) :
    (toGL (orderedProd a) : Matrix ι ι R) i j = a ⟨(i, j), hij.lt⟩ := by
  rw [toGL_orderedProd, UpperUnitriangularGroup.inv_apply_of_covBy_of_mem
    (upperUnitriangularOfEntries (-a)).property hij, coe_upperUnitriangularOfEntries_apply,
    unitDiagonalMatrixOfEntries_apply_of_mem _ _ hij.lt.ne hij.lt, Pi.neg_apply, neg_neg]

end Fintype

section Finite

variable [Finite ι]

/-- For a covering pair `i ⋖ j`, the factorization `t = x_{ij}(a) t′` with `t′ ∈ T′_{ij}`
(`TauCeti.IndexedSteinbergGroup.exists_x_mul_eq_of_mem_upperUnipotentSubgroup`) has unique
factors: `a` is the `(i, j)` entry of the matrix
(`TauCeti.IndexedSteinbergGroup.toGL_x_mul_apply_of_covBy`), and then `t′` is determined. -/
theorem eq_and_eq_of_x_mul_eq_x_mul {i j : ι} (hij : i ⋖ j) {a b : R}
    {t s : IndexedSteinbergGroup ι R} (ht : t ∈ upperUnipotentSubgroupExcept R i j)
    (hs : s ∈ upperUnipotentSubgroupExcept R i j) (h : x hij.lt.ne a * t = x hij.lt.ne b * s) :
    a = b ∧ t = s := by
  cases nonempty_fintype ι
  obtain rfl : a = b := by
    rw [← toGL_x_mul_apply_of_covBy hij a ht, h, toGL_x_mul_apply_of_covBy hij b hs]
  exact ⟨rfl, mul_left_cancel h⟩

end Finite

end TauCeti.IndexedSteinbergGroup
