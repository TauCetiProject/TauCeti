/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.ClassGraph
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Zigzags in a first-quadrant bicomplex of modules

Let `K` be a first-quadrant bicomplex of modules with commuting differentials, that is an object of
`HomologicalComplex₂ (ModuleCat R) (ComplexShape.up ℕ) (ComplexShape.up ℕ)`. An element of degree
`m` of the total complex of `K` is a family of elements of the modules `(K.X i).X q` with
`i + q = m`, and its differential is `d z = dₕ z + (-1)ⁱ dᵥ z`. This file works with families
`z : ∀ i q, (K.X i).X q` over all bidegrees at once: the entry of the total differential at `(i, q)`
depends only on the entries on the preceding diagonal, so a statement in total degree `m` concerns
the diagonal `i + q = m` only. A *zigzag* is a cocycle of the total complex whose entries above a
given row `t` vanish. When `t ≤ m`, its ends lie in rows `0` and `t`.

Suppose that the horizontal cohomology modules of the rows of positive index form exact complexes in
the vertical direction, and that for every `q` the complex `i ↦ H^q(K.X i)` of vertical cohomology
modules is exact outside the same column `n`. For `n + t = m`, every degree-`m` cohomology
class of the bottom row has a representative at the bottom of a zigzag. Every degree-`n` cocycle of
`i ↦ Hᵗ(K.X i)` occurs at the top of a zigzag. One end is a coboundary exactly when the other is.
Thus zigzags relate the cohomology of the bottom row in degree `m` to that of `i ↦ Hᵗ(K.X i)` in
degree `n`. The four results use exactness on individual diagonals. For a short exact sequence of
bicomplexes we also prove a lifting result when the top entry lifts to a vertical cocycle.

Neither the rows nor the columns of `K` are assumed to be exact. The horizontal cohomology of the
vertical cohomology may be concentrated in any column. So these results do not follow from
`HomologicalComplex₂.quasiIso_total_map_of_rows_up`, which needs a map which is a quasi-isomorphism
on every row, and `HomologicalComplex₂.quasiIso_totalCoaugmentation`, which needs exact rows.

## Main definitions

* `HomologicalComplex₂.totalD`: the total differential on families of elements.
* `HomologicalComplex₂.zigzag`: the submodule of the zigzags.

## Main results

* `HomologicalComplex₂.exists_mem_zigzag_of_bottom`, `HomologicalComplex₂.exists_mem_zigzag_of_top`:
  existence with the bottom end prescribed modulo horizontal coboundaries or the top end given.
* `HomologicalComplex₂.exists_eq_totalD_of_mem_zigzag`,
  `HomologicalComplex₂.exists_eq_fromLeft_of_mem_zigzag`: a zigzag with one end a coboundary has the
  other end a coboundary.
* `HomologicalComplex₂.exists_lift_of_mem_zigzag`: a zigzag of the quotient in a short exact
  sequence of bicomplexes lifts to a family whose total differential is a zigzag of the subobject
  provided the top entry lifts to a vertical cocycle.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Springer, 1982, Sections 8,
  9 and 14 (zigzags in a double complex).
* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178 (a bicomplex
  whose vertical cohomology has horizontal cohomology in one column for a Serre spectral sequence).
-/

public section

open CategoryTheory

namespace HomologicalComplex₂

universe v

variable {R : Type*} [Ring R]
  (K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ))

/-! ### The total differential on families of elements -/

/-- The horizontal differential of a first-quadrant bicomplex of modules, as a linear map. -/
def dh (i q : ℕ) : (K.X i).X q →ₗ[R] (K.X (i + 1)).X q := ((K.d i (i + 1)).f q).hom

/-- The vertical differential of a first-quadrant bicomplex of modules, with the sign `(-1)ⁱ` with
which it enters in the differential of the total complex, as a linear map. -/
def dv (i q : ℕ) : (K.X i).X q →ₗ[R] (K.X i).X (q + 1) :=
  (-1 : ℤ) ^ i • ((K.X i).d q (q + 1)).hom

/-- The horizontal differential on an element. -/
lemma dh_apply {i q : ℕ} (x : (K.X i).X q) : K.dh i q x = (K.d i (i + 1)).f q x := (rfl)

/-- The signed vertical differential on an element. -/
lemma dv_apply {i q : ℕ} (x : (K.X i).X q) :
    K.dv i q x = (-1 : ℤ) ^ i • (K.X i).d q (q + 1) x := (rfl)

/-- On one summand the differential of the total complex is the sum of the
horizontal and signed vertical differentials, followed by the summand inclusions. -/
lemma total_d_ιTotal_apply [K.HasTotal (ComplexShape.up ℕ)] (i q : ℕ) (x : (K.X i).X q) :
    (K.total (ComplexShape.up ℕ)).d (i + q) (i + q + 1)
      (K.ιTotal (ComplexShape.up ℕ) i q (i + q) rfl x) =
    K.ιTotal (ComplexShape.up ℕ) (i + 1) q (i + q + 1) (by simp; lia) (K.dh i q x) +
    K.ιTotal (ComplexShape.up ℕ) i (q + 1) (i + q + 1) (by simp; lia) (K.dv i q x) := by
  rw [← ConcreteCategory.comp_apply, total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    d₁_eq K _ (ComplexShape.up_mk i (i + 1) rfl) q (i + q + 1) (by simp; lia),
    d₂_eq K _ i (ComplexShape.up_mk q (q + 1) rfl) (i + q + 1) (by simp; lia)]
  simp [dh_apply, dv_apply]
  -- The second sign acts through its integer value on the underlying module.
  rfl

/-- The horizontal differential squares to zero. -/
@[simp] lemma dh_dh (i q : ℕ) (x : (K.X i).X q) : K.dh (i + 1) q (K.dh i q x) = 0 := by
  rw [dh_apply, dh_apply]
  -- At q the composite acts by successive application and the zero chain map acts by zero.
  exact ConcreteCategory.congr_hom (K.d_f_comp_d_f i (i + 1) (i + 2) q) x

/-- The signed vertical differential squares to zero. -/
@[simp] lemma dv_dv (i q : ℕ) (x : (K.X i).X q) : K.dv i (q + 1) (K.dv i q x) = 0 := by
  rw [dv_apply, dv_apply, map_zsmul, HomologicalComplex.d_comp_d_apply, smul_zero, smul_zero]

/-- The horizontal and the signed vertical differentials anticommute. -/
lemma dh_dv (i q : ℕ) (x : (K.X i).X q) :
    K.dh i (q + 1) (K.dv i q x) = -K.dv (i + 1) q (K.dh i q x) := by
  rw [dv_apply, dv_apply, map_zsmul, dh_apply, dh_apply, HomologicalComplex.Hom.comm_apply,
    pow_succ, mul_neg_one, neg_smul, neg_neg]

/-- The part of the total differential arriving at `(i, q)` horizontally. -/
def fromLeft : (∀ i q, (K.X i).X q) →ₗ[R] ∀ i q, (K.X i).X q where
  toFun z
    | 0, _ => 0
    | i + 1, q => K.dh i q (z i q)
  map_add' z w := by funext i q; cases i <;> simp
  map_smul' r z := by funext i q; cases i <;> simp

/-- No horizontal differential arrives at the first column. -/
@[simp] lemma fromLeft_zero (z : ∀ i q, (K.X i).X q) (q : ℕ) : K.fromLeft z 0 q = 0 := (rfl)

/-- The horizontal differential arriving at a column of positive index. -/
@[simp] lemma fromLeft_succ (z : ∀ i q, (K.X i).X q) (i q : ℕ) :
    K.fromLeft z (i + 1) q = K.dh i q (z i q) := (rfl)

/-- The part of the total differential arriving at `(i, q)` vertically. -/
def fromBelow : (∀ i q, (K.X i).X q) →ₗ[R] ∀ i q, (K.X i).X q where
  toFun z
    | _, 0 => 0
    | i, q + 1 => K.dv i q (z i q)
  map_add' z w := by funext i q; cases q <;> simp
  map_smul' r z := by funext i q; cases q <;> simp

/-- No vertical differential arrives at the bottom row. -/
@[simp] lemma fromBelow_zero (z : ∀ i q, (K.X i).X q) (i : ℕ) : K.fromBelow z i 0 = 0 := (rfl)

/-- The vertical differential arriving at a row of positive index. -/
@[simp] lemma fromBelow_succ (z : ∀ i q, (K.X i).X q) (i q : ℕ) :
    K.fromBelow z i (q + 1) = K.dv i q (z i q) := (rfl)

/-- The total differential of a family `z` of elements of a first-quadrant bicomplex of modules,
one in each bidegree. Its entry at `(i, q)` is the sum of the horizontal differential and of the
signed vertical differential arriving there, from the entries of `z` on the preceding diagonal: the
formula for the differential of the total complex. -/
def totalD : (∀ i q, (K.X i).X q) →ₗ[R] ∀ i q, (K.X i).X q :=
  K.fromLeft + K.fromBelow

/-- The two parts of the total differential. -/
lemma totalD_apply (z : ∀ i q, (K.X i).X q) (i q : ℕ) :
    K.totalD z i q = K.fromLeft z i q + K.fromBelow z i q := (rfl)

/-- The total differential vanishes at the corner. -/
@[simp] lemma totalD_zero_zero (z : ∀ i q, (K.X i).X q) : K.totalD z 0 0 = 0 := by
  simp [totalD_apply]

/-- The total differential on the bottom row. -/
@[simp] lemma totalD_succ_zero (z : ∀ i q, (K.X i).X q) (i : ℕ) :
    K.totalD z (i + 1) 0 = K.dh i 0 (z i 0) := by
  simp [totalD_apply]

/-- The total differential on the first column. -/
@[simp] lemma totalD_zero_succ (z : ∀ i q, (K.X i).X q) (q : ℕ) :
    K.totalD z 0 (q + 1) = K.dv 0 q (z 0 q) := by
  simp [totalD_apply]

/-- The total differential away from the edges. -/
@[simp] lemma totalD_succ_succ (z : ∀ i q, (K.X i).X q) (i q : ℕ) :
    K.totalD z (i + 1) (q + 1) = K.dh i (q + 1) (z i (q + 1)) + K.dv (i + 1) q (z (i + 1) q) :=
  (rfl)

/-- The total differential squares to zero. -/
@[simp] lemma totalD_totalD (z : ∀ i q, (K.X i).X q) : K.totalD (K.totalD z) = 0 := by
  funext i q
  rcases i with _ | _ | i <;> rcases q with _ | _ | q <;> simp [dh_dv]

variable {K} in
/-- The total differential at `(i, q)` depends only on the entries of the preceding diagonal. -/
lemma totalD_congr {z z' : ∀ i q, (K.X i).X q} {i q : ℕ}
    (h : ∀ i' q', i' + q' + 1 = i + q → z i' q' = z' i' q') : K.totalD z i q = K.totalD z' i q := by
  rcases i with _ | i <;> rcases q with _ | q
  · simp
  · simp [h 0 q (by lia)]
  · simp [h i 0 (by lia)]
  · simp [h i (q + 1) (by lia), h (i + 1) q (by lia)]

variable {K} in
/-- The total differential of a family vanishes above the row `t` when the family vanishes there and
its entries in the row `t` are vertical cocycles. -/
lemma totalD_eq_zero_of_lt {z : ∀ i q, (K.X i).X q} {i q t : ℕ} (hz : ∀ i q, t < q → z i q = 0)
    (ht : q = t + 1 → K.dv i t (z i t) = 0) (hq : t < q) : K.totalD z i q = 0 := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by lia⟩
  have h : K.dv i q (z i q) = 0 := by
    obtain rfl | hq := (Nat.lt_succ_iff.1 hq).eq_or_lt
    · exact ht rfl
    · rw [hz i q hq, map_zero]
  cases i <;> simp [h, hz _ (q + 1) hq]

variable {K} in
private lemma dv_eq_zero_of_totalD {z : ∀ i q, (K.X i).X q} {i q : ℕ}
    (h : K.totalD z i (q + 1) = 0) (h₀ : ∀ j, j + 1 = i → z j (q + 1) = 0) :
    K.dv i q (z i q) = 0 := by
  rcases i with _ | i
  · simpa using h
  · simpa [h₀ i rfl] using h

variable {K} in
private lemma dh_eq_fromBelow_of_totalD {z : ∀ i q, (K.X i).X q} {i q : ℕ}
    (h : K.totalD z (i + 1) q = 0) :
    K.dh i q (z i q) = K.fromBelow (-z) (i + 1) q := by
  rcases q with _ | q
  · simpa using h
  · simpa [eq_neg_iff_add_eq_zero] using h

/-- The family with the single entry `a`, at `(i, q)`. -/
def singleFamily (i q : ℕ) (a : (K.X i).X q) : ∀ i q, (K.X i).X q := Pi.single i (Pi.single q a)

/-- The entry of `HomologicalComplex₂.singleFamily` at its place. -/
@[simp] lemma singleFamily_eq_same (i q : ℕ) (a : (K.X i).X q) : K.singleFamily i q a i q = a := by
  simp [singleFamily]

/-- The other entries of `HomologicalComplex₂.singleFamily` vanish. -/
lemma singleFamily_eq_of_ne {i q : ℕ} (a : (K.X i).X q) {i' q' : ℕ} (h : i' ≠ i ∨ q' ≠ q) :
    K.singleFamily i q a i' q' = 0 := by
  by_cases hi : i' = i
  · subst hi
    simp [singleFamily, h.resolve_left (not_not_intro rfl)]
  · simp [singleFamily, hi]

/-- The horizontal differential of the bicomplex with its two directions exchanged is the vertical
differential of `K`, without the sign. -/
lemma flip_dh (i q : ℕ) (x : (K.X i).X q) : K.flip.dh q i x = (-1 : ℤ) ^ i • K.dv i q x := by
  rw [dv_apply, TauCeti.neg_one_pow_smul_neg_one_pow_smul]
  -- The differentials of `K.flip` are those of `K`, by definition.
  rfl

/-- The signed vertical differential of the bicomplex with its two directions exchanged is the
horizontal differential of `K`, with the sign of the new direction. -/
lemma flip_dv (i q : ℕ) (x : (K.X i).X q) : K.flip.dv q i x = (-1 : ℤ) ^ q • K.dh i q x :=
  -- The column differential after flipping is the original horizontal differential.
  (rfl)

variable {K} in
/-- The total differential of a single element which is a cocycle in both directions vanishes. -/
private lemma totalD_singleFamily_eq_zero {n t : ℕ} {a : (K.X n).X t} (ha : K.dh n t a = 0)
    (ha' : K.dv n t a = 0) (i q : ℕ) : K.totalD (K.singleFamily n t a) i q = 0 := by
  have h (i q : ℕ) : K.dh i q (K.singleFamily n t a i q) = 0 ∧
      K.dv i q (K.singleFamily n t a i q) = 0 := by
    by_cases hiq : i = n ∧ q = t
    · obtain ⟨rfl, rfl⟩ := hiq
      simp [ha, ha']
    · simp [K.singleFamily_eq_of_ne a (by lia : i ≠ n ∨ q ≠ t)]
  rcases i with _ | i <;> rcases q with _ | q <;> simp [h]

/-- Exchanging the two directions changes the total differential by the signs `(-1)^(i q)`. -/
private lemma flip_totalD (z : ∀ i q, (K.X i).X q) (i q : ℕ) :
    K.flip.totalD (fun q i ↦ (-1 : ℤ) ^ (i * q) • z i q) q i =
      (-1 : ℤ) ^ (i * q) • K.totalD z i q := by
  have h₁ (i q : ℕ) : (-1 : ℤ) ^ (i * q) * (-1) ^ i = (-1) ^ (i * (q + 1)) := by ring
  have h₂ (i q : ℕ) : (-1 : ℤ) ^ (i * q) * (-1) ^ q = (-1) ^ ((i + 1) * q) := by ring
  rcases i with _ | i <;> rcases q with _ | q
  · simp
  · rw [totalD_succ_zero, totalD_zero_succ, map_zsmul, flip_dh, smul_smul, h₁]
  · rw [totalD_succ_zero, totalD_zero_succ, map_zsmul, flip_dv, smul_smul, h₂]
  · rw [totalD_succ_succ, totalD_succ_succ, map_zsmul, map_zsmul, flip_dh, flip_dv, smul_smul,
      smul_smul, h₁, h₂, smul_add]
    exact add_comm _ _

/-- On a family which vanishes on the bottom row, the total differential of the rows of positive
index is that of the bicomplex. -/
private lemma rowsSuccUp_totalD (z : ∀ i q, (K.X i).X q) (i q : ℕ) (h : q = 0 → z i 0 = 0) :
    K.rowsSuccUp.totalD (fun i q ↦ z i (q + 1)) i q = K.totalD z i (q + 1) := by
  -- The differentials of `K.rowsSuccUp` are those of `K`, by definition.
  rcases i with _ | i <;> rcases q with _ | q
  · simp [h rfl]
  · rfl
  · rw [totalD_succ_succ, h rfl, map_zero, add_zero, totalD_succ_zero]
    rfl
  · rfl

/-! ### Exactness of the complexes of cohomology modules -/

variable {K}

/-- The vertical cocycles of class zero are the vertical coboundaries. -/
lemma mem_moduleCatClassGraph_zero_iff_fromBelow {i q : ℕ} {c : (K.X i).X q} :
    (c, 0) ∈ (K.X i).moduleCatClassGraph q ↔ ∃ x, c = K.fromBelow x i q := by
  rcases q with _ | q
  · exact CochainComplex.mem_moduleCatClassGraph_zero_zero_iff.trans
      ⟨fun h ↦ ⟨0, by simpa using h⟩, fun ⟨_, h⟩ ↦ by simpa using h⟩
  · refine CochainComplex.mem_moduleCatClassGraph_succ_zero_iff.trans
      ⟨fun ⟨y, hy⟩ ↦ ⟨K.singleFamily i q ((-1 : ℤ) ^ i • y), ?_⟩,
        fun ⟨x, hx⟩ ↦ ⟨(-1 : ℤ) ^ i • x i q, by rw [map_zsmul, hx, fromBelow_succ, dv_apply]⟩⟩
    rw [fromBelow_succ, singleFamily_eq_same, map_zsmul, dv_apply,
      TauCeti.neg_one_pow_smul_neg_one_pow_smul, hy]

/-- The row differential is the horizontal differential of the original bicomplex. -/
lemma flip_X_d_apply (i q : ℕ) (x : (K.X i).X q) :
    (K.flip.X q).d i (i + 1) x = K.dh i q x := (rfl)

/-- The horizontal cocycles of class zero are the horizontal coboundaries. -/
lemma mem_moduleCatClassGraph_zero_iff_fromLeft {i q : ℕ} {c : (K.X i).X q} :
    (c, 0) ∈ (K.flip.X q).moduleCatClassGraph i ↔ ∃ x, c = K.fromLeft x i q := by
  rcases i with _ | i
  · exact CochainComplex.mem_moduleCatClassGraph_zero_zero_iff.trans
      ⟨fun h ↦ ⟨0, by simpa using h⟩, fun ⟨_, h⟩ ↦ by simpa using h⟩
  · refine CochainComplex.mem_moduleCatClassGraph_succ_zero_iff.trans
      ⟨fun ⟨y, hy⟩ ↦ ⟨K.singleFamily i q y, ?_⟩,
        fun ⟨x, hx⟩ ↦ ⟨x i q, by rw [flip_X_d_apply, hx, fromLeft_succ]⟩⟩
    rw [fromLeft_succ, singleFamily_eq_same]
    rw [flip_X_d_apply] at hy
    exact hy.symm

/-- The sign does not change the vertical cocycles. -/
lemma dv_eq_zero_iff {i q : ℕ} {c : (K.X i).X q} :
    K.dv i q c = 0 ↔ (K.X i).d q (q + 1) c = 0 := by
  rw [dv_apply]
  rcases neg_one_pow_eq_or ℤ i with hi | hi <;> simp [hi]

section Vertical

variable {q i : ℕ}

private lemma exists_verticalClass_iff {c : (K.X i).X q} :
    (∃ b, (c, b) ∈ (K.X i).moduleCatClassGraph q) ↔ K.dv i q c = 0 :=
  ⟨fun ⟨_, h⟩ ↦ dv_eq_zero_iff.2
      (HomologicalComplex.d_eq_zero_of_mem_moduleCatClassGraph h _),
    fun h ↦ HomologicalComplex.exists_mem_moduleCatClassGraph_of_d_eq_zero (q + 1) (by simp)
      (dv_eq_zero_iff.1 h)⟩

private lemma dh_mem_verticalClass {c : (K.X i).X q} {b : (K.X i).homology q}
    (h : (c, b) ∈ (K.X i).moduleCatClassGraph q) :
    (K.dh i q c, (K.verticalHomology q).d i (i + 1) b) ∈ (K.X (i + 1)).moduleCatClassGraph q := by
  rw [verticalHomology_d, dh_apply]
  exact HomologicalComplex.map_mem_moduleCatClassGraph (K.d _ _) h

/-- The class of a vertical cocycle is a cocycle in vertical homology exactly when its
horizontal coboundary is a vertical coboundary. -/
lemma verticalHomology_d_eq_zero_iff
    {c : (K.X i).X q} {b : (K.verticalHomology q).X i}
    (h : (c, b) ∈ (K.X i).moduleCatClassGraph q) :
    (K.verticalHomology q).d i (i + 1) b = 0 ↔ ∃ e, K.dh i q c = K.fromBelow e (i + 1) q := by
  rw [← mem_moduleCatClassGraph_zero_iff_fromBelow]
  exact ⟨fun h₀ ↦ h₀ ▸ dh_mem_verticalClass h,
    HomologicalComplex.eq_of_mem_moduleCatClassGraph (dh_mem_verticalClass h)⟩

/-- The class of a vertical cocycle is a coboundary in vertical homology exactly when the
representative is a horizontal coboundary of a vertical cocycle plus a vertical coboundary. -/
lemma mem_verticalHomology_moduleCatClassGraph_zero_iff
    {c : (K.X i).X q} {b : (K.verticalHomology q).X i}
    (h : (c, b) ∈ (K.X i).moduleCatClassGraph q) :
    (b, 0) ∈ (K.verticalHomology q).moduleCatClassGraph i ↔
      ∃ y x, (∀ j, j + 1 = i → K.dv j q (y j q) = 0) ∧
      c = K.fromLeft y i q + K.fromBelow x i q := by
  rcases i with _ | i
  · rw [CochainComplex.mem_moduleCatClassGraph_zero_zero_iff]
    refine ⟨?_, fun ⟨y, x, _, hc⟩ ↦ HomologicalComplex.eq_of_mem_moduleCatClassGraph h
      (mem_moduleCatClassGraph_zero_iff_fromBelow.2 ⟨x, by simpa using hc⟩)⟩
    rintro rfl
    obtain ⟨x, hx⟩ := mem_moduleCatClassGraph_zero_iff_fromBelow.1 h
    exact ⟨0, x, by simp, by simpa using hx⟩
  · rw [CochainComplex.mem_moduleCatClassGraph_succ_zero_iff]
    constructor
    · rintro ⟨b', rfl⟩
      obtain ⟨y, hy⟩ := HomologicalComplex.exists_mem_moduleCatClassGraph b'
      have hcy := sub_mem h (dh_mem_verticalClass hy)
      rw [Prod.mk_sub_mk, sub_self] at hcy
      obtain ⟨x, hx⟩ := mem_moduleCatClassGraph_zero_iff_fromBelow.1 hcy
      refine ⟨K.singleFamily i q y, x, fun j hj ↦ ?_, by simp [← hx]⟩
      obtain rfl : j = i := by lia
      rw [singleFamily_eq_same]
      exact exists_verticalClass_iff.1 ⟨_, hy⟩
    · rintro ⟨y, x, hy, rfl⟩
      obtain ⟨b', hb'⟩ := exists_verticalClass_iff.2 (hy i rfl)
      have h' := add_mem (dh_mem_verticalClass hb')
        (mem_moduleCatClassGraph_zero_iff_fromBelow.2 ⟨x, rfl⟩)
      rw [Prod.mk_add_mk, add_zero] at h'
      exact ⟨b', HomologicalComplex.eq_of_mem_moduleCatClassGraph h' h⟩

/-- **Exactness of a complex of vertical cohomology modules, on elements.** The complex is exact
at `i` exactly when every vertical cocycle `c` of bidegree `(i, q)` whose horizontal coboundary is a
vertical coboundary is the sum of the horizontal coboundary of a vertical cocycle and of a vertical
coboundary. -/
theorem verticalHomology_exactAt_iff : (K.verticalHomology q).ExactAt i ↔
    ∀ c : (K.X i).X q, K.dv i q c = 0 → (∃ e, K.dh i q c = K.fromBelow e (i + 1) q) →
      ∃ y x, (∀ j, j + 1 = i → K.dv j q (y j q) = 0) ∧
        c = K.fromLeft y i q + K.fromBelow x i q := by
  rw [HomologicalComplex.exactAt_iff_forall_mem_moduleCatClassGraph (CochainComplex.next ℕ i)]
  refine ⟨fun hex c hc he ↦ ?_, fun hex b hb ↦ ?_⟩
  · obtain ⟨b, h⟩ := exists_verticalClass_iff.2 hc
    exact (mem_verticalHomology_moduleCatClassGraph_zero_iff h).1
      (hex b ((verticalHomology_d_eq_zero_iff h).2 he))
  · obtain ⟨c, h⟩ := HomologicalComplex.exists_mem_moduleCatClassGraph b
    exact (mem_verticalHomology_moduleCatClassGraph_zero_iff h).2
      (hex c (exists_verticalClass_iff.1 ⟨b, h⟩) ((verticalHomology_d_eq_zero_iff h).1 hb))

end Vertical

/-! ### Zigzags -/

/-- At a point of exactness, a vertical cocycle whose horizontal coboundary is a vertical
coboundary is the entry at `(i, q)` of the total differential of a family that vanishes,
along with its total differential, above row `q`. -/
private lemma exists_totalD_eq_of_exactAt {i q : ℕ} (h : (K.verticalHomology q).ExactAt i)
    {c : (K.X i).X q} (hc : K.dv i q c = 0) (he : ∃ e, K.dh i q c = K.fromBelow e (i + 1) q) :
    ∃ w, (∀ i' q', q < q' → w i' q' = 0) ∧ (∀ i' q', q < q' → K.totalD w i' q' = 0) ∧
      K.totalD w i q = c := by
  obtain ⟨y, x, hy, rfl⟩ := verticalHomology_exactAt_iff.1 h c hc he
  let w : ∀ i q, (K.X i).X q := fun i' q' ↦
    if q' = q then if i' + 1 = i then y i' q' else 0
    else if q' + 1 = q then x i' q' else 0
  have hw₀ (i' q' : ℕ) (hq : q < q') : w i' q' = 0 := by
    simp [w, hq.ne', (hq.trans (Nat.lt_succ_self q')).ne']
  refine ⟨w, hw₀, fun i' q' hq ↦ totalD_eq_zero_of_lt hw₀ (fun _ ↦ ?_) hq, ?_⟩
  · by_cases hi : i' + 1 = i <;> simp [w, hi, hy]
  · cases i <;> cases q <;> simp [w]

variable (K)

/-- **Descending a staircase.** Let the complexes of vertical cohomology modules be exact at the
points of the diagonal `i + q = m` with `lo ≤ q < hi`. If the entries of `z` on this diagonal vanish
for `hi ≤ q`, and the total differential of `z` vanishes on the next diagonal for `lo ≤ q`, then `z`
agrees with a total coboundary on the diagonal for `lo ≤ q`. -/
private theorem exists_eq_totalD {m lo hi : ℕ}
    (hex : ∀ i q, i + q = m → lo ≤ q → q < hi → (K.verticalHomology q).ExactAt i)
    (z : ∀ i q, (K.X i).X q)
    (hz : ∀ i q, i + q = m → hi ≤ q → z i q = 0)
    (hDz : ∀ i q, i + q = m + 1 → lo ≤ q → K.totalD z i q = 0) :
    ∃ x, (∀ i q, hi ≤ q → x i q = 0) ∧
      ∀ i q, i + q = m → lo ≤ q → z i q = K.totalD x i q := by
  -- Remove the entry in the highest row by a total coboundary, and continue with the next row.
  induction hi generalizing z with
  | zero => exact ⟨0, by simp, fun i q hiq _ ↦ by simp [hz i q hiq]⟩
  | succ h ih =>
    obtain hlo | hlo := lt_or_ge h lo
    · exact ⟨0, by simp, fun i q hiq hq ↦ by simp [hz i q hiq (by lia)]⟩
    by_cases hhm : h ≤ m
    · obtain ⟨i, rfl⟩ : ∃ i, i + h = m := ⟨m - h, by lia⟩
      -- The entry in the row `h` is a vertical cocycle, with horizontal coboundary a vertical one.
      have h₁ : K.dv i h (z i h) = 0 :=
        dv_eq_zero_of_totalD (hDz i (h + 1) (by lia) (by lia)) fun j hj ↦
          hz j (h + 1) (by lia) le_rfl
      have h₂ : K.dh i h (z i h) = K.fromBelow (-z) (i + 1) h :=
        dh_eq_fromBelow_of_totalD (hDz (i + 1) h (by lia) hlo)
      obtain ⟨w, hw₀, hw₁, hw⟩ := exists_totalD_eq_of_exactAt (hex i h rfl hlo (by lia)) h₁ ⟨_, h₂⟩
      have hz' : ∀ i' q', i' + q' = i + h → h ≤ q' → (z - K.totalD w) i' q' = 0 := by
        intro i' q' hiq hq
        obtain rfl | hq := hq.eq_or_lt
        · obtain rfl : i' = i := by lia
          simp [hw]
        · simp [hz i' q' hiq hq, hw₁ i' q' hq]
      obtain ⟨x, hx₀, hx⟩ := ih (fun i q h₁ h₂ h₃ ↦ hex i q h₁ h₂ (by lia))
        (z - K.totalD w) hz' (fun i' q' hiq hq ↦ by simp [hDz i' q' hiq hq])
      refine ⟨x + w, fun i q hq ↦ ?_, fun i q hiq hq ↦ ?_⟩
      · simp [hx₀ i q (by lia), hw₀ i q (by lia)]
      · simp [← hx i q hiq hq]
    · obtain ⟨x, hx₀, hx⟩ := ih (fun i q h₁ h₂ _ ↦ hex i q h₁ h₂ (by lia)) z
        (fun i q hiq hq ↦ hz i q hiq (by lia)) hDz
      exact ⟨x, fun i q hq ↦ hx₀ i q (by lia), hx⟩

/-- **The rows of positive index do not contribute.** If the horizontal cohomology modules of the
rows of positive index form exact complexes in the vertical direction, at the points of the diagonal
of degree `m` of `K`, then a cocycle of the total complex, of degree `m`, whose entry in the bottom
row vanishes is the coboundary of a family which vanishes on the bottom row. -/
private lemma exists_eq_totalD_of_rowsSuccUp {m : ℕ}
    (hex : ∀ i q, i + q + 1 = m → (K.rowsSuccUp.flip.verticalHomology i).ExactAt q)
    (z : ∀ i q, (K.X i).X q) (hz₀ : z m 0 = 0)
    (hDz : ∀ i q, i + q = m + 1 → K.totalD z i q = 0) :
    ∃ x, (∀ i, x i 0 = 0) ∧ ∀ i q, i + q = m → z i q = K.totalD x i q := by
  rcases m with _ | m
  · refine ⟨0, by simp, fun i q hiq ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ q = 0 := by lia
    simp [hz₀]
  -- Descend the staircase in the bicomplex of the rows of positive index with its two directions
  -- exchanged; the exchange introduces the signs `(-1)^(i q)`.
  obtain ⟨x, -, hx⟩ := K.rowsSuccUp.flip.exists_eq_totalD (m := m) (lo := 0) (hi := m + 1)
    (fun q i hiq _ _ ↦ hex i q (by lia)) (fun q i ↦ (-1 : ℤ) ^ (i * q) • z i (q + 1))
    (fun q i _ _ ↦ by lia) (fun q i hiq _ ↦ by
      rw [flip_totalD K.rowsSuccUp (fun i q ↦ z i (q + 1)), rowsSuccUp_totalD _ _ _ _ fun hq ↦ by
        obtain rfl : i = m + 1 := by lia
        exact hz₀, hDz i (q + 1) (by lia), smul_zero])
  let x' : ∀ i q, (K.X i).X q := fun i q ↦ match q with
    | 0 => 0
    | q + 1 => (-1 : ℤ) ^ (i * q) • x q i
  refine ⟨x', fun _ ↦ rfl, fun i q hiq ↦ ?_⟩
  rcases q with _ | q
  · obtain rfl : i = m + 1 := by lia
    simp [hz₀, x']
  · have h := flip_totalD K.rowsSuccUp (fun i q ↦ x' i (q + 1)) i q
    have h₀ : (fun q i ↦ (-1 : ℤ) ^ (i * q) • x' i (q + 1)) = x := by
      funext q i
      rw [TauCeti.neg_one_pow_smul_neg_one_pow_smul]
    rw [h₀, ← hx q i (by lia) (by lia), rowsSuccUp_totalD _ _ _ _ fun _ ↦ rfl] at h
    simpa [TauCeti.neg_one_pow_smul_neg_one_pow_smul] using congrArg (((-1 : ℤ) ^ (i * q)) • ·) h

/-- A zigzag is supported in total degree m through row t and is a total cocycle. -/
def zigzag (m t : ℕ) : Submodule R (∀ i q, (K.X i).X q) where
  carrier := {z | (∀ i q, (i + q = m → t < q) → z i q = 0) ∧
    ∀ i q, i + q = m + 1 → K.totalD z i q = 0}
  zero_mem' := by simp
  add_mem' := fun ⟨h, h'⟩ ⟨k, k'⟩ ↦ ⟨fun i q hq ↦ by simp [h i q hq, k i q hq],
    fun i q hm ↦ by simp [h' i q hm, k' i q hm]⟩
  smul_mem' _ _ := fun ⟨h, h'⟩ ↦ ⟨fun i q hq ↦ by simp [h i q hq],
    fun i q hm ↦ by simp [h' i q hm]⟩

variable {K}

/-- Membership requires both the support condition and the cocycle equation. -/
lemma mem_zigzag_iff {m t : ℕ} {z : ∀ i q, (K.X i).X q} : z ∈ K.zigzag m t ↔
    (∀ i q, (i + q = m → t < q) → z i q = 0) ∧ ∀ i q, i + q = m + 1 → K.totalD z i q = 0 :=
  Iff.rfl

/-- A zigzag is determined by the entries on its diagonal up to its last row. -/
lemma zigzag_ext {m t : ℕ} {z w : ∀ i q, (K.X i).X q} (hz : z ∈ K.zigzag m t)
    (hw : w ∈ K.zigzag m t) (h : ∀ i q, i + q = m → q ≤ t → z i q = w i q) : z = w := by
  funext i q
  by_cases hq : i + q = m → t < q
  · rw [hz.1 i q hq, hw.1 i q hq]
  · exact h i q (by lia) (by lia)

private def onDiagonal (m : ℕ) (z : ∀ i q, (K.X i).X q) (i q : ℕ) : (K.X i).X q :=
  if i + q = m then z i q else 0

private lemma onDiagonal_mem {m t : ℕ} {z : ∀ i q, (K.X i).X q}
    (h : ∀ i q, i + q = m → t < q → z i q = 0)
    (hd : ∀ i q, i + q = m + 1 → K.totalD z i q = 0) :
    onDiagonal (K := K) m z ∈ K.zigzag m t := by
  constructor
  · intro i q hiq
    unfold onDiagonal
    split_ifs with hm
    · exact h i q hm (hiq hm)
    · rfl
  · intro i q hiq
    exact (totalD_congr (z' := z) fun i' q' h' ↦ ite_eq_left (by lia)).trans (hd i q hiq)

/-- The bottom end of a zigzag is a horizontal cocycle. -/
lemma dh_eq_zero_of_mem_zigzag {m t : ℕ} {z : ∀ i q, (K.X i).X q} (hz : z ∈ K.zigzag m t) :
    K.dh m 0 (z m 0) = 0 := by
  simpa using hz.2 (m + 1) 0 rfl

/-- The top end of a zigzag is a vertical cocycle. -/
lemma dv_eq_zero_of_mem_zigzag {m n t : ℕ} (hm : n + t = m) {z : ∀ i q, (K.X i).X q}
    (hz : z ∈ K.zigzag m t) : K.dv n t (z n t) = 0 := by
  exact dv_eq_zero_of_totalD (hz.2 n (t + 1) (by lia)) fun j _ ↦ hz.1 j (t + 1) (by lia)

/-- The horizontal coboundary of the top end of a zigzag is a vertical coboundary. -/
lemma dh_eq_fromBelow_of_mem_zigzag {m n t : ℕ} (hm : n + t = m) {z : ∀ i q, (K.X i).X q}
    (hz : z ∈ K.zigzag m t) : K.dh n t (z n t) = K.fromBelow (-z) (n + 1) t := by
  exact dh_eq_fromBelow_of_totalD (hz.2 (n + 1) t (by lia))

/-- **Cocycles of the bottom row start zigzags.** On the diagonal `i + q = m`, let the complexes of
horizontal cohomology modules of the rows of positive index be exact in the vertical direction, and
let the complexes of vertical cohomology modules be exact above the row `t`. Then every cocycle of
degree `m` of the bottom row is, up to a coboundary, the start of a zigzag. In the hypothesis `hexh`
the point `(i, q)` is that of `K.rowsSuccUp`, whose row `q` is the row `q + 1` of `K`. -/
theorem exists_mem_zigzag_of_bottom {m t : ℕ}
    (hexh : ∀ i q, i + q = m → (K.rowsSuccUp.flip.verticalHomology i).ExactAt q)
    (hexv : ∀ i q, i + q = m → t < q → (K.verticalHomology q).ExactAt i)
    (a : (K.X m).X 0) (ha : K.dh m 0 a = 0) :
    ∃ z b, z ∈ K.zigzag m t ∧ z m 0 = a + K.fromLeft b m 0 := by
  obtain ⟨x, hx₀, hx⟩ := K.exists_eq_totalD_of_rowsSuccUp (m := m + 1)
    (fun i q h ↦ hexh i q (by lia)) (K.totalD (K.singleFamily m 0 a)) (by simp [ha]) (by simp)
  obtain ⟨y, -, hy⟩ := K.exists_eq_totalD (m := m) (lo := t + 1) (hi := m + 1)
    (fun i q h₁ h₂ _ ↦ hexv i q h₁ h₂) (K.singleFamily m 0 a - x) (fun _ _ _ _ ↦ by lia)
    (fun i q hiq _ ↦ by simp [← hx i q hiq])
  refine ⟨onDiagonal (K := K) m (K.singleFamily m 0 a - x - K.totalD y), -y,
    onDiagonal_mem (fun i q hiq hq ↦ ?_) (fun i q hiq ↦ ?_), ?_⟩
  · simp [← hy i q hiq hq]
  · simp [← hx i q hiq]
  · cases m <;> simp [onDiagonal, hx₀, sub_eq_add_neg]

/-- **Vertical cocycles end zigzags.** Let the complexes of vertical cohomology modules be exact
below the row `t`, on the diagonal `i + q = m + 1`. Then every vertical cocycle of bidegree
`(n, t)` whose horizontal coboundary is a vertical coboundary ends a zigzag at `(n, t)`. -/
theorem exists_mem_zigzag_of_top {m n t : ℕ} (hm : n + t = m)
    (hexv : ∀ i q, i + q = m + 1 → q < t → (K.verticalHomology q).ExactAt i)
    (c : (K.X n).X t) (hc : K.dv n t c = 0)
    (e : ∀ i q, (K.X i).X q) (he : K.dh n t c = K.fromBelow e (n + 1) t) :
    ∃ z, z ∈ K.zigzag m t ∧ z n t = c := by
  set y : ∀ i q, (K.X i).X q := K.singleFamily n t c - fun i q ↦ if q < t then e i q else 0 with hy
  have hy₀ (i q : ℕ) (hq : t < q) : y i q = 0 := by
    simp [hy, K.singleFamily_eq_of_ne c (.inr hq.ne'), hq.not_gt]
  have hyt : y n t = c := by simp [hy]
  have hDy (i q : ℕ) (hiq : i + q = m + 1) (hq : t ≤ q) : K.totalD y i q = 0 := by
    obtain rfl | hq := hq.eq_or_lt
    · obtain rfl : i = n + 1 := by lia
      cases t <;> simp [hy, he, singleFamily_eq_of_ne]
    · refine totalD_eq_zero_of_lt hy₀ (fun hqt ↦ ?_) hq
      obtain rfl : i = n := by lia
      rw [hyt, hc]
  obtain ⟨x, hx₀, hx⟩ := K.exists_eq_totalD (m := m + 1) (lo := 0) (hi := t)
    (fun i q h₁ _ h₂ ↦ hexv i q h₁ h₂) (K.totalD y) hDy (by simp)
  refine ⟨onDiagonal (K := K) m (y - x),
    onDiagonal_mem (fun i q _ hq ↦ ?_) (fun i q hiq ↦ ?_), ?_⟩
  · simp [hy₀ i q hq, hx₀ i q hq.le]
  · simp [hx i q hiq (by lia)]
  · simp [onDiagonal, hm, hyt, hx₀ n t le_rfl]

/-- **A zigzag which starts at a coboundary ends at one.** On the diagonal `i + q + 1 = m`, let the
complexes of horizontal cohomology modules of the rows of positive index be exact in the vertical
direction, and let the complexes of vertical cohomology modules be exact above the row `t`. If a
zigzag starts at a coboundary of the bottom row, then its end is the sum of a vertical coboundary
and of the horizontal coboundary of a vertical cocycle. In the hypothesis `hexh` the point `(i, q)`
is that of `K.rowsSuccUp`, and lies in the total degree `m` of `K`. -/
theorem exists_eq_totalD_of_mem_zigzag {m n t : ℕ} (hm : n + t = m)
    (hexh : ∀ i q, i + q + 1 = m → (K.rowsSuccUp.flip.verticalHomology i).ExactAt q)
    (hexv : ∀ i q, i + q + 1 = m → t < q → (K.verticalHomology q).ExactAt i)
    {z : ∀ i q, (K.X i).X q} (hz : z ∈ K.zigzag m t) (b : ∀ i q, (K.X i).X q)
    (hb : z m 0 = K.fromLeft b m 0) :
    ∃ x, z n t = K.totalD x n t ∧ ∀ i, i + 1 = n → K.dv i t (x i t) = 0 := by
  have hD (i : ℕ) : K.totalD (fun i q ↦ if q = 0 then b i q else 0) i 0 = K.fromLeft b i 0 := by
    cases i <;> simp
  obtain ⟨x, -, hx⟩ := K.exists_eq_totalD_of_rowsSuccUp hexh (m := m)
    (z - K.totalD fun i q ↦ if q = 0 then b i q else 0) (by simp [hb, hD])
    (fun i q hiq ↦ by simp [hz.2 i q hiq])
  replace hx (i q : ℕ) (hiq : i + q = m) :
      z i q = K.totalD (x + fun i q ↦ if q = 0 then b i q else 0) i q := by
    simp [← hx i q hiq]
  generalize (x + fun i q ↦ if q = 0 then b i q else 0) = x₀ at hx
  rcases m with _ | m
  · exact ⟨x₀, hx n t hm, by lia⟩
  obtain ⟨y, -, hy⟩ := K.exists_eq_totalD (m := m) (lo := t + 1) (hi := m + 1)
    (fun i q h₁ h₂ _ ↦ hexv i q (by lia) h₂) x₀ (fun _ _ _ _ ↦ by lia)
    (fun i q hiq hq ↦ by rw [← hx i q hiq, hz.1 i q (fun _ ↦ hq)])
  refine ⟨x₀ - K.totalD y, by simp [hx n t hm], fun i hi ↦ ?_⟩
  have h := hx i (t + 1) (by lia)
  rw [hz.1 i (t + 1) (by lia)] at h
  have h' : K.totalD (x₀ - K.totalD y) i (t + 1) = 0 := by simp [← h]
  apply dv_eq_zero_of_totalD h'
  intro j hj
  simp only [Pi.sub_apply, hy j (t + 1) (by lia) le_rfl, sub_self]

/-- **A zigzag which ends at a coboundary starts at one.** Let the complexes of vertical cohomology
modules be exact below the row `t`, on the diagonal `i + q = m`. If the end of a zigzag is the sum
of a horizontal and of a vertical coboundary, then the zigzag starts at a coboundary of the bottom
row. -/
theorem exists_eq_fromLeft_of_mem_zigzag {m n t : ℕ} (hm : n + t = m)
    (hexv : ∀ i q, i + q = m → q < t → (K.verticalHomology q).ExactAt i)
    {z : ∀ i q, (K.X i).X q} (hz : z ∈ K.zigzag m t) (y x : ∀ i q, (K.X i).X q)
    (hx : z n t = K.fromLeft y n t + K.fromBelow x n t) :
    ∃ b, z m 0 = K.fromLeft b m 0 := by
  rcases t with _ | t
  · obtain rfl : n = m := hm
    exact ⟨y, by simpa using hx⟩
  -- The horizontal coboundary `a` at `(n, t + 1)` is a cocycle in both directions. Removing it and
  -- the total coboundary of `x n t`, the zigzag vanishes in the row `t + 1`, and descends to zero.
  obtain ⟨a, ha⟩ : ∃ a, a = K.fromLeft y n (t + 1) := ⟨_, rfl⟩
  have hda : K.dh n (t + 1) a = 0 := by cases n <;> simp [ha]
  have hda' : K.dv n (t + 1) a = 0 := by
    have h := dv_eq_zero_of_mem_zigzag hm hz
    rwa [hx, ← ha, map_add, fromBelow_succ, dv_dv, add_zero] at h
  let w := K.singleFamily n t (x n t)
  have hw (i q : ℕ) (hq : t < q) : w i q = 0 := K.singleFamily_eq_of_ne _ (.inr hq.ne')
  have h₀ (i q : ℕ) (hiq : i + q = m) (hq : t + 1 ≤ q) :
      (z - K.singleFamily n (t + 1) a - K.totalD w) i q = 0 := by
    obtain rfl | hq := hq.eq_or_lt
    · obtain rfl : i = n := by lia
      have h : K.totalD w i (t + 1) = K.dv i t (x i t) := by
        cases i <;> simp [w, singleFamily_eq_of_ne]
      simp [h, hx, ha]
    · simp [hz.1 i q (fun _ ↦ hq), K.singleFamily_eq_of_ne a (.inr hq.ne'),
        totalD_eq_zero_of_lt hw (fun h ↦ absurd h hq.ne') (Nat.lt_of_succ_lt hq)]
  obtain ⟨y', -, hy'⟩ := K.exists_eq_totalD (m := m) (lo := 0) (hi := t + 1)
    (fun i q h₁ _ h₂ ↦ hexv i q h₁ h₂) _ h₀
    (fun i q hiq _ ↦ by simp [hz.2 i q hiq, totalD_singleFamily_eq_zero hda hda'])
  refine ⟨y' + w, ?_⟩
  have h := hy' m 0 rfl le_rfl
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, sub_eq_iff_eq_add,
    K.singleFamily_eq_of_ne a (.inr (Nat.succ_ne_zero t).symm), sub_zero] at h
  rw [h]
  cases m <;> simp

/-! ### Morphisms and the connecting map -/

section Hom

variable {K' K'' : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ)}

/-- A morphism of bicomplexes commutes with the vertical parts of the total differentials. -/
lemma f_f_fromBelow (f : K ⟶ K') (z : ∀ i q, (K.X i).X q) (i q : ℕ) :
    (f.f i).f q (K.fromBelow z i q) = K'.fromBelow (fun i q ↦ (f.f i).f q (z i q)) i q := by
  rcases q with _ | q
  · simp
  · rw [fromBelow_succ, fromBelow_succ, dv_apply, dv_apply, map_zsmul,
      HomologicalComplex.Hom.comm_apply]

/-- A morphism of bicomplexes commutes with the horizontal parts of the total differentials. -/
lemma f_f_fromLeft (f : K ⟶ K') (z : ∀ i q, (K.X i).X q) (i q : ℕ) :
    (f.f i).f q (K.fromLeft z i q) = K'.fromLeft (fun i q ↦ (f.f i).f q (z i q)) i q := by
  rcases i with _ | i
  · simp
  · rw [fromLeft_succ, fromLeft_succ, dh_apply, dh_apply]
    -- At q each composite in the commutative square acts by successive application.
    exact (ConcreteCategory.congr_hom (HomologicalComplex₂.comm_f f i (i + 1) q) _).symm

/-- A morphism of bicomplexes commutes with the total differentials. -/
lemma f_f_totalD (f : K ⟶ K') (z : ∀ i q, (K.X i).X q) (i q : ℕ) :
    (f.f i).f q (K.totalD z i q) = K'.totalD (fun i q ↦ (f.f i).f q (z i q)) i q := by
  rw [totalD_apply, totalD_apply, map_add, f_f_fromLeft, f_f_fromBelow]

/-- A morphism of bicomplexes carries a zigzag to a zigzag on the same diagonal. -/
lemma map_mem_zigzag (f : K ⟶ K') {m t : ℕ} {z : ∀ i q, (K.X i).X q}
    (hz : z ∈ K.zigzag m t) : (fun i q ↦ (f.f i).f q (z i q)) ∈ K'.zigzag m t := by
  obtain ⟨hs, hc⟩ := mem_zigzag_iff.mp hz
  refine mem_zigzag_iff.mpr ⟨fun i q h ↦ ?_, fun i q h ↦ ?_⟩
  · rw [hs i q h, map_zero]
  · rw [← f_f_totalD, hc i q h, map_zero]

/-- **Zigzags and connecting maps.** Let `K → K' → K''` be a short exact sequence of bicomplexes,
let `z` be a zigzag of `K''` and let `y` be a vertical cocycle of `K'` which lifts the top end of
`z`. Then `z` lifts to a family `z'` with top end `y`, and the total differential of `z'` comes from
a zigzag of `K`. -/
theorem exists_lift_of_mem_zigzag (f : K ⟶ K') (g : K' ⟶ K'')
    (hf : ∀ i q, Function.Injective ((f.f i).f q)) (hg : ∀ i q, Function.Surjective ((g.f i).f q))
    (hfg : ∀ i q x, (g.f i).f q x = 0 → ∃ w, (f.f i).f q w = x) {m n t : ℕ}
    (hm : n + t = m) {z : ∀ i q, (K''.X i).X q} (hz : z ∈ K''.zigzag m t) (y : (K'.X n).X t)
    (hy : (g.f n).f t y = z n t) (hy₀ : K'.dv n t y = 0) :
    ∃ z' w, z' n t = y ∧ (∀ i q, i + q = m → (g.f i).f q (z' i q) = z i q) ∧
      w ∈ K.zigzag (m + 1) t ∧
      ∀ i q, i + q = m + 1 → (f.f i).f q (w i q) = K'.totalD z' i q := by
  -- Choose lifts of the entries of `z`, zero above the row `t`, and put `y` at `(n, t)`.
  have hlift (i q : ℕ) : ∃ x, (i + q = m → (g.f i).f q x = z i q) ∧ (t < q → x = 0) := by
    by_cases hq : t < q
    · exact ⟨0, fun _ ↦ by rw [map_zero, hz.1 i q (fun _ ↦ hq)], fun _ ↦ rfl⟩
    · obtain ⟨x, hx⟩ := hg i q (z i q)
      exact ⟨x, fun _ ↦ hx, fun h ↦ absurd h hq⟩
  choose z₁ hz₁ hz₀ using hlift
  let z' := z₁ + K'.singleFamily n t (y - z₁ n t)
  have hz't : z' n t = y := by simp [z']
  have hz' (i q : ℕ) (h : i ≠ n ∨ q ≠ t) : z' i q = z₁ i q := by
    simp [z', K'.singleFamily_eq_of_ne _ h]
  have hz'₀ (i q : ℕ) (hq : t < q) : z' i q = 0 := by rw [hz' i q (.inr hq.ne'), hz₀ i q hq]
  have hgz (i q : ℕ) (h : i + q = m) : (g.f i).f q (z' i q) = z i q := by
    by_cases hi : i = n ∧ q = t
    · obtain ⟨rfl, rfl⟩ := hi
      rw [hz't, hy]
    · rw [hz' i q (by lia), hz₁ i q h]
  -- The total differential of the lift dies in `K''`, hence comes from `K`.
  have hw (i q : ℕ) : ∃ w, i + q = m + 1 → (f.f i).f q w = K'.totalD z' i q := by
    by_cases h : i + q = m + 1
    · obtain ⟨w, hw⟩ := hfg i q (K'.totalD z' i q) (by
        rw [f_f_totalD, totalD_congr fun i' q' h' ↦ hgz i' q' (by lia), hz.2 i q h])
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose w hw using hw
  refine ⟨z', onDiagonal (K := K) (m + 1) w, hz't, hgz,
    onDiagonal_mem (fun i q h hq ↦ hf i q ?_) (fun i q h ↦ hf i q ?_),
    fun i q h ↦ by simpa [onDiagonal, h] using hw i q h⟩
  · rw [hw i _ h, map_zero]
    refine totalD_eq_zero_of_lt hz'₀ (fun hqt ↦ ?_) hq
    obtain rfl : i = n := by lia
    rw [hz't, hy₀]
  · rw [f_f_totalD, totalD_congr fun i' q' h' ↦ hw i' q' (by lia), totalD_totalD, map_zero,
      Pi.zero_apply, Pi.zero_apply]

end Hom

end HomologicalComplex₂
