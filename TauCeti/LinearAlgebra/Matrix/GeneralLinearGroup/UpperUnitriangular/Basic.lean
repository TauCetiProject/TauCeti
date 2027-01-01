/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Upper-unitriangular matrix groups

For a ring `R`, the upper-unitriangular group `Uₙ(R)` consists of the invertible
upper-triangular matrices whose diagonal entries are all one. This file packages these matrices
as a subgroup of `GLₙ(R)`, proves functoriality for commutative coefficient rings, and verifies
that their natural linear action is unipotent in the commutative case.

The nilpotence calculation is valid over every ring: if `N` is a strictly upper-triangular
`n × n` matrix, then `N ^ n = 0`. Applying it to `g - 1` proves that every element of `Uₙ(R)`
is unipotent. This is the matrix-group input for the upper-unitriangular embedding
characterization of unipotent groups.

The group also carries coordinates: an upper-unitriangular matrix is determined by its entries
strictly above the diagonal, so `Uₙ(R)` is in bijection with the functions on the pairs `i < j`.
These coordinates, and those on the Bruhat subgroups of
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell`, are instances of
`TauCeti.unitriangularGroupEquivFunOfSupported`, the coordinates of a group of upper-unitriangular
matrices whose entries above the diagonal are supported on a prescribed set of pairs.

## Main declarations

* `TauCeti.upperUnitriangularGroup`: the subgroup `Uₙ(R)` of `GLₙ(R)`.
* `TauCeti.UpperUnitriangularGroup.ext`: upper-unitriangular group elements are determined
  by their entries strictly above the diagonal.
* `TauCeti.UpperUnitriangularGroup.mul_apply_of_lt`: the entries strictly above the diagonal of
  a product.
* `TauCeti.UpperUnitriangularGroup.mul_apply_of_covBy`: for a covering pair `i ⋖ j`, the
  `(i, j)` entry of a product is the sum of the entries of the factors;
  `TauCeti.UpperUnitriangularGroup.inv_apply_of_covBy` is the corresponding inverse entry.
* `TauCeti.UpperUnitriangularGroup.map`: base change along a ring homomorphism;
  `TauCeti.UpperUnitriangularGroup.mem_range_map_iff`: its image consists of the matrices whose
  entries above the diagonal are in the image of the homomorphism.
* `OrderIso.reindexUpperUnitriangularGroup`: order-preserving reindexing as a group isomorphism.
* `TauCeti.UpperUnitriangularGroup.isUnipotent_toLin`: the natural representation of every
  element of `Uₙ(R)` is unipotent.
* `TauCeti.unitriangularGroupEquivFunOfSupported`: the coordinates of a group of
  upper-unitriangular matrices supported on a set of pairs `i < j`.
* `TauCeti.upperUnitriangularGroupEquivFun`: `Uₙ(R)` in bijection with the functions on the pairs
  `i < j`, through `TauCeti.upperUnitriangularEntries` and `TauCeti.upperUnitriangularOfEntries`.
* `TauCeti.exists_mem_upperUnitriangularGroup_mul_row_bot_eq_zero`: clearing the `⊥`-row of
  `u * g` off `(⊥, ⊥)` by some `u ∈ Uₙ(R)` when `g⁻¹ ⊥ ⊥` is a unit.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

namespace Matrix

variable {R : Type*} {m : Type*} [Fintype m] [LinearOrder m]

section Ring

variable [Ring R]

/-- Package an upper-unitriangular matrix as an element of the general linear group. -/
noncomputable def IsUpperUnitriangular.toGL {M : Matrix m m R} (hM : M.IsUpperUnitriangular) :
    GL m R := by
  have hMunit : IsUnit M := by
    simpa only [sub_add_cancel] using hM.isNilpotent_sub_one.isUnit_add_one
  exact hMunit.unit

/-- The matrix underlying `IsUpperUnitriangular.toGL` is the original matrix. -/
@[simp]
theorem IsUpperUnitriangular.coe_toGL {M : Matrix m m R} (hM : M.IsUpperUnitriangular) :
    (hM.toGL : Matrix m m R) = M := by
  exact IsUnit.unit_spec _

end Ring

private theorem IsUpperUnitriangular.units_inv [Ring R] (g : (Matrix m m R)ˣ)
    (hg : (g : Matrix m m R).IsUpperUnitriangular) :
    ((g⁻¹ : (Matrix m m R)ˣ) : Matrix m m R).IsUpperUnitriangular := by
  -- `g = 1 - x` with `x` strictly upper triangular, so the truncated geometric series in `x` is a
  -- two-sided inverse of `g`, and it is upper unitriangular
  let x : Matrix m m R := -((g : Matrix m m R) - 1)
  have hxtri : x.IsUpperTriangular :=
    (hg.isUpperTriangular.sub Matrix.blockTriangular_one).neg
  have hxdiag : ∀ i, x i i = 0 := by
    intro i
    simp [x, hg.apply_diag i]
  have hxpow : x ^ Fintype.card m = 0 :=
    Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hxtri hxdiag
  have hg_eq : (g : Matrix m m R) = 1 - x := by
    simp [x]
  have hS : (∑ i ∈ Finset.range (Fintype.card m), x ^ i).IsUpperUnitriangular :=
    isUpperUnitriangular_geom_sum_card_of_isUpperTriangular_of_diag_eq_zero hxtri hxdiag
  let u : (Matrix m m R)ˣ :=
    { val := g
      inv := ∑ i ∈ Finset.range (Fintype.card m), x ^ i
      val_inv := by
        rw [hg_eq, mul_neg_geom_sum, hxpow, sub_zero]
      inv_val := by
        rw [hg_eq, geom_sum_mul_neg, hxpow, sub_zero] }
  have hgu : g = u := Units.ext rfl
  rw [hgu]
  exact hS

end Matrix

namespace TauCeti

open Matrix

universe u

variable (m : Type*) [Fintype m] [LinearOrder m] (R : Type u)

section Ring

variable [Ring R]

/-- The upper-unitriangular subgroup of `GLₘ(R)` for a finite linearly ordered index type `m`. -/
def upperUnitriangularGroup : Subgroup (GL m R) where
  carrier := {g | (g : Matrix m m R).IsUpperUnitriangular}
  one_mem' := Matrix.isUpperUnitriangular_one
  mul_mem' := by
    intro g h hg hh
    simpa only [Set.mem_ofPred_eq, Units.val_mul, Matrix.isUpperUnitriangular_def] using hg.mul hh
  inv_mem' := by
    intro g hg
    exact hg.units_inv g

end Ring

namespace UpperUnitriangularGroup

variable {m R}

section Ring

variable [Ring R]

/-- Membership in the upper-unitriangular group means that the underlying matrix is upper
unitriangular. -/
@[simp]
theorem mem_iff {g : GL m R} :
    g ∈ upperUnitriangularGroup m R ↔ (g : Matrix m m R).IsUpperUnitriangular :=
  Iff.rfl

/-- The underlying matrix of an element of `Uₙ(R)` is upper unitriangular. -/
theorem isUpperUnitriangular (g : upperUnitriangularGroup m R) :
    ((g : GL m R) : Matrix m m R).IsUpperUnitriangular :=
  g.property

/-- An upper-unitriangular matrix is upper triangular. -/
theorem isUpperTriangular (g : upperUnitriangularGroup m R) :
    ((g : GL m R) : Matrix m m R).IsUpperTriangular :=
  (isUpperUnitriangular g).isUpperTriangular

/-- Every diagonal entry of an upper-unitriangular matrix is one. -/
@[simp]
theorem apply_diag (g : upperUnitriangularGroup m R) (i : m) :
    ((g : GL m R) : Matrix m m R) i i = 1 :=
  (isUpperUnitriangular g).apply_diag i

/-- Two upper-unitriangular group elements are equal if their entries strictly above the diagonal
agree. -/
@[ext]
theorem ext {g h : upperUnitriangularGroup m R}
    (heq : ∀ i j, i < j →
      ((g : GL m R) : Matrix m m R) i j = ((h : GL m R) : Matrix m m R) i j) : g = h := by
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact congrFun (congrFun
    ((isUpperUnitriangular g).ext (isUpperUnitriangular h) heq) i) j

/-- Packaging an upper-unitriangular matrix as an element of `GLₘ(R)` lands in the
upper-unitriangular subgroup. -/
theorem toGL_mem_upperUnitriangularGroup {M : Matrix m m R}
    (hM : M.IsUpperUnitriangular) : hM.toGL ∈ upperUnitriangularGroup m R := by
  simpa only [mem_iff, hM.coe_toGL] using hM

/-- The matrix of a product in `Uₙ(R)` is the product of the matrices. -/
theorem coe_mul (g h : upperUnitriangularGroup m R) :
    (((g * h : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) =
      ((g : GL m R) : Matrix m m R) * ((h : GL m R) : Matrix m m R) := by
  rw [Subgroup.coe_mul, Units.val_mul]

/-- The matrices of `g` and `g⁻¹` in `Uₙ(R)` multiply to the identity. -/
theorem coe_mul_coe_inv (g : upperUnitriangularGroup m R) :
    ((g : GL m R) : Matrix m m R) *
        (((g⁻¹ : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) = 1 := by
  rw [Subgroup.coe_inv, Units.mul_inv]

/-- The matrices of `g⁻¹` and `g` in `Uₙ(R)` multiply to the identity. -/
theorem coe_inv_mul_coe (g : upperUnitriangularGroup m R) :
    (((g⁻¹ : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) *
        ((g : GL m R) : Matrix m m R) = 1 := by
  rw [Subgroup.coe_inv, Units.inv_mul]

/-- An entry strictly above the diagonal of a product in `Uₙ(R)` is the sum of the two entries and
of the products through the intermediate indices:
`(g * h) i j = g i j + h i j + ∑_{i < k < j} g i k * h k j`. -/
theorem mul_apply_of_lt [LocallyFiniteOrder m] (g h : upperUnitriangularGroup m R) {i j : m}
    (hij : i < j) :
    (((g * h : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) i j =
      ((g : GL m R) : Matrix m m R) i j + ((h : GL m R) : Matrix m m R) i j +
        ∑ k ∈ Finset.Ioo i j,
          ((g : GL m R) : Matrix m m R) i k * ((h : GL m R) : Matrix m m R) k j := by
  rw [coe_mul, (isUpperUnitriangular g).mul_apply_of_lt (isUpperUnitriangular h) hij]

/-- For a covering pair `i ⋖ j`, the `(i, j)` entry of a product in `Uₙ(R)` is the sum of the
`(i, j)` entries of the factors, since no index lies strictly between `i` and `j`. -/
theorem mul_apply_of_covBy (g h : upperUnitriangularGroup m R) {i j : m} (hij : i ⋖ j) :
    (((g * h : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) i j =
      ((g : GL m R) : Matrix m m R) i j + ((h : GL m R) : Matrix m m R) i j := by
  let := Fintype.toLocallyFiniteOrder (α := m)
  have hIoo : Finset.Ioo i j = ∅ :=
    Finset.coe_eq_empty.1 (by rw [Finset.coe_Ioo]; exact hij.Ioo_eq)
  rw [mul_apply_of_lt g h hij.lt, hIoo, Finset.sum_empty, add_zero]

/-- For a covering pair `i ⋖ j`, the `(i, j)` entry of the inverse of an element of `Uₙ(R)` is the
negative of its `(i, j)` entry. -/
theorem inv_apply_of_covBy (g : upperUnitriangularGroup m R) {i j : m} (hij : i ⋖ j) :
    (((g⁻¹ : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) i j =
      -((g : GL m R) : Matrix m m R) i j := by
  have h := mul_apply_of_covBy g g⁻¹ hij
  rw [mul_inv_cancel, OneMemClass.coe_one, Units.val_one, Matrix.one_apply_ne hij.lt.ne] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- `TauCeti.UpperUnitriangularGroup.mul_apply_of_covBy` for upper-unitriangular elements of
`GL m R`. -/
theorem mul_apply_of_covBy_of_mem {g h : GL m R} (hg : g ∈ upperUnitriangularGroup m R)
    (hh : h ∈ upperUnitriangularGroup m R) {i j : m} (hij : i ⋖ j) :
    ((g * h : GL m R) : Matrix m m R) i j = (g : Matrix m m R) i j + (h : Matrix m m R) i j :=
  mul_apply_of_covBy ⟨g, hg⟩ ⟨h, hh⟩ hij

/-- `TauCeti.UpperUnitriangularGroup.inv_apply_of_covBy` for upper-unitriangular elements of
`GL m R`. -/
theorem inv_apply_of_covBy_of_mem {g : GL m R} (hg : g ∈ upperUnitriangularGroup m R) {i j : m}
    (hij : i ⋖ j) : ((g⁻¹ : GL m R) : Matrix m m R) i j = -(g : Matrix m m R) i j :=
  inv_apply_of_covBy ⟨g, hg⟩ hij

/-- Column `i` of an element of `Uₙ(R)` at a least index `i` is that of the identity, so
multiplying a row vector by it keeps the entry at `i`. -/
theorem vecMul_coe_apply_of_isBot (g : upperUnitriangularGroup m R) (u : m → R) {i : m}
    (hi : IsBot i) : (u ᵥ* ((g : GL m R) : Matrix m m R)) i = u i := by
  conv_rhs => rw [← Matrix.vecMul_one u]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (u k * ·) ?_
  rcases eq_or_ne k i with rfl | hk
  · rw [apply_diag, Matrix.one_apply_eq]
  · rw [isUpperTriangular g ((hi k).lt_of_ne hk.symm), Matrix.one_apply_ne hk]

/-- Row `j` of an element of `Uₙ(R)` at a greatest index `j` is that of the identity, so
multiplying a column vector by it keeps the entry at `j`. -/
theorem coe_mulVec_apply_of_isTop (g : upperUnitriangularGroup m R) (v : m → R) {j : m}
    (hj : IsTop j) : (((g : GL m R) : Matrix m m R) *ᵥ v) j = v j := by
  conv_rhs => rw [← Matrix.one_mulVec v]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * v k) ?_
  rcases eq_or_ne k j with rfl | hk
  · rw [apply_diag, Matrix.one_apply_eq]
  · rw [isUpperTriangular g ((hj k).lt_of_ne hk), Matrix.one_apply_ne hk.symm]

/-- Left multiplication by an element of `Uₙ(R)` does not change the row at a greatest index. -/
theorem row_coe_mul_of_isTop {n : Type*} (g : upperUnitriangularGroup m R) (X : Matrix m n R)
    {j : m} (hj : IsTop j) : (((g : GL m R) : Matrix m m R) * X).row j = X.row j := by
  funext k
  rw [Matrix.row_apply, Matrix.row_apply, ← Matrix.col_apply (_ * X), Matrix.col_mul_eq_mulVec_col,
    coe_mulVec_apply_of_isTop g _ hj, Matrix.col_apply]

end Ring

section CommRing

variable [CommRing R]

/-- The determinant of an element of `Uₙ(R)` is one. -/
@[simp]
theorem det_coe (g : upperUnitriangularGroup m R) :
    Matrix.GeneralLinearGroup.det (g : GL m R) = 1 :=
  Units.ext <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, (isUpperUnitriangular g).det_eq_one, Units.val_one]

/-- Applying a ring homomorphism entrywise gives the base-change homomorphism between
upper-unitriangular groups. -/
def map {S : Type*} [CommRing S] (f : R →+* S) :
    upperUnitriangularGroup m R →* upperUnitriangularGroup m S :=
  ((Matrix.GeneralLinearGroup.map f).domRestrict (upperUnitriangularGroup m R)).codRestrict
    (upperUnitriangularGroup m S) fun g ↦ (isUpperUnitriangular g).map f

/-- The underlying `GLₘ` element of base change is Mathlib's base change map. -/
@[simp]
theorem coe_map {S : Type*} [CommRing S] (f : R →+* S)
    (g : upperUnitriangularGroup m R) :
    ((map f g : upperUnitriangularGroup m S) : GL m S) =
      Matrix.GeneralLinearGroup.map f g :=
  by rfl

/-- Base change acts entrywise on upper-unitriangular matrices. -/
theorem map_apply {S : Type*} [CommRing S] (f : R →+* S)
    (g : upperUnitriangularGroup m R) (i j : m) :
    (map f g : GL m S) i j = f ((g : GL m R) i j) := by
  rw [coe_map, Matrix.GeneralLinearGroup.map_apply]

/-- Base change along the identity ring homomorphism is the identity. -/
@[simp]
theorem map_id :
    map (m := m) (RingHom.id R) = MonoidHom.id (upperUnitriangularGroup m R) := by
  ext x i j
  simp only [map_apply, RingHom.id_apply, MonoidHom.id_apply]

/-- Successive base changes agree with base change along the composite ring homomorphism. -/
@[simp]
theorem map_comp {S T : Type*} [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    map (m := m) (g.comp f) = (map (m := m) g).comp (map (m := m) f) := by
  ext x i j
  simp only [map_apply, RingHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp]

/-- The natural linear action of every upper-unitriangular matrix is unipotent. -/
theorem isUnipotent_toLin (g : upperUnitriangularGroup m R) :
    LinearMap.GeneralLinearGroup.IsUnipotent
      (Matrix.GeneralLinearGroup.toLin (g : GL m R)) :=
  (LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff m R (g : GL m R)).2
    (isUpperUnitriangular g).isNilpotent_sub_one

end CommRing

end UpperUnitriangularGroup

/-! ### Coordinates on the upper-unitriangular group -/

section Coordinates

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {R : Type*} [Ring R]

/-- **Coordinates on a group of upper-unitriangular matrices supported on a set of pairs.**
Let `P` be a predicate on pairs of indices, satisfied only by pairs `i < j`, and `H` a subgroup of
`GL ι R` whose elements are exactly the upper-unitriangular matrices whose entries at the pairs
`i < j` not satisfying `P` vanish. Then an element of `H` is determined by its entries at the
pairs satisfying `P`, and these entries are arbitrary: the map sending `g` to its entries at the
pairs satisfying `P` is a bijection from `H` onto the functions `{p : ι × ι // P p} → R`. -/
noncomputable def unitriangularGroupEquivFunOfSupported (H : Subgroup (GL ι R)) (P : ι × ι → Prop)
    (hP : ∀ p, P p → p.1 < p.2)
    (hH : ∀ g : GL ι R, g ∈ H ↔ (g : Matrix ι ι R).IsUpperUnitriangular ∧
      ∀ i j, i < j → ¬ P (i, j) → (g : Matrix ι ι R) i j = 0) :
    H ≃ ({p : ι × ι // P p} → R) where
  toFun g p := ((g : GL ι R) : Matrix ι ι R) p.val.1 p.val.2
  invFun c :=
    ⟨(isUpperUnitriangular_unitDiagonalMatrixOfEntries P hP c).toGL,
      (hH _).mpr ⟨by
        rw [IsUpperUnitriangular.coe_toGL]
        exact isUpperUnitriangular_unitDiagonalMatrixOfEntries P hP c, fun i j hij hijP => by
        rw [IsUpperUnitriangular.coe_toGL]
        exact unitDiagonalMatrixOfEntries_apply_of_notMem P c (ne_of_lt hij) hijP⟩⟩
  left_inv g := by
    obtain ⟨hg, hgv⟩ := (hH _).mp g.property
    have hM := isUpperUnitriangular_unitDiagonalMatrixOfEntries P hP
      (fun p => ((g : GL ι R) : Matrix ι ι R) p.val.1 p.val.2)
    have hN : ((hM.toGL : GL ι R) : Matrix ι ι R).IsUpperUnitriangular := by
      rw [IsUpperUnitriangular.coe_toGL]; exact hM
    apply Subtype.ext
    apply Units.ext
    refine hN.ext hg fun i j hij => ?_
    by_cases hPij : P (i, j)
    · rw [IsUpperUnitriangular.coe_toGL,
        unitDiagonalMatrixOfEntries_apply_of_mem P _ (ne_of_lt hij) hPij]
    · rw [IsUpperUnitriangular.coe_toGL,
        unitDiagonalMatrixOfEntries_apply_of_notMem P _ (ne_of_lt hij) hPij, hgv i j hij hPij]
  right_inv c := by
    funext p
    simp only [IsUpperUnitriangular.coe_toGL,
      unitDiagonalMatrixOfEntries_apply_of_mem P _ (ne_of_lt (hP _ p.property)) p.property]

/-- The coordinates of `g` are its entries at the pairs satisfying `P`. -/
@[simp]
theorem unitriangularGroupEquivFunOfSupported_apply (H : Subgroup (GL ι R)) (P : ι × ι → Prop)
    (hP : ∀ p, P p → p.1 < p.2)
    (hH : ∀ g : GL ι R, g ∈ H ↔ (g : Matrix ι ι R).IsUpperUnitriangular ∧
      ∀ i j, i < j → ¬ P (i, j) → (g : Matrix ι ι R) i j = 0) (g : ↥H)
    (p : {p : ι × ι // P p}) :
    unitriangularGroupEquivFunOfSupported H P hP hH g p =
      ((g : GL ι R) : Matrix ι ι R) p.val.1 p.val.2 :=
  (rfl)

/-- The entries of the element with coordinates `c` are those of the matrix
`TauCeti.unitDiagonalMatrixOfEntries P c`. -/
@[simp]
theorem unitriangularGroupEquivFunOfSupported_symm_apply_coe (H : Subgroup (GL ι R))
    (P : ι × ι → Prop) (hP : ∀ p, P p → p.1 < p.2)
    (hH : ∀ g : GL ι R, g ∈ H ↔ (g : Matrix ι ι R).IsUpperUnitriangular ∧
      ∀ i j, i < j → ¬ P (i, j) → (g : Matrix ι ι R) i j = 0)
    (c : {p : ι × ι // P p} → R) (i j : ι) :
    ((unitriangularGroupEquivFunOfSupported H P hP hH).symm c : GL ι R) i j =
      unitDiagonalMatrixOfEntries P c i j := by
  have h : ((unitriangularGroupEquivFunOfSupported H P hP hH).symm c : GL ι R) =
      (isUpperUnitriangular_unitDiagonalMatrixOfEntries P hP c).toGL := (rfl)
  rw [h, IsUpperUnitriangular.coe_toGL]

/-- `Uₙ(R)` is in bijection with the functions on the pairs `i < j` of indices: an
upper-unitriangular matrix is determined by its entries strictly above the diagonal, which are
arbitrary (`TauCeti.upperUnitriangularEntries` and `TauCeti.upperUnitriangularOfEntries`). -/
noncomputable def upperUnitriangularGroupEquivFun (ι : Type*) [Fintype ι] [LinearOrder ι]
    (R : Type*) [Ring R] :
    upperUnitriangularGroup ι R ≃ ({p : ι × ι // p.1 < p.2} → R) :=
  unitriangularGroupEquivFunOfSupported _ (fun p => p.1 < p.2) (fun _ hp => hp)
    (fun _ => (UpperUnitriangularGroup.mem_iff).trans
      ⟨fun hg => ⟨hg, fun _ _ hij hijP => absurd hij hijP⟩, fun hg => hg.1⟩)

/-- The entries strictly above the diagonal of an upper-unitriangular matrix. -/
noncomputable def upperUnitriangularEntries (g : upperUnitriangularGroup ι R) :
    {p : ι × ι // p.1 < p.2} → R :=
  upperUnitriangularGroupEquivFun ι R g

/-- The element of `Uₙ(R)` with prescribed entries strictly above the diagonal. -/
noncomputable def upperUnitriangularOfEntries (f : {p : ι × ι // p.1 < p.2} → R) :
    upperUnitriangularGroup ι R :=
  (upperUnitriangularGroupEquivFun ι R).symm f

@[simp]
theorem upperUnitriangularGroupEquivFun_apply (g : upperUnitriangularGroup ι R) :
    upperUnitriangularGroupEquivFun ι R g = upperUnitriangularEntries g := (rfl)

@[simp]
theorem upperUnitriangularGroupEquivFun_symm_apply (f : {p : ι × ι // p.1 < p.2} → R) :
    (upperUnitriangularGroupEquivFun ι R).symm f = upperUnitriangularOfEntries f := (rfl)

/-- The entries above the diagonal of an upper-unitriangular matrix, read off the matrix. This is
deliberately not a `simp` lemma: on `upperUnitriangularOfEntries f`, `simp` evaluates
`upperUnitriangularEntries` with `upperUnitriangularEntries_upperUnitriangularOfEntries`. -/
theorem upperUnitriangularEntries_apply (g : upperUnitriangularGroup ι R)
    (p : {p : ι × ι // p.1 < p.2}) :
    upperUnitriangularEntries g p = ((g : GL ι R) : Matrix ι ι R) p.val.1 p.val.2 := (rfl)

/-- The entries above the diagonal of the identity are zero. -/
@[simp]
theorem upperUnitriangularEntries_one :
    upperUnitriangularEntries (1 : upperUnitriangularGroup ι R) = 0 := by
  ext p
  rw [upperUnitriangularEntries_apply, Subgroup.coe_one, Units.val_one, one_apply_ne p.property.ne,
    Pi.zero_apply]

/-- The matrix of `upperUnitriangularOfEntries f` is
`TauCeti.unitDiagonalMatrixOfEntries` of `f`. -/
@[simp]
theorem coe_upperUnitriangularOfEntries_apply (f : {p : ι × ι // p.1 < p.2} → R) (i j : ι) :
    ((upperUnitriangularOfEntries f : GL ι R) : Matrix ι ι R) i j =
      unitDiagonalMatrixOfEntries (fun p : ι × ι => p.1 < p.2) f i j := by
  rw [upperUnitriangularOfEntries, upperUnitriangularGroupEquivFun,
    unitriangularGroupEquivFunOfSupported_symm_apply_coe]

/-- The entries above the diagonal of `upperUnitriangularOfEntries f` are `f`. -/
@[simp]
theorem upperUnitriangularEntries_upperUnitriangularOfEntries
    (f : {p : ι × ι // p.1 < p.2} → R) (p : {p : ι × ι // p.1 < p.2}) :
    upperUnitriangularEntries (upperUnitriangularOfEntries f) p = f p :=
  congrFun (Equiv.apply_symm_apply (upperUnitriangularGroupEquivFun ι R) f) p

/-- An upper-unitriangular matrix is recovered from its entries above the diagonal. -/
@[simp]
theorem upperUnitriangularOfEntries_upperUnitriangularEntries (g : upperUnitriangularGroup ι R) :
    upperUnitriangularOfEntries (upperUnitriangularEntries g) = g :=
  Equiv.symm_apply_apply _ g

/-- An upper-unitriangular matrix over `S` lifts along a ring homomorphism `f : R →+* S` to an
upper-unitriangular matrix over `R` exactly when its entries above the diagonal are in the image
of `f`. -/
theorem UpperUnitriangularGroup.mem_range_map_iff {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} {g : upperUnitriangularGroup ι S} :
    g ∈ (map (m := ι) f).range ↔
      ∀ i j, i < j → ((g : GL ι S) : Matrix ι ι S) i j ∈ f.range := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, rfl⟩ i j -
    exact ⟨_, (map_apply f u i j).symm⟩
  · choose a ha using h
    refine ⟨upperUnitriangularOfEntries fun p ↦ a p.val.1 p.val.2 p.property, ext fun i j hij ↦ ?_⟩
    rw [map_apply, coe_upperUnitriangularOfEntries_apply,
      unitDiagonalMatrixOfEntries_apply_of_mem _ _ hij.ne hij, ha]

end Coordinates

end TauCeti

namespace OrderIso

open Matrix TauCeti

variable {m m' : Type*} [Fintype m] [Fintype m'] [LinearOrder m] [LinearOrder m']
  (e : m ≃o m') (R : Type*) [Ring R]

/-- Order-preserving reindexing identifies the corresponding upper-unitriangular groups. -/
def reindexUpperUnitriangularGroup :
    upperUnitriangularGroup m R ≃* upperUnitriangularGroup m' R := by
  let reindexEquiv : GL m R ≃* GL m' R :=
    Units.mapEquiv (Matrix.reindexRingEquiv R e.toEquiv).toMulEquiv
  let inverseReindexEquiv : GL m' R ≃* GL m R :=
    Units.mapEquiv (Matrix.reindexRingEquiv R e.symm.toEquiv).toMulEquiv
  refine (MulEquiv.subgroupMap reindexEquiv (upperUnitriangularGroup m R)).trans
    (MulEquiv.subgroupCongr ?_)
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (UpperUnitriangularGroup.mem_iff.mp hh).submatrix e.symm.strictMono
  · intro hg
    refine ⟨inverseReindexEquiv g, ?_, ?_⟩
    · exact (UpperUnitriangularGroup.mem_iff.mp hg).submatrix e.strictMono
    · exact inverseReindexEquiv.symm_apply_apply g

/-- Reindexing an upper-unitriangular group element reindexes its underlying matrix. -/
@[simp]
theorem coe_reindexUpperUnitriangularGroup (g : upperUnitriangularGroup m R) :
    ((e.reindexUpperUnitriangularGroup R g : GL m' R) : Matrix m' m' R) =
      ((g : GL m R) : Matrix m m R).submatrix e.symm e.symm := (rfl)

/-- Reindexing by the identity order isomorphism is the identity. -/
@[simp]
theorem reindexUpperUnitriangularGroup_refl :
    (OrderIso.refl m).reindexUpperUnitriangularGroup R =
      MulEquiv.refl (upperUnitriangularGroup m R) := by
  ext g i j
  simp

/-- Reindexing by the inverse order isomorphism is the inverse group isomorphism. -/
@[simp]
theorem reindexUpperUnitriangularGroup_symm :
    e.symm.reindexUpperUnitriangularGroup R = (e.reindexUpperUnitriangularGroup R).symm := by
  apply MulEquiv.ext
  intro g
  apply (e.reindexUpperUnitriangularGroup R).injective
  ext i j
  simp

/-- Successive order-preserving reindexings agree with reindexing by the composite. -/
@[simp]
theorem reindexUpperUnitriangularGroup_trans {m'' : Type*} [Fintype m''] [LinearOrder m'']
    (e' : m' ≃o m'') :
    (e.trans e').reindexUpperUnitriangularGroup R =
      (e.reindexUpperUnitriangularGroup R).trans (e'.reindexUpperUnitriangularGroup R) := by
  ext g i j
  simp

end OrderIso

namespace TauCeti

/-- **Clearing the `⊥`-row by an upper-unitriangular matrix.** Over a commutative ring `R`, if
`g : GL m R` has a unit `(⊥, ⊥)`-entry in `g⁻¹`, then there exists `u ∈ upperUnitriangularGroup m R`
such that the `⊥`-row of `u * g` vanishes off `(⊥, ⊥)`.

Adapted from `New.Patching.exists_clear_first_row` in
`src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC). -/
theorem exists_mem_upperUnitriangularGroup_mul_row_bot_eq_zero {m R : Type*}
    [Fintype m] [LinearOrder m] [OrderBot m] [CommRing R] {g : GL m R}
    (hg : IsUnit (((g⁻¹ : GL m R) : Matrix m m R) ⊥ ⊥)) :
    ∃ u ∈ upperUnitriangularGroup m R,
      ∀ j ≠ (⊥ : m), ((u * g : GL m R) : Matrix m m R) ⊥ j = 0 := by
  obtain ⟨c, hc⟩ := hg
  let uM : Matrix m m R :=
    Matrix.updateRow (1 : Matrix m m R) ⊥ (c⁻¹.val • ((g⁻¹ : GL m R) : Matrix m m R) ⊥)
  have huM_bot : uM ⊥ ⊥ = 1 := by
    simp only [uM, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, ← hc, Units.inv_mul]
  have huM : uM.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hi : i ≠ ⊥ := ne_of_gt (bot_le.trans_lt hij)
      have hne : i ≠ j := ne_of_gt hij
      simp [uM, Matrix.updateRow_apply, hi, Matrix.one_apply_ne hne]
    · by_cases hi : i = ⊥
      · subst hi; exact huM_bot
      · simp [uM, Matrix.updateRow_apply, hi]
  refine ⟨huM.toGL, by simpa [UpperUnitriangularGroup.mem_iff] using huM, fun j hj ↦ ?_⟩
  rw [Units.val_mul, Matrix.IsUpperUnitriangular.coe_toGL]
  simp [uM, Matrix.updateRow_mul, Matrix.smul_vecMul, ← Matrix.mul_apply_eq_vecMul, hj.symm]

end TauCeti
