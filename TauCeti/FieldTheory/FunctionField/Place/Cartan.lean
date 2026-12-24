/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Cartan exponents at a place

A one-coordinate diagonal factor contributes one signed exponent. If division of one column
gives an integral isomorphism,
a change of basis transfers the Smith type to a second place where the matrix is unimodular.

A rational invertible matrix is integral with integral inverse at almost every place.
The determinant records the sum of the Cartan exponents. For an integral matrix, order zero
of the determinant forces every exponent to vanish. An order-preserving embedding of fields
preserves the ordered Cartan exponents. In particular, they are unchanged by simultaneous
transport of a matrix and its place along a field equivalence.
-/

public noncomputable section

open Matrix

namespace TauCeti.Place

section Integrality

open Filter

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A rational invertible matrix and its inverse are integral at all but finitely many places. -/
theorem eventually_mem_range_map_algebraMap_integers
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hF : IsFunctionField K F) (A : GL ι F) :
    ∀ᶠ (P : Place K F) in cofinite,
      A ∈ (Matrix.GeneralLinearGroup.map (algebraMap P.integers F)).range := by
  have h (g : GL ι F) : ∀ᶠ (P : Place K F) in cofinite, ∀ i j, g.val i j ∈ P.integers := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    filter_upwards [(finite_setOf_ord_neg hF (g.val i j)).compl_mem_cofinite] with P hP
    exact P.mem_integers_iff_ord_nonneg.mpr (le_of_not_gt hP)
  filter_upwards [h A, h A⁻¹] with P hA hB
  have he : algebraMap P.integers F = P.integers.toSubring.subtype :=
    RingHom.ext fun x ↦ ValuationSubring.algebraMap_apply _ x
  rw [he]
  exact (Matrix.GeneralLinearGroup.mem_range_map_subtype_iff P.integers.toSubring).mpr ⟨hA, hB⟩

end Integrality

section Transport

open Matrix.GeneralLinearGroup

variable {k F E : Type*} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  {n : ℕ} (P : Place k F) (e : F ≃ₐ[k] E)

/-- An embedding preserving orders preserves the ordered Smith exponents, even when
the target is not algebraic over the source. -/
theorem cartanExponents_map_of_ord_eq {k' : Type*} [Field k'] {K : Type*} [Field K]
    [Algebra k' K] (Q : Place k' K) (f : F →+* K) (hf : ∀ x, Q.ord (f x) = P.ord x)
    (g : GL (Fin n) F) :
    (Matrix.GeneralLinearGroup.map f g).cartanExponents Q.integers =
      g.cartanExponents P.integers := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have he : Q.valuation.IsUniformizer (f t) := by
    rw [isUniformizer_iff_ord_eq_one, hf]
    exact P.isUniformizer_iff_ord_eq_one.mp ht
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  let φ : P.integers →+* Q.integers :=
    (f.comp (algebraMap P.integers F)).codRestrict Q.integers.toSubring fun x ↦
      Q.mem_integers_iff_ord_nonneg.mpr (by
        rw [RingHom.comp_apply, hf, ValuationSubring.algebraMap_apply]
        exact P.mem_integers_iff_ord_nonneg.mp x.property)
  have hφ (x : P.integers) : algebraMap Q.integers K (φ x) = f (algebraMap P.integers F x) := by
    unfold φ
    rw [ValuationSubring.algebraMap_apply, RingHom.codRestrict_apply, RingHom.comp_apply]
  refine g.cartanExponents_map_of_irreducible φ f (RingHom.ext fun x ↦ (hφ x).symm) hϖ
    (Q.irreducible_of_isUniformizer ?_)
  rw [← ValuationSubring.algebraMap_apply, hφ, hπ, Units.val_mk0]
  exact he

/-- The ordered Smith exponents are unchanged under simultaneous transport of a matrix
and its place. -/
@[simp]
theorem cartanExponents_map (g : GL (Fin n) F) :
    (Matrix.GeneralLinearGroup.map (e : F →+* E) g).cartanExponents (P.map e).integers =
      g.cartanExponents P.integers := by
  exact P.cartanExponents_map_of_ord_eq (P.map e) (e : F →+* E)
    (fun x ↦ ord_map_apply e P x) g

/-- Evaluate the transported matrix at a fixed place by moving that place backwards. -/
@[simp]
theorem cartanExponents_map_inv_smul (P : Place k F) (σ : F ≃ₐ[k] F) (g : GL (Fin n) F) :
    (Matrix.GeneralLinearGroup.map (σ : F →+* F) g).cartanExponents P.integers =
      g.cartanExponents (σ⁻¹ • P).integers := by
  have h := cartanExponents_map (σ⁻¹ • P) σ g
  rwa [← smul_eq_map_self, smul_inv_smul] at h

/-- Transporting both the matrix and the place preserves its ordered Smith exponents. -/
@[simp high]
theorem cartanExponents_map_smul (P : Place k F) (σ : F ≃ₐ[k] F) (g : GL (Fin n) F) :
    (Matrix.GeneralLinearGroup.map (σ : F →+* F) g).cartanExponents (σ • P).integers =
      g.cartanExponents P.integers := by
  rw [smul_eq_map_self, cartanExponents_map]

end Transport

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- The sum of the Cartan exponents at a place is the order of the determinant. -/
theorem sum_cartanExponents_eq_ord_det (P : Place K F) (g : GL (Fin n) F) :
    ∑ i, g.cartanExponents P.integers i = P.ord (g : Matrix (Fin n) (Fin n) F).det := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have ht1 : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
  have ht0 := ht.ne_zero
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  obtain ⟨u, hu⟩ := g.exists_unit_det_eq_mul_zpow_sum_cartanExponents hϖ hπ
  have hu_ne : ((u : P.integers) : F) ≠ 0 := fun h ↦ u.ne_zero (Subtype.ext h)
  have hu0 : P.ord ((u : P.integers) : F) = 0 :=
    (P.isUnit_iff_ord_eq_zero hu_ne).mp u.isUnit
  rw [hu]
  simp [ValuationSubring.algebraMap_apply, P.ord_mul hu_ne (zpow_ne_zero _ ht0),
    hu0, P.ord_zpow, ht1]

/-- An integral matrix with unit determinant has trivial Cartan exponents at the place. -/
theorem cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
    (P : Place K F) (g : GL (Fin n) F)
    (hmem : ∀ i j, (g : Matrix (Fin n) (Fin n) F) i j ∈ P.integers)
    (hord : P.ord (g : Matrix (Fin n) (Fin n) F).det = 0) :
    g.cartanExponents P.integers = 0 := by
  rw [Matrix.GeneralLinearGroup.cartanExponents_eq_zero_iff]
  refine P.integers.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one
    (fun i j ↦ (P.integers.valuation_le_one_iff _).mpr (hmem i j)) ?_
  let d : P.integers := ⟨g.val.det, P.mem_integers_iff_ord_nonneg.mpr hord.ge⟩
  exact (P.integers.valuation_eq_one_iff d).mp ((P.isUnit_iff_ord_eq_zero g.det_ne_zero).mpr hord)

open Matrix.GeneralLinearGroup

local notation "D" => Matrix.GeneralLinearGroup.diagonal

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Place K F) (i : ι) (x : Fˣ)

/-- A diagonal matrix whose entries have nonnegative orders is integral. -/
theorem diagGL_mem_integers (d : ι → Fˣ) (hd : ∀ l, 0 ≤ P.ord (d l)) (j k : ι) :
    (D d).val j k ∈ P.integers := by
  rw [GeneralLinearGroup.coe_diagonal_apply]
  exact (Matrix.diagonal_mem_matrix_iff (S := (P.integers : Set F))
    (d := fun l ↦ ↑(d l)) (zero_mem P.integers)).mpr
      (fun l ↦ P.mem_integers_iff_ord_nonneg.mpr (hd l)) j k

/-- A diagonal matrix with one integral factor and all other entries one is integral. -/
theorem diagGL_mulSingle_mem_integers (hx : 0 ≤ P.ord x) (j k : ι) :
    (D (Pi.mulSingle i x)).val j k ∈ P.integers := by
  refine P.diagGL_mem_integers _ (fun l ↦ ?_) j k
  by_cases h : l = i
  · simpa [h] using hx
  simp [h]

/-- The order of the determinant drops by the order of the divisor of one column. -/
theorem ord_det_mul_diagGL_mulSingle_inv (A : GL ι F) :
    P.ord (A * (D (Pi.mulSingle i x))⁻¹).val.det = P.ord A.val.det - P.ord x := by
  have h := det_diagGL_mulSingle_mul_mul_inv i i x 1 A
  simp only [Pi.mulSingle_one, map_one, one_mul] at h
  rw [← val_det_apply, h, Units.val_div_eq_div_val, val_det_apply,
    P.ord_div A.det_ne_zero x.ne_zero]

end

variable (P : Place K F) (i : Fin n) (x : Fˣ)

/-- An arbitrary diagonal of local units has trivial Smith type. -/
theorem cartanExponents_diagGL_of_ord_eq_zero (d : Fin n → Fˣ)
    (hd : ∀ j, P.ord (d j) = 0) : (D d).cartanExponents P.integers = 0 := by
  apply P.cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
  · exact P.diagGL_mem_integers d (fun j ↦ (hd j).ge)
  · rw [← val_det_apply, det_diagGL]
    exact ord_prod_eq_zero (fun j _ ↦ hd j)

/-- A diagonal change in one coordinate by a local unit has trivial Smith type. -/
theorem cartanExponents_diagGL_mulSingle_of_ord_eq_zero (hx : P.ord x = 0) :
    (D (Pi.mulSingle i x)).cartanExponents P.integers = 0 := by
  refine P.cartanExponents_diagGL_of_ord_eq_zero _ fun j ↦ ?_
  by_cases h : j = i
  · simpa [h] using hx
  simp [h]

/-- Any permutation sorting the entry orders computes the Smith type of the diagonal.
In particular one can take `Tuple.sort` of the orders, including when some coincide. -/
theorem cartanExponents_diagGL_of_monotone_comp (d : Fin n → Fˣ) (σ : Equiv.Perm (Fin n))
    (hs : Monotone fun j ↦ P.ord (d (σ j))) :
    (D d).cartanExponents P.integers = fun j ↦ P.ord (d (σ j)) := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  let π := Units.mk0 t ht.ne_zero
  let a := fun j ↦ P.ord (d (σ j))
  let u := fun j ↦ d (σ j) / π ^ a j
  have hu : ∀ j, P.ord (u j) = 0 := by
    intro j
    dsimp only [u]
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
      P.ord_div_zpow (d (σ j)).ne_zero π.ne_zero, Units.val_mk0,
      P.isUniformizer_iff_ord_eq_one.mp ht, mul_one]
    exact sub_self _
  have he : D (d ∘ σ) = D u * D (fun j ↦ π ^ a j) := by
    rw [← map_mul]
    congr 1
    funext j
    exact (div_mul_cancel (d (σ j)) (π ^ a j)).symm
  rw [← cartanExponents_diagGL_comp_perm σ, he,
    cartanExponents_mul_of_cartanExponents_eq_zero_left
      (P.cartanExponents_diagGL_of_ord_eq_zero u hu)]
  exact cartanExponents_diagGL_zpow hϖ hπ hs

/-- A single diagonal factor contributes its order as the first exponent for a pole
and the last exponent for a zero. All other exponents vanish. -/
theorem cartanExponents_diagGL_mulSingle :
    (D (Pi.mulSingle i x)).cartanExponents P.integers = fun j ↦
      if (P.ord x < 0 ∧ j.val = 0) ∨ (0 ≤ P.ord x ∧ j.val + 1 = n) then P.ord x else 0 := by
  let m := P.ord x
  let k : Fin n := ⟨if m < 0 then 0 else n - 1, by have := i.isLt; split <;> omega⟩
  let a : Fin n → ℤ := fun j ↦ if j = k then m else 0
  have ha : Monotone a := by
    intro b c h
    simp only [a, k, Fin.ext_iff]
    split_ifs <;> omega
  have he : (fun j ↦ P.ord ((Pi.mulSingle k x : Fin n → Fˣ) j)) = a := by
    funext j
    by_cases hj : j = k <;> simp [hj, a, m]
  rw [cartanExponents_diagGL_mulSingle_eq i k x]
  refine Eq.trans (P.cartanExponents_diagGL_of_monotone_comp _ (Equiv.refl _) ?_) ?_
  · simpa only [Equiv.refl_apply, he] using ha
  simp only [Equiv.refl_apply, he]
  funext j
  simp only [a, k, Fin.ext_iff, m]
  split_ifs <;> omega

variable (j : Fin n) (Q : Place K F) (y : Fˣ) (A : GL (Fin n) F)

/-- Two single-coordinate changes by local units preserve the Smith type. -/
theorem cartanExponents_diagGL_mulSingle_mul_mul_inv_of_ord_eq_zero
    (hx : P.ord x = 0) (hy : P.ord y = 0) :
    (D (Pi.mulSingle i y) * A * (D (Pi.mulSingle j x))⁻¹).cartanExponents P.integers =
      A.cartanExponents P.integers := by
  have hi := P.cartanExponents_diagGL_mulSingle_of_ord_eq_zero j x hx
  have hj := P.cartanExponents_diagGL_mulSingle_of_ord_eq_zero i y hy
  rw [cartanExponents_mul_of_cartanExponents_eq_zero_right _ (by ext; simp [hi]),
    cartanExponents_mul_of_cartanExponents_eq_zero_left hj]

/-- Suppose dividing column `j` by `x` gives an integral isomorphism at `P`.
The Smith type moves along row `i` to `Q` when `y` has the same order there.
Assume the factors are units at the opposite places and the original matrix is regular
and invertible at `Q`. -/
theorem cartanExponents_diagGL_mulSingle_mul_mul_inv_eq_zero_and_eq
    (hx : Q.ord x = 0) (hy : P.ord y = 0)
    (he : P.ord x = Q.ord y)
    (hP : (A * (D (Pi.mulSingle j x))⁻¹).cartanExponents P.integers = 0)
    (hQ : A.cartanExponents Q.integers = 0) :
    let B := D (Pi.mulSingle i y) * A * (D (Pi.mulSingle j x))⁻¹
    B.cartanExponents P.integers = 0 ∧
      B.cartanExponents Q.integers = A.cartanExponents P.integers := by
  have hi := Q.cartanExponents_diagGL_mulSingle_of_ord_eq_zero j x hx
  have hj := P.cartanExponents_diagGL_mulSingle_of_ord_eq_zero i y hy
  dsimp only
  constructor
  · rw [mul_assoc, cartanExponents_mul_of_cartanExponents_eq_zero_left hj, hP]
  · have hA := cartanExponents_mul_of_cartanExponents_eq_zero_left hP (D (Pi.mulSingle j x))
    rw [inv_mul_cancel_right] at hA
    rw [hA, cartanExponents_mul_of_cartanExponents_eq_zero_right _ (by ext; simp [hi]),
      cartanExponents_mul_of_cartanExponents_eq_zero_right _ hQ,
      Q.cartanExponents_diagGL_mulSingle, P.cartanExponents_diagGL_mulSingle, he]

/-- Dividing the distinguished column by `x` gives an integral isomorphism if the resulting
entries are integral and the determinant of the original matrix has the order of `x`. -/
theorem cartanExponents_mul_diagGL_mulSingle_inv_eq_zero
    (hd : P.ord A.val.det = P.ord x)
    (hi : ∀ j, A.val j i / x ∈ P.integers)
    (ho : ∀ j k, k ≠ i → A.val j k ∈ P.integers) :
    (A * (GeneralLinearGroup.diagonal (Pi.mulSingle i x))⁻¹).cartanExponents P.integers = 0 := by
  apply P.cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
  · intro j k
    rw [← map_inv, GeneralLinearGroup.coe_mul]
    rw [GeneralLinearGroup.coe_diagonal_apply, Matrix.mul_diagonal]
    by_cases h : k = i
    · simpa [h, div_eq_mul_inv] using hi j
    simpa [h] using ho j k h
  · rw [P.ord_det_mul_diagGL_mulSingle_inv, hd, sub_self]

end TauCeti.Place
