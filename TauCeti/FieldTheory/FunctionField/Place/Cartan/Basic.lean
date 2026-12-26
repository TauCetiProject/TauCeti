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

A rational invertible matrix is integral with integral inverse at almost every place.
The determinant records the sum of the Cartan exponents. For an integral matrix, order zero
of the determinant forces every exponent to vanish. An embedding multiplying orders by a natural
number scales the Cartan exponents by the same factor. In particular, they are unchanged by
simultaneous transport of a matrix and its place along a field equivalence.

A one-coordinate diagonal factor contributes one signed exponent. Suppose dividing column
`j` by `x` gives an integral isomorphism at `P`. Multiplying row `i` by `y` then moves the
Smith type to a place `Q` where the original matrix was an integral isomorphism, provided
`P.ord x = Q.ord y`, `Q.ord x = 0` and `P.ord y = 0`.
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

section BaseChange

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

open Matrix.GeneralLinearGroup

/-- The Smith exponents of an invertible diagonal matrix are its sorted orders. -/
theorem cartanExponents_diagGL (P : Place K F) (d : Fin n → Fˣ) :
    (GeneralLinearGroup.diagonal d).cartanExponents P.integers =
      (fun i ↦ P.ord (d i)) ∘ Tuple.sort (fun i ↦ P.ord (d i)) := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  choose u hu using fun i ↦ P.exists_eq_zpow_mul_unit ht (d i).ne_zero
  refine Eq.trans ?_ (cartanExponents_diagGL_zpow_mul_unit hϖ hπ (fun i ↦ P.ord (d i)) u)
  congr 2
  funext i
  apply Units.ext
  simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    Units.coe_map, MonoidHom.coe_ofClass, ValuationSubring.algebraMap_apply] using hu i

variable {k k' E : Type*} [Field k] [Field k'] [Field E]
  [Algebra k F] [Algebra k' E] (P : Place k F) (Q : Place k' E)

/-- Extending scalars along an embedding multiplying orders by `e` multiplies each Smith
exponent by `e`. No algebraicity or finiteness hypothesis on the extension is needed. -/
theorem cartanExponents_map_of_ord (f : F →+* E) {e : ℕ}
    (hf : ∀ x, Q.ord (f x) = e * P.ord x) (g : GL (Fin n) F) :
    (GeneralLinearGroup.map f g).cartanExponents Q.integers =
      fun i ↦ (e : ℤ) * g.cartanExponents P.integers i := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  have hf' : ∀ x ∈ P.integers, f x ∈ Q.integers := by
    intro x hx
    apply Q.mem_integers_iff_ord_nonneg.mpr
    rw [hf]
    exact mul_nonneg (by positivity) (P.mem_integers_iff_ord_nonneg.mp hx)
  let φ := f.restrict P.integers Q.integers hf'
  obtain ⟨s, hs⟩ := Q.exists_isUniformizer
  obtain ⟨τ, hτ, hρ⟩ := Q.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer hs
  obtain ⟨u, hu⟩ := Q.exists_eq_zpow_mul_unit hs ((map_ne_zero f).mpr ht.ne_zero)
  rw [hf, P.isUniformizer_iff_ord_eq_one.mp ht, mul_one, zpow_natCast] at hu
  have hcomp : f.comp (algebraMap P.integers F) = (algebraMap Q.integers E).comp φ := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, ValuationSubring.algebraMap_apply,
      ValuationSubring.algebraMap_apply, RingHom.coe_restrict_apply]
  refine g.cartanExponents_map_of_associated_pow φ f hcomp hϖ hτ (e := e) ?_
  symm
  refine ⟨u, ?_⟩
  apply IsFractionRing.injective Q.integers E
  rw [map_mul, map_pow, hρ, Units.val_mk0]
  have hx : algebraMap Q.integers E (φ ϖ) = f (algebraMap P.integers F ϖ) := by
    rw [← RingHom.comp_apply, ← hcomp, RingHom.comp_apply]
  rw [hx, hπ, Units.val_mk0, ValuationSubring.algebraMap_apply]
  exact hu.symm

end BaseChange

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
  simpa using P.cartanExponents_map_of_ord Q f (e := 1) (by simpa using hf) g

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

/-- Entries are integral when the diagonal factors have nonnegative order. -/
theorem diagGL_apply_mem_integers_of_ord_nonneg (d : ι → Fˣ) (hd : ∀ l, 0 ≤ P.ord (d l)) (j k : ι) :
    (D d).val j k ∈ P.integers := by
  rw [GeneralLinearGroup.coe_diagonal_apply]
  exact (Matrix.diagonal_mem_matrix_iff (S := (P.integers : Set F))
    (d := fun l ↦ ↑(d l)) (zero_mem P.integers)).mpr
      (fun l ↦ P.mem_integers_iff_ord_nonneg.mpr (hd l)) j k

/-- The order of the determinant drops by the order of the divisor of one column. -/
theorem ord_det_mul_diagGL_mulSingle_inv (A : GL ι F) :
    P.ord (A * (D (Pi.mulSingle i x))⁻¹).val.det = P.ord A.val.det - P.ord x := by
  rw [← val_det_apply, map_mul, map_inv, det_diagGL_mulSingle, ← div_eq_mul_inv,
    Units.val_div_eq_div_val, val_det_apply, P.ord_div A.det_ne_zero x.ne_zero]

end

variable (P : Place K F) (i : Fin n) (x : Fˣ)

/-- An arbitrary diagonal of local units has trivial Smith type. -/
theorem cartanExponents_diagGL_eq_zero_of_ord_eq_zero (d : Fin n → Fˣ)
    (hd : ∀ j, P.ord (d j) = 0) : (D d).cartanExponents P.integers = 0 := by
  apply P.cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
  · exact P.diagGL_apply_mem_integers_of_ord_nonneg d (fun j ↦ (hd j).ge)
  · rw [← val_det_apply, det_diagGL]
    exact ord_prod_eq_zero (fun j _ ↦ hd j)

/-- A diagonal change in one coordinate by a local unit has trivial Smith type. -/
theorem cartanExponents_diagGL_mulSingle_eq_zero_of_ord_eq_zero (hx : P.ord x = 0) :
    (D (Pi.mulSingle i x)).cartanExponents P.integers = 0 := by
  refine P.cartanExponents_diagGL_eq_zero_of_ord_eq_zero _ fun j ↦ ?_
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
  choose u hu using fun j ↦ P.exists_eq_zpow_mul_unit ht (d (σ j)).ne_zero
  have he : D (d ∘ σ) = D (fun j ↦ π ^ a j) *
      Matrix.GeneralLinearGroup.map (algebraMap P.integers F) (D u) := by
    rw [map_diagGL, ← map_mul]
    congr 1
    funext j
    apply Units.ext
    rw [Pi.mul_apply, Units.val_mul, Units.val_zpow_eq_zpow_val]
    exact hu j
  rw [← cartanExponents_diagGL_comp_perm σ, he, cartanExponents_mul_map_right]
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
  have hi := P.cartanExponents_diagGL_mulSingle_eq_zero_of_ord_eq_zero j x hx
  have hj := P.cartanExponents_diagGL_mulSingle_eq_zero_of_ord_eq_zero i y hy
  rw [cartanExponents_mul_of_cartanExponents_eq_zero_right _
      ((cartanExponents_inv_eq_zero_iff _).mpr hi),
    cartanExponents_mul_of_cartanExponents_eq_zero_left hj]

variable {P x j Q y A} in
/-- Multiplication of row `i` by a local unit preserves the trivial type obtained by
dividing column `j` by `x`. -/
theorem cartanExponents_diagGL_mulSingle_mul_mul_inv_eq_zero
    (hy : P.ord y = 0)
    (hP : (A * (D (Pi.mulSingle j x))⁻¹).cartanExponents P.integers = 0) :
    (D (Pi.mulSingle i y) * A * (D (Pi.mulSingle j x))⁻¹).cartanExponents P.integers = 0 := by
  have hj := P.cartanExponents_diagGL_mulSingle_eq_zero_of_ord_eq_zero i y hy
  rw [mul_assoc, cartanExponents_mul_of_cartanExponents_eq_zero_left hj, hP]

variable {P x j Q y A} in
/-- The modified matrix at `Q` has the original Smith type at `P` if the row factor
at `Q` has the order of the removed column factor at `P`. -/
theorem cartanExponents_diagGL_mulSingle_mul_mul_inv_eq
    (hx : Q.ord x = 0) (he : P.ord x = Q.ord y)
    (hP : (A * (D (Pi.mulSingle j x))⁻¹).cartanExponents P.integers = 0)
    (hQ : A.cartanExponents Q.integers = 0) :
    (D (Pi.mulSingle i y) * A * (D (Pi.mulSingle j x))⁻¹).cartanExponents Q.integers =
      A.cartanExponents P.integers := by
  have hi := Q.cartanExponents_diagGL_mulSingle_eq_zero_of_ord_eq_zero j x hx
  have hA := cartanExponents_mul_of_cartanExponents_eq_zero_left hP (D (Pi.mulSingle j x))
  rw [inv_mul_cancel_right] at hA
  rw [hA, cartanExponents_mul_of_cartanExponents_eq_zero_right _
      ((cartanExponents_inv_eq_zero_iff _).mpr hi),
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
