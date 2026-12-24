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

/-- The Smith exponents of an invertible diagonal matrix with nondecreasing
diagonal-entry orders are the individual orders. -/
theorem cartanExponents_diagGL (P : Place K F) {d : Fin n → Fˣ}
    (hd : Monotone fun i ↦ P.ord (d i)) :
    (GeneralLinearGroup.diagonal d).cartanExponents P.integers = fun i ↦ P.ord (d i) := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  choose u hu using fun i ↦ P.exists_eq_zpow_mul_unit ht (d i).ne_zero
  have he : GeneralLinearGroup.diagonal d =
      GeneralLinearGroup.diagonal (fun i ↦ Units.mk0 t ht.ne_zero ^ P.ord (d i)) *
        GeneralLinearGroup.map (algebraMap P.integers F) (GeneralLinearGroup.diagonal u) := by
    rw [map_diagGL, ← map_mul]
    congr 1
    funext i
    apply Units.ext
    simpa only [Pi.mul_apply, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Units.coe_map, MonoidHom.coe_ofClass, ValuationSubring.algebraMap_apply] using hu i
  rw [he, cartanExponents_mul_map_right, cartanExponents_diagGL_zpow hϖ hπ hd]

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
  have hcomp := (f.comp_restrict P.integers Q.integers hf').symm
  refine g.cartanExponents_map_of_associated_pow φ f hcomp hϖ hτ (e := e) ?_
  symm
  refine ⟨u, ?_⟩
  apply IsFractionRing.injective Q.integers E
  rw [map_mul, map_pow, hρ, Units.val_mk0]
  have hx : algebraMap Q.integers E (φ ϖ) = f (algebraMap P.integers F ϖ) :=
    DFunLike.congr_fun hcomp.symm ϖ
  rw [hx, hπ, Units.val_mk0]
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

end TauCeti.Place
