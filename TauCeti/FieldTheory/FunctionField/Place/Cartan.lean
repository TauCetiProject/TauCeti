/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Cartan exponents at a place

The determinant records the sum of the Cartan exponents. For an integral matrix, order zero
of the determinant forces every exponent to vanish. Transporting a matrix and its place
along a field equivalence preserves the ordered Cartan exponents.
-/

public noncomputable section

open Matrix

namespace TauCeti.Place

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
  obtain ⟨ψ, hψ, hτ⟩ := Q.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer he
  let φ : P.integers →+* Q.integers :=
    (f.comp (algebraMap P.integers F)).codRestrict Q.integers.toSubring fun x ↦
      Q.mem_integers_iff_ord_nonneg.mpr (by
        rw [RingHom.comp_apply, hf]
        exact P.mem_integers_iff_ord_nonneg.mp x.property)
  have hmap (x : GL (Fin n) P.integers) :
      Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.map (algebraMap P.integers F) x) =
        Matrix.GeneralLinearGroup.map (algebraMap Q.integers K)
          (Matrix.GeneralLinearGroup.map φ x) := by
    ext i j
    rfl
  obtain ⟨x, y, hg⟩ := g.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  conv_lhs => rw [hg, map_mul, map_mul, hmap, hmap, map_diagGL]
  rw [cartanExponents_mul_map_right, cartanExponents_mul_map_left]
  have hu : Units.map (f : F →* K) (Units.mk0 t ht.ne_zero) =
      Units.mk0 (f t) he.ne_zero := Units.ext (by simp [Units.coe_map, Units.val_mk0])
  simp_rw [map_zpow, hu]
  exact cartanExponents_diagGL_zpow hψ hτ
    (g.monotone_cartanExponents (R := P.integers))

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

end Transport

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

open Filter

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
