/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Cartan.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

/-!
# Smith type under extension of places

The order of the image of a uniformizer scales the entire ordered tuple of Smith
exponents, including negative entries. In particular completion preserves the tuple.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.Place

variable {k k' F E : Type*} [Field k] [Field k'] [Field F] [Field E]
  [Algebra k F] [Algebra k' E] {n : ℕ} (P : Place k F) (Q : Place k' E)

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
  have hmap (x : GL (Fin n) P.integers) :
      GeneralLinearGroup.map f (GeneralLinearGroup.map (algebraMap P.integers F) x) =
        GeneralLinearGroup.map (algebraMap Q.integers E) (GeneralLinearGroup.map φ x) := by
    have h : (algebraMap Q.integers E).comp φ = f.comp (algebraMap P.integers F) :=
      f.comp_restrict P.integers Q.integers hf'
    simpa only [GeneralLinearGroup.map_comp, MonoidHom.comp_apply] using
      congrArg (fun r ↦ GeneralLinearGroup.map r x) h.symm
  obtain ⟨x, y, hg⟩ := g.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  conv_lhs => rw [hg, map_mul, map_mul, hmap, hmap, map_diagGL]
  rw [cartanExponents_mul_map_right, cartanExponents_mul_map_left]
  have hd : (fun i ↦ Q.ord (f (↑(Units.mk0 t ht.ne_zero ^
      g.cartanExponents P.integers i) : F))) =
      fun i ↦ (e : ℤ) * g.cartanExponents P.integers i := by
    simp only [hf, Units.val_zpow_eq_zpow_val, Units.val_mk0, P.ord_zpow,
      P.isUniformizer_iff_ord_eq_one.mp ht, mul_one]
  refine (Q.cartanExponents_diagGL ?_).trans hd
  simp only [Units.coe_map, MonoidHom.coe_ofClass, hd]
  exact (g.monotone_cartanExponents (R := P.integers)).const_mul (Int.natCast_nonneg e)

/-- Completion preserves the ordered Smith type of every invertible matrix over `F`. -/
@[simp] theorem cartanExponents_completionEmbedding (g : GL (Fin n) F) :
    (GeneralLinearGroup.map (P.completionEmbedding : F →+* P.Completion) g).cartanExponents
      P.completionPlace.integers = g.cartanExponents P.integers := by
  simpa using P.cartanExponents_map_of_ord P.completionPlace
    (P.completionEmbedding : F →+* P.Completion) (e := 1)
    (fun x ↦ by simp [P.ord_completionEmbedding]) g

variable [Algebra k k'] [Algebra F E] [Algebra k E] [IsScalarTower k k' E]
  [IsScalarTower k F E] [Algebra.IsIntegral F E] (k)

/-- For an algebraic extension of function fields the scaling factor is the ramification
index of the place upstairs. -/
theorem cartanExponents_algebraMap_restrict (g : GL (Fin n) F) :
    (GeneralLinearGroup.map (algebraMap F E) g).cartanExponents Q.integers =
      fun i ↦ (Q.ramificationIdx F : ℤ) * g.cartanExponents (Q.restrict k F).integers i :=
  cartanExponents_map_of_ord _ _ _ (Q.ord_algebraMap_restrict k F) g

end TauCeti.Place
