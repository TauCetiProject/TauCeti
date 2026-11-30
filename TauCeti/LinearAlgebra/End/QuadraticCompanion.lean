/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# The companion operator of a quadratic with operator coefficients

For endomorphisms `T` and `U` of a module `M`, the companion operator
`C (x, y) = (T x + U y, -x)` on `M × M` is the block operator `[[T, U], [-1, 0]]`. It is a root
of the quadratic `X² - T X + U` with coefficients acting diagonally on `M × M`:
`C² = diag(T) ∘ C - diag(U)`, with `diag(T)` applied after `C`; in this order no commutation
between `T` and `U` is needed. The operator `C` is invertible exactly when `U` is, the inverse
being `(x, y) ↦ (-y, U⁻¹ x + U⁻¹ (T y))`, again with no commutation hypothesis.

Its eigenvectors are graphs: for an invertible endomorphism `ξ`, the vectors `z` with
`C z = (ξ z.1, ξ z.2)` are those of the form `(f, -ξ⁻¹ f)` with `T f = ξ f + U (ξ⁻¹ f)`. When the
quadratic splits as `(X - a)(X - b)` with commuting `a` and `b`, the companion operator satisfies
`(C - diag(a)) (C - diag(b)) = 0`.

This is the operator through which Boxer, Calegari, Gee and Pilloni double ordinary forms of
weight two on Hilbert–Siegel varieties: with `T` the Klingen operator and `U` the second `U`
operator at a place above `p`, the doubling map `(f, g) ↦ f + Z g` intertwines `C` with the
Iwahori operator, and the eigenvector description above turns an eigenvector of `C` in its kernel
into an eigenform `f` with `T f = ξ f + ξ⁻¹ U f`.

## Main declarations

* `Module.End.quadraticCompanion T U`: the operator `(x, y) ↦ (T x + U y, -x)` on `M × M`.
* `Module.End.quadraticCompanion_sq`: `C² = diag(T) ∘ C - diag(U)`.
* `Module.End.commute_prodMap_quadraticCompanion_iff`: `diag(S)` commutes with `C` exactly when
  `S` commutes with `T` and `U`.
* `Module.End.quadraticCompanion_sub_prodMap_mul_sub_prodMap`: if `a + b = T`, `a b = U` and
  `a`, `b` commute, then `(C - diag(a)) (C - diag(b)) = 0`.
* `Module.End.quadraticCompanionUnit`: for a unit `U`, the companion operator as a unit, with
  inverse `(x, y) ↦ (-y, U⁻¹ x + U⁻¹ (T y))`.
* `Module.End.isUnit_quadraticCompanion_iff`: `C` is invertible exactly when `U` is.
* `Module.End.quadraticCompanion_apply_eq_prodMap_apply_iff` and
  `Module.End.mem_eigenspace_quadraticCompanion_iff`: the eigenvectors of `C` for an invertible
  endomorphism, respectively an invertible scalar, are the graphs `(f, -ξ⁻¹ f)` with
  `T f = ξ f + ξ⁻¹ U f`.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Abelian surfaces over totally real fields are
  potentially modular*, Publ. Math. IHÉS 134 (2021): the matrix before Lemma 5.8.2 (p. 133) and
  its inverse in the proof of Lemma 5.8.3 (pp. 133–134).
-/

public section

namespace Module.End

open LinearMap

section Semiring

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- The companion operator `(x, y) ↦ (T x + U y, -x)` of the quadratic `X² - T X + U` on `M × M`,
the block operator `[[T, U], [-1, 0]]`. -/
def quadraticCompanion (T U : Module.End R M) : Module.End R (M × M) :=
  (T.coprod U).prod (-LinearMap.fst R M M)

/-- The companion operator sends `(x, y)` to `(T x + U y, -x)`. -/
@[simp]
theorem quadraticCompanion_apply (T U : Module.End R M) (z : M × M) :
    quadraticCompanion T U z = (T z.1 + U z.2, -z.1) :=
  (rfl)

/-- **The quadratic relation of the companion operator.** `C² = diag(T) ∘ C - diag(U)`, that is
`C² - diag(T) ∘ C + diag(U) = 0`. No commutation between `T` and `U` is needed in this order of
composition. -/
theorem quadraticCompanion_sq (T U : Module.End R M) :
    quadraticCompanion T U ^ 2 = T.prodMap T * quadraticCompanion T U - U.prodMap U := by
  ext z <;> simp [sq, sub_eq_add_neg]

/-- A diagonal operator `diag(S)` commutes with the companion operator of `T` and `U` exactly
when `S` commutes with both `T` and `U`. -/
theorem commute_prodMap_quadraticCompanion_iff {S T U : Module.End R M} :
    Commute (S.prodMap S) (quadraticCompanion T U) ↔ Commute S T ∧ Commute S U := by
  constructor
  · intro h
    refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
    · simpa using congr_arg Prod.fst (LinearMap.congr_fun h.eq (x, 0))
    · simpa using congr_arg Prod.fst (LinearMap.congr_fun h.eq (0, y))
  · rintro ⟨hT, hU⟩
    have hT' : ∀ x, S (T x) = T (S x) := LinearMap.congr_fun hT.eq
    have hU' : ∀ x, S (U x) = U (S x) := LinearMap.congr_fun hU.eq
    ext z <;> simp [hT', hU']

/-- **Factorization of the quadratic relation.** If the quadratic `X² - T X + U` splits as
`(X - a)(X - b)` with `a` and `b` commuting, then `(C - diag(a)) (C - diag(b)) = 0`. -/
theorem quadraticCompanion_sub_prodMap_mul_sub_prodMap {T U a b : Module.End R M}
    (hab : Commute a b) (hT : a + b = T) (hU : a * b = U) :
    (quadraticCompanion T U - a.prodMap a) * (quadraticCompanion T U - b.prodMap b) = 0 := by
  subst hT hU
  have hb : Commute (b.prodMap b) (quadraticCompanion (a + b) (a * b)) :=
    commute_prodMap_quadraticCompanion_iff.2
      ⟨hab.symm.add_right (Commute.refl b), hab.symm.mul_right (Commute.refl b)⟩
  rw [sub_mul, mul_sub, mul_sub, ← hb.eq, prodMap_mul, ← sq, quadraticCompanion_sq, prodMap_add,
    add_mul]
  abel

/-- For a unit `U`, the companion operator of `T` and `U` as a unit of `Module.End R (M × M)`, with
inverse `(x, y) ↦ (-y, U⁻¹ x + U⁻¹ (T y))`. -/
def quadraticCompanionUnit (T : Module.End R M) (U : (Module.End R M)ˣ) :
    (Module.End R (M × M))ˣ where
  val := quadraticCompanion T U
  inv := (-LinearMap.snd R M M).prod (↑U⁻¹ ∘ₗ (LinearMap.fst R M M + T ∘ₗ LinearMap.snd R M M))
  val_inv := by
    have h (m : M) : (U : Module.End R M) ((↑U⁻¹ : Module.End R M) m) = m := by
      rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    ext z <;> simp [h]
  inv_val := by
    have h (m : M) : (↑U⁻¹ : Module.End R M) ((U : Module.End R M) m) = m := by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    ext z <;> simp [h]

/-- The underlying endomorphism of `quadraticCompanionUnit T U` is the companion operator. -/
@[simp]
theorem coe_quadraticCompanionUnit (T : Module.End R M) (U : (Module.End R M)ˣ) :
    (quadraticCompanionUnit T U : Module.End R (M × M)) = quadraticCompanion T U :=
  (rfl)

/-- The inverse of the companion operator sends `(x, y)` to `(-y, U⁻¹ x + U⁻¹ (T y))`. -/
@[simp]
theorem quadraticCompanionUnit_inv_apply (T : Module.End R M) (U : (Module.End R M)ˣ)
    (z : M × M) :
    (↑(quadraticCompanionUnit T U)⁻¹ : Module.End R (M × M)) z =
      (-z.2, (↑U⁻¹ : Module.End R M) z.1 + (↑U⁻¹ : Module.End R M) (T z.2)) := by
  simp [quadraticCompanionUnit]

/-- The companion operator of `T` and `U` is invertible exactly when `U` is. -/
theorem isUnit_quadraticCompanion_iff {T U : Module.End R M} :
    IsUnit (quadraticCompanion T U) ↔ IsUnit U := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨quadraticCompanionUnit T h.unit, by simp⟩⟩
  rw [Module.End.isUnit_iff] at h ⊢
  refine ⟨fun y y' hy ↦ ?_, fun z ↦ ?_⟩
  · simpa using h.1 (a₁ := (0, y)) (a₂ := (0, y')) (by simp [hy])
  · obtain ⟨⟨x, y⟩, hxy⟩ := h.2 (z, 0)
    simp only [quadraticCompanion_apply, Prod.mk.injEq, neg_eq_zero] at hxy
    exact ⟨y, by simpa [hxy.2] using hxy.1⟩

/-- **Eigenvectors of the companion operator are graphs.** For an invertible endomorphism `ξ` of
`M`, `C z = (ξ z.1, ξ z.2)` exactly when `z = (f, -ξ⁻¹ f)` with `T f = ξ f + U (ξ⁻¹ f)`. -/
theorem quadraticCompanion_apply_eq_prodMap_apply_iff {T U : Module.End R M}
    (ξ : (Module.End R M)ˣ) (z : M × M) :
    quadraticCompanion T U z = (ξ : Module.End R M).prodMap ξ z ↔
      z.2 = -(↑ξ⁻¹ : Module.End R M) z.1 ∧
        T z.1 = (ξ : Module.End R M) z.1 + U ((↑ξ⁻¹ : Module.End R M) z.1) := by
  obtain ⟨f, g⟩ := z
  have hξ : ∀ m : M, (ξ : Module.End R M) ((↑ξ⁻¹ : Module.End R M) m) = m := fun m ↦ by
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  have hξ' : ∀ m : M, (↑ξ⁻¹ : Module.End R M) ((ξ : Module.End R M) m) = m := fun m ↦ by
    rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  simp only [quadraticCompanion_apply, prodMap_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hg : g = -(↑ξ⁻¹ : Module.End R M) f := by
      rw [← map_neg (↑ξ⁻¹ : Module.End R M) f, h₂, hξ']
    refine ⟨hg, ?_⟩
    rw [hg, map_neg] at h₁
    rw [← h₁]
    abel
  · rintro ⟨hg, hT⟩
    refine ⟨?_, by rw [hg, map_neg, hξ]⟩
    rw [hT, hg, map_neg]
    abel

end Semiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Eigenvectors of the companion operator for a scalar.** For a unit `ξ` of a commutative ring,
`z` is a `ξ`-eigenvector of `C` exactly when `z = (f, -ξ⁻¹ f)` with `T f = ξ f + ξ⁻¹ U f`. -/
theorem mem_eigenspace_quadraticCompanion_iff {T U : Module.End R M} (ξ : Rˣ) (z : M × M) :
    z ∈ (quadraticCompanion T U).eigenspace (ξ : R) ↔
      z.2 = -(((ξ⁻¹ : Rˣ) : R) • z.1) ∧ T z.1 = (ξ : R) • z.1 + ((ξ⁻¹ : Rˣ) : R) • U z.1 := by
  let ξ' : (Module.End R M)ˣ :=
    ⟨(ξ : R) • 1, ((ξ⁻¹ : Rˣ) : R) • 1, by simp [smul_smul], by simp [smul_smul]⟩
  have h := quadraticCompanion_apply_eq_prodMap_apply_iff (T := T) (U := U) ξ' z
  simp only [ξ', Units.inv_mk, Units.val_mk, prodMap_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_smul] at h
  rw [Module.End.mem_eigenspace_iff, Prod.smul_def, h]

end CommRing

end Module.End
