/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Basic
public import TauCeti.RingTheory.DifferentialPolynomial.Screening
import Mathlib.Tactic.LinearCombination

/-!
# The Miura transformation for `PGL₂`-opers and its screening derivation

Let `B` be a commutative ring with a derivation `D`. The connection `D + [[-u, 0], [1, u]]` is a
`PGL₂`-oper whose flag is transversal to a second flag preserved by the connection, and its
canonical form is `D + [[0, q], [1, 0]]` with `q = u² - u'`. This formula is the *Miura
transformation*. The upper unitriangular gauge transformations between two such connections are
given by the solutions `t` of the Riccati equation `t' = 2 u t - t²`. To first order in `t` this is
the equation `t' = 2 u t`, and `y = 2 u` changes to `y - 2 t`. So the infinitesimal gauge
transformations are described by the screening derivation of the differential polynomials in `y`
attached to the `1 × 1` Cartan matrix `[2]`.

We show that a differential polynomial in `y` is killed by the screening derivation exactly when its
value at `y = 2 u` depends only on the oper, as a differential polynomial in the coordinate `q`. The
latter is unique, so the Miura transformation identifies the differential polynomials on
`PGL₂`-opers with the kernel of the screening derivation.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.miuraMatrix u`: the matrix `[[-u, 0], [1, u]]`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.matrixGauge_miuraMatrix_eq_iff`: the upper unitriangular gauge
  transformations between two matrices of this form.
* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_miuraMatrix_eq_operTangent_iff`: the canonical
  form has the coordinate `u² - u'`.
* `TauCeti.ProjectiveGeneralLinear.lift_kerScreeningEquiv`: the isomorphism of the differential
  polynomials with the kernel of the screening derivation is the Miura transformation.
* `TauCeti.ProjectiveGeneralLinear.screening_eq_zero_iff_existsUnique`: the kernel of the screening
  derivation consists of the differential polynomials in the coordinate of the oper.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced Mathematics
  103, Cambridge University Press (2007), §8.2, in particular Proposition 8.2.3.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.ProjectiveGeneralLinear

open DifferentialPolynomial

universe u v

section Miura

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- The connection matrix `[[-u, 0], [1, u]]` of a `PGL₂`-oper with a transversal flag preserved by
the connection. -/
def miuraMatrix (u : B) : Matrix (Fin 2) (Fin 2) B := !![-u, 0; 1, u]

theorem miuraMatrix_def (u : B) : miuraMatrix u = !![-u, 0; 1, u] := (rfl)

@[simp]
theorem miuraMatrix_apply_zero_zero (u : B) : miuraMatrix u 0 0 = -u := by simp [miuraMatrix_def]

@[simp]
theorem miuraMatrix_apply_zero_one (u : B) : miuraMatrix u 0 1 = 0 := by simp [miuraMatrix_def]

@[simp]
theorem miuraMatrix_apply_one_zero (u : B) : miuraMatrix u 1 0 = 1 := by simp [miuraMatrix_def]

@[simp]
theorem miuraMatrix_apply_one_one (u : B) : miuraMatrix u 1 1 = u := by simp [miuraMatrix_def]

@[simp]
theorem map_miuraMatrix {C F : Type*} [CommRing C] [FunLike F B C] [RingHomClass F B C] (f : F)
    (u : B) : (miuraMatrix u).map f = miuraMatrix (f u) := by
  simp [← Matrix.ext_iff, Fin.forall_fin_two]

/-- The connection with matrix `[[-u, 0], [1, u]]` is an oper. -/
theorem isOper_tangentOfMatrix_miuraMatrix (u : B) :
    IsOper (tangentOfMatrix (R := R) 2 (miuraMatrix u)) :=
  isOper_tangentOfMatrix_two_iff.2 (by simp)

variable (D : Derivation R B B)

/-- The matrix `[[1, t], [0, 1]]` is a gauge transformation from `[[-u, 0], [1, u]]` to
`[[-v, 0], [1, v]]` exactly when `v = u - t` and `t` solves the Riccati equation
`t' = 2 u t - t²`. -/
theorem matrixGauge_miuraMatrix_eq_iff {u v t : B} :
    D.matrixGauge (GL2Borel.mk 1 1 t) (miuraMatrix u) = miuraMatrix v ↔
      v = u - t ∧ D t = 2 * u * t - t ^ 2 := by
  rw [D.matrixGauge_GL2Borel_mk, miuraMatrix_def, miuraMatrix_def, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, inv_one,
    Units.val_one, D.map_one_eq_zero, one_mul, mul_one, mul_zero, zero_add, add_zero, sub_zero,
    sub_neg_eq_add, true_and]
  constructor
  · rintro ⟨⟨h, h'⟩, -⟩
    exact ⟨by linear_combination h, by linear_combination -h'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨by ring, by linear_combination -h⟩, rfl⟩

/-- **The Miura transformation.** If `2` is not a zero divisor in `B`, then the oper with matrix
`[[-u, 0], [1, u]]` has the canonical form `D + [[0, q], [1, 0]]` with `q = u² - u'`, and no
other. -/
theorem exists_pointGauge_miuraMatrix_eq_operTangent_iff (h2 : IsLeftRegular (2 : B)) {u q : B} :
    (∃ g ∈ GL2Borel B, D.pointGauge (pointOfMatrix 2 g) (tangentOfMatrix 2 (miuraMatrix u)) =
      operTangent R q) ↔ q = u ^ 2 - D u := by
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨s, x, hx⟩ := exists_pointOfMatrix_GL2Borel_mk_eq (R := R) hg
    rw [← hx, pointGauge_pointOfMatrix_tangentOfMatrix,
      tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff] at h
    obtain ⟨hs, hx, hq⟩ := h
    obtain rfl : s = 1 := Units.ext (by simpa using hs.symm)
    obtain rfl : x = u := h2 (by simpa [two_mul] using hx)
    simpa using hq
  · rintro rfl
    refine ⟨GL2Borel.mk 1 1 u, GL2Borel.mk_mem _ _ _, ?_⟩
    rw [pointGauge_pointOfMatrix_tangentOfMatrix,
      tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff]
    simp [two_mul]

end Miura

section Screening

variable {k : Type u} [CommRing k] [Invertible (2 : k)] {A : Matrix Unit Unit k}

/-- The generator of the kernel of the screening derivation attached to a `1 × 1` matrix has the
value `u² - u'` at `y = 2 u`. -/
@[simp]
theorem lift_screeningKerGen_unit {B : Type v} [CommRing B] [Algebra k B] (D : Derivation k B B)
    (u : B) :
    lift D (fun _ ↦ 2 * u) (screeningKerGen A () ()) = u ^ 2 - D u := by
  have h2 : algebraMap k B ⅟2 * 2 = 1 := by
    rw [← map_ofNat (algebraMap k B) 2, ← map_mul, invOf_mul_self, map_one]
  have hC (a : k) : lift D (fun _ : Unit ↦ 2 * u) (C a) = algebraMap k B a := AlgHom.commutes _ a
  have hD : D (2 * u) = 2 * D u := by rw [two_mul, map_add, two_mul]
  rw [screeningKerGen_self, map_sub, map_pow, map_mul, map_mul, hC, lift_X, lift_X]
  simp only [Function.iterate_zero, id_eq, Function.iterate_one, hD]
  linear_combination (u ^ 2 * (algebraMap k B ⅟2 * 2 + 1) - D u) * h2

variable [HasUniqueDiv k]

/-- The isomorphism of the differential polynomials in one indeterminate with the kernel of the
screening derivation is the Miura transformation: the value of `kerScreeningEquiv Q` at `y = 2 u` is
the value of `Q` at `u² - u'`. -/
theorem lift_kerScreeningEquiv (hA : A () () = 2) {B : Type v} [CommRing B] [Algebra k B]
    (D : Derivation k B B) (u : B) (Q : DifferentialPolynomial k Unit) :
    lift D (fun _ ↦ 2 * u) (kerScreeningEquiv hA Q : DifferentialPolynomial k Unit) =
      lift D (fun _ ↦ u ^ 2 - D u) Q := by
  rw [coe_kerScreeningEquiv_apply, map_lift _ _ (lift_deriv D _)]
  exact congr(lift D $(funext fun _ ↦ lift_screeningKerGen_unit D u) Q)

/-- **Differential polynomials on `PGL₂`-opers are the kernel of the screening derivation.** A
differential polynomial `P` is killed by the screening derivation attached to the Cartan matrix
`[2]` exactly when there is a differential polynomial `Q` such that, for every connection with
matrix `[[-u, 0], [1, u]]` and with canonical form `[[0, q], [1, 0]]`, the value of `P` at `y = 2 u`
is the value of `Q` at `q`. Then `Q` is unique. -/
theorem screening_eq_zero_iff_existsUnique (hA : A () () = 2) {P : DifferentialPolynomial k Unit} :
    screening A () P = 0 ↔
      ∃! Q : DifferentialPolynomial k Unit, ∀ (B : Type u) [CommRing B] [Algebra k B]
        (D : Derivation k B B) (u q : B),
        (∃ g ∈ GL2Borel B, D.pointGauge (pointOfMatrix 2 g) (tangentOfMatrix 2 (miuraMatrix u)) =
          operTangent k q) → lift D (fun _ ↦ 2 * u) P = lift D (fun _ ↦ q) Q := by
  have hreg (B : Type u) [CommRing B] [Algebra k B] : IsLeftRegular (2 : B) := by
    simpa only [map_ofNat] using
      ((isUnit_of_invertible (2 : k)).map (algebraMap k B)).isRegular.left
  -- The universal case is `B` the differential polynomials and `u = y / 2`.
  have huniv {Q} (hQ : ∀ (B : Type u) [CommRing B] [Algebra k B] (D : Derivation k B B) (u q : B),
      (∃ g ∈ GL2Borel B, D.pointGauge (pointOfMatrix 2 g) (tangentOfMatrix 2 (miuraMatrix u)) =
        operTangent k q) → lift D (fun _ ↦ 2 * u) P = lift D (fun _ ↦ q) Q) :
      (kerScreeningEquiv hA Q : DifferentialPolynomial k Unit) = P := by
    have h := hQ _ (deriv k Unit) (C ⅟2 * X ((), 0)) _
      ((exists_pointGauge_miuraMatrix_eq_operTangent_iff _ (hreg _)).2 rfl)
    have hX : (fun _ ↦ 2 * (C ⅟2 * X ((), 0)) : Unit → DifferentialPolynomial k Unit) =
        fun j ↦ X (j, 0) := by
      funext
      rw [← mul_assoc, ← map_ofNat C 2, ← C_mul, mul_invOf_self, C_1, one_mul]
    rw [← lift_kerScreeningEquiv hA, hX, lift_X_zero] at h
    exact h.symm
  constructor
  · intro hP
    obtain ⟨Q, hQ⟩ := (kerScreeningEquiv hA).surjective ⟨P, Derivation.mem_kerSubalgebra.2 hP⟩
    refine ⟨Q, fun B _ _ D u q hq ↦ ?_, fun Q' hQ' ↦ ?_⟩
    · rw [(exists_pointGauge_miuraMatrix_eq_operTangent_iff D (hreg B)).1 hq,
        ← lift_kerScreeningEquiv hA, hQ]
    · exact (kerScreeningEquiv hA).injective ((Subtype.ext (huniv hQ')).trans hQ.symm)
  · rintro ⟨Q, hQ, -⟩
    exact Derivation.mem_kerSubalgebra.1 (huniv hQ ▸ SetLike.coe_mem _)

end Screening

end TauCeti.ProjectiveGeneralLinear
