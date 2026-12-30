/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
public import TauCeti.NumberTheory.BinaryQuadraticForm.QuadraticMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# Normalized change of variables for binary quadratic forms

`TauCeti.BinaryQuadraticForm.normalizedAction` pulls back along the transpose of an
invertible matrix and divides by its determinant. It uses `QuadraticMap.toBinaryQuadraticForm`
to read the coefficients of the resulting quadratic map in the standard basis.
The changes compose in matrix multiplication order and preserve the discriminant over any
commutative ring, without a hypothesis on `2`. Scalar matrices act trivially
(`TauCeti.BinaryQuadraticForm.normalizedAction_scalar`), so `M` and `u M` give the same change of
variables for every unit `u`, and over `ℤ` the changes preserve the content and hence
`p`-primitivity. For a subgroup `Γ` of `SL(2, R)`,
`TauCeti.BinaryQuadraticForm.normalizedOrbitRel Γ` is equivalence of forms under the normalized
action of `Γ`, the equivalence by which coefficient functions on binary forms are made
covariant.

## References

Calegari–Geraghty, *Minimal modularity lifting for nonregular symplectic representations*
(2020), §8.2, pp. 56–57 (internal pagination), use `M · Q = (det M)⁻¹ M Q Mᵀ` for the
action on Fourier indices.
-/

public section

open Matrix Module
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

variable {R : Type*} [CommRing R]

/-- The normalized pullback of `Q` along `Mᵀ`, scaled by the inverse of `M.det`. -/
noncomputable def normalizedAction (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    BinaryQuadraticForm R :=
  let t := (M : Matrix (Fin 2) (Fin 2) R)ᵀ.mulVecLin
  (↑(M.det⁻¹) : R) • (Q.toQuadraticMap.comp t).toBinaryQuadraticForm (Pi.basisFun R (Fin 2))

/-- Evaluation after normalized change of variables is evaluation at `Mᵀ v`, divided by
`M.det`. -/
@[simp] theorem eval_normalizedAction (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) (x y : R) :
    (Q.normalizedAction M).eval x y =
      (↑(M.det⁻¹) : R) * Q.eval (((M : Matrix (Fin 2) (Fin 2) R)ᵀ *ᵥ ![x, y]) 0)
        (((M : Matrix (Fin 2) (Fin 2) R)ᵀ *ᵥ ![x, y]) 1) := by
  have hv : x • Pi.basisFun R (Fin 2) 0 + y • Pi.basisFun R (Fin 2) 1 = ![x, y] := by
    ext i
    fin_cases i <;> simp [Pi.basisFun_apply]
  rw [normalizedAction, eval_smul', QuadraticMap.eval_toBinaryQuadraticForm, hv]
  rw [QuadraticMap.comp_apply, mulVecLin_apply, toQuadraticMap_apply]

/-- The identity matrix fixes every binary quadratic form under normalized change of variables. -/
@[simp] theorem normalizedAction_one (Q : BinaryQuadraticForm R) : Q.normalizedAction 1 = Q := by
  apply eval_injective
  funext x y
  simp only [eval_normalizedAction, map_one, inv_one, Units.val_one, one_mul,
    transpose_one, one_mulVec, cons_val_zero, cons_val_one]

/-- Changing variables first by `N` and then by `M` is the change by `M * N`. -/
theorem normalizedAction_mul (Q : BinaryQuadraticForm R) (M N : GL (Fin 2) R) :
    Q.normalizedAction (M * N) = (Q.normalizedAction N).normalizedAction M := by
  apply eval_injective
  funext x y
  let v := (M : Matrix (Fin 2) (Fin 2) R)ᵀ *ᵥ ![x, y]
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simp only [eval_normalizedAction, transpose_mul,
    ← mulVec_mulVec, map_mul, _root_.mul_inv_rev, Units.val_mul]
  rw [hv]
  ac_rfl

/-- The `x²` coefficient is the form evaluated on the first row, divided by the determinant. -/
@[simp] theorem normalizedAction_a (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).a = (↑(M.det⁻¹) : R) *
      (Q.a * M 0 0 ^ 2 + Q.b * M 0 0 * M 0 1 + Q.c * M 0 1 ^ 2) := by
  rw [← eval_one_zero, eval_normalizedAction]
  simp [mulVec, dotProduct, Fin.sum_univ_two, eval_def]

/-- The `y²` coefficient is the form evaluated on the second row, divided by the determinant. -/
@[simp] theorem normalizedAction_c (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).c = (↑(M.det⁻¹) : R) *
      (Q.a * M 1 0 ^ 2 + Q.b * M 1 0 * M 1 1 + Q.c * M 1 1 ^ 2) := by
  rw [← eval_zero_one, eval_normalizedAction]
  simp [mulVec, dotProduct, Fin.sum_univ_two, eval_def]

/-- The `xy` coefficient is the polar form on the two rows, divided by the determinant. -/
@[simp] theorem normalizedAction_b (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).b = (↑(M.det⁻¹) : R) *
      (2 * Q.a * M 0 0 * M 1 0 +
        Q.b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) +
        2 * Q.c * M 0 1 * M 1 1) := by
  have h := Q.eval_normalizedAction M 1 1
  rw [eval_def (Q.normalizedAction M)] at h
  simp only [one_pow, mul_one, normalizedAction_a, normalizedAction_c, eval_def, mulVec,
    dotProduct, Fin.sum_univ_two, transpose_apply, cons_val_zero, cons_val_one] at h
  linear_combination h

/-- On determinant-one matrices, normalized change of variables is the existing action by
the inverse transpose. -/
theorem normalizedAction_coe_specialLinearGroup (Q : BinaryQuadraticForm R) (γ : SL(2, R)) :
    Q.normalizedAction (γ : GL (Fin 2) R) = (SpecialLinearGroup.transpose γ)⁻¹ • Q := by
  apply eval_injective
  funext x y
  simp [eval_normalizedAction, eval_smul, mulVec, dotProduct, Fin.sum_univ_two,
    SpecialLinearGroup.coe_transpose, adjugate_fin_two, sub_eq_add_neg]

/-- After extending scalars, normalized change of variables by a determinant-one matrix acts
by the image of its inverse transpose. -/
theorem normalizedAction_mapGL {S : Type*} [CommRing S] [Algebra R S]
    (Q : BinaryQuadraticForm S) (γ : SL(2, R)) :
    Q.normalizedAction (SpecialLinearGroup.mapGL S γ) =
      SpecialLinearGroup.map (algebraMap R S) γ.transpose⁻¹ • Q := by
  have hGL : SpecialLinearGroup.mapGL S γ =
      (SpecialLinearGroup.map (algebraMap R S) γ : GL (Fin 2) S) := by
    apply GeneralLinearGroup.ext
    intro i j
    simp only [SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.coe_GL_coe_matrix]
  have htranspose : (SpecialLinearGroup.map (algebraMap R S) γ).transpose =
      SpecialLinearGroup.map (algebraMap R S) γ.transpose := by
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_transpose, SpecialLinearGroup.map_apply_coe,
      Matrix.transpose_map]
  rw [hGL, normalizedAction_coe_specialLinearGroup, htranspose, map_inv]

/-- Normalized change of variables by an invertible matrix preserves `Q.discrim`. -/
@[simp] theorem discrim_normalizedAction (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).discrim = Q.discrim := by
  have hdet : (↑(M.det⁻¹) : R) * (M : Matrix (Fin 2) (Fin 2) R).det = 1 := by
    rw [← GeneralLinearGroup.val_det_apply, Units.inv_mul]
  rw [det_fin_two] at hdet
  simp only [discrim_def, discrim, normalizedAction_a, normalizedAction_b, normalizedAction_c]
  linear_combination (Q.b ^ 2 - 4 * Q.a * Q.c) * congr($hdet ^ 2)

/-- Mapping the coefficients along a ring homomorphism commutes with normalized change of
variables, through the entrywise map of invertible matrices. -/
@[simp] theorem map_normalizedAction {S : Type*} [CommRing S] (φ : R →+* S)
    (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).map φ = (Q.map φ).normalizedAction (GeneralLinearGroup.map φ M) := by
  have hdet : (↑((GeneralLinearGroup.map φ M).det⁻¹) : S) = φ ↑(M.det⁻¹) := by
    simp [GeneralLinearGroup.map_det]
  ext <;> simp [hdet, GeneralLinearGroup.map_apply, map_ofNat]

/-- Extending scalars commutes with normalized change of variables by a determinant-one matrix
`δ`: over `S`, the form `δ · P` is the change of variables of `P` by the image of `δ` in
`GL(2, S)`. -/
theorem map_normalizedAction_coe_specialLinearGroup {S : Type*} [CommRing S] [Algebra R S]
    (P : BinaryQuadraticForm R) (δ : SL(2, R)) :
    (P.normalizedAction (δ : GL (Fin 2) R)).map (algebraMap R S) =
      (P.map (algebraMap R S)).normalizedAction (SpecialLinearGroup.mapGL S δ) := by
  rw [map_normalizedAction, ← SpecialLinearGroup.toGL_map, SpecialLinearGroup.mapGL,
    MonoidHom.comp_apply]

/-- Casting integer coefficients commutes with normalized change of variables by a
determinant-one matrix `δ`: over `S`, the form `δ · P` is the change of variables of `P` by the
image of `δ` in `GL(2, S)`. -/
theorem map_intCast_normalizedAction_coe_specialLinearGroup {S : Type*} [CommRing S]
    (P : BinaryQuadraticForm ℤ) (δ : SL(2, ℤ)) :
    (P.normalizedAction (δ : GL (Fin 2) ℤ)).map (Int.castRingHom S) =
      (P.map (Int.castRingHom S)).normalizedAction (SpecialLinearGroup.mapGL S δ) := by
  rw [← algebraMap_int_eq, map_normalizedAction_coe_specialLinearGroup]

/-- The zero form is fixed by every normalized change of variables. -/
@[simp] theorem zero_normalizedAction (M : GL (Fin 2) R) :
    (0 : BinaryQuadraticForm R).normalizedAction M = 0 := by
  ext <;> simp

/-- Changing variables by `M` and then by `M⁻¹` gives back the form. -/
@[simp] theorem normalizedAction_normalizedAction_inv (Q : BinaryQuadraticForm R)
    (M : GL (Fin 2) R) : (Q.normalizedAction M).normalizedAction M⁻¹ = Q := by
  rw [← normalizedAction_mul, inv_mul_cancel, normalizedAction_one]

/-- Changing variables by `M⁻¹` and then by `M` gives back the form. -/
@[simp] theorem normalizedAction_inv_normalizedAction (Q : BinaryQuadraticForm R)
    (M : GL (Fin 2) R) : (Q.normalizedAction M⁻¹).normalizedAction M = Q := by
  rw [← normalizedAction_mul, mul_inv_cancel, normalizedAction_one]

/-- A normalized change of variables only vanishes on the zero form. -/
@[simp] theorem normalizedAction_eq_zero_iff {Q : BinaryQuadraticForm R} {M : GL (Fin 2) R} :
    Q.normalizedAction M = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zero_normalizedAction M⟩
  rw [← Q.normalizedAction_normalizedAction_inv M, h, zero_normalizedAction]

/-- **Scalar matrices act trivially.** The normalized change of variables by `u I₂` is the
identity: the pullback along `u I₂` multiplies the form by `u²`, which the determinant `u²`
divides out. -/
@[simp] theorem normalizedAction_scalar (Q : BinaryQuadraticForm R) (u : Rˣ) :
    Q.normalizedAction (GeneralLinearGroup.scalar (Fin 2) u) = Q := by
  have hu : (↑u⁻¹ : R) ^ 2 * ↑u ^ 2 = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  ext <;> simp [GeneralLinearGroup.coe_scalar]
  · linear_combination Q.a * hu
  · linear_combination Q.b * hu
  · linear_combination Q.c * hu

/-- Rescaling the matrix by a unit does not change the normalized change of variables. -/
@[simp] theorem normalizedAction_scalar_mul (Q : BinaryQuadraticForm R) (u : Rˣ)
    (M : GL (Fin 2) R) :
    Q.normalizedAction (GeneralLinearGroup.scalar (Fin 2) u * M) = Q.normalizedAction M := by
  rw [normalizedAction_mul, normalizedAction_scalar]

/-- A conjugate `x (u I₂) x⁻¹` of a scalar matrix acts trivially, being the scalar matrix
itself. -/
@[simp] theorem normalizedAction_mul_scalar_mul_inv (Q : BinaryQuadraticForm R) (x : GL (Fin 2) R)
    (u : Rˣ) : Q.normalizedAction (x * GeneralLinearGroup.scalar (Fin 2) u * x⁻¹) = Q := by
  rw [← GeneralLinearGroup.scalar_commute, mul_inv_cancel_right, normalizedAction_scalar]

/-- **The content is invariant under integral changes of variables.** For `M ∈ GL(2, ℤ)`, the
form `M · Q` has the content of `Q`: a natural number `n` divides either content exactly when the
reduction modulo `n` of the form vanishes, and `M` acts invertibly modulo `n`. -/
@[simp] theorem content_normalizedAction (Q : BinaryQuadraticForm ℤ) (M : GL (Fin 2) ℤ) :
    (Q.normalizedAction M).content = Q.content := by
  have h (n : ℕ) : n ∣ (Q.normalizedAction M).content ↔ n ∣ Q.content := by
    rw [← map_eq_zero_iff_dvd_content, ← map_eq_zero_iff_dvd_content, map_normalizedAction,
      normalizedAction_eq_zero_iff]
  exact Nat.dvd_antisymm ((h _).mp dvd_rfl) ((h _).mpr dvd_rfl)

-- This is not a `@[simp]` lemma: simp proves it from `isPPrimitive_iff_not_dvd_content` and
-- `content_normalizedAction`.
/-- **`p`-primitivity is invariant under integral changes of variables.** For `M ∈ GL(2, ℤ)`, the
form `M · Q` is `p`-primitive exactly when `Q` is. -/
theorem isPPrimitive_normalizedAction_iff {Q : BinaryQuadraticForm ℤ} {p : ℕ}
    {M : GL (Fin 2) ℤ} : (Q.normalizedAction M).IsPPrimitive p ↔ Q.IsPPrimitive p := by
  rw [isPPrimitive_iff_map_ne_zero, isPPrimitive_iff_map_ne_zero, map_normalizedAction,
    Ne, normalizedAction_eq_zero_iff]

section OrbitRel

/-- **Equivalence of forms under a subgroup `Γ` of `SL(2, R)`.** The form `P` is related to `P'`
when a normalized change of variables by an element of `Γ` takes `P` to `P'`. On `SL(2, R)` the
normalized action is the action by the inverse transpose
(`TauCeti.BinaryQuadraticForm.normalizedAction_coe_specialLinearGroup`), so these classes are
the orbits of the transposed group, not of `Γ` itself, under the action `γ • f = f ∘ γ⁻¹`. -/
def normalizedOrbitRel (Γ : Subgroup SL(2, R)) : Setoid (BinaryQuadraticForm R) where
  r P P' := ∃ γ ∈ Γ, P.normalizedAction (γ : GL (Fin 2) R) = P'
  iseqv :=
    { refl P := ⟨1, Γ.one_mem, by rw [map_one, normalizedAction_one]⟩
      symm := fun ⟨γ, hγ, h⟩ ↦ ⟨γ⁻¹, Γ.inv_mem hγ, by
        rw [← h, ← normalizedAction_mul, ← map_mul, inv_mul_cancel, map_one,
          normalizedAction_one]⟩
      trans := fun ⟨γ, hγ, h⟩ ⟨δ, hδ, h'⟩ ↦ ⟨δ * γ, Γ.mul_mem hδ hγ, by
        rw [map_mul, normalizedAction_mul, h, h']⟩ }

variable {Γ : Subgroup SL(2, R)} {P P' : BinaryQuadraticForm R}

/-- `P` is `Γ`-equivalent to `P'` when `γ · P = P'` for some `γ ∈ Γ`. -/
theorem normalizedOrbitRel_iff :
    normalizedOrbitRel Γ P P' ↔ ∃ γ ∈ Γ, P.normalizedAction (γ : GL (Fin 2) R) = P' :=
  Iff.rfl

/-- A form is `Γ`-equivalent to its normalized change of variables by any element of `Γ`. -/
theorem normalizedOrbitRel_normalizedAction {γ : SL(2, R)} (hγ : γ ∈ Γ) :
    normalizedOrbitRel Γ P (P.normalizedAction (γ : GL (Fin 2) R)) :=
  ⟨γ, hγ, rfl⟩

open scoped Pointwise in
/-- **Changing variables transports equivalence to the conjugate subgroup.** For `σ ∈ SL(2, R)`,
the forms `σ · X` and `σ · Y` are `Γ`-equivalent exactly when `X` and `Y` are
`σ⁻¹ Γ σ`-equivalent: `γ σ · X = σ · Y` means `(σ⁻¹ γ σ) · X = Y`. -/
theorem normalizedOrbitRel_normalizedAction_normalizedAction_iff {σ : SL(2, R)}
    {X Y : BinaryQuadraticForm R} :
    normalizedOrbitRel Γ (X.normalizedAction (σ : GL (Fin 2) R))
        (Y.normalizedAction (σ : GL (Fin 2) R)) ↔
      normalizedOrbitRel (ConjAct.toConjAct σ⁻¹ • Γ) X Y := by
  have hmem {γ : SL(2, R)} : γ ∈ ConjAct.toConjAct σ⁻¹ • Γ ↔ σ * γ * σ⁻¹ ∈ Γ := by
    simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]
  have hconj (γ : SL(2, R)) : X.normalizedAction ((σ⁻¹ * γ * σ : SL(2, R)) : GL (Fin 2) R) =
      ((X.normalizedAction σ).normalizedAction γ).normalizedAction (σ : GL (Fin 2) R)⁻¹ := by
    rw [map_mul, map_mul, map_inv, normalizedAction_mul, normalizedAction_mul]
  rw [normalizedOrbitRel_iff, normalizedOrbitRel_iff]
  constructor
  · rintro ⟨γ, hγ, h⟩
    refine ⟨σ⁻¹ * γ * σ, hmem.mpr (by simpa [mul_assoc] using hγ), ?_⟩
    rw [hconj, h, normalizedAction_normalizedAction_inv]
  · rintro ⟨η, hη, rfl⟩
    refine ⟨σ * η * σ⁻¹, hmem.mp hη, ?_⟩
    rw [← normalizedAction_mul, ← normalizedAction_mul, ← map_mul, ← map_mul]
    congr 2
    group

/-- `Γ`-equivalent forms have the same discriminant. -/
theorem discrim_eq_of_normalizedOrbitRel (h : normalizedOrbitRel Γ P P') :
    P'.discrim = P.discrim := by
  obtain ⟨γ, -, rfl⟩ := h
  exact discrim_normalizedAction P γ

/-- For the whole group `SL(2, R)`, `Γ`-equivalence under the normalized action is equivalence
under the action `γ • f = f ∘ γ⁻¹`, since transposition is a bijection of `SL(2, R)`. -/
theorem normalizedOrbitRel_top :
    normalizedOrbitRel (⊤ : Subgroup SL(2, R)) =
      MulAction.orbitRel SL(2, R) (BinaryQuadraticForm R) := by
  ext P P'
  rw [normalizedOrbitRel_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, -, rfl⟩
    refine ⟨γ.transpose, ?_⟩
    rw [normalizedAction_coe_specialLinearGroup, smul_inv_smul]
  · rintro ⟨γ, rfl⟩
    refine ⟨γ.transpose, trivial, ?_⟩
    have hγ : γ.transpose.transpose = γ := Subtype.ext (transpose_transpose _)
    rw [normalizedAction_coe_specialLinearGroup, hγ, inv_smul_smul]

end OrbitRel

end TauCeti.BinaryQuadraticForm
