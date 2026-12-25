/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Adjugate.Line
public import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.NormalizedAction.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.ProjectiveZeros
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.NumberTheory.BinaryQuadraticForm.QuadraticMap

/-!
# Integrality of the inverse transform by a determinant-`p` matrix

Let `p` be prime, `M` an integral two-by-two matrix of determinant `p` and `Q` an integral binary
quadratic form. Over `ℚ`, `M⁻¹ = p⁻¹ adj(M)`, so the normalized inverse transform is
`M⁻¹ · Q = p⁻¹ (Q ∘ adj(M)ᵀ)`: its value at `(x, y)` is `Q(adj(M)ᵀ (x, y)) / p`. It is therefore
integral exactly when `Q` vanishes modulo `p` on the image of `adj(M)ᵀ` modulo `p`, which is the
line `Matrix.adjugateLine` of `Mᵀ` modulo `p`. This is the integrality test for the coefficients
`a(M⁻¹ · Q)` that a determinant-`p` Hecke coset contributes to a Fourier expansion.

## Main results

* `TauCeti.BinaryQuadraticForm.exists_map_eq_normalizedAction_inv_iff`: `M⁻¹ · Q` is integral if
  and only if the adjugate line of `Mᵀ` modulo `p` is a projective zero of `Q` modulo `p`.

## References

Calegari–Geraghty, *Minimal modularity lifting for nonregular symplectic representations*
(2020), Lemma 8.3 and its proof, p. 58 (internal pagination).
-/

public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace TauCeti.BinaryQuadraticForm

variable {p : ℕ}

section CompAdjugate

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The form `Q ∘ adj(A)ᵀ`, the binary form of the quadratic map `v ↦ Q(adj(A)ᵀ v)` in the
standard basis. For integral `A` and `Q`, its coefficients are `p` times those of `A⁻¹ · Q` when
`det A = p`. -/
private noncomputable def compAdjugate (Q : BinaryQuadraticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    BinaryQuadraticForm R :=
  (Q.toQuadraticMap.comp (adjugate A)ᵀ.mulVecLin).toBinaryQuadraticForm (Pi.basisFun R (Fin 2))

/-- The value of `Q ∘ adj(A)ᵀ` at `(x, y)` is the value of `Q` at `adj(A)ᵀ (x, y)`. -/
private theorem eval_compAdjugate (Q : BinaryQuadraticForm R) (A : Matrix (Fin 2) (Fin 2) R)
    (x y : R) : (compAdjugate Q A).eval x y = Q.toQuadraticMap ((adjugate A)ᵀ *ᵥ ![x, y]) := by
  rw [compAdjugate, QuadraticMap.eval_toBinaryQuadraticForm, QuadraticMap.comp_apply,
    mulVecLin_apply]
  congr 2
  ext i
  fin_cases i <;> simp

/-- Forming `Q ∘ adj(A)ᵀ` commutes with mapping the coefficients along a ring homomorphism. -/
private theorem map_compAdjugate (φ : R →+* S) (Q : BinaryQuadraticForm R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    (compAdjugate Q A).map φ = compAdjugate (Q.map φ) (A.map φ) := by
  ext <;> simp [compAdjugate, QuadraticMap.polar, trace_fin_two, ← eval_map]

end CompAdjugate

/-- Over `ℚ`, `p • (A⁻¹ · Q) = Q ∘ adj(A)ᵀ` for an integral matrix `A` of determinant `p`: as
`M⁻¹ = p⁻¹ adj(M)`, the value of `M⁻¹ · Q` at `v` is `p Q(p⁻¹ adj(M)ᵀ v) = p⁻¹ Q(adj(M)ᵀ v)`. -/
private theorem smul_normalizedAction_inv (Q : BinaryQuadraticForm ℤ)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = p) (hp : p ≠ 0) {M : GL (Fin 2) ℚ}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.castRingHom ℚ)) :
    (p : ℚ) • (Q.map (Int.castRingHom ℚ)).normalizedAction M⁻¹ =
      (compAdjugate Q A).map (Int.castRingHom ℚ) := by
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hdet : (M : Matrix (Fin 2) (Fin 2) ℚ).det = p := by
    rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hA, map_natCast]
  have hinv : ((M⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (p : ℚ)⁻¹ • adjugate (A.map (Int.castRingHom ℚ)) := by
    rw [GeneralLinearGroup.coe_inv, inv_def, hdet, Ring.inverse_eq_inv', hM]
  rw [map_compAdjugate]
  apply eval_injective
  funext x y
  -- write both sides with `Q` as a quadratic map, which is homogeneous of degree two
  rw [eval_smul', eval_normalizedAction, ← toQuadraticMap_apply, eval_compAdjugate]
  -- `M⁻¹ = p⁻¹ adj(A)` scales the argument by `p⁻¹`, and `det M⁻¹ = p⁻¹`
  rw [hinv, transpose_smul, smul_mulVec, QuadraticMap.map_smul]
  simp only [map_inv, inv_inv, GeneralLinearGroup.val_det_apply, hdet, smul_eq_mul]
  field_simp

/-- Reducing `Q ∘ adj(A)ᵀ` modulo `p` and evaluating at `(s, t)` evaluates `Q` modulo `p` at
`adj(A)ᵀ (s, t)`. -/
private theorem eval_compAdjugate_map (Q : BinaryQuadraticForm ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (s t : ZMod p) :
    ((compAdjugate Q A).map (Int.castRingHom (ZMod p))).eval s t =
      (Q.map (Int.castRingHom (ZMod p))).eval
        ((adjugate (A.map (Int.castRingHom (ZMod p)))ᵀ *ᵥ ![s, t]) 0)
        ((adjugate (A.map (Int.castRingHom (ZMod p)))ᵀ *ᵥ ![s, t]) 1) := by
  rw [map_compAdjugate, eval_compAdjugate, toQuadraticMap_apply, adjugate_transpose]

/-- **Integrality of `M⁻¹ · Q`.** Let `A` be an integral matrix of prime determinant `p`, `M` its
image in `GL(2, ℚ)`, and `Q` an integral binary quadratic form. Then the normalized transform
`M⁻¹ · Q` is integral exactly when `Q` modulo `p` vanishes on the image of `adj(A)ᵀ` modulo `p`,
the adjugate line of `Aᵀ` modulo `p` (which is defined by `Matrix.map_ne_zero_of_det_eq` and
`Matrix.det_map_eq_zero_of_det_eq`). -/
theorem exists_map_eq_normalizedAction_inv_iff [Fact p.Prime] (Q : BinaryQuadraticForm ℤ)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = p) {M : GL (Fin 2) ℚ}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.castRingHom ℚ)) :
    (∃ P : BinaryQuadraticForm ℤ, P.map (Int.castRingHom ℚ) =
        (Q.map (Int.castRingHom ℚ)).normalizedAction M⁻¹) ↔
      (A.map (Int.castRingHom (ZMod p)))ᵀ.adjugateLine
          (transpose_eq_zero.not.mpr (map_ne_zero_of_det_eq (Fact.out : p.Prime).one_lt hA))
          ((det_transpose _).trans (det_map_eq_zero_of_det_eq hA)) ∈
        (Q.map (Int.castRingHom (ZMod p))).projectiveZeros := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  have key := smul_normalizedAction_inv Q hA hp0 hM
  set R := compAdjugate Q A
  -- Step 1: `M⁻¹ · Q = p⁻¹ R` is integral exactly when `p` divides every coefficient of `R`.
  have hint : (∃ P : BinaryQuadraticForm ℤ, P.map (Int.castRingHom ℚ) =
      (Q.map (Int.castRingHom ℚ)).normalizedAction M⁻¹) ↔
        R.map (Int.castRingHom (ZMod p)) = 0 := by
    have hF : (Q.map (Int.castRingHom ℚ)).normalizedAction M⁻¹ =
        (p : ℚ)⁻¹ • R.map (Int.castRingHom ℚ) := by
      rw [← key, smul_smul, inv_mul_cancel₀ hpQ, one_smul]
    have hcoeff (n r : ℤ) : (n : ℚ) = (p : ℚ)⁻¹ * r ↔ r = p * n := by
      rw [eq_inv_mul_iff_mul_eq₀ hpQ]
      exact_mod_cast eq_comm
    rw [hF]
    simp only [BinaryQuadraticForm.ext_iff, map_a, map_b, map_c, smul_a', smul_b', smul_c',
      smul_eq_mul, Int.coe_castRingHom, zero_a, zero_b, zero_c,
      ZMod.intCast_zmod_eq_zero_iff_dvd, hcoeff]
    constructor
    · rintro ⟨P, ha, hb, hc⟩
      exact ⟨⟨P.a, ha⟩, ⟨P.b, hb⟩, ⟨P.c, hc⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
      exact ⟨⟨a, b, c⟩, ha, hb, hc⟩
  -- Step 2: `R` modulo `p` is `Q` modulo `p` composed with `adj(A)ᵀ`, so it vanishes exactly
  -- when `Q` modulo `p` vanishes on the image of `adj(A)ᵀ`.
  rw [hint, mem_projectiveZeros, submodule_adjugateLine]
  constructor
  · rintro hR _ ⟨w, rfl⟩
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [mulVecLin_apply, hw, ← eval_compAdjugate_map, hR, eval_zero]
  · intro h
    apply eval_injective
    funext s t
    rw [eval_compAdjugate_map, eval_zero]
    exact h _ ⟨![s, t], mulVecLin_apply _ _⟩

end TauCeti.BinaryQuadraticForm
