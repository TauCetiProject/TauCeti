/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation

/-!
# Cyclic vectors for the lower triangular subgroup of `GL_N` inside `GL_{N+1}`

This file proves the cyclic-vector property of the lower triangular subgroup of `GL_N` acting on
the dual Weyl module coordinates of `GL_{N+1}` via `Matrix.blockSucc`, which underlies
multiplicity-at-most-one branching from `GL_{N+1}` to `GL_N`.

The proof is algebraic. Let `u` be the identity matrix with its last row replaced by ones. A
matrix `z` outside the zero locus of a certain nonzero polynomial factors as `blockSucc g * u * B`
with `g` invertible lower triangular and `B` upper triangular. As `B` rescales the evaluation
vector at `1`, the evaluation vector at `z` is a multiple of the translate by `g` of the evaluation
vector at `u`, and over an infinite field the evaluation vectors at such `z` span.

## Main results

* `TauCeti.DualWeylModule.exists_cyclic_lowerTriangular`: over any infinite field `𝕜`, there exists
  a vector `v : BoundedSSYT (N + 1) μ → 𝕜` whose translates `schurMatrix μ (blockSucc g) *ᵥ v` for
  invertible lower triangular `g : GL (Fin N) 𝕜` span the entire coordinate space.

## Provenance

The cyclic-vector theorem is `New.GL.exists_cyclic_lower_triangular` in
`src/Lib/GLn/Branching/IntegralMap.lean` of `grh-lean` (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC), revision `72fead1`, where it is stated over `ℂ` for
products of general linear groups in orthogonality form; here it holds over any infinite field and
is stated directly as a span over the lower triangular subgroup of `GL_N`.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Finset

namespace DualWeylModule

variable {N : ℕ} {μ : YoungDiagram}

/-- The matrix with the rows of `z` above row `c`, the row `r` at `c`, and the rows of the identity
matrix below `c`. -/
private def partialRows {R : Type*} [CommRing R] (z : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (r : Fin (N + 1) → R) (c : Fin (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun a d ↦ if a < c then z a d else if a = c then r d else (1 : Matrix _ _ R) a d

/-- If the matrices `partialRows z r c` with `r` the last row of `z`, respectively the row `c` of
the identity matrix, are nonsingular, then some invertible upper triangular `C` makes the last row
of `z * C` constant equal to `1` and the entries of `z * C` above the diagonal, outside the last
row, zero. -/
private theorem exists_upperTriangular_mul {𝕜 : Type*} [Field 𝕜]
    (z : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜)
    (h₁ : ∀ c, (partialRows z (z (Fin.last N)) c).det ≠ 0)
    (h₂ : ∀ c, (partialRows z ((1 : Matrix _ _ 𝕜) c) c).det ≠ 0) :
    ∃ C : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜, C.BlockTriangular id ∧ C.det ≠ 0 ∧
      (∀ c, (z * C) (Fin.last N) c = 1) ∧ ∀ a c, a < c → (z * C) a c = 0 := by
  -- The column `c` of `C` solves the linear system with matrix `partialRows z (z (last N)) c`.
  choose b hb using fun c ↦ ((partialRows z (z (Fin.last N)) c).mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (h₁ c).isUnit)) (Pi.single c 1)
  have hrow (c a : Fin (N + 1)) := congrFun (hb c) a
  have hone (a : Fin (N + 1)) (v : Fin (N + 1) → 𝕜) :
      (fun j ↦ (1 : Matrix _ _ 𝕜) a j) ⬝ᵥ v = v a := congrFun (one_mulVec v) a
  have hlow (c a : Fin (N + 1)) (h : c < a) : b c a = 0 := by
    simpa [mulVec, partialRows, h.not_gt, h.ne', hone] using hrow c a
  have htop (c a : Fin (N + 1)) (h : a < c) : z a ⬝ᵥ b c = 0 := by
    simpa [mulVec, partialRows, h, h.ne] using hrow c a
  have hlast (c : Fin (N + 1)) : z (Fin.last N) ⬝ᵥ b c = 1 := by
    simpa [mulVec, partialRows] using hrow c c
  have hdiag (c : Fin (N + 1)) (h : b c c = 0) : False := by
    have h0 : b c = 0 := (eq_zero_of_mulVec_eq_zero (h₂ c)) <| funext fun a ↦ by
      rcases lt_trichotomy a c with ha | rfl | ha
      · simpa [mulVec, partialRows, ha] using htop c a ha
      · simpa [mulVec, partialRows, hone] using h
      · simpa [mulVec, partialRows, ha.not_gt, ha.ne', hone] using hlow c a ha
    simpa [h0] using hlast c
  have hC : (Matrix.of fun a c ↦ b c a).BlockTriangular id := fun a c h ↦ hlow c a h
  refine ⟨Matrix.of fun a c ↦ b c a, hC, ?_, hlast, fun a c h ↦ htop c a h⟩
  rw [det_of_isUpperTriangular hC]
  exact prod_ne_zero_iff.2 fun c _ ↦ hdiag c

/-- A ring homomorphism maps `partialRows` entrywise. -/
private theorem map_partialRows {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (r : Fin (N + 1) → R) (c : Fin (N + 1)) :
    f.mapMatrix (partialRows z r c) = partialRows (z.map f) (f ∘ r) c := by
  ext a d
  simp only [partialRows, RingHom.mapMatrix_apply, map_apply, of_apply]
  split_ifs <;> simp [Matrix.one_apply, apply_ite f]

/-- The matrix `partialRows z r c` is the identity if `z` has the rows of the identity matrix above
`c` and `r` is its row `c`. -/
private theorem partialRows_eq_one {R : Type*} [CommRing R]
    {z : Matrix (Fin (N + 1)) (Fin (N + 1)) R} {r : Fin (N + 1) → R} {c : Fin (N + 1)}
    (hz : ∀ a < c, z a = (1 : Matrix _ _ R) a) (hr : r = (1 : Matrix _ _ R) c) :
    partialRows z r c = 1 := by
  ext a d
  rcases lt_trichotomy a c with ha | rfl | ha
  · simp [partialRows, ha, hz a ha]
  · simp [partialRows, hr]
  · simp [partialRows, ha.not_gt, ha.ne']

/-- Outside the zero locus of some nonzero polynomial, a matrix is nonsingular and satisfies the
hypotheses of `exists_upperTriangular_mul`. -/
private theorem exists_polynomial_det_partialRows (𝕜 : Type*) [Field 𝕜] (N : ℕ) :
    ∃ P : MvPolynomial (Fin (N + 1) × Fin (N + 1)) 𝕜, P ≠ 0 ∧
      ∀ z : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜, eval (fun p ↦ z p.1 p.2) P ≠ 0 →
        z.det ≠ 0 ∧ (∀ c, (partialRows z (z (Fin.last N)) c).det ≠ 0) ∧
          ∀ c, (partialRows z ((1 : Matrix _ _ 𝕜) c) c).det ≠ 0 := by
  let X := mvPolynomialX (Fin (N + 1)) (Fin (N + 1)) 𝕜
  let P₁ (c : Fin (N + 1)) := (partialRows X (X (Fin.last N)) c).det
  let P₂ (c : Fin (N + 1)) := (partialRows X ((1 : Matrix _ _ _) c) c).det
  have hX (z : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) : X.map (eval fun p ↦ z p.1 p.2) = z := by
    ext a c; exact eval_X _
  have hP₁ (z c) : eval (fun p ↦ z p.1 p.2) (P₁ c) =
      (partialRows z (z (Fin.last N)) c).det := by
    rw [RingHom.map_det, map_partialRows, hX]
    exact congrArg (fun r ↦ (partialRows z r c).det) (congrFun (hX z) (Fin.last N))
  have hP₂ (z c) : eval (fun p ↦ z p.1 p.2) (P₂ c) =
      (partialRows z ((1 : Matrix _ _ 𝕜) c) c).det := by
    rw [RingHom.map_det, map_partialRows, hX]
    congr 2
    ext d
    simp [Matrix.one_apply, apply_ite (eval _)]
  -- Each factor takes the value `1` at some matrix.
  have h₁ (c) : P₁ c ≠ 0 := fun h ↦ by
    have h1 := hP₁ (Matrix.updateRow 1 (Fin.last N) ((1 : Matrix _ _ 𝕜) c)) c
    rw [h, map_zero, partialRows_eq_one (fun a ha ↦ updateRow_ne (ha.trans_le c.le_last).ne)
      updateRow_self, det_one] at h1
    exact zero_ne_one h1
  have h₂ (c) : P₂ c ≠ 0 := fun h ↦ by
    have h1 := hP₂ 1 c
    rw [h, map_zero, partialRows_eq_one (fun _ _ ↦ rfl) rfl, det_one] at h1
    exact zero_ne_one h1
  refine ⟨X.det * ((∏ c, P₁ c) * ∏ c, P₂ c), mul_ne_zero (det_mvPolynomialX_ne_zero _ _)
    (mul_ne_zero (prod_ne_zero_iff.2 fun c _ ↦ h₁ c) (prod_ne_zero_iff.2 fun c _ ↦ h₂ c)),
    fun z hz ↦ ?_⟩
  simp only [map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff, hP₁, hP₂, mem_univ,
    true_implies, RingHom.map_det, RingHom.mapMatrix_apply, hX] at hz
  exact hz

/-- Let `u` be the identity matrix with its last row replaced by ones. Under the hypotheses of
`exists_upperTriangular_mul`, a nonsingular matrix `z` is `blockSucc g * u * B` with `g` invertible
lower triangular and `B` upper triangular. -/
private theorem exists_eq_blockSucc_mul_mul {𝕜 : Type*} [Field 𝕜]
    (z : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) (hz : z.det ≠ 0)
    (h₁ : ∀ c, (partialRows z (z (Fin.last N)) c).det ≠ 0)
    (h₂ : ∀ c, (partialRows z ((1 : Matrix _ _ 𝕜) c) c).det ≠ 0) :
    ∃ (g : GL (Fin N) 𝕜) (B : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜),
      (g : Matrix (Fin N) (Fin N) 𝕜)ᵀ.BlockTriangular id ∧ B.BlockTriangular id ∧
      z = blockSucc (g : Matrix (Fin N) (Fin N) 𝕜) *
        Matrix.updateRow 1 (Fin.last N) (fun _ ↦ 1) * B := by
  obtain ⟨C, hC, hCdet, hlast, habove⟩ := exists_upperTriangular_mul z h₁ h₂
  let w := (z * C).submatrix Fin.castSucc Fin.castSucc
  have hw : z * C = blockSucc w * Matrix.updateRow 1 (Fin.last N) (fun _ ↦ 1) := by
    ext a c
    rw [Matrix.mul_apply (M := blockSucc w), Fin.sum_univ_castSucc]
    induction a using Fin.lastCases with
    | last => simp [hlast]
    | cast i =>
      induction c using Fin.lastCases with
      | last => simp [Fin.castSucc_ne_last, habove _ _ (Fin.castSucc_lt_last i)]
      | cast j => simp [w, Fin.castSucc_ne_last, Matrix.one_apply]
  have hwdet : w.det ≠ 0 := fun h ↦ mul_ne_zero hz hCdet <| by
    rw [← det_mul, hw, det_mul, det_blockSucc, h, zero_mul]
  have := invertibleOfIsUnitDet C hCdet.isUnit
  refine ⟨.mkOfDetNeZero w hwdet, C⁻¹, fun i j h ↦ ?_,
    blockTriangular_inv_of_blockTriangular hC, ?_⟩
  · simpa [w] using habove j.castSucc i.castSucc (Fin.castSucc_lt_castSucc_iff.2 h)
  · rw [Matrix.GeneralLinearGroup.val_mkOfDetNeZero, ← hw, mul_inv_cancel_right_of_invertible]

/-- Over any infinite field `𝕜`, there exists a vector `v : BoundedSSYT (N + 1) μ → 𝕜` whose
translates `schurMatrix μ (blockSucc g) *ᵥ v` for invertible lower triangular `g : GL (Fin N) 𝕜`
span the entire coordinate space. -/
theorem exists_cyclic_lowerTriangular {𝕜 : Type*} [Field 𝕜] [Infinite 𝕜] :
    ∃ v : BoundedSSYT (N + 1) μ → 𝕜,
      Submodule.span 𝕜 (Set.range fun g :
        {g : GL (Fin N) 𝕜 // (g : Matrix (Fin N) (Fin N) 𝕜)ᵀ.BlockTriangular id} ↦
        schurMatrix μ (blockSucc (g.val : Matrix (Fin N) (Fin N) 𝕜)) *ᵥ v) = ⊤ := by
  -- If the first column is too long, there is no tableau and the coordinate space is zero.
  by_cases hμ : μ.colLen 0 ≤ N + 1; swap
  · have := BoundedSSYT.isEmpty_of_lt_colLen (not_le.mp hμ)
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨P, hP, hdet⟩ := exists_polynomial_det_partialRows 𝕜 N
  -- The evaluation vectors off the zero locus of `P` span; each is a multiple of a translate.
  refine ⟨evalVector μ hμ (Matrix.updateRow 1 (Fin.last N) fun _ ↦ 1), top_le_iff.1 <|
    (span_range_evalVector_eq_top μ hμ (s := fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ)
      hP).ge.trans (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨⟨x, -, hx⟩, rfl⟩
  obtain ⟨hz, h₁, h₂⟩ := hdet (Matrix.of fun a b ↦ x (a, b)) hx
  obtain ⟨g, B, hg, hB, h⟩ := exists_eq_blockSucc_mul_mul _ hz h₁ h₂
  simp only [h]
  rw [← Matrix.mul_one (_ * _ * B), ← schurMatrix_mulVec_evalVector, schurMatrix_mul,
    ← mulVec_mulVec, schurMatrix_mulVec_evalVector_one_of_blockTriangular μ hμ hB, mulVec_smul,
    schurMatrix_mulVec_evalVector, Matrix.mul_one, ← schurMatrix_mulVec_evalVector]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩)

end DualWeylModule

end TauCeti
