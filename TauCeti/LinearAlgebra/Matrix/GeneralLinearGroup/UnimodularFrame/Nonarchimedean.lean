/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Coset
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.Analysis.ExteriorPower.Nonarchimedean
import TauCeti.Data.Matrix.Mul

/-!
# Integral representatives of frames over nonarchimedean fields

Right multiplication by a change of basis takes a full-column-rank matrix over a
nonarchimedean normed field to a frame with a left inverse over the closed unit ball. Over a
product of such fields, a matrix with a left inverse admits such a change of basis componentwise.
The changes of basis that work form a unique coset modulo the image of the integral general
linear group.

## Main results

* `TauCeti.exists_mul_eq_map_unimodularFrames`: local normalization by a maximal minor.
* `TauCeti.existsUnique_unimodularFrames_coset`: the unique normalizing coset over a product.

## Formalization source

The normalization is used by `New.exists_isCommonCosetRep` in the construction of
`New.localSection` in [grh-lean][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

open Matrix

namespace TauCeti

variable {n : Type*} [Fintype n] {p : ℕ}

/-- Over a nonarchimedean normed field, a matrix with independent columns is a change of
column basis away from a matrix with a left inverse over the closed unit ball. -/
theorem exists_mul_eq_map_unimodularFrames {K : Type*} [NormedField K] [IsUltrametricDist K]
    {X : Matrix n (Fin p) K} (hX : LinearIndependent K X.col) :
    ∃ (g : GL (Fin p) K) (A : Matrix n (Fin p) (Subring.unitClosedBall K)),
      A ∈ unimodularFrames (Subring.unitClosedBall K) n (Fin p) ∧
        X * (g : Matrix (Fin p) (Fin p) K) = A.map (Subring.unitClosedBall K).subtype := by
  classical
  let : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  obtain ⟨e, he, -, hnorm⟩ :=
    (NormedField.toAbsoluteValue K).exists_pivot_inv_mul_le_one (row_transpose X ▸ hX)
  let P := Xᵀ.submatrix id e
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr he
  have hinv : IsUnit P⁻¹ᵀ := (isUnit_transpose _).mpr
    (isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu))
  let g : GL (Fin p) K := hinv.unit
  have hmul : X * (g : Matrix (Fin p) (Fin p) K) = (P⁻¹ * Xᵀ)ᵀ := by
    rw [hinv.unit_spec, transpose_mul, transpose_transpose]
  have hbound (i : n) (j : Fin p) : ‖(X * (g : Matrix (Fin p) (Fin p) K)) i j‖ ≤ 1 := by
    rw [hmul, transpose_apply]
    exact hnorm j i
  let A : Matrix n (Fin p) (Subring.unitClosedBall K) := of fun i j ↦
    ⟨(X * (g : Matrix (Fin p) (Fin p) K)) i j, Subring.mem_unitClosedBall.mpr (hbound i j)⟩
  have hA : A.map (Subring.unitClosedBall K).subtype = X * (g : Matrix (Fin p) (Fin p) K) :=
    Matrix.ext fun _ _ ↦ rfl
  have hminor : A.submatrix e id = 1 := by
    apply Matrix.map_injective (Subring.unitClosedBall K).subtype_injective
    dsimp only
    rw [← submatrix_map, hA, hmul, ← transpose_submatrix,
      submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    have hp : Xᵀ.submatrix id e = P := rfl
    simp [hp, Matrix.nonsing_inv_mul _ hu, Matrix.map_one]
  refine ⟨g, A, mem_unimodularFrames_iff.mpr ⟨(1 : Matrix n n _).submatrix e id, ?_⟩, hA.symm⟩
  simpa using (one_submatrix_mul e (Equiv.refl n) A).trans hminor

variable {ι : Type*} {K : ι → Type*} [∀ w, NormedField (K w)] [∀ w, IsUltrametricDist (K w)]

/-- Over a product of nonarchimedean normed fields, a matrix with a left inverse has precisely
one coset of changes of column basis that yield a unimodular frame over the product of the
closed unit balls. In particular the property does not depend on the representative. -/
theorem existsUnique_unimodularFrames_coset {X : Matrix n (Fin p) (∀ w, K w)}
    (hX : X ∈ unimodularFrames (∀ w, K w) n (Fin p)) :
    ∃! q : GL (Fin p) (∀ w, K w) ⧸ (GeneralLinearGroup.map (RingHom.pi fun w ↦
        (Subring.unitClosedBall (K w)).subtype.comp (Pi.evalRingHom _ w))).range,
      ∀ g : GL (Fin p) (∀ w, K w), (g : GL (Fin p) (∀ w, K w) ⧸ _) = q ↔
        ∃ A ∈ unimodularFrames (∀ w, Subring.unitClosedBall (K w)) n (Fin p),
          X * (g : Matrix (Fin p) (Fin p) (∀ w, K w)) = A.map (RingHom.pi fun w ↦
            (Subring.unitClosedBall (K w)).subtype.comp (Pi.evalRingHom _ w)) := by
  classical
  let O := fun w ↦ Subring.unitClosedBall (K w)
  let f : (∀ w, O w) →+* (∀ w, K w) :=
    RingHom.pi fun w ↦ (O w).subtype.comp (Pi.evalRingHom (fun v ↦ ↥(O v)) w)
  obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hX
  have hcol (w : ι) : LinearIndependent (K w) (X.map (Pi.evalRingHom K w)).col := by
    let ev := Pi.evalRingHom K w
    apply Matrix.mulVec_injective_iff.mp
    refine Function.LeftInverse.injective (g := (L.map ev).mulVec) fun v ↦ ?_
    rw [Matrix.mulVec_mulVec, L.map_mul_map_eq_one ev hL, Matrix.one_mulVec]
  choose a A hA ha using fun w ↦ exists_mul_eq_map_unimodularFrames (hcol w)
  choose B hB using fun w ↦ mem_unimodularFrames_iff.mp (hA w)
  let U : Matrix n (Fin p) (∀ w, O w) := Matrix.piEquiv.symm A
  let V : Matrix (Fin p) n (∀ w, O w) := Matrix.piEquiv.symm B
  have hVU : V * U = 1 := by
    refine Matrix.ext fun i j ↦ funext fun w ↦ ?_
    by_cases h : i = j <;>
      simpa [U, V, Matrix.mul_apply, Finset.sum_apply, Matrix.one_apply, h] using
        congrFun₂ (hB w) i j
  let g := (GeneralLinearGroup.piEquiv K).symm a
  have hg : X * (g : Matrix (Fin p) (Fin p) (∀ w, K w)) = U.map f := by
    refine Matrix.ext fun i j ↦ funext fun w ↦ ?_
    simpa [Matrix.mul_apply, Finset.sum_apply, g, U, f] using congrFun₂ (ha w) i j
  have hf : Function.Injective f := by
    intro u v huv
    funext w
    exact Subtype.ext (congrFun huv w)
  have hU : U ∈ unimodularFrames (∀ w, O w) n (Fin p) := ⟨V, hVU⟩
  refine ⟨g, fun g' ↦ (exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk
    hf hU (g' := g') hg).symm, ?_⟩
  rintro q hq
  exact ((hq g).mpr ⟨U, hU, hg⟩).symm

end TauCeti
