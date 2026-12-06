/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.Analysis.ExteriorPower.Nonarchimedean
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Integral representatives of frames over nonarchimedean fields

Right multiplication by a change of basis takes a full-column-rank matrix over a product of
nonarchimedean fields to a frame with a left inverse over the product of the rings of integers.
The change of basis is unique modulo right multiplication by an integral invertible matrix.
This singles out one coset in a sum over changes of basis whose summand is supported on
integral unimodular frames.

The local normalization is used by `New.exists_isCommonCosetRep` in the construction of
`New.localSection` in
[lsernau/grh-lean, `New/Determinant/Exchange/MatchingPartners.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

open scoped Matrix
open TauCeti

namespace Matrix.GeneralLinearGroup

variable {R S n k : Type*} [CommRing R] [CommRing S] [Fintype n] [Fintype k] [DecidableEq k]

/-- A change of column basis between two unimodular frames over `R`, computed over a larger
ring `S`, is already invertible over `R`. -/
theorem mem_range_map_of_unimodularFrames {f : R →+* S} (hf : Function.Injective f)
    {A B : Matrix n k R} (hA : A ∈ unimodularFrames R n k) (hB : B ∈ unimodularFrames R n k)
    {g : GL k S} (h : A.map f * (g : Matrix k k S) = B.map f) :
    g ∈ (map (n := k) f).range := by
  obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hA
  obtain ⟨M, hM⟩ := mem_unimodularFrames_iff.mp hB
  have hL' : L.map f * A.map f = 1 := by
    rw [← Matrix.map_mul, hL, Matrix.map_one f (map_zero f) (map_one f)]
  have hM' : M.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, hM, Matrix.map_one f (map_zero f) (map_one f)]
  have hg : (L * B).map f = (g : Matrix k k S) := by
    rw [Matrix.map_mul, ← h, ← Matrix.mul_assoc, hL', Matrix.one_mul]
  have hginv : (M * A).map f = (↑g⁻¹ : Matrix k k S) := by
    have hinv : B.map f * (↑g⁻¹ : Matrix k k S) = A.map f := by
      rw [← h, Matrix.mul_assoc, g.mul_inv, Matrix.mul_one]
    rw [Matrix.map_mul, ← hinv, ← Matrix.mul_assoc, hM', Matrix.one_mul]
  exact (mem_range_map_iff_of_injective hf).2
    ⟨fun i j ↦ ⟨(L * B) i j, congrFun₂ hg i j⟩,
      fun i j ↦ ⟨(M * A) i j, congrFun₂ hginv i j⟩⟩

/-- Once one change of column basis `g` makes `X` a unimodular frame over `R`, the other changes
that do so are precisely the elements of the left coset `g GL(k, R)`. -/
theorem exists_mul_eq_map_unimodularFrames_iff_quotient_eq
    {f : R →+* S} (hf : Function.Injective f)
    {X : Matrix n k S} {A : Matrix n k R} (hA : A ∈ unimodularFrames R n k)
    {g g' : GL k S} (hg : X * (g : Matrix k k S) = A.map f) :
    (∃ B ∈ unimodularFrames R n k, X * (g' : Matrix k k S) = B.map f) ↔
      (g' : GL k S ⧸ (map (n := k) f).range) = g := by
  rw [eq_comm, QuotientGroup.eq]
  constructor
  · rintro ⟨B, hB, hB'⟩
    refine mem_range_map_of_unimodularFrames hf hA hB (g := g⁻¹ * g') ?_
    rw [← hg, Units.val_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X,
      g.mul_inv, Matrix.mul_one, hB']
  · rintro ⟨u, hu⟩
    refine ⟨A * (u : Matrix k k R), mem_unimodularFrames_iff.mpr ?_, ?_⟩
    · obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hA
      exact ⟨(↑u⁻¹ : Matrix k k R) * L, by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, u.inv_mul]⟩
    · have hgu : g * map f u = g' := by rw [hu, ← mul_assoc, mul_inv_cancel, one_mul]
      have hmap : (u : Matrix k k R).map f = (map f u : Matrix k k S) := by
        ext i j
        simp
      rw [Matrix.map_mul, hmap, ← hg, Matrix.mul_assoc, ← Units.val_mul, hgu]

end Matrix.GeneralLinearGroup

namespace Matrix

variable {K n : Type*} [NormedField K] [IsUltrametricDist K] [Fintype n] {p : ℕ}

/-- Over a nonarchimedean normed field, a matrix with independent columns is a change of
column basis away from a matrix with a left inverse over the closed unit ball. -/
theorem exists_mul_eq_map_unimodularFrames {X : Matrix n (Fin p) K}
    (hX : LinearIndependent K X.col) :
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
    -- `NormedField.toAbsoluteValue` uses the field norm.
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
    have hp : Xᵀ.submatrix id e = P := (rfl)
    simp [hp, Matrix.nonsing_inv_mul _ hu, Matrix.map_one]
  refine ⟨g, A, mem_unimodularFrames_iff.mpr ⟨(1 : Matrix n n _).submatrix e id, ?_⟩, hA.symm⟩
  simpa using (one_submatrix_mul e (Equiv.refl n) A).trans hminor

end Matrix

namespace Matrix

variable {ι n : Type*} [Fintype n] {p : ℕ} (K : ι → Type*)
  [∀ w, NormedField (K w)] [∀ w, IsUltrametricDist (K w)]

/-- Over a product of nonarchimedean normed fields, a matrix with a left inverse has precisely
one coset of changes of column basis that yield a unimodular frame over the product of the
rings of integers. In particular the property does not depend on the representative. -/
theorem existsUnique_unimodularFrame_coset {X : Matrix n (Fin p) (∀ w, K w)}
    (hX : X ∈ unimodularFrames (∀ w, K w) n (Fin p)) :
    let O := fun w ↦ Subring.unitClosedBall (K w)
    let f : (∀ w, O w) →+* (∀ w, K w) :=
      RingHom.pi fun w ↦ (O w).subtype.comp (Pi.evalRingHom (fun w ↦ O w) w)
    ∃! q : GL (Fin p) (∀ w, K w) ⧸ (GeneralLinearGroup.map f).range,
      ∀ g : GL (Fin p) (∀ w, K w), (g : GL (Fin p) (∀ w, K w) ⧸ _) = q ↔
        ∃ A ∈ unimodularFrames (∀ w, O w) n (Fin p),
          X * (g : Matrix (Fin p) (Fin p) (∀ w, K w)) = A.map f := by
  classical
  intro O f
  obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hX
  have hcol (w : ι) : LinearIndependent (K w) (X.map (Pi.evalRingHom K w)).col := by
    let ev := Pi.evalRingHom K w
    have hl : L.map ev * X.map ev = 1 := by
      rw [← Matrix.map_mul, hL, Matrix.map_one ev (map_zero ev) (map_one ev)]
    apply Matrix.mulVec_injective_iff.mp
    refine Function.LeftInverse.injective (g := (L.map ev).mulVec) fun v ↦ ?_
    rw [Matrix.mulVec_mulVec, hl, Matrix.one_mulVec]
  choose a A hA ha using fun w ↦ exists_mul_eq_map_unimodularFrames (hcol w)
  choose B hB using fun w ↦ mem_unimodularFrames_iff.mp (hA w)
  let U : Matrix n (Fin p) (∀ w, O w) := Matrix.of fun i j w ↦ A w i j
  let V : Matrix (Fin p) n (∀ w, O w) := Matrix.of fun i j w ↦ B w i j
  have hVU : V * U = 1 := by
    refine Matrix.ext fun i j ↦ funext fun w ↦ ?_
    by_cases h : i = j <;>
      simpa [U, V, Matrix.mul_apply, Finset.sum_apply, Matrix.one_apply, h] using
        congrFun₂ (hB w) i j
  let g := (GeneralLinearGroup.piEquiv K).symm a
  have heval (w : ι) : GeneralLinearGroup.map (Pi.evalRingHom K w) g = a w := by
    rw [← GeneralLinearGroup.piEquiv_apply_eq_map_eval, MulEquiv.apply_symm_apply]
  have hg : X * (g : Matrix (Fin p) (Fin p) (∀ w, K w)) = U.map f := by
    refine Matrix.ext fun i j ↦ funext fun w ↦ ?_
    have he (v b : Fin p) : (g : Matrix (Fin p) (Fin p) (∀ w, K w)) v b w =
        (a w : Matrix (Fin p) (Fin p) (K w)) v b := by
      have h := congrArg (fun u : GL (Fin p) (K w) ↦ u.val v b) (heval w)
      simpa only [GeneralLinearGroup.map_apply, Pi.evalRingHom_apply] using h
    simpa [Matrix.mul_apply, Finset.sum_apply, he, U, f] using congrFun₂ (ha w) i j
  have hf : Function.Injective f := by
    intro u v huv
    funext w
    exact Subtype.ext (congrFun huv w)
  have hU : U ∈ unimodularFrames (∀ w, O w) n (Fin p) := ⟨V, hVU⟩
  refine ⟨g, fun g' ↦ (GeneralLinearGroup.exists_mul_eq_map_unimodularFrames_iff_quotient_eq
    hf hU (g' := g') hg).symm, ?_⟩
  rintro q hq
  exact ((hq g).mpr ⟨U, hU, hg⟩).symm

end Matrix
