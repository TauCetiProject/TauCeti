/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameSection
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.WeightedCosetSum
import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Evaluation
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Section sums of matched data

The row and column section sums of matched data agree up to the determinant character of
an ambient matrix providing the complementary frames. A nonzero summand on either side
supplies an integral completion, which gives split integral normalizations on both sides.
Each sum then has at most one nonzero term. Neither common choices of representatives nor
compact support or tameness assumptions are required.

This is the single-term argument in `New.mem_sameSectionPairs` in
[lsernau/grh-lean, `New/Determinant/Exchange/MatchingPartners.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

open Matrix
open TauCeti (unimodularFrames mem_unimodularFrames_iff)

namespace Subring.AreMatrixPartners

/-- Split integral normalizations identify the only potentially contributing cosets. -/
private theorem frameSection_eq_of_normalizations
    {A C b a : Type*} [CommRing A] [CommSemiring C]
    [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]
    {O : Subring A} {χ : MulChar A C} {Φ : Matrix a (b ⊕ a) A → C}
    {Ψ : Matrix (b ⊕ a) b A → C} (h : O.AreMatrixPartners (χ.domRestrict O) Φ Ψ)
    (k : GL (b ⊕ a) A)
    {r : GL a A ⧸ (GeneralLinearGroup.map O.subtype).range → GL a A}
    {s : GL b A ⧸ (GeneralLinearGroup.map O.subtype).range → GL b A}
    (hr : ∀ q, QuotientGroup.mk (r q) = q) (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    let x := k⁻¹.val.toRows₂
    let y := k.val.toCols₁
    (∃ (v : GL a A) (X : Matrix a (b ⊕ a) O) (B : Matrix (b ⊕ a) a O),
      X * B = 1 ∧ X.map O.subtype = v.valᵀ * x) →
    (∃ (u : GL b A) (Y : Matrix (b ⊕ a) b O) (L : Matrix b (b ⊕ a) O),
      L * Y = 1 ∧ Y.map O.subtype = y * u.val) →
    xᵀ.frameSection r (fun g ↦ χ g.val.det) (fun Z ↦ Φ Zᵀ) =
      χ k.val.det * y.frameSection s (fun g ↦ χ g.val.det) Ψ := by
  intro x y ⟨v, X, B, hB, hX⟩ ⟨u, Y, L, hL, hY⟩
  have hΦ (Z : Matrix (b ⊕ a) a A) (hZ : Φ Zᵀ ≠ 0) :
      ∃ U ∈ unimodularFrames O (b ⊕ a) a, U.map O.subtype = Z := by
    obtain ⟨g, hg⟩ := h.row_support Zᵀ hZ
    refine ⟨g⁻¹.val.toRows₂ᵀ, mem_unimodularFrames_iff.mpr ⟨g.val.toCols₂ᵀ, ?_⟩, ?_⟩
    · -- The last rows and columns restrict the inverse identity along `Sum.inr`.
      have hg₁ : g⁻¹.val.toRows₂ * g.val.toCols₂ = 1 :=
        submatrix_mul_submatrix_eq_one Sum.inr_injective (Units.inv_mul g)
      rw [← transpose_mul, hg₁, transpose_one]
    · simpa only [transpose_map, transpose_transpose, Subring.coe_subtype] using
        congrArg transpose hg
  have hΨ (Z : Matrix (b ⊕ a) b A) (hZ : Ψ Z ≠ 0) :
      ∃ U ∈ unimodularFrames O (b ⊕ a) b, U.map O.subtype = Z := by
    obtain ⟨g, hg⟩ := h.col_support Z hZ
    -- The first rows and columns restrict the inverse identity along `Sum.inl`.
    exact ⟨g.val.toCols₁, mem_unimodularFrames_iff.mpr
      ⟨g⁻¹.val.toRows₁, submatrix_mul_submatrix_eq_one Sum.inl_injective (Units.inv_mul g)⟩, hg⟩
  have transpose_normalization (U : Matrix a (b ⊕ a) O) (w : GL a A) :
      Uᵀ.map O.subtype = xᵀ * w.val ↔ U.map O.subtype = w.valᵀ * x := by
    rw [← transpose_inj (A := U.map O.subtype), transpose_mul, transpose_transpose, ← transpose_map]
  have hXT : Xᵀ ∈ unimodularFrames O (b ⊕ a) a :=
    mem_unimodularFrames_iff.mpr ⟨Bᵀ, by rw [← transpose_mul, hB, transpose_one]⟩
  obtain ⟨X', hX'mem, hX', hrow⟩ :=
    xᵀ.exists_mem_unimodularFrames_and_frameSection_eq O.subtype_injective hr
      (fun g ↦ χ g.val.det) (fun Z ↦ Φ Zᵀ) (fun _ hq ↦ hΦ _ (right_ne_zero_of_mul hq))
      v hXT ((transpose_normalization X v).mpr hX)
  obtain ⟨B', hB'⟩ := mem_unimodularFrames_iff.mp hX'mem
  obtain ⟨Y', hY'mem, hY', hcol⟩ :=
    y.exists_mem_unimodularFrames_and_frameSection_eq O.subtype_injective hs
      (fun g ↦ χ g.val.det) Ψ (fun _ hq ↦ hΨ _ (right_ne_zero_of_mul hq))
      u (mem_unimodularFrames_iff.mpr ⟨L, hL⟩) hY
  obtain ⟨L', hL'⟩ := mem_unimodularFrames_iff.mp hY'mem
  have hX'' := (transpose_normalization X'ᵀ (r (QuotientGroup.mk v))).mp
    (by simpa only [transpose_transpose] using hX')
  have hB'' : X'ᵀ * B'ᵀ = 1 := by rw [← transpose_mul, hB', transpose_one]
  have hmatch := h.mul_apply_map_eq_of_toCols₁_eq_mul_of_toRows₂_inv_eq_mul k hL' hB'' hY' hX''
  rw [det_transpose] at hmatch
  rw [hrow, hcol, ← transpose_map]
  exact hmatch

/-- For matched data, the section sum of the last rows of `k⁻¹`, with each representative acting
on the left by its transpose, is `χ(det k)` times the section sum of the first columns of `k`.
Each sum uses a representative of every left coset modulo the corresponding integral general
linear group, weighted by `χ` of the representative's determinant. The two sets of representatives
are independent. If the blocks have no integral completion after changes of frame, all summands on
both sides vanish. -/
theorem frameSection_transpose_toRows₂_inv_eq_det_mul_frameSection_toCols₁
    {A C b a : Type*} [CommRing A] [CommSemiring C]
    [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]
    {O : Subring A} {χ : MulChar A C} {Φ : Matrix a (b ⊕ a) A → C}
    {Ψ : Matrix (b ⊕ a) b A → C} (h : O.AreMatrixPartners (χ.domRestrict O) Φ Ψ)
    (k : GL (b ⊕ a) A)
    {r : GL a A ⧸ (GeneralLinearGroup.map O.subtype).range → GL a A}
    {s : GL b A ⧸ (GeneralLinearGroup.map O.subtype).range → GL b A}
    (hr : ∀ q, QuotientGroup.mk (r q) = q) (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    k⁻¹.val.toRows₂ᵀ.frameSection r (fun g ↦ χ g.val.det) (fun Z ↦ Φ Zᵀ) =
      χ k.val.det * k.val.toCols₁.frameSection s (fun g ↦ χ g.val.det) Ψ := by
  let liftGL := GeneralLinearGroup.map O.subtype (n := b ⊕ a)
  -- `toRows₂` is definitionally `submatrix Sum.inr id`; `toCols₁` is `submatrix id Sum.inl`.
  have rows (g : GL (b ⊕ a) O) :
      (liftGL g)⁻¹.val.toRows₂ = g⁻¹.val.toRows₂.map O.subtype := by
    rw [← map_inv liftGL, GeneralLinearGroup.val_map_apply]
    exact Matrix.submatrix_map O.subtype Sum.inr id g⁻¹.val
  have cols (g : GL (b ⊕ a) O) :
      (liftGL g).val.toCols₁ = g.val.toCols₁.map O.subtype := by
    rw [GeneralLinearGroup.val_map_apply]
    exact Matrix.submatrix_map O.subtype id Sum.inl g.val
  by_cases he : ∃ g : GL (b ⊕ a) O, (liftGL g)⁻¹.val.toRows₂ * k.val.toCols₁ = 0
  · obtain ⟨g, hg⟩ := he
    obtain ⟨u, v, hu, hv⟩ := ((liftGL g).exists_toCols₁_eq_mul_and_toRows₂_inv_eq_mul_iff k).mpr hg
    -- Restrict the inverse identity to each summand to give the split normalizations.
    refine frameSection_eq_of_normalizations h k hr hs
      ⟨(GeneralLinearGroup.transposeMulEquiv a v).unop, g⁻¹.val.toRows₂, g.val.toCols₂,
        submatrix_mul_submatrix_eq_one Sum.inr_injective (Units.inv_mul g), ?_⟩
      ⟨u, g.val.toCols₁, g⁻¹.val.toRows₁,
        submatrix_mul_submatrix_eq_one Sum.inl_injective (Units.inv_mul g), (cols g).symm.trans hu⟩
    simpa only [GeneralLinearGroup.coe_unop_transposeMulEquiv, transpose_transpose] using
      (rows g).symm.trans hv
  · have hrow (q) : Φ ((r q).valᵀ * k⁻¹.val.toRows₂) = 0 := by
      by_contra hn
      obtain ⟨g, hg⟩ := h.row_support _ hn
      apply he
      refine ⟨g, ?_⟩
      rw [rows, Subring.coe_subtype, hg, Matrix.mul_assoc, k.toRows₂_inv_mul_toCols₁,
        Matrix.mul_zero]
    have hcol (q) : Ψ (k.val.toCols₁ * (s q).val) = 0 := by
      by_contra hn
      obtain ⟨g, hg⟩ := h.col_support _ hn
      apply he
      have hz := (liftGL g).toRows₂_inv_mul_toCols₁
      rw [cols, Subring.coe_subtype, hg, ← Matrix.mul_assoc] at hz
      refine ⟨g, Matrix.mul_left_injective_of_inv _ _ (Units.mul_inv (s q)) ?_⟩
      simpa only [Matrix.zero_mul] using hz
    simp only [frameSection_def, transpose_mul, transpose_transpose, hrow, hcol, mul_zero,
      finsum_zero]

end Subring.AreMatrixPartners
