/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.SaturatedLattice
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.NumberTheory.NumberField.CMField.OrthogonalComplement
import TauCeti.NumberTheory.NumberField.Global.Adeles.SaturatedLattice.Primitive

/-!
# Discriminants of orthogonal saturated adelic lattices

For the standard Hermitian form over a CM field, complementary orthogonal subspaces
have the same saturated lattice discriminant in any unitary translate of the integral
lattice. Integral bases of the translated saturations are primitive, so Jacobi's
complementary determinant identity has relative index one.

This is the discriminant comparison used in `New.Filling.siegel_lemma` in
[lsernau/grh-lean, `New/Spanning/RemainingTerms/SiegelLemma.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/RemainingTerms/SiegelLemma.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing MatrixGroups

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {κ : Type*} [Fintype κ]

/-- Orthogonality of two rational subspaces persists on their adelic scalar extensions. -/
private theorem conjTranspose_mul_eq_zero_of_col_mem_saturatedLattice
    {ι α β : Type*} {U W : Submodule E (κ → E)} {H : Matrix ι κ 𝔸ᶠ[E]}
    {B : Matrix κ α 𝔸ᶠ[E]} {C : Matrix κ β 𝔸ᶠ[E]}
    (horth : ∀ x ∈ U, ∀ y ∈ W, (complexConj E ∘ x) ⬝ᵥ y = 0)
    (hB : ∀ j, B.col j ∈ saturatedLattice U H) (hC : ∀ j, C.col j ∈ saturatedLattice W H) :
    Bᴴ * C = 0 := by
  let b := Module.finBasis E U
  let c := Module.finBasis E W
  let X : Matrix κ (Fin (Module.finrank E U)) E := of fun i j ↦ (b j : κ → E) i
  let Y : Matrix κ (Fin (Module.finrank E W)) E := of fun i j ↦ (c j : κ → E) i
  let a := algebraMap E 𝔸ᶠ[E]
  have hX : ∀ j, ∃ v, X.map a *ᵥ v = B.col j := by
    intro j
    have hj := (mem_saturatedLattice.1 (hB j)).1
    rw [U.span_image_algebraMap_eq_range_mulVecLin b, LinearMap.mem_range] at hj
    exact hj
  have hY : ∀ j, ∃ v, Y.map a *ᵥ v = C.col j := by
    intro j
    have hj := (mem_saturatedLattice.1 (hC j)).1
    rw [W.span_image_algebraMap_eq_range_mulVecLin c, LinearMap.mem_range] at hj
    exact hj
  choose u hu using hX
  choose v hv using hY
  have hBeq : X.map a * of (fun i j ↦ u j i) = B := funext₂ fun i j ↦ congrFun (hu j) i
  have hCeq : Y.map a * of (fun i j ↦ v j i) = C := funext₂ fun i j ↦ congrFun (hv j) i
  have hXY : (X.map a)ᴴ * Y.map a = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    simpa only [Matrix.mul_apply, conjTranspose_apply, map_apply, X, Y, of_apply, dotProduct,
      Function.comp_apply, map_sum, map_mul, map_zero, Matrix.zero_apply, a,
      ← finiteAdeleConj_apply, finiteAdeleConj_algebraMap] using
      congrArg a (horth (b i) (b i).property (c j) (c j).property)
  rw [← hBeq, ← hCeq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X.map a)ᴴ,
    hXY, Matrix.zero_mul, Matrix.mul_zero]

/-- In a unitary translate of the integral lattice, complementary orthogonal subspaces
have equal saturated lattice discriminants. Orthogonality uses the standard Hermitian form. -/
theorem latticeDiscriminant_saturatedLattice_eq_of_orthogonal [DecidableEq κ]
    {U W : Submodule E (κ → E)} {H : Matrix κ κ 𝔸ᶠ[E]} (hH : Hᴴ * H = 1)
    (horth : ∀ x ∈ U, ∀ y ∈ W, (complexConj E ∘ x) ⬝ᵥ y = 0)
    (hdim : Module.finrank E W + Module.finrank E U = Fintype.card κ) :
    latticeDiscriminant (Module.finrank E U) (saturatedLattice U H) =
      latticeDiscriminant (Module.finrank E W) (saturatedLattice W H) := by
  classical
  obtain ⟨x, a, hx, hxspan⟩ := isLatticeOfRank_iff.1
    (isLatticeOfRank_saturatedLattice (U := U) ⟨_, hH⟩)
  obtain ⟨y, b, hy, hyspan⟩ := isLatticeOfRank_iff.1
    (isLatticeOfRank_saturatedLattice (U := W) ⟨_, hH⟩)
  let B := x.map (algebraMap E 𝔸ᶠ[E]) * a.val
  let C := y.map (algebraMap E 𝔸ᶠ[E]) * b.val
  have hB := exists_mul_map_mul_eq_one_of_linearIndependent_col hx a
  have hC := exists_mul_map_mul_eq_one_of_linearIndependent_col hy b
  obtain ⟨L, hLint, hL⟩ :=
    exists_integral_leftInverse_mul_of_span_col_eq_saturatedLattice (B := B) hB hxspan
  obtain ⟨L', hL'int, hL'⟩ :=
    exists_integral_leftInverse_mul_of_span_col_eq_saturatedLattice (B := C) hC hyspan
  have hcol {V : Submodule E (κ → E)} {r : ℕ} {D : Matrix κ (Fin r) 𝔸ᶠ[E]}
      (h : Submodule.span (integralAdeles (𝓞 E) E) (Set.range D.col) = saturatedLattice V H) (j) :
      D.col j ∈ saturatedLattice V H := h ▸ Submodule.subset_span (Set.mem_range_self j)
  have hint {V : Submodule E (κ → E)} {r : ℕ} {D : Matrix κ (Fin r) 𝔸ᶠ[E]}
      (h : ∀ j, D.col j ∈ saturatedLattice V H) (i j) :
      (H * D) i j ∈ integralAdeles (𝓞 E) E := by
    simpa only [← col_mul_eq_mulVec_col, col_apply] using (mem_saturatedLattice.1 (h j)).2 i
  have hBC : Bᴴ * C = 0 :=
    conjTranspose_mul_eq_zero_of_col_mem_saturatedLattice horth (hcol hxspan) (hcol hyspan)
  have hgram {r s : ℕ} (D : Matrix κ (Fin r) 𝔸ᶠ[E]) (F : Matrix κ (Fin s) 𝔸ᶠ[E]) :
      (H * D)ᴴ * (1 : Matrix κ κ 𝔸ᶠ[E]) * (H * F) = Dᴴ * F := by
    rw [Matrix.mul_one, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ, hH,
      Matrix.one_mul]
  have hone (i j : κ) : (1 : Matrix κ κ 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hJ := genIndex_det_eq_genIndex_det_mul_relIndex_sq hone ⟨1, hone, Matrix.one_mul 1⟩
    (hint (hcol hyspan)) ⟨L', hL'int, hL'⟩ (hint (hcol hxspan))
    ((hgram B C).trans hBC) (by simpa using hdim)
    (Or.inl ⟨L, hL⟩)
  have hidx := relIndex_comap_mulVecLin_eq_genIndex_det (F := H * B) (k := H * B)
    (hint (hcol hxspan)) hLint (hint (hcol hxspan)) (by rw [hL, Matrix.mul_one])
    (by rw [hL, det_one]; exact isUnit_one)
  rw [hgram, hgram, hidx, hL, det_one, map_one, one_pow, mul_one] at hJ
  rw [← hxspan, ← hyspan, latticeDiscriminant_span_col hx, latticeDiscriminant_span_col hy]
  simpa only [gramDet_def, ← conjTranspose_eq_transpose_map_finiteAdeleConj] using
    congrArg (fun q : ℚ ↦ Real.sqrt q) hJ

end NumberField.FiniteAdeleRing
