/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Model
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.WittVector.Truncated.Units

/-!
# Smoothness of the truncated determinant locus where a cofactor is invertible

Let `N < h`. The truncated determinant locus is the space of square matrices `M` over `W_h` whose
determinant has vanishing Witt coordinates below `N` and invertible `N`-th Witt coordinate, with
coordinate algebra `TauCeti.AffineGrassmannian.DetLocusModel p k ι hNh` over any base ring `k`. This
file shows that it is smooth over `k` where some entry of the adjugate of the universal matrix is
invertible, and everywhere for `N = 0`.

The proof lifts points directly, without computing Jacobians. Let `A → B` be a surjection of rings
that reflects units, and `M` a point of the locus over `B`. Lift `M` to any matrix `L` over
`W_h(A)`. Its determinant is a sum `y + z`, where `y` consists of the coordinates below `N`, which
vanish in `B`, and `z` of the remaining ones. If the cofactor of some entry of `L` is a unit `c`,
then subtracting `y c⁻¹` from that entry gives a matrix of determinant `z`, which still lifts `M`.

## Main results

* `TauCeti.AffineGrassmannian.exists_map_eq_of_exists_isUnit_adjugate_apply`: points of the locus
  with an invertible cofactor lift along surjections that reflect units.
* `TauCeti.AffineGrassmannian.formallySmooth_of_exists_isUnit_adjugate_detLocusMatrix_apply`: a
  formally smooth algebra over the coordinate algebra, over which an entry of the adjugate of the
  universal matrix is invertible, is formally smooth over `k`.
* `TauCeti.AffineGrassmannian.smooth_detLocusModel_zero`: for `N = 0` the locus is smooth.
-/

public section

open Matrix

namespace TauCeti.AffineGrassmannian

/-- **Lifting points of the truncated determinant locus.** Let `f : A →+* B` be a surjection that
reflects units and `M` a matrix over `W_h(B)` whose determinant has vanishing Witt coordinates below
`N` and invertible `N`-th Witt coordinate. If `N = 0` or some entry of the adjugate of `M` is a
unit, then `M` lifts to a matrix over `W_h(A)` with the same property. -/
theorem exists_map_eq_of_exists_isUnit_adjugate_apply {p : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι] {N h : ℕ} (hNh : N < h)
    (f : A →+* B) [IsLocalHom f] (hf : Function.Surjective f)
    (M : Matrix ι ι (TruncatedWittVector p h B))
    (h0 : ∀ m : Fin h, (m : ℕ) < N → M.det.coeff m = 0) (h1 : IsUnit (M.det.coeff ⟨N, hNh⟩))
    (hM : N = 0 ∨ ∃ i j, IsUnit (M.adjugate i j)) :
    ∃ M' : Matrix ι ι (TruncatedWittVector p h A), M'.map (TruncatedWittVector.map h f) = M ∧
      (∀ m : Fin h, (m : ℕ) < N → M'.det.coeff m = 0) ∧ IsUnit (M'.det.coeff ⟨N, hNh⟩) := by
  obtain ⟨L, hL⟩ := Matrix.map_surjective (TruncatedWittVector.map_surjective (p := p) h f hf) M
  dsimp only at hL
  have hdet (m : Fin h) : f (L.det.coeff m) = M.det.coeff m := by
    rw [← TruncatedWittVector.coeff_det_map, hL]
  rcases hM with rfl | ⟨i, j, hij⟩
  · exact ⟨L, hL, fun m hm ↦ absurd hm (Nat.not_lt_zero _), isUnit_of_map_unit f _ (hdet _ ▸ h1)⟩
  have hadj : IsUnit (L.adjugate i j) := by
    have hLM := congrFun₂ ((TruncatedWittVector.map h f).map_adjugate L) i j
    simp only [RingHom.mapMatrix_apply, hL, Matrix.map_apply] at hLM
    exact isUnit_of_map_unit (TruncatedWittVector.map h f) _ (hLM ▸ hij)
  obtain ⟨c, hc⟩ := hadj.exists_left_inv
  obtain ⟨y, z, hyz, hy, hz⟩ := L.det.exists_add_eq_and_coeff_eq_ite N
  have hdet' : (L + single j i (-y * c)).det = z := by
    rw [det_add_single, mul_assoc, hc, ← hyz]
    ring
  have hy0 : TruncatedWittVector.map h f y = 0 := by
    ext m
    rw [TruncatedWittVector.map_coeff, hy]
    split_ifs with hm
    · simp [hdet, h0 m hm]
    · simp
  refine ⟨L + single j i (-y * c), ?_, fun m hm ↦ ?_, ?_⟩
  · rw [Matrix.map_add _ (map_add _), hL, map_single]
    simp [hy0]
  · rw [hdet', hz, ite_eq_left hm]
  · rw [hdet', hz, ite_eq_right (lt_irrefl N)]
    exact isUnit_of_map_unit f _ (hdet _ ▸ h1)

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] {N h : ℕ}
variable (ι : Type*) [Fintype ι] [DecidableEq ι] (hNh : N < h)

/-- **Smoothness of the truncated determinant locus.** Let `L` be a formally smooth algebra over the
coordinate algebra of the locus, for instance a localization. If `N = 0`, or if some entry of the
adjugate of the universal matrix becomes a unit in `W_h(L)`, then `L` is formally smooth over the
base ring `k`. -/
theorem formallySmooth_of_exists_isUnit_adjugate_detLocusMatrix_apply (L : Type*) [CommRing L]
    [Algebra k L] [Algebra (DetLocusModel p k ι hNh) L]
    [IsScalarTower k (DetLocusModel p k ι hNh) L]
    [Algebra.FormallySmooth (DetLocusModel p k ι hNh) L]
    (hL : N = 0 ∨ ∃ i j, IsUnit (((detLocusMatrix p k ι hNh).map (TruncatedWittVector.map h
      (algebraMap (DetLocusModel p k ι hNh) L))).adjugate i j)) : Algebra.FormallySmooth k L := by
  refine .of_comp_surjective fun C _ _ I hI f ↦ ?_
  let π : C →ₐ[k] C ⧸ I := Ideal.Quotient.mkₐ k I
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k I
  have : IsLocalHom (π : C →+* C ⧸ I) :=
    _root_.RingHom.isLocalHom_of_surjective_of_isNilpotent_ker' _ hπ
      ⟨2, by rw [Ideal.Quotient.mkₐ_ker k I, hI, Ideal.zero_eq_bot]⟩
  let g : DetLocusModel p k ι hNh →ₐ[k] C ⧸ I := f.comp (IsScalarTower.toAlgHom k _ L)
  let E := detLocusModelAlgHomEquiv p k ι hNh
  have hg : (E _ g).val = ((detLocusMatrix p k ι hNh).map (TruncatedWittVector.map h
      (algebraMap (DetLocusModel p k ι hNh) L))).map
        (TruncatedWittVector.map h (f : L →+* C ⧸ I)) := by
    rw [← detLocusMatrix_map]
    ext
    simp [g]
  -- Lift the point `g` of the locus from `C ⧸ I` to a point `g'` over `C`.
  obtain ⟨M, hM, hM'⟩ := exists_map_eq_of_exists_isUnit_adjugate_apply hNh (π : C →+* C ⧸ I) hπ _
    (E _ g).property.1 (E _ g).property.2 <| hL.imp_right fun ⟨i, j, hij⟩ ↦ ⟨i, j, by
      have hadj := congrFun₂ ((TruncatedWittVector.map (p := p) h (f : L →+* C ⧸ I)).map_adjugate
        ((detLocusMatrix p k ι hNh).map (TruncatedWittVector.map h (algebraMap _ L)))) i j
      simp only [RingHom.mapMatrix_apply, ← hg, Matrix.map_apply] at hadj
      exact hadj ▸ hij.map _⟩
  let g' := (E C).symm ⟨M, hM'⟩
  have hg' : π.comp g' = g := (E _).injective <| Subtype.ext <| by
    rw [coe_detLocusModelAlgHomEquiv_comp, Equiv.apply_symm_apply, hM]
  -- Then lift `f` along `C → C ⧸ I` as an algebra map over the coordinate algebra.
  let := (g' : DetLocusModel p k ι hNh →+* C).toAlgebra
  have : IsScalarTower k (DetLocusModel p k ι hNh) C :=
    .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]
  let f' : L →ₐ[DetLocusModel p k ι hNh] C ⧸ I :=
    { (f : L →+* C ⧸ I) with
      commutes' := fun x ↦ by
        rw [← Ideal.Quotient.mk_algebraMap, RingHom.algebraMap_toAlgebra]
        simpa [π, g] using (DFunLike.congr_fun hg' x).symm }
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.comp_surjective (DetLocusModel p k ι hNh) L I hI f'
  exact ⟨l.restrictScalars k, AlgHom.ext fun x ↦ by simpa [f'] using DFunLike.congr_fun hl x⟩

/-- For `N = 0` the truncated determinant locus, the space of matrices over `W_h` whose determinant
has invertible zeroth Witt coordinate, is smooth over any base ring. In characteristic `p` these are
the invertible matrices over `W_h` (`TruncatedWittVector.isUnit_iff_isUnit_coeff_zero`). Over other
base rings they need not be invertible if `h ≥ 2`: over `ℚ` the Witt vector `(1, -1/p)` of length
two has ghost components `1` and `0`. -/
theorem smooth_detLocusModel_zero (hh : 0 < h) : Algebra.Smooth k (DetLocusModel p k ι hh) where
  formallySmooth :=
    formallySmooth_of_exists_isUnit_adjugate_detLocusMatrix_apply p k ι hh _ (.inl rfl)

end TauCeti.AffineGrassmannian
