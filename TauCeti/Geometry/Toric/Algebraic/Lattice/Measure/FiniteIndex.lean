/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Lattice.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Lattice-normalized measures along a finite-index map of lattices

Let `i : N →+ V` and `i' : N' →+ V'` be integral lattices (`TauCeti.Toric.IsIntegralLattice`),
and let `g : V ≃L[ℝ] V'` carry the first into the second: `g (i n) = i' (f n)` for an additive
map `f : N →+ N'`, necessarily injective. The image `f(N)` is then a sublattice of full rank in
`N'`, of finite index `d = [N' : f(N)]`. The transpose `y ↦ y ∘ g` maps the weight lattice of
`i'` into that of `i`, with the same index `d`, so it carries the lattice-normalized measure of
`i'` (`TauCeti.Toric.IsIntegralLattice.dualMeasure`) to `d⁻¹` times that of `i`:

`(y ↦ y ∘ g)_* vol' = d⁻¹ vol`

(`TauCeti.Toric.IsIntegralLattice.map_comp_dualMeasure_eq_inv_index_smul`).

For an isomorphism of lattices, `d = 1`: the transpose carries one lattice-normalized measure to
the other (`TauCeti.Toric.IsIntegralLattice.map_comp_dualMeasure`). The case `d > 1` is that of
an isogeny of tori `G → G'` with finite kernel of order `d`, whose Lie map carries the period
lattice of `G` onto a sublattice of index `d` of the period lattice of `G'`: Lebesgue measures
normalized by the two weight lattices differ by the order of the kernel. This is how a finite
generic stabilizer of a torus action enters the Duistermaat–Heckman density.

The proof computes with dual bases. For integral bases `b` of `N` and `b'` of `N'`, the
transpose of `g` sends the dual basis of `b'` to a basis of `V*` whose matrix in the dual basis of
`b` is the transpose of the matrix of `f` in the bases `b` and `b'`. Its determinant is, up to
sign, the index `d` (`LinearMap.index_range_eq_natAbs_det_toMatrix`).

## Main results

* `TauCeti.Toric.IsIntegralLattice.index_range_ne_zero`: `f(N)` has finite index in `N'`.
* `TauCeti.Toric.IsIntegralLattice.map_comp_dualMeasure_eq_inv_index_smul`: the transpose of `g`
  carries the lattice-normalized measure of `i'` to `[N' : f(N)]⁻¹` times that of `i`.
* `TauCeti.Toric.IsIntegralLattice.map_comp_dualMeasure`: naturality under lattice isomorphisms.
-/

public section

noncomputable section

open MeasureTheory Module

namespace TauCeti.Toric.IsIntegralLattice

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
  (h : IsIntegralLattice i)
  {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {i' : N' →+ V'}
  (h' : IsIntegralLattice i')

/-- The determinant of the transpose of `g` on dual bases is the determinant of `f` on the
integral bases: for integral bases `b` of `N` and `b'` of `N'`, the transposed dual basis of `b'`
has determinant `det (matrix of f in b, b')` in the dual basis of `b`. -/
private theorem det_dualBasis_comp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : N →+ N') (g : V ≃L[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (b : Basis ι ℤ N) (b' : Basis ι ℤ N') :
    (h.dualBasis b).det (fun k ↦ (h'.dualBasis b' k).comp (g : V →L[ℝ] V')) =
      ((LinearMap.toMatrix b b' f.toIntLinearMap).det : ℝ) := by
  rw [Basis.det_apply, ← Matrix.det_transpose (LinearMap.toMatrix b b' _),
    ← eq_intCast (Int.castRingHom ℝ), RingHom.map_det]
  congr 1
  ext j k
  simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply, hfg]

include h h' in
/-- Lattices that span isomorphic real vector spaces have the same rank. -/
private theorem finrank_int_eq (g : V ≃L[ℝ] V') : finrank ℤ N' = finrank ℤ N := by
  rw [h'.finrank_eq, h.finrank_eq]
  exact g.toLinearEquiv.finrank_eq.symm

/-- The index of `f(N)` in `N'` is the absolute value of the determinant, in the dual basis of an
integral basis `b` of `N`, of the transposed dual basis of an integral basis `b'` of `N'`. -/
private theorem natCast_index_range_eq_abs_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : N →+ N') (g : V ≃L[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (b : Basis ι ℤ N) (b' : Basis ι ℤ N') :
    (f.range.index : ℝ) = |(h.dualBasis b).det ((h'.dualBasis b').map
      (g.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toLinearEquiv)| := by
  have hidx := LinearMap.index_range_eq_natAbs_det_toMatrix b b' f.toIntLinearMap
  rw [AddMonoidHom.coe_toIntLinearMap_range, AddSubgroup.toIntSubmodule_toAddSubgroup] at hidx
  have hD' : ⇑((h'.dualBasis b').map
      (g.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toLinearEquiv) =
      fun k ↦ (h'.dualBasis b' k).comp (g : V →L[ℝ] V') := by
    ext k v
    simp
  rw [hD', det_dualBasis_comp_eq h h' f g hfg b b', hidx, Nat.cast_natAbs, Int.cast_abs]

include h h' in
/-- **A map of lattices along a linear isomorphism has image of finite index.** If
`g : V ≃L[ℝ] V'` carries the integral lattice `i` into the integral lattice `i'` along
`f : N →+ N'`, then `f(N)` has finite index in `N'`. -/
theorem index_range_ne_zero (f : N →+ N') (g : V ≃L[ℝ] V')
    (hfg : ∀ n, g (i n) = i' (f n)) : f.range.index ≠ 0 := by
  classical
  have := h.free
  have := h.finite
  have := h'.free
  have := h'.finite
  let b := finBasis ℤ N
  let b' := finBasisOfFinrankEq ℤ N' (finrank_int_eq h h' g)
  -- The transposed dual basis of `b'` is a basis, so its determinant in the dual basis of `b`
  -- does not vanish.
  have hunit := (h.dualBasis b).isUnit_det ((h'.dualBasis b').map
    (g.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toLinearEquiv)
  intro h0
  have hidx := natCast_index_range_eq_abs_det h h' f g hfg b b'
  rw [h0, Nat.cast_zero, eq_comm, abs_eq_zero] at hidx
  exact hunit.ne_zero hidx

variable [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)]
  [MeasurableSpace (StrongDual ℝ V')] [BorelSpace (StrongDual ℝ V')]

/-- **Lattice-normalized measures along a finite-index map of lattices.** Let `g : V ≃L[ℝ] V'`
carry the integral lattice `i` into the integral lattice `i'`, `g (i n) = i' (f n)` for
`f : N →+ N'`. Then the transpose `y ↦ y ∘ g` carries the lattice-normalized measure of `i'` to
`[N' : f(N)]⁻¹` times the lattice-normalized measure of `i`. -/
theorem map_comp_dualMeasure_eq_inv_index_smul (f : N →+ N')
    (g : V ≃L[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n)) :
    h'.dualMeasure.map (fun y : StrongDual ℝ V' ↦ y.comp (g : V →L[ℝ] V')) =
      (f.range.index : ENNReal)⁻¹ • h.dualMeasure := by
  classical
  have := h.free
  have := h.finite
  have := h'.free
  have := h'.finite
  have := h.finiteDimensional
  let b := finBasis ℤ N
  let b' := finBasisOfFinrankEq ℤ N' (finrank_int_eq h h' g)
  let T : StrongDual ℝ V' ≃L[ℝ] StrongDual ℝ V :=
    g.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hT : ⇑T = fun y : StrongDual ℝ V' ↦ y.comp (g : V →L[ℝ] V') := by
    ext y v
    simp [T]
  have hne : f.range.index ≠ 0 := index_range_ne_zero h h' f g hfg
  -- `Basis.addHaar_eq_iff` needs a `SigmaFinite` instance for the scaled measure, which Mathlib
  -- provides for scalars in `NNReal` (`MeasureTheory.SMul.sigmaFinite`) but not in `ENNReal`.
  -- So the coefficient is moved to `NNReal` here and moved back once the measures are evaluated.
  have hc : (f.range.index : ENNReal)⁻¹ = (((f.range.index : NNReal)⁻¹ : NNReal) : ENNReal) := by
    rw [ENNReal.coe_inv (by exact_mod_cast hne), ENNReal.coe_natCast]
  rw [← hT, ← h'.addHaar_dualBasis b', Basis.map_addHaar, ← h.addHaar_dualBasis b, hc,
    ← ENNReal.smul_def]
  -- Both sides are Haar measures; compare them on the parallelepiped of the transposed dual basis
  -- of `b'`, whose measure for the dual basis of `b` is the index.
  rw [Basis.addHaar_eq_iff, smul_apply, Basis.coe_parallelepiped, Measure.addHaar_parallelepiped,
    ← natCast_index_range_eq_abs_det h h' f g hfg b b', ENNReal.ofReal_natCast,
    ENNReal.smul_def, smul_eq_mul, ← hc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hne) (ENNReal.natCast_ne_top _)]

/-- **Naturality of the lattice-normalized measure.** If a lattice isomorphism `f : N ≃+ N'` and a
real-linear isomorphism `g : V ≃L[ℝ] V'` are compatible, `g ∘ i = i' ∘ f`, then the transpose
`y ↦ y ∘ g` carries the lattice-normalized measure of `i'` to that of `i`. -/
theorem map_comp_dualMeasure (f : N ≃+ N') (g : V ≃L[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n)) :
    h'.dualMeasure.map (fun y : StrongDual ℝ V' ↦ y.comp (g : V →L[ℝ] V')) = h.dualMeasure := by
  simpa [AddMonoidHom.range_eq_top_of_surjective f.toAddMonoidHom f.surjective] using
    h.map_comp_dualMeasure_eq_inv_index_smul h' f.toAddMonoidHom g hfg

end TauCeti.Toric.IsIntegralLattice
