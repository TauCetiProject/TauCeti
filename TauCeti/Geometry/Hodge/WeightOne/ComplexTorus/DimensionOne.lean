/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.WeightOne.ComplexTorus
import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Algebra.Module.ZLattice.BilinForm
import TauCeti.Algebra.Module.ZLattice.Rank
import TauCeti.Geometry.Hodge.SelfDuality
import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Homological
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Determinant.Cons

/-!
# One-dimensional complex tori are polarizable

A complex torus `E / Λ` of dimension at most one has a Riemann form. In dimension zero it is zero.
In dimension one it is, in a basis `(ω₁, ω₂)` of the lattice, the determinant form or its negative,
the sign being opposite to that of `Im(conj ω₁ * ω₂)`: on `E ≃ ℂ` the real extension of the
determinant form is `(v, w) ↦ Im(conj v * w) / Im(conj ω₁ * ω₂)`, and the real extension `E_ℝ` of a
Riemann form satisfies `E_ℝ(i v, v) > 0` for `v ≠ 0`. Hence the weight-one Hodge structure on the
first cohomology of `E / Λ` is polarizable. In higher dimension a general complex torus has no
Riemann form.

## Main results

* `TauCeti.ComplexTorus.exists_isRiemannForm_of_finrank_le_one`: a complex torus of dimension at
  most one has a Riemann form.
* `TauCeti.ComplexTorus.isPolarizable_cohomological_of_finrank_le_one`: its first cohomology is
  polarizable.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§1.1, 4.1, for complex tori, their
  lattices and Riemann forms.
-/

public section

open Module
open scoped ComplexConjugate

namespace TauCeti.ComplexTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- For a complex-linear isomorphism `L : E ≃ ℂ`, an alternating integral form on `Λ` that is a
negative multiple of `Im(conj (L x) * L y)` is a Riemann form. -/
private theorem isRiemannForm_of_im_conj_mul (L : E ≃ₗ[ℂ] ℂ) {ω : LinearMap.BilinForm ℝ E}
    (hω : ∀ v w, ω v w = (conj (L v) * L w).im) {B : LinearMap.BilinForm ℤ Λ} (hBalt : B.IsAlt)
    {c : ℝ} (hc : c < 0) (hB : ∀ x y : Λ, ω x y = c * B x y) :
    (almostComplexStructure Λ).IsRiemannForm B := by
  have h (v w : E) : c * realForm Λ B v w = (conj (L v) * L w).im := by
    rw [← hω, ZLattice.bilinForm_ext Λ (ω := ω) (ω' := c • realForm Λ B) fun x y ↦ by simp [hB]]
    simp
  refine (isRiemannForm_iff Λ B).2 ⟨hBalt, fun v w ↦ mul_left_cancel₀ hc.ne ?_, fun v hv ↦ ?_⟩
  · simp [h]
  · have hpos : 0 < Complex.normSq (L v) :=
      Complex.normSq_pos.2 ((LinearEquiv.map_ne_zero_iff L).2 hv)
    have h' : c * realForm Λ B (Complex.I • v) v = -Complex.normSq (L v) := by
      rw [h, Complex.normSq_apply]
      simp
      ring
    exact pos_of_mul_neg_right (by rw [h']; exact neg_neg_of_pos hpos) hc.le

/-- **A complex torus of dimension at most one has a Riemann form.** -/
theorem exists_isRiemannForm_of_finrank_le_one (hE : finrank ℂ E ≤ 1) :
    ∃ B : LinearMap.BilinForm ℤ Λ, (almostComplexStructure Λ).IsRiemannForm B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hE with hE | hE
  · have := finrank_zero_iff.1 hE
    exact ⟨0, (isRiemannForm_iff Λ 0).2 ⟨LinearMap.BilinForm.isAlt_zero,
      fun v w ↦ by rw [Subsingleton.elim (Complex.I • v) v, Subsingleton.elim (Complex.I • w) w],
      fun v hv ↦ (hv (Subsingleton.elim v 0)).elim⟩⟩
  have := ZLattice.module_free ℝ Λ
  have := ZLattice.module_finite ℝ Λ
  let L : E ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq E ℂ (by rw [hE, finrank_self])
  let b : Basis (Fin 2) ℤ Λ :=
    finBasisOfFinrankEq ℤ Λ (by rw [ZLattice.finrank_eq_two_mul_finrank_complex, hE])
  -- The real form `Im(conj v * w)`, the oriented area on `ℂ`.
  have := Complex.finrank_real_complex_fact
  let ω : LinearMap.BilinForm ℝ E := Complex.orientation.areaForm.compl₁₂
    (L.restrictScalars ℝ).toLinearMap (L.restrictScalars ℝ).toLinearMap
  have hω (v w : E) : ω v w = (conj (L v) * L w).im := Complex.areaForm (L v) (L w)
  have hωself (v : E) : ω v v = 0 := Complex.orientation.areaForm_apply_self (L v)
  have hωswap (v w : E) : ω w v = -ω v w := Complex.orientation.areaForm_swap (L w) (L v)
  -- The determinant form in the basis `b`.
  let D : LinearMap.BilinForm ℤ Λ := b.det.toMultilinearMap.toBilinMap
  have hD (x y : Λ) : D x y = b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0 := by
    rw [MultilinearMap.toBilinMap_apply]
    exact b.det_vecCons_fin_two x y
  have hDalt : D.IsAlt := AlternatingMap.isAlt_toBilinMap _
  set d : ℝ := ω (b 0) (b 1) with hd
  have hωD (x y : Λ) : ω x y = d * D x y := by
    have hb (z : Λ) : (z : E) = b.repr z 0 • (b 0 : E) + b.repr z 1 • (b 1 : E) := by
      conv_lhs => rw [← b.sum_repr z, Fin.sum_univ_two]
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
    rw [hb x, hb y, hD, hd]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul, hωself,
      hωswap (b 0) (b 1)]
    push_cast
    ring
  have hd0 : d ≠ 0 := fun h0 ↦ by
    have h := ZLattice.bilinForm_ext Λ (ω := ω) (ω' := 0) fun x y ↦ by simp [hωD, h0]
    have h' := hω (L.symm 1) (L.symm Complex.I)
    simp [h] at h'
  rcases hd0.lt_or_gt with h | h
  · exact ⟨D, isRiemannForm_of_im_conj_mul Λ L hω hDalt h hωD⟩
  · exact ⟨-D, isRiemannForm_of_im_conj_mul Λ L hω hDalt.neg (neg_neg_of_pos h)
      fun x y ↦ by simp [hωD]⟩

/-- **The first cohomology of a complex torus of dimension at most one is polarizable.** -/
theorem isPolarizable_cohomological_of_finrank_le_one (hE : finrank ℂ E ≤ 1) {Λℂ : Type*}
    [AddCommGroup Λℂ] [Module ℂ Λℂ] {ιℂ : Λ →ₗ[ℤ] Λℂ} (hℂ : IsBaseChange ℂ ιℂ) :
    haveI := ZLattice.module_free ℝ Λ
    haveI := ZLattice.module_finite ℝ Λ
    Hodge.IsPolarizable (Hodge.isBaseChange_dualLatticeMap hℂ)
      (AlmostComplexStructure.RiemannForm.cohomological (almostComplexStructure Λ) hℂ) := by
  have := ZLattice.module_free ℝ Λ
  have := ZLattice.module_finite ℝ Λ
  obtain ⟨B, hB⟩ := exists_isRiemannForm_of_finrank_le_one Λ hE
  rw [AlmostComplexStructure.RiemannForm.cohomological_def]
  exact Hodge.Polarization.isPolarizable ⟨_, hB.isPolarization_homological hℂ⟩ |>.dual

end TauCeti.ComplexTorus
