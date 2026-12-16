/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.PeriodDomain
public import TauCeti.LinearAlgebra.Projectivization.RealSpan
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Orientation

import Mathlib.Tactic.FinCases

/-!
# The positive real plane of a period

For a symmetric real bilinear form `B`, a period line determines a positive definite
two-dimensional real subspace. Its real and imaginary parts give a basis of that subspace.
The subspace is `Projectivization.realSpan`, defined on the line itself, so it does not depend
on the nonzero representative used to compute it. A period belongs to the hyperplane of `δ`
exactly when its real plane is orthogonal to `δ`.

The ordered real and imaginary parts orient the plane. Any nonzero representative gives
the same orientation, since the change of real basis has determinant equal to the positive
squared modulus of the rescaling factor.

This is the linear algebra underlying the positive-plane description of periods of K3 surfaces.

## References

* D. Huybrechts, *Lectures on K3 surfaces*, Chapter 6, Proposition 1.5.
-/

public section

open scoped TensorProduct LinearAlgebra.Projectivization
open TauCeti Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {B : BilinForm ℝ W} {p : ℙ ℂ (ℂ ⊗[ℝ] W)}

/-- The real and imaginary parts of a period representative are linearly independent. -/
theorem linearIndependent_realPart_imaginaryPart_of_mem_periodDomain
    (hB : B.IsSymm) (hp : p ∈ B.periodDomain) :
    LinearIndependent ℝ ![realPart W p.rep, imaginaryPart W p.rep] := by
  obtain ⟨heq, horth, hpos⟩ := (mem_periodDomain_iff_realPart_imaginaryPart hB p).1 hp
  apply linearIndependent_of_iIsOrtho (B := B)
  · rw [iIsOrtho_def]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hB.eq]
  · intro i
    fin_cases i <;> dsimp <;> grind

/-- A period determines a real plane of dimension two, even when the ambient space is not
assumed finite-dimensional. -/
theorem finrank_realSpan_of_mem_periodDomain (hB : B.IsSymm) (hp : p ∈ B.periodDomain) :
    finrank ℝ p.realSpan = 2 := by
  rw [p.realSpan_eq_span, ← Matrix.range_cons_cons_empty _ _ ![]]
  exact finrank_span_eq_card
    (linearIndependent_realPart_imaginaryPart_of_mem_periodDomain hB hp)

/-- The restriction of the form to the real plane of a period is positive definite. -/
theorem posDef_restrict_realSpan_of_mem_periodDomain
    (hB : B.IsSymm) (hp : p ∈ B.periodDomain) :
    (B.restrict p.realSpan).toQuadraticMap.PosDef := by
  obtain ⟨heq, horth, hpos⟩ := (mem_periodDomain_iff_realPart_imaginaryPart hB p).1 hp
  intro v hv
  have hvspan : (v : W) ∈ Submodule.span ℝ {realPart W p.rep, imaginaryPart W p.rep} := by
    rw [← p.realSpan_eq_span]
    exact v.property
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hvspan
  have hab0 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hv
    apply Subtype.ext
    simpa [h.1, h.2] using hab.symm
  have hnorm : 0 < a ^ 2 + b ^ 2 := by
    rcases hab0 with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  have hval : B (v : W) v = (a ^ 2 + b ^ 2) * B (realPart W p.rep) (realPart W p.rep) := by
    rw [← hab]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, horth,
      hB.eq (imaginaryPart W p.rep) (realPart W p.rep), ← heq]
    ring
  rw [BilinMap.toQuadraticMap_apply, restrict_apply, domRestrict_apply, hval]
  exact mul_pos hnorm hpos

/-- The ordered real and imaginary parts of the chosen representative form a basis of the
positive real plane of a period. -/
noncomputable def periodPlaneBasis (hB : B.IsSymm) (hp : p ∈ B.periodDomain) :
    Basis (Fin 2) ℝ p.realSpan :=
  (Basis.span (linearIndependent_realPart_imaginaryPart_of_mem_periodDomain hB hp)).map
    (LinearEquiv.ofEq _ _ (by rw [Matrix.range_cons_cons_empty, p.realSpan_eq_span]))

/-- The basis of the period plane is the ordered pair of real and imaginary parts. -/
@[simp]
theorem coe_periodPlaneBasis (hB : B.IsSymm) (hp : p ∈ B.periodDomain) (i : Fin 2) :
    (periodPlaneBasis hB hp i : W) = ![realPart W p.rep, imaginaryPart W p.rep] i := by
  simp [periodPlaneBasis]

/-- The orientation of the positive real plane of a period, with real part followed by
imaginary part. -/
noncomputable def periodPlaneOrientation (hB : B.IsSymm) (hp : p ∈ B.periodDomain) :
    Orientation ℝ p.realSpan (Fin 2) :=
  (periodPlaneBasis hB hp).orientation

/-- Computing the orientation using any nonzero representative gives the same answer:
complex rescaling has positive real determinant. -/
theorem periodPlaneOrientation_eq_orientation (hB : B.IsSymm) (hp : p ∈ B.periodDomain)
    (b : Basis (Fin 2) ℝ p.realSpan) {z : ℂ ⊗[ℝ] W} (hz : z ≠ 0)
    (hzp : Projectivization.mk ℂ z hz = p)
    (h0 : (b 0 : W) = realPart W z) (h1 : (b 1 : W) = imaginaryPart W z) :
    periodPlaneOrientation hB hp = b.orientation := by
  have heq : Projectivization.mk ℂ z hz =
      Projectivization.mk ℂ p.rep p.rep_ne_zero := hzp.trans p.mk_rep.symm
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 heq
  let e := periodPlaneBasis hB hp
  have hb0 : b 0 = (c : ℂ).re • e 0 - (c : ℂ).im • e 1 := by
    apply Subtype.ext
    simp [e, h0, ← hc, Units.smul_def, TauCeti.realPart_smul]
  have hb1 : b 1 = (c : ℂ).re • e 1 + (c : ℂ).im • e 0 := by
    apply Subtype.ext
    simp [e, h1, ← hc, Units.smul_def, TauCeti.imaginaryPart_smul]
  apply (e.orientation_eq_iff_det_pos b).2
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, hb0, hb1, map_sub, map_smul, map_add,
    Basis.repr_self, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply]
  have hcpos := Complex.normSq_pos.2 c.ne_zero
  simp [Complex.normSq_apply] at hcpos
  simpa [Complex.normSq_apply, pow_two] using hcpos

/-- A period lies on the hyperplane of `δ` exactly when its real plane is orthogonal to `δ`. -/
theorem mem_periodHyperplane_iff_realSpan_le_orthogonal
    (hB : B.IsSymm) (hp : p ∈ B.periodDomain) (δ : W) :
    p ∈ B.periodHyperplane δ ↔
      p.realSpan ≤ B.orthogonal (Submodule.span ℝ {δ}) := by
  have hz := p.rep_ne_zero
  rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W p.rep] at hz
  have h : p ∈ B.periodHyperplane δ ↔
      (B (realPart W p.rep) (realPart W p.rep) =
        B (imaginaryPart W p.rep) (imaginaryPart W p.rep) ∧
        B (realPart W p.rep) (imaginaryPart W p.rep) = 0 ∧
        0 < B (realPart W p.rep) (realPart W p.rep)) ∧
        B (realPart W p.rep) δ = 0 ∧ B (imaginaryPart W p.rep) δ = 0 := by
    simpa only [one_tmul_realPart_add_I_tmul_imaginaryPart, Projectivization.mk_rep] using
      mk_one_tmul_add_I_tmul_mem_periodHyperplane_iff hB hz δ
  have hcoords := (mem_periodDomain_iff_realPart_imaginaryPart hB p).1 hp
  have h' : p ∈ B.periodHyperplane δ ↔
      B (realPart W p.rep) δ = 0 ∧ B (imaginaryPart W p.rep) δ = 0 :=
    ⟨fun hmem ↦ (h.mp hmem).2, fun hδ ↦ h.mpr ⟨hcoords, hδ⟩⟩
  rw [h', p.realSpan_eq_span, Submodule.span_le]
  simp only [Set.pair_subset_iff, SetLike.mem_coe, orthogonal,
    Submodule.mem_orthogonalBilin_span, Set.mem_singleton_iff, forall_eq, hB.eq δ]

end LinearMap.BilinForm
