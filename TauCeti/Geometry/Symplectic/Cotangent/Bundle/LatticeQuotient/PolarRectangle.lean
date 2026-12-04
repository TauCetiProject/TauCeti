/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.DevelopingMap
public import TauCeti.Analysis.SpecialFunctions.Complex.PolarCoord
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.PeriodLattice

/-!
# A torus bundle with exact period forms but no global action coordinates

Let `B = (1, 2) × (0, 3π)` be the open rectangle of polar coordinates `(r, φ)`
(`TauCeti.polarRectangle`), and let `a : B → ℝ²` be the polar map

`a(r, φ) = (r cos φ, r sin φ)`

(`TauCeti.polarDevelopingMap`). Its differential at `(r, φ)` has determinant `r > 0`, so the
one-forms `α_i = 2π d a_i` (`TauCeti.CotangentBundle.developingForm`) are a global frame of `T*B`
(`TauCeti.isLocalFrameOn_developingForm_polarDevelopingMap`). They span the period lattice
`Λ ⊆ T*B`, and the torus bundle `T*B/Λ` (`TauCeti.CotangentBundle.LatticeQuotient`) is a regular
Lagrangian torus fibration whose period forms are exact, with developing map `a`.

Since the angle `φ` ranges over an interval longer than `2π`, the map `a` wraps the rectangle more
than once around the annulus `1 < ‖·‖ < 2`, and is not injective:
`a(3/2, π/2) = a(3/2, 5π/2)` (`TauCeti.not_injective_polarDevelopingMap`). Consequently:

* the action–angle chart of `T*B/Λ` with actions `a` is not injective
  (`TauCeti.not_injective_actionAngleChart_polarDevelopingMap`);
* more generally, no `C¹` functions `J : B → ℝ²` whose differentials, scaled by `2π`, lie in `Λ`
  at every point are injective (`TauCeti.not_injective_of_mem_span_polarDevelopingMap`). Such
  functions are integral affine functions `N a + b` of the developing map
  (`TauCeti.CotangentBundle.LatticeQuotient.exists_eq_mulVec_add_of_mem_span`), and none of these
  is injective.

So the fibration `T*B/Λ` admits no global action coordinates onto an open subset of `ℝ²`,
although its period forms are exact and its base is a convex rectangle. Injectivity of the
developing map is a separate condition for global action–angle coordinates.

In particular `T*B/Λ` has no global action–angle coordinates, for any period `p > 0` of the
angles (`TauCeti.not_exists_injective_actionAngle_polarRectangle`). The actions `J` of such
coordinates would be injective (`IsLagrangianTorusFibration.injective_of_actionAngle`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), and the covectors `p • dJ_i` would span the
period lattice (`IsLagrangianTorusFibration.periodLattice_eq_closure_of_actionAngle`), which is
`Λ` (`TauCeti.CotangentBundle.LatticeQuotient.periodLattice_eq_closure`); after rescaling
`J` by `p / (2π)`, this contradicts `TauCeti.not_injective_of_mem_span_polarDevelopingMap`. All
the other conditions of Duistermaat's criterion hold: the period forms `2π d a_i` are exact, so
the linear monodromy is trivial, and the zero section is a Lagrangian section. Indeed the
action–angle chart with actions `a` is a symplectic local diffeomorphism which is injective on
every fibre (`TauCeti.CotangentBundle.LatticeQuotient.isLocalDiffeomorph_actionAngleChart`,
`TauCeti.CotangentBundle.LatticeQuotient.mpullback_actionAngleChart_symplecticForm`,
`TauCeti.CotangentBundle.LatticeQuotient.injOn_actionAngleChart`): action–angle coordinates on
`B × T²` exist, and only injectivity fails.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706.
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc.
  (N.S.) 42 (2011), 783–803, arXiv:1110.5627, pp. 6–10 (Duistermaat's criterion).
-/

public section

noncomputable section

open Set Function Real TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

/-- The period `2π` of the angle coordinates of the action–angle chart is positive. -/
local instance polarRectangleTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The open rectangle `(1, 2) × (0, 3π)` of polar coordinates `(r, φ)`. -/
def polarRectangle : Opens (ℝ × ℝ) :=
  ⟨Ioo 1 2 ×ˢ Ioo 0 (3 * π), isOpen_Ioo.prod isOpen_Ioo⟩

/-- A point lies in the polar rectangle when `1 < r < 2` and `0 < φ < 3π`. -/
@[simp]
theorem mem_polarRectangle {z : ℝ × ℝ} :
    z ∈ polarRectangle ↔ z.1 ∈ Ioo 1 2 ∧ z.2 ∈ Ioo 0 (3 * π) :=
  Iff.rfl

/-- The polar rectangle is convex, hence preconnected. -/
instance : PreconnectedSpace polarRectangle :=
  Subtype.preconnectedSpace ((convex_Ioo 1 2).prod (convex_Ioo 0 (3 * π))).isPreconnected

/-- The polar map `(r, φ) ↦ (r cos φ, r sin φ)` on `ℝ²`, with values in `Fin 2 → ℝ`. -/
private def polarMap (z : ℝ × ℝ) : Fin 2 → ℝ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (polarCoord.symm z)

private theorem contDiff_polarMap : ContDiff ℝ ∞ polarMap := by
  have h : ⇑polarCoord.symm = fun z : ℝ × ℝ ↦ (z.1 * cos z.2, z.1 * sin z.2) :=
    funext polarCoord_symm_apply
  refine (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.contDiff.comp ?_
  rw [h]
  fun_prop

private theorem hasFDerivAt_polarMap (z : ℝ × ℝ) :
    HasFDerivAt polarMap ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap.comp
      (fderivPolarCoordSymm z)) z :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.hasFDerivAt.comp z (hasFDerivAt_polarCoord_symm z)

/-- The **polar developing map** `(r, φ) ↦ (r cos φ, r sin φ)` on the rectangle
`(1, 2) × (0, 3π)`. -/
def polarDevelopingMap : C^∞⟮𝓘(ℝ, ℝ × ℝ), polarRectangle; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ :=
  ⟨polarMap ∘ Subtype.val, contDiff_polarMap.contMDiff.comp contMDiff_subtypeVal⟩

/-- The underlying function of the polar developing map is the polar map on the underlying
point. -/
private theorem coe_polarDevelopingMap : ⇑polarDevelopingMap = polarMap ∘ Subtype.val :=
  rfl

/-- The polar developing map sends `(r, φ)` to `(r cos φ, r sin φ)`. -/
@[simp]
theorem polarDevelopingMap_apply (z : polarRectangle) :
    polarDevelopingMap z = ![z.val.1 * cos z.val.2, z.val.1 * sin z.val.2] := by
  rw [coe_polarDevelopingMap, comp_apply, polarMap, polarCoord_symm_apply,
    ContinuousLinearEquiv.finTwoArrow_symm_apply]

/-- The differentials of the polar developing map are bijective: the polar map has Jacobian
determinant `r ≠ 0`. -/
theorem bijective_mfderiv_polarDevelopingMap (z : polarRectangle) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) polarDevelopingMap z) := by
  have hz : (z : ℝ × ℝ).1 ≠ 0 := (zero_lt_one.trans z.property.1.1).ne'
  -- The differential is that of the polar map on `ℝ²`.
  have hd : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) polarDevelopingMap z) =
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm ∘ fderivPolarCoordSymm z := funext fun v ↦ by
    have h := Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, Fin 2 → ℝ)) (f := polarMap)
      (x := z) v
    rw [mfderiv_eq_fderiv, (hasFDerivAt_polarMap z).fderiv] at h
    rw [coe_polarDevelopingMap, h]
    -- `rfl`: `NormedSpace.fromTangentSpace` is the identity equivalence of the model space.
    rfl
  have hP : Bijective (fderivPolarCoordSymm z) := bijective_fderivPolarCoordSymm z hz
  rw [hd]
  exact (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.bijective.comp hP

/-- **The polar developing map is not injective**: `a(3/2, π/2) = a(3/2, 5π/2)`. -/
theorem not_injective_polarDevelopingMap : ¬ Injective polarDevelopingMap := by
  have hπ := pi_pos
  let z₁ : polarRectangle := ⟨(3 / 2, π / 2), by
    rw [mem_polarRectangle]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by positivity, by linarith⟩⟩⟩
  let z₂ : polarRectangle := ⟨(3 / 2, π / 2 + 2 * π), by
    rw [mem_polarRectangle]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by positivity, by linarith⟩⟩⟩
  intro h
  have h12 : z₁ = z₂ := h (by
    rw [polarDevelopingMap_apply, polarDevelopingMap_apply]
    simp [z₁, z₂, cos_add_two_pi, sin_add_two_pi])
  have := congrArg (fun z : polarRectangle ↦ (z : ℝ × ℝ).2) h12
  simp only [z₁, z₂] at this
  linarith

/-- The period forms `2π d a_i` of the polar developing map are a global frame of the cotangent
bundle of the rectangle. -/
theorem isLocalFrameOn_developingForm_polarDevelopingMap :
    IsLocalFrameOn 𝓘(ℝ, ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ) ∞
      (fun i x ↦ SmoothForm.degreeOneEquiv
        (CotangentBundle.developingForm (2 * π) polarDevelopingMap i) x) univ :=
  CotangentBundle.isLocalFrameOn_developingForm two_pi_pos.ne'
    bijective_mfderiv_polarDevelopingMap

/-- **No injective action coordinates over the polar rectangle.** No `C¹` map `J` on
`(1, 2) × (0, 3π)` whose differentials, scaled by `2π`, lie at every point in the lattice spanned
by the period forms `2π d a_i` of the polar developing map is injective. -/
theorem not_injective_of_mem_span_polarDevelopingMap {J : polarRectangle → Fin 2 → ℝ}
    (hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 J)
    (hJα : ∀ x i, (2 * π) • (ContinuousLinearMap.proj i).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) J x) ∈ Submodule.span ℤ
        (range fun j ↦ SmoothForm.degreeOneEquiv
          (CotangentBundle.developingForm (2 * π) polarDevelopingMap j) x)) :
    ¬ Injective J :=
  CotangentBundle.LatticeQuotient.not_injective_of_mem_span
    isLocalFrameOn_developingForm_polarDevelopingMap two_pi_pos.ne'
    (polarDevelopingMap.contMDiff.of_le (by simp))
    (CotangentBundle.degreeOneEquiv_developingForm_apply _ _) hJ hJα
    not_injective_polarDevelopingMap

/-- **The action–angle chart over the polar rectangle is not injective.** -/
theorem not_injective_actionAngleChart_polarDevelopingMap :
    ¬ Injective (CotangentBundle.LatticeQuotient.actionAngleChart
      isLocalFrameOn_developingForm_polarDevelopingMap (2 * π) polarDevelopingMap) := by
  rw [CotangentBundle.LatticeQuotient.actionAngleChart_injective_iff]
  exact not_injective_polarDevelopingMap

/-- **The polar rectangle has no global action–angle coordinates.** For every period `p > 0`,
no injective local diffeomorphism `Φ` from the torus bundle `T*B/Λ` over `(1, 2) × (0, 3π)`,
whose lattice `Λ` is spanned by the period forms `2π d a_i` of the polar developing map, into
`T*(ℝ/pℤ)²` pulls the canonical symplectic form back to the symplectic form of `T*B/Λ` and has
actions `a ∘ π` pulled back from the base. Action–angle coordinates on `B × T²`, injective only
on the fibres, do exist: the action–angle chart with actions `a`. -/
theorem not_exists_injective_actionAngle_polarRectangle (p : ℝ) [Fact (0 < p)] :
    ¬ ∃ (a : polarRectangle → Fin 2 → ℝ)
      (Φ : CotangentBundle.LatticeQuotient
          (CotangentBundle.developingForm (2 * π) polarDevelopingMap)
          isLocalFrameOn_developingForm_polarDevelopingMap →
        CotangentBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (Fin 2 → AddCircle p))
      (hΦ : IsLocalDiffeomorph (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
        ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (Fin 2 → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      Injective Φ ∧
        SmoothForm.mpullback Φ hΦ.contMDiff (CotangentBundle.symplecticForm
            (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (Fin 2 → AddCircle p)) =
          CotangentBundle.LatticeQuotient.symplecticForm
            isLocalFrameOn_developingForm_polarDevelopingMap
            (CotangentBundle.isClosed_developingForm (2 * π) polarDevelopingMap) ∧
        ∀ y, CotangentBundle.torusActions p (Φ y) =
          a (CotangentBundle.LatticeQuotient.proj
            isLocalFrameOn_developingForm_polarDevelopingMap y) := by
  rintro ⟨a, Φ, hΦ, hΦi, hΦσ, hΦa⟩
  have hα := isLocalFrameOn_developingForm_polarDevelopingMap
  have hclosed := CotangentBundle.isClosed_developingForm (2 * π) polarDevelopingMap
  have h := CotangentBundle.LatticeQuotient.isLagrangianTorusFibration_proj hα hclosed
  have hσc := (CotangentBundle.LatticeQuotient.isSymplectic_symplecticForm hα hclosed).isClosed
  have ha := h.contMDiff_of_actionAngle p hΦ hΦa
  have hc : p / (2 * π) ≠ 0 := div_ne_zero (Fact.out : 0 < p).ne' two_pi_pos.ne'
  have hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 (fun x ↦ (p / (2 * π)) • a x) :=
    (contDiff_const_smul (p / (2 * π))).contMDiff.comp (ha.of_le (by simp))
  -- The rescaled actions `J = (p / 2π) • a` are injective, since `a` is.
  refine not_injective_of_mem_span_polarDevelopingMap hJ (fun x i ↦ ?_)
    ((smul_right_injective _ hc).comp (h.injective_of_actionAngle p hΦ hΦσ hΦa hΦi))
  -- `2π • dJ_i = p • da_i` is a period, and the period lattice is `Λ`.
  have hdJ : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun x ↦ (p / (2 * π)) • a x) x =
      (p / (2 * π)) • mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) a x :=
    (((ha x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul _).mfderiv
  have hper : p • (ContinuousLinearMap.proj i).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) a x) ∈ h.periodLattice hσc x := by
    rw [h.periodLattice_eq_closure_of_actionAngle p hσc hΦ hΦσ hΦa (fun _ ↦ hΦi.injOn) x]
    exact AddSubgroup.subset_closure ⟨i, rfl⟩
  rw [CotangentBundle.LatticeQuotient.periodLattice_eq_closure hα hclosed x] at hper
  have hscale (L : (ℝ × ℝ) →L[ℝ] Fin 2 → ℝ) : (2 * π) • (ContinuousLinearMap.proj i).comp
      ((p / (2 * π)) • L) = p • (ContinuousLinearMap.proj i).comp L := by
    rw [ContinuousLinearMap.comp_smul, smul_smul, mul_div_cancel₀ _ two_pi_pos.ne']
  rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure, hdJ]
  exact (hscale (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) a x)).symm ▸ hper

end TauCeti
