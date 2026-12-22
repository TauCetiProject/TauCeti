/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Holomorphic
public import TauCeti.Topology.VectorBundle.Orientation.Subbundle
public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Geometry.Manifold.Complex.EulerClass
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Comparison

/-!
# The Euler number of the generalized tangent bundle

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a compact connected Riemann
surface to a manifold with a smooth almost complex structure `J`. Its generalized tangent bundle
`T_u` (`TauCeti.generalizedTangentSpace`) is the complex line subbundle of `u*TN` which is `im du`
at the regular points and the range of the leading value of `du` at the critical points. This file
computes the Euler number of `T_u` for its complex orientation, the orientation given by `J`
(Wendl, §3.3; Ivashkovich–Shevchishin, §1):

`e(T_u)[S] = χ(S) + Z(du)`

(`TauCeti.evalFundamentalClass_eulerClass_generalizedTangentOrientation`), where `Z(du)` is the
total order of the critical points of `u` (`TauCeti.totalCriticalPointOrder`). For a complex line
bundle the first Chern class is the Euler class of the complex orientation
(`TauCeti.lineFirstChernClass`), so this is the first Chern number `c₁(T_u)[S]`. Here `T_u` is not
given the structure of a complex vector bundle: it is a real plane bundle with the complex
orientation, which is all the Euler class depends on. This is the degree of `T_u` that enters the
index `ind D_u^T = χ(S) + 2 c₁(T_u)[S]` of the tangential Cauchy–Riemann operator, and through
`c₁(u*TN) = c₁(T_u) + c₁(N_u)` the index `D(u) - 2 Z(du)` of the normal Cauchy–Riemann operator of
a curve with critical points, the dimension count behind the generic regularity of simple curves.

**The bundle and its orientation.** With the topology of a subbundle of `u*TN` and the atlas of
its smooth local frames (`TauCeti.hasLocalContMDiffSubbundleFrames_generalizedTangentSpace`),
`T_u` is a real plane bundle with model fibre `Fin 2 → ℝ`. Near a point `x₀`, the derivative of
the coordinate expression of `u` factors as `dg_z = F z ∘ (z - a) ^ k` with `F z` injective and
complex linear for `J`, and the vectors with coordinates `F z 1` and `F z i` form a smooth local
frame (`TauCeti.isSubbundleFrameOn_generalizedTangentFrame`) adapted to `J`
(`TauCeti.apply_generalizedTangentFrame_zero`). The structure `J` preserves the fibres of `T_u`
(`TauCeti.generalizedTangentAlmostComplexStructure`), and its complex orientations, in which the
bases `(w, J w)` are positive, are the orientations of these frames
(`TauCeti.generalizedTangentFiberOrientation_eq_orientation`); so they are locally constant in the
frame trivializations and orient `T_u` (`TauCeti.generalizedTangentOrientation`).

**The section `du (s)`.** In the frame at `x₀`, `du_x w` has the coordinates of
`(z - a) ^ k w'`, read in the basis `1, i` of `ℂ`, where `w'` is the coordinate of `w` in the
tangent trivialization at `x₀` (`TauCeti.mfderiv_apply_eq_sum_generalizedTangentFrame`,
`TauCeti.basis_equivFun_generalizedTangentSection`). So for a continuous vector field `s` on `S`,
`x ↦ du_x (s x)` is a continuous section of `T_u`
(`TauCeti.generalizedTangentSection`, `TauCeti.continuous_generalizedTangentSection`), vanishing at
the zeros of `s` and at the critical points of `u`
(`TauCeti.generalizedTangentSection_eq_zero_iff`). Choose `s` with finitely many zeros, none of
them critical (`TauCeti.exists_contMDiffSection_regular_finite_zero_forall_mem_ne_zero`). Then the
local indices of `du (s)` are

* at a zero of `s`, where `k = 0`, the local index of `s`, for the complex orientation of `TS`
  (`TauCeti.sectionIndex_generalizedTangentSection_of_criticalPointOrder_eq_zero`): near it `du` is
  a complex linear isomorphism `TS ≅ T_u`;
* at a critical point, where `s` does not vanish, the order `k = ord(du; z)`
  (`TauCeti.sectionIndex_generalizedTangentSection_eq_criticalPointOrder`): its coordinate is
  `(y - a) ^ k` times a nonvanishing function.

Summing the local indices
(`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`), the
indices of `s` add up to `e(TS)[S] = χ(S)`
(`TauCeti.evalFundamentalClass_eulerClass_riemannSurfaceTangentOrientation`) and the orders to
`Z(du)`.

## Main definitions

* `TauCeti.generalizedTangentAlmostComplexStructure`: the restriction of `J` to a fibre of `T_u`.
* `TauCeti.generalizedTangentOrientation`: the complex orientation of `T_u`.
* `TauCeti.generalizedTangentSection`: the section `x ↦ du_x (s x)` of `T_u`.

## Main results

* `TauCeti.evalFundamentalClass_eulerClass_generalizedTangentOrientation`:
  `e(T_u)[S] = χ(S) + Z(du)`, the first Chern number of `T_u`.
* `TauCeti.mfderiv_apply_mem_generalizedTangentSpace`: `du` takes values in `T_u`.
* `TauCeti.sectionIndex_generalizedTangentSection_eq_criticalPointOrder`: at a critical point the
  local index of `du (s)` is the order of the critical point.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in
  dimension four*, Comment. Math. Helv. 85 (2010), Section 3.3.
* S. Ivashkovich and V. Shevchishin, *Structure of the moduli space in a neighborhood of a cusp
  curve and meromorphic hulls*, Invent. Math. 136 (1999), Section 1.
-/

public noncomputable section

open Bundle ContinuousLinearMap Filter Function Metric Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {J : SmoothAlmostComplexStructure I N}

section Frame

variable {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} {x₀ : S} {k : ℕ} {r : ℝ} {F : ℂ → ℂ →L[ℝ] E}

/-- **The derivative of the curve in the leading factor.** In the tangent trivialization at `u x₀`,
the derivative of `u` at a point `x` of the chart at `x₀`, with chart image `z` in the ball, sends a
tangent vector with coordinate `w` in the tangent trivialization at `x₀` to `F z ((z - a) ^ k w)`,
`a` the chart image of `x₀`. -/
theorem trivializationAt_mfderiv_snd_eq_leadingFactor_apply
    (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k))
    {x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r)
    (w : TangentSpace 𝓘(ℝ, ℂ) x) :
    (trivializationAt E (TangentSpace I) (u x₀) ⟨u x, mfderiv 𝓘(ℝ, ℂ) I u x w⟩).2 =
      F (extChartAt 𝓘(ℝ, ℂ) x₀ x)
        ((extChartAt 𝓘(ℝ, ℂ) x₀ x - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k *
          (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀ ⟨x, w⟩).2) := by
  have hux' : u x ∈ (chartAt H (u x₀)).source := by
    rw [← extChartAt_source I]
    exact apply_mem_extChartAt_source_of_mem_ball hs hx
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) I u x := (u.contMDiff x).mdifferentiableAt (by simp)
  -- The coordinate expression of `u` in the charts at `x₀` and `u x₀` is differentiable at the
  -- chart image of `x`.
  have hd : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) (extChartAt 𝓘(ℝ, ℂ) x₀ x) := by
    have hx' : x ∈ (chartAt ℂ x₀).source := by rw [← extChartAt_source 𝓘(ℝ, ℂ)]; exact hx.1
    simpa only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id,
      differentiableWithinAt_univ] using ((mdifferentiableAt_iff_of_mem_source hx' hux').1 hmd).2
  rw [← hmd.fderiv_writtenInExtChartAt_trivializationAt_snd hx.1 hux' hd w, hfac _ hx.2]
  simp only [ContinuousLinearMap.comp_apply, lsmul_apply, smul_eq_mul]

omit [IsManifold 𝓘(ℂ) ∞ S] in
/-- **The leading factor frame is adapted to `J`.** If the leading factor `F` is complex linear
for the structure read in the chart, `J (F z 1) = F z i`, then `J` sends the first vector of the
frame to the second. -/
theorem apply_generalizedTangentFrame_zero (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    (hJF : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      J.inChart (u x₀) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u z) ∘L F z =
        F z ∘L lsmul ℝ ℂ Complex.I)
    {x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r) :
    J (u x) (generalizedTangentFrame u x₀ F 0 x) = generalizedTangentFrame u x₀ F 1 x := by
  set τ := trivializationAt E (TangentSpace I) (u x₀)
  have hux : u x ∈ (extChartAt I (u x₀)).source := apply_mem_extChartAt_source_of_mem_ball hs hx
  have hτ : u x ∈ τ.baseSet := apply_mem_trivializationAt_baseSet_of_mem_ball hs hx
  have hg : writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u (extChartAt 𝓘(ℝ, ℂ) x₀ x) =
      extChartAt I (u x₀) (u x) := by
    simp only [writtenInExtChartAt, Function.comp_apply]
    rw [(extChartAt 𝓘(ℝ, ℂ) x₀).left_inv hx.1]
  have h := congr($(hJF _ hx.2) 1)
  simp only [ContinuousLinearMap.comp_apply, lsmul_apply, smul_eq_mul, mul_one, hg,
    J.inChart_extChartAt_apply (u x₀) hux] at h
  simp only [generalizedTangentFrame_apply, Complex.coe_basisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [← h, τ.symm_apply_apply_mk hτ]

/-- **The derivative of the curve in the leading factor frame.** At a point `x` of the chart at
`x₀` with chart image `z` in the ball, `du_x w` is the combination of the frame with coordinates
`(z - a) ^ k w'` read in the basis `1, i` of `ℂ`, where `w'` is the coordinate of `w` in the
tangent trivialization at `x₀` and `a` the chart image of `x₀`. -/
theorem mfderiv_apply_eq_sum_generalizedTangentFrame (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k))
    {x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r)
    (w : TangentSpace 𝓘(ℝ, ℂ) x) :
    mfderiv 𝓘(ℝ, ℂ) I u x w = ∑ i, Complex.basisOneI.equivFun
        ((extChartAt 𝓘(ℝ, ℂ) x₀ x - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k *
          (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀ ⟨x, w⟩).2) i •
        generalizedTangentFrame u x₀ F i x := by
  set τ := trivializationAt E (TangentSpace I) (u x₀)
  have hτ : u x ∈ τ.baseSet := apply_mem_trivializationAt_baseSet_of_mem_ball hs hx
  set c := Complex.basisOneI.equivFun
    ((extChartAt 𝓘(ℝ, ℂ) x₀ x - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k *
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀ ⟨x, w⟩).2)
  -- Computed in the tangent space at `u x`, the combination is read in `τ` as the leading factor
  -- applied to the combination of `1, i` with coefficients `c`.
  have key : (∑ i, c i • τ.symmL ℝ (u x) (F (extChartAt 𝓘(ℝ, ℂ) x₀ x) (Complex.basisOneI i)) :
      TangentSpace I (u x)) = mfderiv 𝓘(ℝ, ℂ) I u x w := by
    have h : (∑ i, c i • τ.symmL ℝ (u x) (F (extChartAt 𝓘(ℝ, ℂ) x₀ x) (Complex.basisOneI i)) :
        TangentSpace I (u x)) = τ.symmL ℝ (u x) (F (extChartAt 𝓘(ℝ, ℂ) x₀ x)
          (∑ i, c i • Complex.basisOneI i)) := by
      simp only [map_sum, map_smul]
    rw [h, Complex.basisOneI.sum_equivFun, τ.symmL_apply (R := ℝ) hτ,
      ← trivializationAt_mfderiv_snd_eq_leadingFactor_apply hs hfac hx, τ.symm_apply_apply_mk hτ]
  rw [← key]
  simp only [generalizedTangentFrame_apply, τ.symmL_apply (R := ℝ) hτ]
  -- The two sums are the same sum, formed in `TangentSpace I (u x)` and in the pullback fibre.
  rfl

end Frame

section Bundle

variable [FiniteDimensional ℝ E] [I.Boundaryless] [PreconnectedSpace S]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
  (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-- The almost complex structure on the fibre at `x` of the generalized tangent bundle of a
nonconstant smooth pseudoholomorphic curve: the restriction of `J (u x)`, which preserves it. -/
def generalizedTangentAlmostComplexStructure (x : S) :
    AlmostComplexStructure (generalizedTangentSubbundle I u x) :=
  (J.almostComplexStructureAt (u x)).restrict (generalizedTangentSpace I u x) fun _ hw ↦ by
    rw [J.almostComplexStructureAt_apply]
    exact toEndomorphism_apply_mem_generalizedTangentSpace u.contMDiff hJu hne hw

/-- The almost complex structure of a fibre of the generalized tangent bundle is `J (u x)`. -/
@[simp]
theorem coe_generalizedTangentAlmostComplexStructure_apply (x : S)
    (w : generalizedTangentSubbundle I u x) :
    (generalizedTangentAlmostComplexStructure hJu hne x w : (u *ᵖ (TangentSpace I)) x) =
      J (u x) (w : (u *ᵖ (TangentSpace I)) x) :=
  ((J.almostComplexStructureAt (u x)).coe_restrict_apply _ _ w).trans
    (J.almostComplexStructureAt_apply (u x) _)

/-- The complex orientation of the fibre at `x` of the generalized tangent bundle: the orientation
in which the bases `(w, J w)` are positive. -/
def generalizedTangentFiberOrientation (x : S) :
    Orientation ℝ (generalizedTangentSubbundle I u x) (Fin 2) :=
  haveI : FiniteDimensional ℝ ((u *ᵖ (TangentSpace I)) x) := inferInstanceAs (FiniteDimensional ℝ E)
  (generalizedTangentAlmostComplexStructure hJu hne x).orientation
    (finrank_generalizedTangentSpace u.contMDiff hJu hne x)

/-- The complex orientation of a fibre of the generalized tangent bundle is the complex orientation
of the restriction of `J` to it. -/
theorem generalizedTangentFiberOrientation_def (x : S) :
    haveI : FiniteDimensional ℝ ((u *ᵖ (TangentSpace I)) x) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    generalizedTangentFiberOrientation hJu hne x =
      (generalizedTangentAlmostComplexStructure hJu hne x).orientation
        (finrank_generalizedTangentSpace u.contMDiff hJu hne x) :=
  (rfl)

variable {x₀ : S} {k : ℕ} {r : ℝ} {F : ℂ → ℂ →L[ℝ] E}

include hJu hne in
/-- In the leading factor frame, which is adapted to `J`, the complex orientation of a fibre of
the generalized tangent bundle is the orientation of the frame. -/
theorem generalizedTangentFiberOrientation_eq_orientation (hr : 0 < r)
    (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    (hF : ContDiffOn ℝ ∞ F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (hinj : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z))
    (hJF : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      J.inChart (u x₀) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u z) ∘L F z =
        F z ∘L lsmul ℝ ℂ Complex.I)
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k))
    {x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r) :
    generalizedTangentFiberOrientation hJu hne x =
      ((isSubbundleFrameOn_generalizedTangentFrame hr hs hF hinj hfac).1.basis hx).orientation := by
  have : FiniteDimensional ℝ ((u *ᵖ (TangentSpace I)) x) := inferInstanceAs (FiniteDimensional ℝ E)
  refine (generalizedTangentAlmostComplexStructure hJu hne x).orientation_eq_basis_orientation
    (n := 1) (fun i ↦ ?_) _
  obtain rfl : i = 0 := Subsingleton.elim i 0
  apply Subtype.ext
  -- The indices `2 * 0 + 1` and `2 * 0` of `Fin 2` are `1` and `0`, and the restricted structure
  -- acts on the frame as `J (u x)`.
  rw [coe_generalizedTangentAlmostComplexStructure_apply]
  exact (IsSubbundleFrameOn.coe_basis _ hx 1).trans ((apply_generalizedTangentFrame_zero hs hJF
    hx).symm.trans (congrArg (fun v ↦ J (u x) v) (IsSubbundleFrameOn.coe_basis _ hx 0).symm))

include hJu hne in
/-- The trivialization of the leading factor frame reads the complex orientation of each fibre of
the generalized tangent bundle over its domain as the standard orientation of `Fin 2 → ℝ`. -/
theorem mapOrientation_trivialization_generalizedTangentFiberOrientation (hr : 0 < r)
    (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    (hF : ContDiffOn ℝ ∞ F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (hinj : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z))
    (hJF : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      J.inChart (u x₀) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u z) ∘L F z =
        F z ∘L lsmul ℝ ℂ Complex.I)
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k))
    (hU : IsOpen ((extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    {x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    ((isSubbundleFrameOn_generalizedTangentFrame hr hs hF hinj hfac).1.trivialization hU
        ).mapOrientation (Fin 2) (by rwa [IsSubbundleFrameOn.trivialization_baseSet])
        (generalizedTangentFiberOrientation hJu hne x) =
      (Pi.basisFun ℝ (Fin 2)).orientation := by
  rw [generalizedTangentFiberOrientation_eq_orientation hJu hne hr hs hF hinj hJF hfac hx]
  exact (isSubbundleFrameOn_generalizedTangentFrame hr hs hF hinj hfac).1
    |>.mapOrientation_trivialization_basis_orientation hU hx

/-- **The complex orientation of the generalized tangent bundle.** The generalized tangent bundle
of a nonconstant smooth pseudoholomorphic curve, with the topology of a subbundle of `u*TN` and
the atlas of its smooth local frames, is oriented by the complex orientations of its fibres, in
which the bases `(w, J w)` are positive. -/
def generalizedTangentOrientation :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    haveI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    VectorBundleOrientation (Fin 2 → ℝ) (fun x ↦ generalizedTangentSubbundle I u x) (Fin 2) :=
  letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  haveI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  { toFun := generalizedTangentFiberOrientation hJu hne
    eventually_mapOrientation_eq' := fun b ↦ by
      let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      -- Near `b`, read the orientations in the trivialization of the `J`-adapted leading factor
      -- frame at `b`, where they are all the standard orientation.
      obtain ⟨k, r, hr, hs, F, hF, hinj, hJF, hfac⟩ :=
        exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow u.contMDiff hJu hne b
      have hU : IsOpen ((extChartAt 𝓘(ℝ, ℂ) b).source ∩
          extChartAt 𝓘(ℝ, ℂ) b ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) b b) r) :=
        isOpen_extChartAt_preimage' b isOpen_ball
      have hbU : b ∈ (extChartAt 𝓘(ℝ, ℂ) b).source ∩
          extChartAt 𝓘(ℝ, ℂ) b ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) b b) r :=
        ⟨mem_extChartAt_source b, mem_ball_self hr⟩
      have hY := (isSubbundleFrameOn_generalizedTangentFrame hr hs hF hinj hfac).1
      have hread := fun x (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source ∩
          extChartAt 𝓘(ℝ, ℂ) b ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) b b) r) ↦
        mapOrientation_trivialization_generalizedTangentFiberOrientation hJu hne hr hs hF hinj hJF
          hfac hU hx
      refine (hY.trivialization hU).eventually_mapOrientation_eq_of_eventually (by simp) _
        (by rwa [IsSubbundleFrameOn.trivialization_baseSet])
        (FiberBundle.mem_baseSet_trivializationAt' b) ?_
      filter_upwards [hU.mem_nhds hbU] with x hx hx'
      rw [hread x hx, hread b hbU] }

/-- The complex orientation of the generalized tangent bundle orients each fibre by the complex
orientation of the restriction of `J`. -/
@[simp]
theorem generalizedTangentOrientation_apply (x : S) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    haveI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    generalizedTangentOrientation hJu hne x = generalizedTangentFiberOrientation hJu hne x :=
  (rfl)

include hJu hne in
/-- **The derivative takes values in the generalized tangent bundle.** For a nonconstant smooth
pseudoholomorphic curve on a connected Riemann surface, `du_x w` lies in the fibre of the
generalized tangent bundle at `x`, for every tangent vector `w` at `x`. -/
theorem mfderiv_apply_mem_generalizedTangentSpace (x : S) (w : TangentSpace 𝓘(ℝ, ℂ) x) :
    mfderiv 𝓘(ℝ, ℂ) I u x w ∈ generalizedTangentSubbundle I u x := by
  obtain ⟨k, r, hr, hs, F, hF, hinj, -, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow u.contMDiff hJu hne x
  have hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x).source ∩
      extChartAt 𝓘(ℝ, ℂ) x ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x x) r :=
    ⟨mem_extChartAt_source x, mem_ball_self hr⟩
  have hY := (isSubbundleFrameOn_generalizedTangentFrame hr hs hF hinj hfac).1
  rw [mfderiv_apply_eq_sum_generalizedTangentFrame hs hfac hx]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hY.apply_mem i hx)

/-- The section `x ↦ du_x (s x)` of the generalized tangent bundle given by a vector field `s` on
the Riemann surface. -/
def generalizedTangentSection (s : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x) (x : S) :
    generalizedTangentSubbundle I u x :=
  ⟨mfderiv 𝓘(ℝ, ℂ) I u x (s x), mfderiv_apply_mem_generalizedTangentSpace hJu hne x (s x)⟩

@[simp]
theorem coe_generalizedTangentSection (s : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x) (x : S) :
    (generalizedTangentSection hJu hne s x : (u *ᵖ (TangentSpace I)) x) =
      mfderiv 𝓘(ℝ, ℂ) I u x (s x) :=
  (rfl)

/-- The section `du (s)` of the generalized tangent bundle is continuous, for the topology of a
subbundle of `u*TN`, when the vector field `s` is continuous. -/
theorem continuous_generalizedTangentSection {s : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x}
    (hs : Continuous fun x ↦ (⟨x, s x⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    Continuous fun x ↦ TotalSpace.mk' (Fin 2 → ℝ) x (generalizedTangentSection hJu hne s x) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  refine (isEmbedding_totalSpace_subbundle E (Fin 2 → ℝ)
    (generalizedTangentSubbundle I u)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding (F := E) (E := TangentSpace I)
    (u : S → N)).continuous_iff.2 ?_
  -- In the tangent bundle of `N`, the section is the tangent map of `u` applied to `s`.
  exact continuous_id.prodMk ((u.contMDiff.continuous_tangentMap (by simp)).comp hs)

/-- In the leading factor frame at `x₀`, the coordinates of `du_x (s x)` are `(z - a) ^ k s'`, read
in the basis `1, i` of `ℂ`, where `z` and `a` are the chart images of `x` and `x₀` and `s'` is the
coordinate of `s x` in the tangent trivialization at `x₀`. -/
theorem basis_equivFun_generalizedTangentSection (hr : 0 < r)
    (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    (hF : ContDiffOn ℝ ∞ F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (hinj : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z))
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k))
    {x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r)
    (s : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x) :
    ((isSubbundleFrameOn_generalizedTangentFrame hr hs hF hinj hfac).1.basis hx).equivFun
        (generalizedTangentSection hJu hne s x) =
      Complex.basisOneI.equivFun ((extChartAt 𝓘(ℝ, ℂ) x₀ x - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k *
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀ ⟨x, s x⟩).2) := by
  refine ((isSubbundleFrameOn_generalizedTangentFrame hr hs hF hinj hfac).1.basis
    hx).equivFun.symm.injective ?_
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [IsSubbundleFrameOn.coe_basis_equivFun_symm, coe_generalizedTangentSection,
    mfderiv_apply_eq_sum_generalizedTangentFrame hs hfac hx]

include hJu hne in
/-- The section `du (s)` vanishes exactly at the zeros of `s` and at the critical points of
`u`. -/
theorem generalizedTangentSection_eq_zero_iff (s : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x) (x : S) :
    generalizedTangentSection hJu hne s x = 0 ↔ s x = 0 ∨ criticalPointOrder I u x ≠ 0 := by
  rw [← Submodule.coe_eq_zero, coe_generalizedTangentSection]
  by_cases hc : criticalPointOrder I u x = 0
  · have hinj := (criticalPointOrder_eq_zero_iff u.contMDiff hJu hne x).1 hc
    simp only [hc, ne_eq, not_true_eq_false, or_false]
    -- The zero of the pullback fibre at `x` is the zero of `TangentSpace I (u x)`.
    exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ by rw [h]; exact map_zero _⟩
  · have h0 := (criticalPointOrder_pos_iff u.contMDiff hJu hne x).1 (Nat.pos_of_ne_zero hc)
    simp only [hc, ne_eq, not_false_eq_true, or_true, iff_true, h0]
    -- The zero of the pullback fibre at `x` is the zero of `TangentSpace I (u x)`.
    exact zero_apply _

variable [T2Space S]

include hJu hne in
/-- **The local index of `du (s)` at a regular zero of `s`.** At a zero `z` of a continuous vector
field `s` which is not a critical point of `u`, the section `du (s)` of the generalized tangent
bundle has the local index of `s`, for the complex orientations: near `z` the derivative of `u` is
a complex linear isomorphism of `TS` onto `T_u`. -/
theorem sectionIndex_generalizedTangentSection_of_criticalPointOrder_eq_zero
    {s : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x}
    (hs : Continuous fun x ↦ (⟨x, s x⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) {z : S}
    (hz : criticalPointOrder I u z = 0) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    haveI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    (generalizedTangentOrientation hJu hne).sectionIndex (by simp)
        (complexHomologicalOrientation S) (continuous_generalizedTangentSection hJu hne hs) z =
      (riemannSurfaceTangentOrientation S).sectionIndex Complex.finrank_real_complex
        (complexHomologicalOrientation S) hs z := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  have := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  obtain ⟨k, r, hr, hsu, F, hF, hinj, hJF, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow u.contMDiff hJu hne z
  obtain rfl : k = 0 :=
    (criticalPointOrder_eq_of_fderiv_eq_of_ball hr hF.continuousOn hinj hfac).symm.trans hz
  have hU₀ : IsOpen ((extChartAt 𝓘(ℝ, ℂ) z).source ∩
      extChartAt 𝓘(ℝ, ℂ) z ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) z z) r) :=
    isOpen_extChartAt_preimage' z isOpen_ball
  have hzU₀ : z ∈ (extChartAt 𝓘(ℝ, ℂ) z).source ∩
      extChartAt 𝓘(ℝ, ℂ) z ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) z z) r :=
    ⟨mem_extChartAt_source z, mem_ball_self hr⟩
  have hY := (isSubbundleFrameOn_generalizedTangentFrame hr hsu hF hinj hfac).1
  set e₁ := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z
  -- Near `z`, the tangent trivialization at `z` reads the orientation of `S` as at `z`.
  obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1
    ((riemannSurfaceTangentOrientation S).eventually_mapOrientation_eq' z)
  refine VectorBundleOrientation.sectionIndex_eq_of_snd_apply_eq_apply
    (riemannSurfaceTangentOrientation S) (generalizedTangentOrientation hJu hne)
    Complex.finrank_real_complex (by simp) (complexHomologicalOrientation S) hs
    (continuous_generalizedTangentSection hJu hne hs) e₁ (hY.trivialization hU₀)
    Complex.basisOneI.equivFun.toContinuousLinearEquiv
    (U := ((extChartAt 𝓘(ℝ, ℂ) z).source ∩
      extChartAt 𝓘(ℝ, ℂ) z ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) z z) r) ∩ W ∩ e₁.baseSet)
    ((hU₀.inter hWo).inter e₁.open_baseSet)
    ⟨⟨hzU₀, hzW⟩, FiberBundle.mem_baseSet_trivializationAt' z⟩ (fun _ hx ↦ hx.2)
    (fun _ hx ↦ by rw [IsSubbundleFrameOn.trivialization_baseSet]; exact hx.1.1)
    («ω» := Complex.orientation) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact (hW x hx.1.2 hx.2).trans
      (mapOrientation_trivializationAt_riemannSurfaceTangentOrientation_self z)
  · rw [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, Complex.orientation,
      Module.Basis.orientation_map_equivFun, generalizedTangentOrientation_apply]
    exact mapOrientation_trivialization_generalizedTangentFiberOrientation hJu hne hr hsu hF hinj
      hJF hfac hU₀ hx.1.1
  · rw [IsSubbundleFrameOn.trivialization_apply _ _ (p := TotalSpace.mk' (Fin 2 → ℝ) x _) hx.1.1]
    -- Reduce the projection of the pair and the fibre of the point of the total space.
    dsimp only
    rw [basis_equivFun_generalizedTangentSection hJu hne hr hsu hF hinj hfac hx.1.1, pow_zero,
      one_mul, LinearEquiv.coe_toContinuousLinearEquiv']

omit [T2Space S] in
include hJu hne in
/-- Near the chart image of `x₀`, the section `du (s)` read in the leading factor frame at `x₀`
through the chart at `x₀` is the coordinate of `s` in the tangent trivialization at `x₀` times
`(y - a) ^ k`, `a` the chart image of `x₀`, read in the basis `1, i` of `ℂ`. -/
theorem eventually_trivialization_generalizedTangentSection_snd_eq (hr : 0 < r)
    (hs : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      u ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) ∈ (extChartAt I (u x₀)).source)
    (hF : ContDiffOn ℝ ∞ F (ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (hinj : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r, Injective (F z))
    (hfac : ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r,
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x₀ u) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x₀ x₀) ^ k))
    (hU : IsOpen ((extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r))
    (s : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    ∀ᶠ y in 𝓝 (chartAt ℂ x₀ x₀),
      ((isSubbundleFrameOn_generalizedTangentFrame hr hs hF hinj hfac).1.trivialization hU
          ⟨(chartAt ℂ x₀).symm y, generalizedTangentSection hJu hne s ((chartAt ℂ x₀).symm y)⟩).2 =
        Complex.basisOneI.equivFun.toContinuousLinearEquiv
          ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀
              ⟨(chartAt ℂ x₀).symm y, s ((chartAt ℂ x₀).symm y)⟩).2 *
            ((fun y ↦ y - chartAt ℂ x₀ x₀) ^ k) y) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  set φ := chartAt ℂ x₀
  -- The extended chart of the Riemann surface is its chart.
  have hext (x : S) : extChartAt 𝓘(ℝ, ℂ) x₀ x = φ x := by
    rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  filter_upwards [φ.open_target.mem_nhds (φ.map_source (mem_chart_source ℂ x₀)),
    ball_mem_nhds (φ x₀) hr] with y hyφ hyr
  have hx : φ.symm y ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
      extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) r :=
    ⟨by rw [extChartAt_source]; exact φ.map_target hyφ, by
      simp only [mem_preimage, hext, φ.right_inv hyφ]; exact hyr⟩
  rw [IsSubbundleFrameOn.trivialization_apply _ _
    (p := TotalSpace.mk' (Fin 2 → ℝ) (φ.symm y) _) hx]
  -- Reduce the projection of the pair and the fibre of the point of the total space.
  dsimp only
  rw [basis_equivFun_generalizedTangentSection hJu hne hr hs hF hinj hfac hx, hext, hext,
    φ.right_inv hyφ, mul_comm, Pi.pow_apply, LinearEquiv.coe_toContinuousLinearEquiv']

include hJu hne in
/-- **The local index of `du (s)` at a critical point.** At a critical point `z` of `u` where the
continuous vector field `s` does not vanish, the section `du (s)` of the generalized tangent bundle
has local index the order `ord(du; z)` of the critical point: in the leading factor frame its
coordinate is `(w - a) ^ k` times the nonvanishing coordinate of `s`. -/
theorem sectionIndex_generalizedTangentSection_eq_criticalPointOrder
    {s : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x}
    (hs : Continuous fun x ↦ (⟨x, s x⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) {z : S} (hsz : s z ≠ 0) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    haveI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    (generalizedTangentOrientation hJu hne).sectionIndex (by simp)
        (complexHomologicalOrientation S) (continuous_generalizedTangentSection hJu hne hs) z =
      criticalPointOrder I u z := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  have := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  obtain ⟨k, r, hr, hsu, F, hF, hinj, hJF, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow u.contMDiff hJu hne z
  rw [criticalPointOrder_eq_of_fderiv_eq_of_ball hr hF.continuousOn hinj hfac]
  have hU₀ : IsOpen ((extChartAt 𝓘(ℝ, ℂ) z).source ∩
      extChartAt 𝓘(ℝ, ℂ) z ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) z z) r) :=
    isOpen_extChartAt_preimage' z isOpen_ball
  have hzU₀ : z ∈ (extChartAt 𝓘(ℝ, ℂ) z).source ∩
      extChartAt 𝓘(ℝ, ℂ) z ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) z z) r :=
    ⟨mem_extChartAt_source z, mem_ball_self hr⟩
  have hY := (isSubbundleFrameOn_generalizedTangentFrame hr hsu hF hinj hfac).1
  set e₁ := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z
  set φ := chartAt ℂ z
  have hzφ : z ∈ φ.source := mem_chart_source ℂ z
  -- The coordinate of `s` in the tangent trivialization at `z`, read in the chart.
  set v : ℂ → ℂ := fun y ↦ (e₁ ⟨φ.symm y, s (φ.symm y)⟩).2
  have hv : ContinuousAt v (φ z) := by
    have h₁ : ContinuousAt (fun p : TangentBundle 𝓘(ℝ, ℂ) S ↦ (e₁ p).2) ⟨z, s z⟩ :=
      continuousAt_snd.comp (e₁.continuousOn.continuousAt
        (e₁.open_source.mem_nhds (e₁.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt' z))))
    have h₂ : ContinuousAt (fun y ↦ (⟨φ.symm y, s (φ.symm y)⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) (φ z) :=
      hs.continuousAt.comp (φ.continuousAt_symm (φ.map_source hzφ))
    exact h₁.comp_of_eq h₂ (by rw [φ.left_inv hzφ])
  have hv₀ : v (φ z) ≠ 0 := by
    simp only [v]
    rw [φ.left_inv hzφ]
    exact (e₁.snd_apply_ne_zero_iff ℝ (v := TotalSpace.mk' ℂ z (s z))
      (FiberBundle.mem_baseSet_trivializationAt' z)).2 hsz
  have key := VectorBundleOrientation.sectionIndex_eq_analyticOrderNatAt_of_eventually_eq_apply_mul
    Complex.finrank_real_complex (complexHomologicalOrientation S)
    (generalizedTangentOrientation hJu hne) (by simp)
    (continuous_generalizedTangentSection hJu hne hs)
    (hY.trivialization hU₀) Complex.basisOneI.equivFun.toContinuousLinearEquiv φ
    (by rw [IsSubbundleFrameOn.trivialization_baseSet]; exact hzU₀) hzφ («ω» := Complex.orientation)
    (by
      filter_upwards [hU₀.mem_nhds hzU₀] with x hx hx'
      rw [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, Complex.orientation,
        Module.Basis.orientation_map_equivFun, generalizedTangentOrientation_apply]
      exact mapOrientation_trivialization_generalizedTangentFiberOrientation hJu hne hr hsu hF
        hinj hJF hfac hU₀ hx)
    (localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := 1) z) hzφ)
    hv hv₀ (σ := (fun y ↦ y - φ z) ^ k) ((analyticAt_id.sub analyticAt_const).pow k)
    (eventually_trivialization_generalizedTangentSection_snd_eq hJu hne hr hsu hF hinj hfac hU₀ s)
  rw [key]
  simp [analyticOrderNatAt, analyticOrderAt_centeredMonomial]

variable [CompactSpace S]

include hJu hne in
/-- **The Euler number of the generalized tangent bundle.** For a nonconstant smooth
pseudoholomorphic curve `u : S → N` on a compact connected Riemann surface, the Euler class of the
generalized tangent bundle `T_u`, a real plane bundle with the complex orientation given by `J`,
evaluated on the fundamental class of `S`, is the Euler characteristic of `S` plus the total order
`Z(du)` of the critical points of `u`: `e(T_u)[S] = χ(S) + Z(du)`. Since the first Chern class of
a complex line bundle is the Euler class of its complex orientation, this is informally the first
Chern number `c₁(T_u)[S]`; here `T_u` is only a real plane bundle with the complex orientation, and
`TauCeti.lineFirstChernClass`, which needs a complex vector bundle, is not applied to it. -/
theorem evalFundamentalClass_eulerClass_generalizedTangentOrientation :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    haveI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        ((generalizedTangentOrientation hJu hne).eulerClass (by simp))).down =
      eulerChar S + totalCriticalPointOrder I u := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  have := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  have hF₂ : Module.finrank ℝ (Fin 2 → ℝ) = 1 + 1 := by simp
  -- The critical points are finitely many.
  have hC := finite_support_criticalPointOrder u.contMDiff hJu hne
  -- A vector field with finitely many zeros, none of them critical.
  obtain ⟨s, -, hsZ, hsC⟩ :=
    exists_contMDiffSection_regular_finite_zero_forall_mem_ne_zero (n := 1)
      (V := (TangentSpace 𝓘(ℝ, ℂ) : S → Type)) (X := ℂ) (F := ℂ) rfl hC.countable
  have hscont : Continuous fun x ↦ (⟨x, s x⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    s.contMDiff.continuous
  have ht := continuous_generalizedTangentSection hJu hne hscont
  have hzero := generalizedTangentSection_eq_zero_iff hJu hne s
  have htZ : {x | generalizedTangentSection hJu hne s x = 0}.Finite :=
    (hsZ.union hC).subset fun x hx ↦ (hzero x).1 hx
  rw [(generalizedTangentOrientation hJu hne).evalFundamentalClass_eulerClass_eq_sum_sectionIndex
    hF₂ (complexHomologicalOrientation S) ht Complex.finrank_real_complex htZ]
  -- The zeros of `du (s)` are those of `s`, which are regular points of `u`, and the critical
  -- points of `u`, where `s` does not vanish.
  classical
  have hsplit : htZ.toFinset = hsZ.toFinset ∪ hC.toFinset := by
    ext x
    simp [hzero x]
  have hdisj : Disjoint hsZ.toFinset hC.toFinset :=
    Finset.disjoint_left.2 fun x hx hx' ↦ hsC x (hC.mem_toFinset.1 hx') (hsZ.mem_toFinset.1 hx)
  -- The Euler number of the tangent bundle is the Euler characteristic.
  have hχ := evalFundamentalClass_eulerClass_riemannSurfaceTangentOrientation (M := S)
  rw [(riemannSurfaceTangentOrientation S).evalFundamentalClass_eulerClass_eq_sum_sectionIndex
    Complex.finrank_real_complex (complexHomologicalOrientation S) hscont
    Complex.finrank_real_complex hsZ] at hχ
  rw [hsplit, Finset.sum_union hdisj, ← hχ, totalCriticalPointOrder_def,
    finsum_eq_sum_of_support_subset _ hC.coe_toFinset.symm.subset, Nat.cast_sum]
  congr 1
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    exact sectionIndex_generalizedTangentSection_of_criticalPointOrder_eq_zero hJu hne hscont
      (by_contra fun h ↦ hsC z h (hsZ.mem_toFinset.1 hz))
  · exact Finset.sum_congr rfl fun z hz ↦
      sectionIndex_generalizedTangentSection_eq_criticalPointOrder hJu hne hscont
        (hsC z (hC.mem_toFinset.1 hz))

end Bundle

end TauCeti
