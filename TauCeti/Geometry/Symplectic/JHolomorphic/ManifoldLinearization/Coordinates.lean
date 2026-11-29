/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coordinate expressions of the linearization along a pseudoholomorphic map

An ambient section along a curve is read in the chart of the pullback tangent bundle.
The differential of each chart transition transports the normalized linearization. This
allows its smoothness to be checked in fixed charts as the evaluation point varies.
-/

public noncomputable section
open Bundle FiberBundle ContinuousLinearMap Filter Set
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)

local notation "V" => ((f : S → N) *ᵖ (TangentSpace I))

/-- An ambient section is read in the tangent trivialization of the target chart and
parametrized by the inverse source chart. -/
def ambientSectionInExtChartAt (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)
    (ξ : ∀ y : S, ((f : S → N) *ᵖ (TangentSpace I)) y) (x : S) (z : ℂ) : E :=
  let y := (extChartAt 𝓘(ℝ, ℂ) x).symm z
  (trivializationAt E (TangentSpace I) (f x) ⟨f y, ξ y⟩).2

/-- Compute the coordinate section using the inverse source chart and the preferred tangent
trivialization in the target. -/
theorem ambientSectionInExtChartAt_def
    (ξ : ∀ y : S, V y) (x : S) (z : ℂ) :
    ambientSectionInExtChartAt f ξ x z =
      let y := (extChartAt 𝓘(ℝ, ℂ) x).symm z
      (trivializationAt E (TangentSpace I) (f x) ⟨f y, ξ y⟩).2 :=
  (rfl)

omit [IsManifold I ∞ N] in
/-- Chart representations of a smooth map agree on the germ after changing both charts. -/
theorem writtenInExtChartAt_eventuallyEq_coordChange {b x : S}
    (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source) (hfb : f x ∈ (extChartAt I (f b)).source) :
    let Ψ := extChartAt 𝓘(ℝ, ℂ) b ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
    let Φ := extChartAt I (f x) ∘ (extChartAt I (f b)).symm
    writtenInExtChartAt 𝓘(ℝ, ℂ) I x f =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)]
      Φ ∘ writtenInExtChartAt 𝓘(ℝ, ℂ) I b f ∘ Ψ := by
  intro Ψ Φ
  let χ := extChartAt 𝓘(ℝ, ℂ) x
  have hc : ContinuousAt χ.symm (χ x) :=
    (continuousOn_extChartAt_symm x (χ x) (mem_extChartAt_target x)).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hc' : χ.symm (χ x) = x := χ.left_inv (mem_extChartAt_source x)
  have hb' := hc.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds (hc' ▸ hb))
  have hfb' := (f.contMDiff.continuous.continuousAt.comp hc).preimage_mem_nhds
    ((isOpen_extChartAt_source (f b)).mem_nhds (hc' ▸ hfb))
  filter_upwards [hb', hfb'] with z hz hzf
  simp only [writtenInExtChartAt, Function.comp_apply, Ψ, Φ]
  have hzf' : f (χ.symm z) ∈ (extChartAt I (f b)).source := hzf
  rw [(extChartAt 𝓘(ℝ, ℂ) b).left_inv hz, (extChartAt I (f b)).left_inv hzf']

section Tangent
variable [I.Boundaryless]

/-- Ambient section coordinates in neighboring preferred charts transform by the derivative of
the target-chart transition composed with the source-chart transition. -/
theorem ambientSectionInExtChartAt_eventuallyEq_coordChange {b x : S}
    (ξ : ∀ y : S, V y)
    (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source) (hfb : f x ∈ (extChartAt I (f b)).source) :
    let Ψ := extChartAt 𝓘(ℝ, ℂ) b ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
    let Φ := extChartAt I (f x) ∘ (extChartAt I (f b)).symm
    ambientSectionInExtChartAt f ξ x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)]
      fun z ↦ fderiv ℝ Φ (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f (Ψ z))
        (ambientSectionInExtChartAt f ξ b (Ψ z)) := by
  intro Ψ Φ
  let χ := extChartAt 𝓘(ℝ, ℂ) x
  have hc : ContinuousAt χ.symm (χ x) :=
    (continuousOn_extChartAt_symm x (χ x) (mem_extChartAt_target x)).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hx : χ.symm (χ x) = x := χ.left_inv (mem_extChartAt_source x)
  have hb' := hc.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds (hx ▸ hb))
  have hf := f.contMDiff.continuous.continuousAt.comp hc
  have hfb' := hf.preimage_mem_nhds ((isOpen_extChartAt_source (f b)).mem_nhds (hx ▸ hfb))
  have hfx0 : (f ∘ χ.symm) (χ x) ∈ (extChartAt I (f x)).source := by
    rw [Function.comp_apply, hx]
    exact mem_extChartAt_source (f x)
  have hfx' := hf.preimage_mem_nhds ((isOpen_extChartAt_source (f x)).mem_nhds hfx0)
  filter_upwards [hb', hfb', hfx'] with z hz hzf hzx
  let y := χ.symm z
  have hleft : (extChartAt 𝓘(ℝ, ℂ) b).symm (Ψ z) = y :=
    (extChartAt 𝓘(ℝ, ℂ) b).left_inv hz
  have huv : writtenInExtChartAt 𝓘(ℝ, ℂ) I b f (Ψ z) = extChartAt I (f b) (f y) := by
    simp only [writtenInExtChartAt, Function.comp_apply, hleft]
  have hΦ : fderiv ℝ Φ (extChartAt I (f b) (f y)) =
      tangentCoordChange I (f b) (f x) (f y) := by
    rw [tangentCoordChange_def, I.range_eq_univ, fderivWithin_univ]
  have htriv (a : N) (w : S) :
      (trivializationAt E (TangentSpace I) a ⟨f w, ξ w⟩).2 =
        tangentCoordChange I (f w) a (f w) (ξ w : E) := by
    rw [TangentBundle.trivializationAt_apply]
    rfl
  have hcoord₁ : ambientSectionInExtChartAt f ξ x z =
      tangentCoordChange I (f y) (f x) (f y) (ξ y : E) := htriv (f x) y
  have hcoord₂ : ambientSectionInExtChartAt f ξ b (Ψ z) =
      tangentCoordChange I (f y) (f b) (f y) (ξ y : E) :=
    (htriv (f b) _).trans (congrArg
      (fun w ↦ tangentCoordChange I (f w) (f b) (f w) (ξ w : E)) hleft)
  have hzf' : f y ∈ (extChartAt I (f b)).source := hzf
  have hzx' : f y ∈ (extChartAt I (f x)).source := hzx
  rw [hcoord₁, huv, hcoord₂, hΦ]
  exact (tangentCoordChange_comp (I := I)
    ⟨⟨mem_extChartAt_source (f y), hzf'⟩, hzx'⟩).symm

end Tangent

section Regularity
variable [IsManifold 𝓘(ℂ) ∞ S]

/-- Read a smooth ambient section in fixed preferred charts over their common domain. -/
theorem contDiffOn_ambientSectionInExtChartAt
    {ξ : ∀ y : S, V y}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y))) (x : S) :
    ContDiffOn ℝ ∞ (ambientSectionInExtChartAt f ξ x)
      ((extChartAt 𝓘(ℝ, ℂ) x).target ∩
        (f ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) ⁻¹' (extChartAt I (f x)).source) := by
  intro z hz
  let y := (extChartAt 𝓘(ℝ, ℂ) x).symm z
  have hLift := (Bundle.Pullback.contMDiff_lift (F := E) (E := TangentSpace I)
    f f.contMDiff)
  have hsec := hLift.comp hξ
  have hy : f y ∈ (extChartAt I (f x)).source := hz.2
  have hb : f y ∈ (trivializationAt E (TangentSpace I) (f x)).baseSet :=
    by simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using hy
  have hcoord := ((trivializationAt E (TangentSpace I) (f x)).contMDiffAt
    ((Bundle.Trivialization.mem_source _).2 hb)).comp y (hsec.contMDiffAt)
  have hchart := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) x z hz.1).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz.1)
  exact (hcoord.snd.comp z hchart).contDiffAt.contDiffWithinAt

/-- The normalized linearization applied to a smooth ambient section is smooth in a fixed
preferred chart, on the common source and target chart domain. -/
theorem contDiffOn_normalizedCauchyRiemannLinearization_writtenInExtChartAt [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I N) {ξ : ∀ y : S, V y}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y))) (x : S) :
    ContDiffOn ℝ ∞ (normalizedCauchyRiemannLinearization
      (lsmul ℝ ℂ Complex.I) (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (ambientSectionInExtChartAt f ξ x))
      ((extChartAt 𝓘(ℝ, ℂ) x).target ∩
        (f ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) ⁻¹' (extChartAt I (f x)).source) := by
  obtain ⟨hU, -, hw, hwMaps⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff x
  have hU' : IsOpen ((extChartAt 𝓘(ℝ, ℂ) x).target ∩
      (f ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) ⁻¹' (extChartAt I (f x)).source) := hU
  exact contDiffOn_normalizedCauchyRiemannLinearization (n := ∞) (lsmul ℝ ℂ Complex.I) hU'
    (isOpen_extChartAt_target (f x)) hwMaps (J.contDiffOn_inChart (f x)) hw
    (contDiffOn_ambientSectionInExtChartAt f hξ x)

end Regularity

section Covariance

variable [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless]

local notation "j" => (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)

/-- The linearization in the preferred charts at `x` and `f x` agrees with the linearization in
the preferred charts at a fixed point `b` and at its image `f b`, after transporting the source
and target tangent coordinates. -/
theorem normalizedCauchyRiemannLinearization_writtenInExtChartAt_covariance
    (J : SmoothAlmostComplexStructure I N)
    (hJu : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    {ξ : ∀ y : S, V y}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y))) {b x : S}
    (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source) (hfb : f x ∈ (extChartAt I (f b)).source) :
    normalizedCauchyRiemannLinearization j (J.inChart (f x))
      (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f) (ambientSectionInExtChartAt f ξ x)
        (extChartAt 𝓘(ℝ, ℂ) x x) =
      tangentCoordChange I (f b) (f x) (f x) ∘L
        normalizedCauchyRiemannLinearization j (J.inChart (f b))
          (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f) (ambientSectionInExtChartAt f ξ b)
            (extChartAt 𝓘(ℝ, ℂ) b x) ∘L
        tangentCoordChange 𝓘(ℝ, ℂ) x b x := by
  let a := extChartAt 𝓘(ℝ, ℂ) x x
  let c := extChartAt 𝓘(ℝ, ℂ) b x
  let Ψ := extChartAt 𝓘(ℝ, ℂ) b ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
  let Φ := extChartAt I (f x) ∘ (extChartAt I (f b)).symm
  let w := writtenInExtChartAt 𝓘(ℝ, ℂ) I b f
  let η := ambientSectionInExtChartAt f ξ b
  let Z := J.inChart (f b)
  let W := J.inChart (f x)
  have hc : Ψ a = c := congrArg (extChartAt 𝓘(ℝ, ℂ) b)
    ((extChartAt 𝓘(ℝ, ℂ) x).left_inv (mem_extChartAt_source x))
  have hwb : w c = extChartAt I (f b) (f x) := writtenInExtChartAt_apply_extChartAt hb
  have hwx : Φ (w c) = extChartAt I (f x) (f x) := by
    simp only [hwb, Φ, Function.comp_apply, (extChartAt I (f b)).left_inv hfb]
  have hcdΨ : ContDiffAt ℝ 1 Ψ a := contDiffAt_ext_coord_change_extChartAt
    (by simpa only [extChartAt_source] using hb)
    (by simpa only [extChartAt_source] using mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) x)
  have hdΨ : fderiv ℝ Ψ a = tangentCoordChange 𝓘(ℝ, ℂ) x b x := by
    rw [tangentCoordChange_def, (modelWithCornersSelf ℝ ℂ).range_eq_univ, fderivWithin_univ]
  have hΨ : fderiv ℝ Ψ a ∘L j = j ∘L fderiv ℝ Ψ a := by
    rw [hdΨ]
    ext v
    simp only [ContinuousLinearMap.comp_apply, lsmul_apply]
    have hs : x ∈ (chartAt ℂ x).source ∩ (chartAt ℂ b).source := by
      simp only [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
      exact ⟨mem_extChartAt_source x, hb⟩
    simpa only [modelWithCornersSelf_restrictScalars] using
      𝓘(ℂ).tangentCoordChange_smul ℝ hs Complex.I v
  obtain ⟨hU, -, hw, _⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff b
  have hUmem : c ∈ (extChartAt 𝓘(ℝ, ℂ) b).target ∩
      (extChartAt 𝓘(ℝ, ℂ) b).symm ⁻¹' (f ⁻¹' (extChartAt I (f b)).source) :=
    ⟨(extChartAt 𝓘(ℝ, ℂ) b).map_source hb, by
      simpa only [mem_preimage, c, (extChartAt 𝓘(ℝ, ℂ) b).left_inv hb] using hfb⟩
  have hdw : DifferentiableAt ℝ w c :=
    (hw.contDiffAt (hU.mem_nhds hUmem)).differentiableAt (by simp)
  have hdη : DifferentiableAt ℝ η c :=
    ((contDiffOn_ambientSectionInExtChartAt f hξ b).contDiffAt
      (hU.mem_nhds hUmem)).differentiableAt (by simp)
  have hdΦ : ContDiffAt ℝ 2 Φ (w c) := by
    rw [hwb]
    exact contDiffAt_ext_coord_change_extChartAt
      (by simpa only [extChartAt_source] using mem_extChartAt_source (I := I) (f x))
      (by simpa only [extChartAt_source] using hfb)
  have hDZ : DifferentiableAt ℝ Z (w c) := by
    rw [hwb]
    exact ((J.contDiffOn_inChart (f b)).contDiffAt
      ((isOpen_extChartAt_target (f b)).mem_nhds ((extChartAt I (f b)).map_source hfb))
      ).differentiableAt (by simp)
  have hDW : DifferentiableAt ℝ W (Φ (w c)) := by
    rw [hwx]
    exact ((J.contDiffOn_inChart (f x)).contDiffAt
      ((isOpen_extChartAt_target (f x)).mem_nhds (mem_extChartAt_target (f x)))
      ).differentiableAt (by simp)
  have hcompat : ∀ᶠ z in 𝓝 (w c), fderiv ℝ Φ z ∘L Z z = W (Φ z) ∘L fderiv ℝ Φ z := by
    rw [hwb]
    let χ := extChartAt I (f b)
    have hzc : χ.symm (χ (f x)) = f x := χ.left_inv hfb
    have ht : χ (f x) ∈ χ.target := χ.map_source hfb
    have hcont := continuousAt_extChartAt_symm'' ht
    have hp : χ.symm ⁻¹' (extChartAt I (f x)).source ∈ 𝓝 (χ (f x)) :=
      hcont.preimage_mem_nhds ((isOpen_extChartAt_source (f x)).mem_nhds
        (by rw [hzc]; exact mem_extChartAt_source (f x)))
    filter_upwards [(isOpen_extChartAt_target (f b)).mem_nhds ht, hp] with z hz hpz
    have hD : fderiv ℝ Φ z = tangentCoordChange I (f b) (f x) (χ.symm z) := by
      rw [tangentCoordChange_def, χ.right_inv hz, I.range_eq_univ, fderivWithin_univ]
    rw [hD]
    have hzEq : extChartAt I (f b) (χ.symm z) = z := χ.right_inv hz
    simpa only [hzEq, Z, W, Φ, Function.comp_apply] using
      J.inChart_comp_tangentCoordChange (χ.map_target hz) hpz
  have hhol : cauchyRiemannOperator j Z w c = 0 := by
    have h := (hJu.isPseudoholomorphicAt ((extChartAt 𝓘(ℝ, ℂ) b).symm c)
      ).cauchyRiemannOperator_writtenInExtChartAt_eq_zero_of_mem hUmem.1 hUmem.2
    rw [SmoothAlmostComplexStructure.inChart_ofComplexManifold hUmem.1] at h
    exact h
  have ht := normalizedCauchyRiemannLinearization_comp_of_cauchyRiemannOperator_eq_zero
    j Z W w η Φ c hdw hdη hdΦ hDZ hDW hcompat hhol
  have hwd : DifferentiableAt ℝ (Φ ∘ w) c := hdΦ.differentiableAt (by norm_num) |>.comp c hdw
  have hηd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ Φ (w z) (η z)) c :=
    ((hdΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      |>.comp c hdw).clm_apply hdη
  have hs := normalizedCauchyRiemannLinearization_comp_right j j W
    (Φ ∘ w) (fun z ↦ fderiv ℝ Φ (w z) (η z)) Ψ a
    (hc.symm ▸ hwd) (hc.symm ▸ hηd) (hcdΨ.differentiableAt one_ne_zero) hΨ
  have hfD : fderiv ℝ Φ (w c) = tangentCoordChange I (f b) (f x) (f x) := by
    rw [hwb, tangentCoordChange_def, I.range_eq_univ, fderivWithin_univ]
  rw [hc, ht, hfD, hdΨ] at hs
  have hew := writtenInExtChartAt_eventuallyEq_coordChange f hb hfb
  have heη := ambientSectionInExtChartAt_eventuallyEq_coordChange f ξ hb hfb
  refine Eq.trans ?_ (hs.trans (ContinuousLinearMap.comp_assoc _ _ _))
  ext v
  simp only [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply,
    hew.self_of_nhds, hew.fderiv_eq, heη.self_of_nhds, heη.fderiv_eq, Function.comp_apply]
  rfl

end Covariance

end TauCeti
