/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
import TauCeti.Geometry.Manifold.ExtChartAt.Comp
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.CoordChange

/-!
# The manifold Cauchy–Riemann linearization

The linearization of the Cauchy–Riemann operator at a curve `f` takes an ambient section `ξ` along
`f` to a one-form with values in the pullback tangent bundle. At each point `x` it is given by a
total formula: the half-normalized coordinate linearization of the chart representative of `f`,
applied to the coordinate reading `TauCeti.Manifold.sectionCoord` of `ξ`, both in the preferred
charts at `x` and at `f x`.

When `f` is pseudoholomorphic at `x`, the target is boundaryless and `ξ` is `C^1` at `x`, this
formula at `x` agrees with the formula in the preferred charts at a fixed point `b` and at `f b`,
whenever `x` lies in the source of the chart at `b` and `f x` lies in the source of the chart at
`f b`. The differential of the source chart transition acts on the input and the differential of
the target chart transition transports the output; the term from differentiating the target
transition vanishes because the curve solves the Cauchy–Riemann equation. Consequently, along a
pseudoholomorphic curve into a boundaryless target, the image of a smooth section is a smooth
one-form, including through critical points of the curve.

## Main results

* `TauCeti.manifoldCauchyRiemannLinearization`: the linearization, with its chart formula
  `TauCeti.manifoldCauchyRiemannLinearization_def` and its real linearity.
* `TauCeti.isComplexAntilinear_manifoldCauchyRiemannLinearization`: for a curve into a
  boundaryless target that is pseudoholomorphic at `x`, its value at `x` is complex antilinear.
* `TauCeti.normalizedCauchyRiemannLinearization_writtenInExtChartAt_eq_tangentCoordChange_comp`:
  the chart-change identity at a point where the curve is pseudoholomorphic.
* `TauCeti.contMDiff_manifoldCauchyRiemannLinearization`: smooth sections have smooth images.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (linearization of the Cauchy–Riemann operator and its independence of coordinates
  at a holomorphic map).
-/

public noncomputable section

open Bundle FiberBundle ContinuousLinearMap Filter Set
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)

local notation "V" => ((f : S → N) *ᵖ (TangentSpace I))

local notation "TS" => (TangentSpace 𝓘(ℝ, ℂ) : S → Type _)
local notation "j" => (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)

section Regularity

variable [IsManifold 𝓘(ℂ) ∞ S]

/-- The coordinate reading of an ambient section, in the preferred tangent trivialization at
`f x` and parametrized by the inverse chart at `x`, is `C^n` at each point `z` of the chart target
which the curve maps into the chart source at `f x`, provided the section is `C^n` at the point
of `S` over `z`. -/
private theorem contDiffAt_sectionCoord_comp_extChartAt_symm {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {ξ : ∀ y : S, V y} {x : S} {z : ℂ}
    (hξ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) n
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) ((extChartAt 𝓘(ℝ, ℂ) x).symm z))
    (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).target)
    (hfz : f ((extChartAt 𝓘(ℝ, ℂ) x).symm z) ∈ (extChartAt I (f x)).source) :
    ContDiffAt ℝ n
      (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z := by
  -- The section is `C^n` into the tangent bundle of `N` after lifting from the pullback.
  have hsec : ContMDiffAt 𝓘(ℝ, ℂ) I.tangent n
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (f y) (ξ y))
      ((extChartAt 𝓘(ℝ, ℂ) x).symm z) :=
    (((Bundle.Pullback.contMDiff_lift (F := E) (E := TangentSpace I) f f.contMDiff).of_le
      hn).contMDiffAt).comp _ hξ
  have hb : f ((extChartAt 𝓘(ℝ, ℂ) x).symm z) ∈
      (trivializationAt E (TangentSpace I) (f x)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using hfz
  have : ContMDiffVectorBundle n E (TangentSpace I : N → Type _) I :=
    ContMDiffVectorBundle.of_le hn
  have hcoord := (Manifold.contMDiffWithinAt_sectionCoord_iff (F := E) (s := univ) (f : S → N) ξ
    (f.contMDiff.of_le hn).contMDiffAt.contMDiffWithinAt hb).2 hsec.contMDiffWithinAt
  rw [contMDiffWithinAt_univ] at hcoord
  exact (hcoord.comp z (((contMDiffOn_extChartAt_symm (n := ∞) x z hz).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz)).of_le hn)).contDiffAt

/-- The normalized linearization applied to a smooth ambient section is smooth in a fixed
preferred chart, on the common source and target chart domain. -/
theorem contDiffOn_normalizedCauchyRiemannLinearization_writtenInExtChartAt [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I N) {ξ : ∀ y : S, V y}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y))) (x : S) :
    ContDiffOn ℝ ∞ (normalizedCauchyRiemannLinearization j (J.inChart (f x))
      (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm))
      ((extChartAt 𝓘(ℝ, ℂ) x).target ∩
        (f ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) ⁻¹' (extChartAt I (f x)).source) := by
  obtain ⟨hU, -, hw, hwMaps⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff x
  have hU' : IsOpen ((extChartAt 𝓘(ℝ, ℂ) x).target ∩
      (f ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) ⁻¹' (extChartAt I (f x)).source) := hU
  exact contDiffOn_normalizedCauchyRiemannLinearization (n := ∞) j hU'
    (isOpen_extChartAt_target (f x)) hwMaps (J.contDiffOn_inChart (f x)) hw
    (fun z hz ↦ (contDiffAt_sectionCoord_comp_extChartAt_symm f le_rfl hξ.contMDiffAt hz.1
      hz.2).contDiffWithinAt)

end Regularity

section Covariance

variable [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless]

/-- For a curve into a boundaryless target that is pseudoholomorphic at `x`, and an ambient section
that is `C^1` at `x`, the linearization in the preferred charts at `x` and `f x` agrees with the
linearization in the preferred charts at a point `b` and at its image `f b`, provided `x` lies in
the source of the chart at `b` and `f x` lies in the source of the chart at `f b`. The source
tangent coordinates are transported from the chart at `x` to the chart at `b`, and the target
tangent coordinates from the chart at `f b` to the chart at `f x`. The term from differentiating
the target transition vanishes because the curve solves the Cauchy–Riemann equation at `x`. -/
theorem normalizedCauchyRiemannLinearization_writtenInExtChartAt_eq_tangentCoordChange_comp
    (J : SmoothAlmostComplexStructure I N) {ξ : ∀ y : S, V y}
    {b x : S} (hξ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) x)
    (hfx : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x)
    (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source) (hfb : f x ∈ (extChartAt I (f b)).source) :
    normalizedCauchyRiemannLinearization j (J.inChart (f x))
      (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) =
      tangentCoordChange I (f b) (f x) (f x) ∘L
        normalizedCauchyRiemannLinearization j (J.inChart (f b))
          (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f)
            (Manifold.sectionCoord ℝ (F := E) f ξ (f b) ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm)
            (extChartAt 𝓘(ℝ, ℂ) b x) ∘L
        tangentCoordChange 𝓘(ℝ, ℂ) x b x := by
  let a := extChartAt 𝓘(ℝ, ℂ) x x
  let c := extChartAt 𝓘(ℝ, ℂ) b x
  let Ψ := extChartAt 𝓘(ℝ, ℂ) b ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
  let Φ := extChartAt I (f x) ∘ (extChartAt I (f b)).symm
  let w := writtenInExtChartAt 𝓘(ℝ, ℂ) I b f
  let η := Manifold.sectionCoord ℝ (F := E) f ξ (f b) ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm
  let Z := J.inChart (f b)
  let W := J.inChart (f x)
  have hc : Ψ a = c := congrArg (extChartAt 𝓘(ℝ, ℂ) b) (extChartAt_to_inv x)
  have hwb : w c = extChartAt I (f b) (f x) := writtenInExtChartAt_apply_extChartAt hb
  have hwx : Φ (w c) = extChartAt I (f x) (f x) := by
    simp only [hwb, Φ, Function.comp_apply, (extChartAt I (f b)).left_inv hfb]
  -- Regularity of the data in the fixed charts at `c`, and of the target transition at `w c`.
  obtain ⟨hU, -, hw, _⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff b
  have hUmem : c ∈ (extChartAt 𝓘(ℝ, ℂ) b).target ∩
      (extChartAt 𝓘(ℝ, ℂ) b).symm ⁻¹' (f ⁻¹' (extChartAt I (f b)).source) :=
    ⟨(extChartAt 𝓘(ℝ, ℂ) b).map_source hb, by
      simpa only [mem_preimage, c, (extChartAt 𝓘(ℝ, ℂ) b).left_inv hb] using hfb⟩
  have hdw : DifferentiableAt ℝ w c :=
    (hw.contDiffAt (hU.mem_nhds hUmem)).differentiableAt (by simp)
  have hdη : DifferentiableAt ℝ η c :=
    (contDiffAt_sectionCoord_comp_extChartAt_symm f (by simp)
      (by rwa [(extChartAt 𝓘(ℝ, ℂ) b).left_inv hb]) hUmem.1 hUmem.2).differentiableAt one_ne_zero
  have hdΦ : ContDiffAt ℝ 2 Φ (w c) := by
    rw [hwb]
    exact contDiffAt_ext_coord_change_extChartAt
      (by simpa only [extChartAt_source] using mem_extChartAt_source (I := I) (f x))
      (by simpa only [extChartAt_source] using hfb)
  have hDZ : DifferentiableAt ℝ Z (w c) := by
    have h := (J.toContMDiff ⊤).contDiffAt_inChart (f b) ((extChartAt I (f b)).map_source hfb)
    rw [SmoothAlmostComplexStructure.toContMDiff_inChart] at h
    exact hwb ▸ h.differentiableAt (by simp)
  have hDW : DifferentiableAt ℝ W (Φ (w c)) := by
    have h := (J.toContMDiff ⊤).contDiffAt_inChart (f x) (mem_extChartAt_target (f x))
    rw [SmoothAlmostComplexStructure.toContMDiff_inChart] at h
    exact hwx ▸ h.differentiableAt (by simp)
  -- Target chain rule: near `w c` the target transition intertwines the chart fields, and the
  -- Cauchy–Riemann defect of `w` vanishes at `c`, so `Φ` transports the linearization.
  have hcompat : ∀ᶠ z in 𝓝 (w c), fderiv ℝ Φ z ∘L Z z = W (Φ z) ∘L fderiv ℝ Φ z := by
    rw [hwb]
    simpa only [SmoothAlmostComplexStructure.toContMDiff_inChart] using
      (J.toContMDiff ⊤).eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart hfb
        (mem_extChartAt_source (f x))
  have hhol : cauchyRiemannOperator j Z w c = 0 := by
    have hfx' : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f
        ((extChartAt 𝓘(ℝ, ℂ) b).symm c) := by
      rwa [(extChartAt 𝓘(ℝ, ℂ) b).left_inv hb]
    have h := hfx'.cauchyRiemannOperator_writtenInExtChartAt_eq_zero_of_mem hUmem.1 hUmem.2
    rw [SmoothAlmostComplexStructure.inChart_ofComplexManifold hUmem.1] at h
    exact h
  have ht := normalizedCauchyRiemannLinearization_comp_of_cauchyRiemannOperator_eq_zero
    j Z W w η Φ c hdw hdη hdΦ hDZ hDW hcompat hhol
  have hfD : fderiv ℝ Φ (w c) = tangentCoordChange I (f b) (f x) (f x) := by
    rw [hwb]
    exact fderiv_extChartAt_comp_extChartAt_symm _ _ _
  -- Source chain rule: the source transition is complex linear, so it acts by precomposition.
  have hdΨ : fderiv ℝ Ψ a = tangentCoordChange 𝓘(ℝ, ℂ) x b x :=
    fderiv_extChartAt_comp_extChartAt_symm x b x
  have hΨ : fderiv ℝ Ψ a ∘L j = j ∘L fderiv ℝ Ψ a := by
    have hs : x ∈ (chartAt ℂ x).source ∩ (chartAt ℂ b).source := by
      simp only [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
      exact ⟨mem_extChartAt_source x, hb⟩
    ext v
    simpa only [hdΨ, ContinuousLinearMap.comp_apply, lsmul_apply,
      modelWithCornersSelf_restrictScalars] using 𝓘(ℂ).tangentCoordChange_smul ℝ hs Complex.I v
  have hcdΨ : ContDiffAt ℝ 1 Ψ a := contDiffAt_ext_coord_change_extChartAt
    (by simpa only [extChartAt_source] using hb)
    (by simpa only [extChartAt_source] using mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) x)
  have hwd : DifferentiableAt ℝ (Φ ∘ w) c := hdΦ.differentiableAt (by norm_num) |>.comp c hdw
  have hηd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ Φ (w z) (η z)) c :=
    ((hdΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      |>.comp c hdw).clm_apply hdη
  have hs := normalizedCauchyRiemannLinearization_comp_right j j W
    (Φ ∘ w) (fun z ↦ fderiv ℝ Φ (w z) (η z)) Ψ a
    (hc.symm ▸ hwd) (hc.symm ▸ hηd) (hcdΨ.differentiableAt one_ne_zero) hΨ
  rw [hc, ht, hfD, hdΨ] at hs
  -- Matching the germs: near `a` the coordinate expressions at `x` are those at `b`, transported
  -- by the two chart transitions.
  have hew := f.contMDiff.continuous.continuousAt.writtenInExtChartAt_eventuallyEq_coordChange
    hb hfb
  have hfbB : f x ∈ (trivializationAt E (TangentSpace I) (f b)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using hfb
  have heη : Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)] fun z ↦ fderiv ℝ Φ (w (Ψ z)) (η (Ψ z)) := by
    filter_upwards [extChartAt_preimage_mem_nhds (I := 𝓘(ℝ, ℂ)) (Filter.inter_mem
      (extChartAt_source_mem_nhds' hb) (f.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (Filter.inter_mem ((trivializationAt E (TangentSpace I) (f b)).open_baseSet.mem_nhds hfbB)
          ((trivializationAt E (TangentSpace I) (f x)).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt' (f x))))))] with z ⟨hzb, hzfb, hzfx⟩
    simp only [Function.comp_apply, Ψ, Φ, w, η, writtenInExtChartAt,
      (extChartAt 𝓘(ℝ, ℂ) b).left_inv hzb, fderiv_extChartAt_comp_extChartAt_symm (I := I)]
    exact Manifold.sectionCoord_coordChange f ξ hzfb hzfx
  refine Eq.trans ?_ (hs.trans (ContinuousLinearMap.comp_assoc _ _ _))
  ext v
  simp only [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply,
    hew.self_of_nhds, hew.fderiv_eq, heη.self_of_nhds, heη.fderiv_eq, Function.comp_apply]
  -- The sides differ only by the local abbreviations `a`, `Ψ`, `Φ`, `w`, `η`, `W` and by the
  -- association of function composition, so they agree definitionally.
  rfl

end Covariance

/-- The normalized ambient linearization as a one-form in the pullback tangent fibre. At each
point `x` it is the half-normalized coordinate linearization of the chart representative of the
curve, applied to the coordinate reading of the section, both in the preferred charts at `x` and
at `f x`, carried to the fibre by the inverse tangent trivialization. The formula is total. Along
a pseudoholomorphic curve into a boundaryless target it is independent of the charts on smooth
sections (`inCoordinates_manifoldCauchyRiemannLinearization`), and smooth sections have smooth
images (`contMDiff_manifoldCauchyRiemannLinearization`). -/
def manifoldCauchyRiemannLinearization (J : SmoothAlmostComplexStructure I N)
    (ξ : ∀ y : S, V y) (x : S) : ℂ →L[ℝ] V x :=
  (trivializationAt E V x).symmL ℝ x ∘L
    normalizedCauchyRiemannLinearization j (J.inChart (f x))
      (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
      (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
      (extChartAt 𝓘(ℝ, ℂ) x x)

/-- The linearization at `x` is the coordinate linearization in the preferred charts at `x` and
`f x`, read in the pullback fibre at `x`. -/
theorem manifoldCauchyRiemannLinearization_def (J : SmoothAlmostComplexStructure I N)
    (ξ : ∀ y : S, V y) (x : S) :
    manifoldCauchyRiemannLinearization f J ξ x =
      ((normalizedCauchyRiemannLinearization j (J.inChart (f x))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) : ℂ →L[ℝ] E) : ℂ →L[ℝ] V x) := by
  ext v
  -- The preferred pullback trivialization is the tangent chart at `f x` pulled back along `f`,
  -- whose inverse at its own centre is the identity.
  rw [manifoldCauchyRiemannLinearization, comp_apply]
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_symmL_apply]
  exact Manifold.symmL_trivializationAt_self (f x) _

/-- Evaluation of the linearization in the preferred charts at `x` and `f x`. -/
theorem manifoldCauchyRiemannLinearization_apply (J : SmoothAlmostComplexStructure I N)
    (ξ : ∀ y : S, V y) (x : S) (v : ℂ) :
    manifoldCauchyRiemannLinearization f J ξ x v =
      (normalizedCauchyRiemannLinearization j (J.inChart (f x))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) v : V x) :=
  DFunLike.congr_fun (manifoldCauchyRiemannLinearization_def f J ξ x) v

/-- The linearization respects real scaling of the ambient section. -/
@[simp]
theorem manifoldCauchyRiemannLinearization_smul (J : SmoothAlmostComplexStructure I N)
    (c : ℝ) (ξ : ∀ y : S, V y) (x : S) :
    manifoldCauchyRiemannLinearization f J (c • ξ) x =
      c • manifoldCauchyRiemannLinearization f J ξ x := by
  have h : Manifold.sectionCoord ℝ (F := E) f (c • ξ) (f x) =
      c • Manifold.sectionCoord ℝ (F := E) f ξ (f x) :=
    Manifold.sectionCoord_const_smul _ _ _ _
  rw [manifoldCauchyRiemannLinearization, manifoldCauchyRiemannLinearization, h, Pi.smul_comp,
    normalizedCauchyRiemannLinearization_smul, comp_smul]

/-- The linearization of the zero section vanishes. -/
@[simp]
theorem manifoldCauchyRiemannLinearization_zero (J : SmoothAlmostComplexStructure I N) (x : S) :
    manifoldCauchyRiemannLinearization f J 0 x = 0 := by
  have h := manifoldCauchyRiemannLinearization_smul f J 0 0 x
  rw [zero_smul] at h
  ext v
  exact (DFunLike.congr_fun h v).trans (zero_smul ℝ (manifoldCauchyRiemannLinearization f J 0 x v))

variable [IsManifold 𝓘(ℂ) ∞ S]

/-- The linearization at `x` is additive on ambient sections that are `C^1` at `x`. -/
@[simp]
theorem manifoldCauchyRiemannLinearization_add (J : SmoothAlmostComplexStructure I N)
    {ξ η : ∀ y : S, V y}
    {x : S} (hξ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) x)
    (hη : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (η y)) x) :
    manifoldCauchyRiemannLinearization f J (ξ + η) x =
      manifoldCauchyRiemannLinearization f J ξ x + manifoldCauchyRiemannLinearization f J η x := by
  have hd {ζ : ∀ y : S, V y} (hζ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ζ y)) x) :
      DifferentiableAt ℝ (Manifold.sectionCoord ℝ (F := E) f ζ (f x) ∘
        (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) :=
    (contDiffAt_sectionCoord_comp_extChartAt_symm f (by simp)
      (by rwa [extChartAt_to_inv]) (mem_extChartAt_target x)
      (by simpa only [extChartAt_to_inv] using mem_extChartAt_source (I := I) (f x))
      ).differentiableAt one_ne_zero
  have h : Manifold.sectionCoord ℝ (F := E) f (ξ + η) (f x) =
      Manifold.sectionCoord ℝ (F := E) f ξ (f x) + Manifold.sectionCoord ℝ (F := E) f η (f x) :=
    Manifold.sectionCoord_add _ _ _ _
  rw [manifoldCauchyRiemannLinearization, manifoldCauchyRiemannLinearization,
    manifoldCauchyRiemannLinearization, h, Pi.add_comp,
    normalizedCauchyRiemannLinearization_add _ _ _ _ _ _ (hd hξ) (hd hη), comp_add]

variable [I.Boundaryless]

/-- For a curve into a boundaryless target that is pseudoholomorphic at `x`, the linearization of
any ambient section is complex antilinear at `x`: it anti-intertwines multiplication by `i` on the
source tangent space and the almost complex structure at `f x`. -/
theorem isComplexAntilinear_manifoldCauchyRiemannLinearization
    (J : SmoothAlmostComplexStructure I N) (ξ : ∀ y : S, V y) {x : S}
    (hfx : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x) :
    IsComplexAntilinear (j : ℂ →L[ℝ] ℂ).toLinearMap (J.toEndomorphism (f x)).toLinearMap
      (manifoldCauchyRiemannLinearization f J ξ x).toLinearMap := by
  have hwx : writtenInExtChartAt 𝓘(ℝ, ℂ) I x f (extChartAt 𝓘(ℝ, ℂ) x x) =
      extChartAt I (f x) (f x) := writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hj (v : ℂ) : j (j v) = -v := by simp [← mul_assoc]
  have hhol : cauchyRiemannOperator j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
      (extChartAt 𝓘(ℝ, ℂ) x x) = 0 := by
    have h := hfx.cauchyRiemannOperator_writtenInExtChartAt_eq_zero
    rw [SmoothAlmostComplexStructure.inChart_ofComplexManifold (mem_extChartAt_target x)] at h
    exact h
  have hD := isComplexAntilinear_cauchyRiemannLinearization
    (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) hj
    (J.eventually_inChart_inChart_writtenInExtChartAt f x) hhol
  rw [hwx, SmoothAlmostComplexStructure.inChart_extChartAt_self] at hD
  rw [manifoldCauchyRiemannLinearization_def, normalizedCauchyRiemannLinearization_def, hwx,
    SmoothAlmostComplexStructure.inChart_extChartAt_self]
  -- The structure at `f x` commutes with itself, and real scaling preserves antilinearity.
  have hT : IsComplexLinear (J.toEndomorphism (f x)).toLinearMap
      (J.toEndomorphism (f x)).toLinearMap (J.toEndomorphism (f x)).toLinearMap :=
    isComplexLinear_of_apply fun _ ↦ rfl
  exact (hT.comp_isComplexAntilinear hD).smul (2⁻¹ : ℝ)

/-- For a curve into a boundaryless target that is pseudoholomorphic at `x`, and an ambient section
that is `C^1` at `x`, the linearization at `x` read in the tangent trivializations at `b` and `f b`
is the normalized coordinate linearization in the preferred charts at `b` and `f b`, evaluated at
the chart image of `x`. Here `x` lies in the source of the chart at `b` and `f x` lies in the
source of the chart at `f b`. -/
theorem inCoordinates_manifoldCauchyRiemannLinearization
    (J : SmoothAlmostComplexStructure I N) {ξ : ∀ y : S, V y}
    {b x : S} (hξ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) x)
    (hfx : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x)
    (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source) (hfb : f x ∈ (extChartAt I (f b)).source) :
    inCoordinates ℂ TS E V b x b x (manifoldCauchyRiemannLinearization f J ξ x) =
      normalizedCauchyRiemannLinearization j (J.inChart (f b))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f)
          (Manifold.sectionCoord ℝ (F := E) f ξ (f b) ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm)
          (extChartAt 𝓘(ℝ, ℂ) b x) := by
  have hb' : x ∈ (chartAt ℂ b).source := by simpa only [extChartAt_source] using hb
  -- The preferred pullback trivialization is the tangent chart at `f b` pulled back along `f`.
  have hTarget : (trivializationAt E V b).continuousLinearMapAt ℝ x =
      (tangentCoordChange (E := E) I (f x) (f b) (f x) : V x →L[ℝ] E) := by
    simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.continuousLinearMapAt_pullback]
    exact TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (by simpa only [extChartAt_source] using hfb)
  have hSource : (trivializationAt ℂ TS b).symmL ℝ x =
      (tangentCoordChange (E := ℂ) 𝓘(ℝ, ℂ) b x x : ℂ →L[ℝ] TS x) :=
    TangentBundle.symmL_trivializationAt_eq_core hb'
  let A := normalizedCauchyRiemannLinearization j (J.inChart (f x))
    (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
    (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
    (extChartAt 𝓘(ℝ, ℂ) x x)
  ext v
  have h_coord :
      inCoordinates ℂ TS E V b x b x (manifoldCauchyRiemannLinearization f J ξ x) v =
        tangentCoordChange I (f x) (f b) (f x) (A (tangentCoordChange 𝓘(ℝ, ℂ) b x x v)) := by
    unfold ContinuousLinearMap.inCoordinates
    rw [hTarget, hSource, manifoldCauchyRiemannLinearization_def]
    -- Both sides are the composite of the two transitions and `A`, applied to `v`; they agree by
    -- unfolding `ContinuousLinearMap.comp` and the definitional identification of the fibres
    -- `V x` and `TS x` with `E` and `ℂ`. Rewriting with `comp_apply` fails here, because the
    -- unfolded composite is only type-correct up to that identification.
    rfl
  rw [h_coord, DFunLike.congr_fun
    (normalizedCauchyRiemannLinearization_writtenInExtChartAt_eq_tangentCoordChange_comp
      f J hξ hfx hb hfb)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_tangentCoordChange hfb (mem_extChartAt_source (f x)),
    tangentCoordChange_tangentCoordChange hb (mem_extChartAt_source x)]

/-- Along a pseudoholomorphic curve into a boundaryless target, the linearization of a smooth
ambient section is a smooth one-form. -/
theorem contMDiff_manifoldCauchyRiemannLinearization
    (J : SmoothAlmostComplexStructure I N)
    (hJu : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    {ξ : ∀ y : S, V y}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y))) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] E) (E := fun y ↦ TS y →L[ℝ] V y) x
        (manifoldCauchyRiemannLinearization f J ξ x)) := by
  intro b
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  obtain ⟨hU, hbU, _, _⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff b
  let g := normalizedCauchyRiemannLinearization j (J.inChart (f b))
    (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f)
    (Manifold.sectionCoord ℝ (F := E) f ξ (f b) ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm)
  have hg : ContDiffAt ℝ ∞ g (extChartAt 𝓘(ℝ, ℂ) b b) :=
    (contDiffOn_normalizedCauchyRiemannLinearization_writtenInExtChartAt f J hξ b
      ).contDiffAt (hU.mem_nhds hbU)
  refine (hg.contMDiffAt.comp b contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  have hb := (isOpen_extChartAt_source b).mem_nhds
    (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) b)
  have hfb := f.contMDiff.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (f b)).mem_nhds (mem_extChartAt_source (I := I) (f b)))
  filter_upwards [hb, hfb] with x hx hfx
  rw [hom_trivializationAt_apply]
  exact inCoordinates_manifoldCauchyRiemannLinearization f J (hξ.contMDiffAt.of_le (by simp))
    (hJu.isPseudoholomorphicAt x) hx hfx

end TauCeti
