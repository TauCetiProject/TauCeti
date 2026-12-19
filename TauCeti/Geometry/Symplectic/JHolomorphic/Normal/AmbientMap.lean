/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann

/-!
# The normal Cauchy–Riemann operator under pseudoholomorphic maps of the target

Let `f : M → X` be a pseudoholomorphic embedding of a manifold with almost complex structure `j`
into `(X, J)`, let `v : X → X'` be a `C²` map, pseudoholomorphic from `(X, J)` to `(X', K)` near
`f(M)`, and let `g = v ∘ f` be an embedding of `M` into `X'`. The differential of `v` descends to
the normal maps `N_x : T_{f x} X ⧸ range (df_x) → T_{g x} X' ⧸ range (dg_x)`
(`TauCeti.SmoothEmbedding.normalMap`). This file shows that they intertwine the normal
Cauchy–Riemann operators of `f` and `g` (`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`):

`D_N^g (N ν) = N (D_N^f ν)`

on normal sections `ν` of `f` differentiable at the point considered.

* `N_x` intertwines the normal complex structures `J_N [w] = [J w]` and `K_N [w] = [K w]`, because
  `dv` intertwines `J` and `K` at `f x`
  (`TauCeti.SmoothEmbedding.normalMap_normalComplexStructureAt`).
* The chart linearizations of `f` and `g` correspond under `N_x`
  (`TauCeti.SmoothEmbedding.normalClass_normalChartLinearization_normalMap`). In the charts at `x`,
  `f x` and `g x`, the coordinate expression of `g` is `Ψ ∘ u`, where `u` and `Ψ` are those of `f`
  and `v`. The image under `dΨ` of the chart lift of `ν` is a lift of `N ν` (the chart identity
  `MDifferentiableAt.fderiv_writtenInExtChartAt_trivializationAt_snd`), so the normal class of the
  linearization of `g` may be computed in its direction
  (`TauCeti.SmoothEmbedding.normalClass_cauchyRiemannLinearization_eq_of_lift`). At a solution of
  the Cauchy–Riemann equation the linearization is natural under the `C²` target map `Ψ`, which
  intertwines the structures read in the charts
  (`TauCeti.cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero`,
  from `TauCeti.cauchyRiemannLinearization_comp_of_cauchyRiemannOperator_eq_zero`).
* Together these give the statement for the normal Cauchy–Riemann operators on the complex normal
  bundles (`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_normalMap`).

No integrability of `J` or `K` is assumed, and `v` need not be a diffeomorphism. When `dv` is
invertible along `f`, for instance when `v` is a covering map, the normal maps are isomorphisms
(`TauCeti.SmoothEmbedding.normalSpaceEquivOfComp`), and the normal operator of `g` is the normal
operator of `f` read through them: the normal operator of a curve may be computed on a cover of the
ambient manifold.

## Main results

* `TauCeti.cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero`:
  naturality of the linearization under a pseudoholomorphic map, read in charts.
* `TauCeti.SmoothEmbedding.normalClass_normalChartLinearization_normalMap`: naturality of the chart
  linearizations.
* `TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_normalMap`: naturality of the
  normal Cauchy–Riemann operator.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator and its independence of coordinates at a holomorphic map).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E V V' H' H'' X X' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [TopologicalSpace H'] [TopologicalSpace H'']
  {I' : ModelWithCorners ℝ V H'} {I'' : ModelWithCorners ℝ V' H''}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [I'.Boundaryless]
  [TopologicalSpace X'] [ChartedSpace H'' X'] [IsManifold I'' ∞ X'] [I''.Boundaryless]
  {v : X → X'} {J : SmoothAlmostComplexStructure I' X} {K : SmoothAlmostComplexStructure I'' X'}

/-- **Naturality of the linearization under a pseudoholomorphic map, in charts.** Let `v` be `C²` at
`p` and pseudoholomorphic near `p`, with coordinate expression `Ψ` in the charts at `p` and `v p`.
If `u` takes the point `c` to the chart image of `p` and solves the Cauchy–Riemann equation at `c`
for the structure read in the chart at `p`, then the linearization of `Ψ ∘ u` at `c` in the
direction `z ↦ dΨ (u z) (ξ z)`, for the structure read in the chart at `v p`, is `dΨ (u c)`
composed with the linearization of `u` at `c` in the direction `ξ`. -/
theorem cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero
    {p : X} (hv : ContMDiffAt I' I'' 2 v p) (hvJ : ∀ᶠ y in 𝓝 p, IsPseudoholomorphicAt J K v y)
    (j₀ : E →L[ℝ] E) {u ξ : E → V} {c : E} (huc : u c = extChartAt I' p p)
    (hu : DifferentiableAt ℝ u c) (hξ : DifferentiableAt ℝ ξ c)
    (hhol : cauchyRiemannOperator j₀ (J.inChart p) u c = 0) :
    cauchyRiemannLinearization j₀ (K.inChart (v p)) (writtenInExtChartAt I' I'' p v ∘ u)
        (fun z ↦ fderiv ℝ (writtenInExtChartAt I' I'' p v) (u z) (ξ z)) c =
      (fderiv ℝ (writtenInExtChartAt I' I'' p v) (u c)).comp
        (cauchyRiemannLinearization j₀ (J.inChart p) u ξ c) := by
  set Ψ := writtenInExtChartAt I' I'' p v
  have hΨ : ContDiffAt ℝ 2 Ψ (u c) := by
    rw [huc]
    exact hv.contDiffAt_writtenInExtChartAt
  -- `dΨ` intertwines the structures read in the charts at `p` and `v p`.
  have hJK : ∀ᶠ y in 𝓝 (u c), (fderiv ℝ Ψ y).comp (J.inChart p y) =
      (K.inChart (v p) (Ψ y)).comp (fderiv ℝ Ψ y) := by
    rw [huc]
    filter_upwards [eventually_cauchyRiemannOperator_writtenInExtChartAt_eq_zero hvJ] with y hy
    exact ContinuousLinearMap.ext fun w ↦ fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hy w
  have hJ : DifferentiableAt ℝ (J.inChart p) (u c) := by
    rw [huc]
    exact ((J.contDiffOn_inChart p).contDiffAt
      (extChartAt_target_mem_nhds p)).differentiableAt (by simp)
  have hK : DifferentiableAt ℝ (K.inChart (v p)) (Ψ (u c)) := by
    have hΨc : Ψ (extChartAt I' p p) = extChartAt I'' (v p) (v p) :=
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source p)
    rw [huc, hΨc]
    exact ((K.contDiffOn_inChart (v p)).contDiffAt
      (extChartAt_target_mem_nhds (v p))).differentiableAt (by simp)
  exact cauchyRiemannLinearization_comp_of_cauchyRiemannOperator_eq_zero j₀ (J.inChart p)
    (K.inChart (v p)) u ξ Ψ c hu hξ hΨ hJ hK hJK hhol

end TauCeti

namespace TauCeti.SmoothEmbedding

variable {E V V' P H H' H'' M X X' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V H'} {I'' : ModelWithCorners ℝ V' H''}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [TopologicalSpace X'] [ChartedSpace H'' X'] [IsManifold I'' ∞ X']
  {n n' : ℕ∞ω} {f : SmoothEmbedding I I' n M X} {g : SmoothEmbedding I I'' n' M X'} {v : X → X'}
  {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' X}
  {K : SmoothAlmostComplexStructure I'' X'}

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
  [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)]

omit [IsManifold I ∞ M] [IsManifold I' ∞ X] [IsManifold I'' ∞ X'] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [I.Boundaryless] [I''.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- The coordinate expression of a `C²` map `v` at `f x` is `C²` at the coordinate expression of
`f` at the chart centre of `x`. -/
private theorem contDiffAt_writtenInExtChartAt_of_contMDiff (hv : ContMDiff I' I'' 2 v) (x : M) :
    ContDiffAt ℝ 2 (writtenInExtChartAt I' I'' (f x) v)
      (writtenInExtChartAt I I' x f (extChartAt I x x)) := by
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)]
  exact (hv (f x)).contDiffAt_writtenInExtChartAt

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V'] [I''.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- Near the chart centre, the derivative of the coordinate expression of `v` applied to the chart
lift of a normal section `ν` of `f` is a vector field along the coordinate expression of `g` that
lifts the normal section `N ν` of `g`. -/
private theorem eventually_normalClass_trivializationAt_symm_fderiv_normalChartLift
    (hn : n ≠ 0) (hn' : n' ≠ 0) (h : v ∘ f = g) (hv : ContMDiff I' I'' 2 v)
    (ν : Π x, f.isImmersion.NormalSpace x hn) (x : M) :
    ∀ᶠ z in 𝓝 (extChartAt I x x),
      g.isImmersion.normalClass ((extChartAt I x).symm z) hn'
        ((trivializationAt V' (TangentSpace I'') (g x)).symm (g ((extChartAt I x).symm z))
          (fderiv ℝ (writtenInExtChartAt I' I'' (f x) v) (writtenInExtChartAt I I' x f z)
            (f.normalChartLift hn ν x z))) =
        f.normalMap g (u := fun y ↦ y) hn hn' (.of_eq h) (ν ((extChartAt I x).symm z)) := by
  have hΨ := contDiffAt_writtenInExtChartAt_of_contMDiff (f := f) hv x
  have hu : ContinuousAt (writtenInExtChartAt I I' x f) (extChartAt I x x) :=
    ((f.contMDiff x).contDiffAt_writtenInExtChartAt).continuousAt
  have hd : ∀ᶠ z in 𝓝 (extChartAt I x x),
      DifferentiableAt ℝ (writtenInExtChartAt I' I'' (f x) v) (writtenInExtChartAt I I' x f z) := by
    exact hu.eventually ((hΨ.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp))
  have hsrc : (f : M → X) ⁻¹' (extChartAt I' (f x)).source ∈ 𝓝 x :=
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
  have hsrc' : (v ∘ f) ⁻¹' (chartAt H'' (v (f x))).source ∈ 𝓝 x :=
    (hv.continuous.comp f.contMDiff.continuous).continuousAt.preimage_mem_nhds
      (chart_source_mem_nhds H'' (v (f x)))
  filter_upwards [extChartAt_preimage_mem_nhds hsrc, extChartAt_preimage_mem_nhds hsrc', hd]
    with z hzf hzv hzd
  set y := (extChartAt I x).symm z
  -- The coordinate expression of `f` at `z` is the chart image of `f y`.
  have huz : writtenInExtChartAt I I' x f z = extChartAt I' (f x) (f y) := rfl
  have hb : v (f y) ∈ (trivializationAt V' (TangentSpace I'') (v (f x))).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hzv
  have hvy : MDifferentiableAt I' I'' v (f y) := (hv (f y)).mdifferentiableAt two_ne_zero
  have hgv : ∀ y, g y = v (f y) := fun y ↦ by rw [← h, Function.comp_apply]
  rw [normalChartLift_apply, huz,
    hvy.fderiv_writtenInExtChartAt_trivializationAt_snd hzf hzv (huz ▸ hzd),
    hgv x, hgv y, Trivialization.symm_apply_apply_mk _ hb]
  conv_rhs => rw [← f.normalClass_normalRepresentative y hn (ν y),
    normalMap_normalClass_of_comp f g hn hn' h]
  -- `normalChartLift_apply` writes the point `y` out as `(extChartAt I x).symm z`.
  rfl

omit [IsManifold I ∞ M] [IsManifold I' ∞ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ V'] [I'.Boundaryless] [I''.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- The Cauchy–Riemann linearization of the coordinate expression of `g = v ∘ f` at the chart
centre is that of the composite of the coordinate expressions of `v` and `f`, with the structure
read in the chart at `v (f x)`: the two coordinate expressions agree near the chart centre. -/
private theorem cauchyRiemannLinearization_writtenInExtChartAt_comp (h : v ∘ f = g) {x : M}
    (j₀ : E →L[ℝ] E) (ξ : E → V') :
    cauchyRiemannLinearization j₀ (K.inChart (g x)) (writtenInExtChartAt I I'' x g) ξ
        (extChartAt I x x) =
      cauchyRiemannLinearization j₀ (K.inChart (v (f x)))
        (writtenInExtChartAt I' I'' (f x) v ∘ writtenInExtChartAt I I' x f) ξ
        (extChartAt I x x) := by
  have hc := f.contMDiff.continuous.continuousAt.writtenInExtChartAt_comp (I := I) (I' := I')
    (I'' := I'') (g := v) (x := x)
  rw [← h]
  ext w
  simp only [cauchyRiemannLinearization_apply, hc.fderiv_eq, hc.eq_of_nhds, Function.comp_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V']
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- At the chart centre, the Cauchy–Riemann linearization of the coordinate expression of
`g = v ∘ f`, in the direction of the image under the derivative of the coordinate expression of
`v` of the chart lift of `ν`, is `dv` composed with the chart linearization of `f` in the
direction of `ν`. -/
private theorem cauchyRiemannLinearization_fderiv_normalChartLift (hn : n ≠ 0) (h : v ∘ f = g)
    (hv : ContMDiff I' I'' 2 v) {x : M}
    (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y)
    (hvJ : ∀ᶠ y in 𝓝 (f x), IsPseudoholomorphicAt J K v y)
    {ν : Π x, f.isImmersion.NormalSpace x hn}
    (hξ : DifferentiableAt ℝ (f.normalChartLift hn ν x) (extChartAt I x x)) (w : E) :
    cauchyRiemannLinearization (j.inChart x (extChartAt I x x)) (K.inChart (g x))
        (writtenInExtChartAt I I'' x g)
        (fun z ↦ fderiv ℝ (writtenInExtChartAt I' I'' (f x) v) (writtenInExtChartAt I I' x f z)
          (f.normalChartLift hn ν x z)) (extChartAt I x x) w =
      mfderiv I' I'' v (f x) (f.normalChartLinearization hn j J ν x w) := by
  set z₀ := extChartAt I x x
  set u := writtenInExtChartAt I I' x f
  have huz₀ : u z₀ = extChartAt I' (f x) (f x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hcomp := cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero
    (hv (f x)) hvJ (j.inChart x z₀) huz₀
    ((f.contMDiff x).mdifferentiableAt hn).differentiableAt_writtenInExtChartAt hξ
    (eventually_cauchyRiemannOperator_writtenInExtChartAt_eq_zero hf).self_of_nhds
  have hlin : f.normalChartLinearization hn j J ν x =
      cauchyRiemannLinearization (j.inChart x z₀) (J.inChart (f x)) u
        (f.normalChartLift hn ν x) z₀ :=
    normalChartLinearization_def ν x
  have hdv : fderiv ℝ (writtenInExtChartAt I' I'' (f x) v) (u z₀) = mfderiv I' I'' v (f x) := by
    rw [huz₀]
    exact ((hv (f x)).mdifferentiableAt two_ne_zero).fderiv_writtenInExtChartAt
  rw [cauchyRiemannLinearization_writtenInExtChartAt_comp h, hcomp,
    ContinuousLinearMap.comp_apply, ← hlin, hdv]
  -- The two sides differ only in the model spaces read as tangent spaces.
  rfl

/-- **Naturality of the chart linearizations.** Let `f` be a `C²` embedding pseudoholomorphic near
`x`, `v` a `C²` map pseudoholomorphic near `f x` and `g = v ∘ f` a `C²` embedding. For a normal
section `ν` of `f` differentiable at `x`, the normal class of the chart linearization of `g` in the
direction of `N ν` is the image under the normal map `N` at `x` of the normal class of the chart
linearization of `f` in the direction of `ν`. -/
theorem normalClass_normalChartLinearization_normalMap (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : v ∘ f = g) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hv : ContMDiff I' I'' 2 v) {x : M}
    (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y)
    (hvJ : ∀ᶠ y in 𝓝 (f x), IsPseudoholomorphicAt J K v y)
    {ν : Π x, f.isImmersion.NormalSpace x hn}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν y)) x)
    (w : TangentSpace I x) :
    g.isImmersion.normalClass x hn' (g.normalChartLinearization hn' j K
        (fun y ↦ f.normalMap g (u := fun y ↦ y) hn hn' (.of_eq h) (ν y)) x w) =
      f.normalMap g (u := fun y ↦ y) hn hn' (.of_eq h)
        (f.isImmersion.normalClass x hn (f.normalChartLinearization hn j J ν x w)) := by
  have hξ := differentiableAt_normalChartLift h2 hdim hν
  -- The image of the chart lift of `ν` under the derivative of the coordinate expression of `v`
  -- is differentiable at the chart centre.
  have hξ' : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (writtenInExtChartAt I' I'' (f x) v)
      (writtenInExtChartAt I I' x f z) (f.normalChartLift hn ν x z)) (extChartAt I x x) := by
    have hΨ := contDiffAt_writtenInExtChartAt_of_contMDiff (f := f) hv x
    exact (((hΨ.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).comp _
      ((f.contMDiff x).mdifferentiableAt hn).differentiableAt_writtenInExtChartAt).clm_apply hξ
  have hg : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j K g y := by
    filter_upwards [hf, f.contMDiff.continuous.continuousAt.eventually hvJ] with y hy hvy
    rw [← h]
    exact hvy.comp hy
  -- A normal bundle atlas of `g`, in which `N ν` is differentiable at `x`.
  have hdim' : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V' - finrank ℝ E))) =
      finrank ℝ V' - finrank ℝ E := finrank_euclideanSpace_fin
  rw [← normalClass_cauchyRiemannLinearization_eq_of_lift h2' hdim' hg
      (mdifferentiableAt_section_normalMap f g hn hn' h h2 h2' hdim hdim' hv hν) hξ'
      (eventually_normalClass_trivializationAt_symm_fderiv_normalChartLift hn hn' h hv ν x) w,
    cauchyRiemannLinearization_fderiv_normalChartLift hn h hv hf hvJ hξ w,
    normalMap_normalClass_of_comp f g hn hn' h]

variable {P' G G' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ P = 2 * finrank ℂ G)] [Fact (finrank ℝ P' = 2 * finrank ℂ G')]

/-- **Naturality of the normal Cauchy–Riemann operator.** Let `f` be a `C²` embedding with
`J`-invariant tangent spaces, pseudoholomorphic near `x`, `v` a `C²` map pseudoholomorphic near
`f x` and `g = v ∘ f` a `C²` embedding with `K`-invariant tangent spaces. For a section `ν` of the
complex normal bundle of `f` differentiable at `x`, the normal Cauchy–Riemann operator of `g` at
`x`, on the section `N ν` of the complex normal bundle of `g`, is the image of the normal
Cauchy–Riemann operator of `f` at `x` on `ν` under the normal map `N` at `x`. The complex normal
fibres are read as the real normal spaces through `fiberEquiv`. -/
theorem fiberEquiv_normalCauchyRiemannOperator_normalMap (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : v ∘ f = g) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hdim' : finrank ℝ P' = finrank ℝ V' - finrank ℝ E) (hv : ContMDiff I' I'' 2 v) {x : M}
    (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y)
    (hvJ : ∀ᶠ y in 𝓝 (f x), IsPseudoholomorphicAt J K v y)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hK : ∀ x, MapsTo (K (g x)) (g.isImmersion.tangentRange x hn')
      (g.isImmersion.tangentRange x hn'))
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) x)
    (w : TangentSpace I x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    (g.normalComplexStructure hn' K hdim' hK).fiberEquiv x
        (g.normalCauchyRiemannOperator P' hn' j K hdim' hK
          (fun y ↦ ((g.normalComplexStructure hn' K hdim' hK).fiberEquiv y).symm
            (f.normalMap g (u := fun y ↦ y) hn hn' (.of_eq h)
              ((f.normalComplexStructure hn J hdim hJ).fiberEquiv y (ν y)))) x w) =
      f.normalMap g (u := fun y ↦ y) hn hn' (.of_eq h)
        ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x
          (f.normalCauchyRiemannOperator P hn j J hdim hJ ν x w)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  -- `ν`, read in the real normal bundle of `f`, is differentiable at `x`.
  have hJN := ((f.contMDiff_normalComplexStructure (m := 1) hn J
    (by rw [one_add_one_eq_two]; exact h2) hdim hJ) x).mdifferentiableAt one_ne_zero
  have hν' := (f.normalComplexStructure hn J hdim hJ).mdifferentiableAt_section_fiberEquiv G hJN hν
  rw [fiberEquiv_normalCauchyRiemannOperator_apply, fiberEquiv_normalCauchyRiemannOperator_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [map_smul, normalMap_normalComplexStructureAt hn hn' (.of_eq h) hvJ.self_of_nhds (hJ x) (hK x),
    normalClass_normalChartLinearization_normalMap hn hn' h h2 h2' hdim hv hf hvJ hν' w]

end TauCeti.SmoothEmbedding
