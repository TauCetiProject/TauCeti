/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Map
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann

/-!
# The normal Cauchy–Riemann operator under reparametrization of the curve

Let `f : M → X` be a pseudoholomorphic embedding of a manifold with almost complex structure `j`
into `(X, J)`, let `φ : M' → M` be pseudoholomorphic for an almost complex structure `j'` on `M'`,
and suppose that `g = f ∘ φ` is again an embedding, for instance when `φ` is a biholomorphism, or
the restriction of a holomorphic covering map to a sheet. Since `dg = df ∘ dφ`, every tangent
vector of `g` is a tangent vector of `f`, so the identity of `X` descends to the normal maps
`N_y : T_{g y} X ⧸ range (dg_y) → T_{f (φ y)} X ⧸ range (df_{φ y})`
(`TauCeti.SmoothEmbedding.normalMap`, for the square `id ∘ g = f ∘ φ`). This file shows that they
intertwine the normal Cauchy–Riemann operators of `g` and of `f`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`): if a normal section `ν'` of `g` and a
normal section `ν` of `f` correspond, `N_y (ν' y) = ν (φ y)` near `x`, then

`N_x (D_N^g ν' x w) = D_N^f ν (φ x) (dφ_x w)`.

So the normal operator of a reparametrized curve is the normal operator of the curve, pulled back
along the reparametrization.

* `N_x` intertwines the normal complex structures `J_N [w] = [J w]` of `g` and of `f`
  (`TauCeti.SmoothEmbedding.normalMap_normalComplexStructureAt`).
* `N_y` is injective, the two source manifolds having the same model space
  (`TauCeti.SmoothEmbedding.normalMap_injective_of_comp`).
* The chart linearizations correspond
  (`TauCeti.SmoothEmbedding.normalMap_normalClass_normalChartLinearization_of_comp_right`). In the
  charts at `x`, `φ x` and `g x = f (φ x)`, the coordinate expression of `g` is `u ∘ ψ`, where `u`
  and `ψ` are those of `f` and `φ`. The chart lift `ξ` of `ν` composed with `ψ` lifts `ν'` near the
  chart centre, so the normal class of the linearization of `g` may be computed in its direction
  (`TauCeti.SmoothEmbedding.normalClass_cauchyRiemannLinearization_eq_of_lift`). Since `dψ`
  intertwines the source structures at the chart centre, the linearization of `u ∘ ψ` on `ξ ∘ ψ` is
  the linearization of `u` on `ξ` composed with `dψ`
  (`TauCeti.cauchyRiemannLinearization_comp_right`; its normal form for parametrized curves in
  coordinates is `TauCeti.normalCauchyRiemannLinearization_comp_right`).
* Together these give the statement on the complex normal bundles
  (`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right`).
* Two pseudoholomorphic embeddings with the same image differ by a pseudoholomorphic diffeomorphism
  `φ` (`TauCeti.SmoothEmbedding.exists_diffeomorph_isPseudoholomorphic_of_range_eq`), so the above
  applies to them.
* When `φ` is a diffeomorphism, every smooth normal section of `f` corresponds to a smooth normal
  section of `g` (`TauCeti.SmoothEmbedding.exists_contMDiff_normalMap_fiberEquiv_eq`).

No integrability of `j`, `j'` or `J` is assumed.

## Main results

* `TauCeti.SmoothEmbedding.normalMap_normalClass_normalChartLinearization_of_comp_right`:
  naturality of the chart linearizations under reparametrization.
* `TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right`:
  naturality of the normal Cauchy–Riemann operator under reparametrization.
* `TauCeti.SmoothEmbedding.exists_contMDiff_normalMap_fiberEquiv_eq`: smooth sections of the complex
  normal bundle pull back along a reparametrization by a diffeomorphism.
* `TauCeti.SmoothEmbedding.exists_diffeomorph_isPseudoholomorphic_of_range_eq`: pseudoholomorphic
  embeddings with the same image are reparametrizations of each other.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator, its normal part and reparametrizations).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
* The proof follows the structure of the target-side naturality argument of
  https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/16059 (lift the section through
  charts, apply naturality of the coordinate linearization, then compare complex structures).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothEmbedding

variable {E V P H H₀ H' M M' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace H₀] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I₀ : ModelWithCorners ℝ E H₀} {I' : ModelWithCorners ℝ V H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H₀ M'] [IsManifold I₀ ∞ M']
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {n n' : ℕ∞ω} {f : SmoothEmbedding I I' n M X} {g : SmoothEmbedding I₀ I' n' M' X} {φ : M' → M}
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure I₀ M'}
  {J : SmoothAlmostComplexStructure I' X}

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]

omit [IsManifold I ∞ M] [IsManifold I₀ ∞ M'] [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- Near the chart centre, the chart lift of a normal section `ν` of `f` at `φ x`, composed with
the coordinate expression of `φ`, is a vector field along the coordinate expression of `g` that
lifts any normal section `ν'` of `g` corresponding to `ν` under the normal maps. -/
private theorem eventually_normalClass_trivializationAt_symm_normalChartLift_comp (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : f ∘ φ = g) {x : M'} (hφc : ContinuousAt φ x)
    (ν : Π x, f.isImmersion.NormalSpace x hn) {ν' : Π x, g.isImmersion.NormalSpace x hn'}
    (hrel : ∀ᶠ y in 𝓝 x,
      g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) (ν' y) = ν (φ y)) :
    ∀ᶠ z in 𝓝 (extChartAt I₀ x x),
      g.isImmersion.normalClass ((extChartAt I₀ x).symm z) hn'
        ((trivializationAt V (TangentSpace I') (g x)).symm (g ((extChartAt I₀ x).symm z))
          (f.normalChartLift hn ν (φ x) (writtenInExtChartAt I₀ I x φ z))) =
        ν' ((extChartAt I₀ x).symm z) := by
  have hsrc : φ ⁻¹' (extChartAt I (φ x)).source ∈ 𝓝 x :=
    hφc.preimage_mem_nhds (extChartAt_source_mem_nhds (φ x))
  have hsrc' : (f ∘ φ) ⁻¹' (chartAt H' (f (φ x))).source ∈ 𝓝 x :=
    (f.contMDiff.continuous.continuousAt.comp hφc).preimage_mem_nhds
      (chart_source_mem_nhds H' (f (φ x)))
  filter_upwards [extChartAt_preimage_mem_nhds hsrc, extChartAt_preimage_mem_nhds hsrc',
    extChartAt_preimage_mem_nhds hrel] with z hzs hzf hzr
  set y := (extChartAt I₀ x).symm z
  -- The coordinate expression of `φ` at `z` is the chart image of `φ y`.
  have hψz : writtenInExtChartAt I₀ I x φ z = extChartAt I (φ x) (φ y) := rfl
  have hy : (extChartAt I (φ x)).symm (extChartAt I (φ x) (φ y)) = φ y :=
    (extChartAt I (φ x)).left_inv hzs
  have hfy : f ((extChartAt I (φ x)).symm (writtenInExtChartAt I₀ I x φ z)) ∈
      (chartAt H' (f (φ x))).source := by
    rw [hψz, hy]
    exact hzf
  have hlift := f.normalClass_trivializationAt_symm_normalChartLift ν hfy
  rw [hψz, hy] at hlift
  apply g.normalMap_injective_of_comp f hn' hn h
  rw [hzr, ← hlift, normalMap_normalClass, mfderiv_id]
  -- The two sides differ only by reading `g x` and `g y` as `f (φ x)` and `f (φ y)`.
  rw [← h, Function.comp_apply, Function.comp_apply]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- At the chart centre, the Cauchy–Riemann linearization of the coordinate expression of
`g = f ∘ φ`, in the direction of the chart lift of a normal section `ν` of `f` at `φ x` composed
with the coordinate expression of `φ`, is the chart linearization of `f` at `φ x` composed with
`dφ_x`. -/
private theorem cauchyRiemannLinearization_normalChartLift_comp (hn : n ≠ 0) (h : f ∘ φ = g)
    (h2 : 2 ≤ n) {x : M'} (hφ : IsPseudoholomorphicAt j' j φ x)
    {ν : Π x, f.isImmersion.NormalSpace x hn}
    (hξ : DifferentiableAt ℝ (f.normalChartLift hn ν (φ x)) (extChartAt I (φ x) (φ x)))
    (w : E) :
    cauchyRiemannLinearization (j'.inChart x (extChartAt I₀ x x)) (J.inChart (g x))
        (writtenInExtChartAt I₀ I' x g)
        (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x) w =
      f.normalChartLinearization hn j J ν (φ x) (mfderiv I₀ I φ x w) := by
  have hψc : writtenInExtChartAt I₀ I x φ (extChartAt I₀ x x) = extChartAt I (φ x) (φ x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  -- Near the chart centre the coordinate expression of `g` is that of `f` composed with that of
  -- `φ`.
  have hcomp : writtenInExtChartAt I₀ I' x g =ᶠ[𝓝 (extChartAt I₀ x x)]
      writtenInExtChartAt I I' (φ x) f ∘ writtenInExtChartAt I₀ I x φ := by
    rw [← h]
    exact hφ.continuousAt.writtenInExtChartAt_comp (I := I₀) (I' := I) (I'' := I') (g := f)
  have hJ : J.inChart (g x) = J.inChart (f (φ x)) := by rw [← h, Function.comp_apply]
  have hg : cauchyRiemannLinearization (j'.inChart x (extChartAt I₀ x x)) (J.inChart (g x))
        (writtenInExtChartAt I₀ I' x g)
        (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x) =
      cauchyRiemannLinearization (j'.inChart x (extChartAt I₀ x x)) (J.inChart (f (φ x)))
        (writtenInExtChartAt I I' (φ x) f ∘ writtenInExtChartAt I₀ I x φ)
        (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x) := by
    ext v
    simp only [cauchyRiemannLinearization_apply, hcomp.fderiv_eq, hcomp.eq_of_nhds, hJ]
  have hu : DifferentiableAt ℝ (writtenInExtChartAt I I' (φ x) f)
      (writtenInExtChartAt I₀ I x φ (extChartAt I₀ x x)) := by
    rw [hψc]
    exact (((f.contMDiff (φ x)).of_le h2).contDiffAt_writtenInExtChartAt).differentiableAt
      (by simp)
  -- `dψ` intertwines the source structures read in the charts at `x` and at `φ x`.
  have hj : (fderiv ℝ (writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x)).comp
        (j'.inChart x (extChartAt I₀ x x)) =
      (j.inChart (φ x) (writtenInExtChartAt I₀ I x φ (extChartAt I₀ x x))).comp
        (fderiv ℝ (writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x)) :=
    ContinuousLinearMap.ext fun v ↦ fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero
      hφ.cauchyRiemannOperator_writtenInExtChartAt_eq_zero v
  rw [hg, cauchyRiemannLinearization_comp_right _ _ _ _ _ _ _ hu (hψc ▸ hξ)
      hφ.mdifferentiableAt.differentiableAt_writtenInExtChartAt hj,
    ContinuousLinearMap.comp_apply, hψc, hφ.mdifferentiableAt.fderiv_writtenInExtChartAt,
    normalChartLinearization_def]
  -- The two sides differ only in the model spaces read as tangent spaces.
  rfl

/-- **Naturality of the chart linearizations under reparametrization.** Let `f` be a `C²`
embedding pseudoholomorphic near `φ x`, `φ` pseudoholomorphic near `x`, and `g = f ∘ φ` a `C²`
embedding. If normal sections `ν` of `f` and `ν'` of `g`, differentiable at `φ x` and at `x`,
correspond near `x` under the normal maps `N` from `g` to `f`, then `N` sends the normal class of
the chart linearization of `g` at `x` in the direction `w` to the normal class of the chart
linearization of `f` at `φ x` in the direction `dφ_x w`. -/
theorem normalMap_normalClass_normalChartLinearization_of_comp_right (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : f ∘ φ = g) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) {x : M'}
    (hf : ∀ᶠ y in 𝓝 (φ x), IsPseudoholomorphicAt j J f y)
    (hφ : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' j φ y)
    {ν : Π x, f.isImmersion.NormalSpace x hn} {ν' : Π x, g.isImmersion.NormalSpace x hn'}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν y)) (φ x))
    (hν' : letI := g.normalSpaceFiberBundle hn' hdim
      MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν' y)) x)
    (hrel : ∀ᶠ y in 𝓝 x,
      g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) (ν' y) = ν (φ y))
    (w : TangentSpace I₀ x) :
    g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
        (g.isImmersion.normalClass x hn' (g.normalChartLinearization hn' j' J ν' x w)) =
      f.isImmersion.normalClass (φ x) hn
        (f.normalChartLinearization hn j J ν (φ x) (mfderiv I₀ I φ x w)) := by
  have hξ := differentiableAt_normalChartLift h2 hdim hν
  have hψ : DifferentiableAt ℝ (writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x) :=
    hφ.self_of_nhds.mdifferentiableAt.differentiableAt_writtenInExtChartAt
  have hψc : writtenInExtChartAt I₀ I x φ (extChartAt I₀ x x) = extChartAt I (φ x) (φ x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  -- The chart lift of `ν` composed with the coordinate expression of `φ` is differentiable at the
  -- chart centre.
  have hξ' : DifferentiableAt ℝ (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₀ I x φ)
      (extChartAt I₀ x x) := (hψc ▸ hξ).comp _ hψ
  have hg : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' J g y := by
    filter_upwards [hφ, hφ.self_of_nhds.continuousAt.eventually hf] with y hy hfy
    rw [← h]
    exact hfy.comp hy
  rw [← normalClass_cauchyRiemannLinearization_eq_of_lift h2' hdim hg hν' hξ'
      (eventually_normalClass_trivializationAt_symm_normalChartLift_comp hn hn' h
        hφ.self_of_nhds.continuousAt ν hrel) w,
    cauchyRiemannLinearization_normalChartLift_comp hn h h2 hφ.self_of_nhds hξ w]
  refine (normalMap_normalClass g f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) _).trans ?_
  rw [mfderiv_id]
  -- `tangentSpaceCast` identifies `T_{g x} X` with `T_{f (φ x)} X` as the identity.
  rfl

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]

/-- **Naturality of the normal Cauchy–Riemann operator under reparametrization.** Let `f` be a
`C²` embedding with `J`-invariant tangent spaces, pseudoholomorphic near `φ x`, let `φ` be
pseudoholomorphic near `x`, and let `g = f ∘ φ` be a `C²` embedding with `J`-invariant tangent
spaces. Let `ν` and `ν'` be sections of the complex normal bundles of `f` and of `g`,
differentiable at `φ x` and at `x`, which correspond near `x` under the normal maps `N` from `g`
to `f`. Then `N` sends the normal Cauchy–Riemann operator of `g` at `x` on `ν'`, in the direction
`w`, to the normal Cauchy–Riemann operator of `f` at `φ x` on `ν`, in the direction `dφ_x w`. The
complex normal fibres are read as the real normal spaces through `fiberEquiv`. -/
theorem normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : f ∘ φ = g) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) {x : M'}
    (hf : ∀ᶠ y in 𝓝 (φ x), IsPseudoholomorphicAt j J f y)
    (hφ : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' j φ y)
    (hJf : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hJg : ∀ x, MapsTo (J (g x)) (g.isImmersion.tangentRange x hn')
      (g.isImmersion.tangentRange x hn'))
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (f.normalComplexStructure hn J hdim hJf).Fiber x}
    {ν' : letI := g.normalSpaceFiberBundle hn' hdim
      letI := g.normalSpaceVectorBundle hn' hdim
      Π x, (g.normalComplexStructure hn' J hdim hJg).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) (φ x))
    (hν' : letI := g.normalSpaceFiberBundle hn' hdim
      letI := g.normalSpaceVectorBundle hn' hdim
      MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν' y)) x)
    (hrel : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn' hdim
      letI := g.normalSpaceVectorBundle hn' hdim
      ∀ᶠ y in 𝓝 x, g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
          ((g.normalComplexStructure hn' J hdim hJg).fiberEquiv y (ν' y)) =
        (f.normalComplexStructure hn J hdim hJf).fiberEquiv (φ y) (ν (φ y)))
    (w : TangentSpace I₀ x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim
    letI := g.normalSpaceVectorBundle hn' hdim
    g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
        ((g.normalComplexStructure hn' J hdim hJg).fiberEquiv x
          (g.normalCauchyRiemannOperator P hn' j' J hdim hJg ν' x w)) =
      (f.normalComplexStructure hn J hdim hJf).fiberEquiv (φ x)
        (f.normalCauchyRiemannOperator P hn j J hdim hJf ν (φ x) (mfderiv I₀ I φ x w)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim
  let := g.normalSpaceVectorBundle hn' hdim
  -- `ν` and `ν'`, read in the real normal bundles, are differentiable at `φ x` and at `x`.
  have hJNf := ((f.contMDiff_normalComplexStructure (m := 1) hn J
    (by rw [one_add_one_eq_two]; exact h2) hdim hJf) (φ x)).mdifferentiableAt one_ne_zero
  have hJNg := ((g.contMDiff_normalComplexStructure (m := 1) hn' J
    (by rw [one_add_one_eq_two]; exact h2') hdim hJg) x).mdifferentiableAt one_ne_zero
  have hνr := (f.normalComplexStructure hn J hdim hJf).mdifferentiableAt_section_fiberEquiv G
    hJNf hν
  have hνr' := (g.normalComplexStructure hn' J hdim hJg).mdifferentiableAt_section_fiberEquiv G
    hJNg hν'
  rw [fiberEquiv_normalCauchyRiemannOperator_apply, fiberEquiv_normalCauchyRiemannOperator_apply,
    map_smul, normalMap_normalComplexStructureAt (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
      (isPseudoholomorphicAt_id J _) (hJg x) (hJf (φ x)),
    normalMap_normalClass_normalChartLinearization_of_comp_right hn hn' h h2 h2' hdim hf hφ hνr
      hνr' hrel w]

omit [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- **Normal sections pull back along a reparametrization.** Let `f` and `g = f ∘ φ` be smooth
embeddings with `J`-invariant tangent spaces, for a diffeomorphism `φ` of their sources. Every
smooth section `ν` of the complex normal bundle of `f` corresponds to a smooth section `ν'` of the
complex normal bundle of `g` under the normal maps `N` from `g` to `f`: `N (ν' y) = ν (φ y)`. -/
theorem exists_contMDiff_normalMap_fiberEquiv_eq {f : SmoothEmbedding I I' ∞ M X}
    {g : SmoothEmbedding I₀ I' ∞ M' X} (hn : (∞ : ℕ∞ω) ≠ 0) (φ : M' ≃ₘ⟮I₀, I⟯ M) (h : f ∘ φ = g)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJf : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hJg : ∀ x, MapsTo (J (g x)) (g.isImmersion.tangentRange x hn)
      (g.isImmersion.tangentRange x hn))
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (f.normalComplexStructure hn J hdim hJf).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ContMDiff I (I.prod 𝓘(ℝ, G)) ∞ (fun y ↦ TotalSpace.mk' G y (ν y))) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    ∃ ν' : Π x, (g.normalComplexStructure hn J hdim hJg).Fiber x,
      ContMDiff I₀ (I₀.prod 𝓘(ℝ, G)) ∞ (fun y ↦ TotalSpace.mk' G y (ν' y)) ∧
      ∀ y, g.normalMap f (u := φ) (v := _root_.id) hn hn (.of_eq h.symm)
          ((g.normalComplexStructure hn J hdim hJg).fiberEquiv y (ν' y)) =
        (f.normalComplexStructure hn J hdim hJf).fiberEquiv (φ y) (ν (φ y)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  have hsymm : _root_.id ∘ f = g ∘ φ.symm := by
    funext x
    simp [← h]
  have hid (y : M') : (mfderiv I' I' (_root_.id : X → X) (g y)).IsInvertible := by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hφ (y : M') : Function.Surjective (mfderiv I₀ I φ y) := by
    rw [← φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (φ.mfderivToContinuousLinearEquiv (by simp) y).surjective
  set r : ∀ x, f.isImmersion.NormalSpace x hn := fun x ↦
    (f.normalComplexStructure hn J hdim hJf).fiberEquiv x (ν x)
  have hr : ContMDiff I (I.prod 𝓘(ℝ, P)) ∞ fun x ↦ TotalSpace.mk' P x (r x) :=
    (f.normalComplexStructure hn J hdim hJf).contMDiff_section_fiberEquiv G
      (f.contMDiff_normalComplexStructure (m := ∞) hn J (by simp) hdim hJf) hν
  let N (y : M') := g.normalSpaceEquiv f (u := φ) (v := _root_.id) hn hn (hid y)
    (hφ y) (.of_eq h.symm)
  have hN (y : M') (w) : g.normalMap f (u := φ) (v := _root_.id) hn hn (.of_eq h.symm) w = N y w :=
    (DFunLike.congr_fun (g.normalSpaceEquiv_toContinuousLinearMap f hn hn (hid y)
      (hφ y) (.of_eq h.symm)) w).symm
  have hr' : ContMDiff I₀ (I₀.prod 𝓘(ℝ, P)) ∞ fun y ↦
      TotalSpace.mk' P (E := fun y ↦ g.isImmersion.NormalSpace y hn) y ((N y).symm (r (φ y))) := by
    refine ((f.contMDiff_normalBundleMap (P := P) (P' := P) (r := ∞) g hn hn (by simp) (by simp)
      hdim hdim contMDiff_id hsymm).comp (hr.comp φ.contMDiff)).congr fun y ↦ ?_
    -- The square over `φ⁻¹` undoes the square over `φ`.
    have hid' : ∀ {u : M' → M'} {v : X → X} (_ : u = _root_.id) (_ : v = _root_.id)
        (h' : v ∘ g = g ∘ u), g.normalBundleMap (K := P) (K' := P) g hn hn h' = _root_.id := by
      rintro _ _ rfl rfl _
      exact g.normalBundleMap_id hn
    obtain ⟨w, hw⟩ := (N y).surjective (r (φ y))
    have hgf : g.normalBundleMap (K := P) (K' := P) f (u := φ) (v := _root_.id) hn hn h.symm
        ⟨y, w⟩ = ⟨φ y, r (φ y)⟩ := by
      rw [normalBundleMap_apply, ← hw, ← hN]
    have hcomp := congrFun (g.normalBundleMap_comp (K := P) (K' := P) (K'' := P) f g hn hn hn
      mdifferentiable_id mdifferentiable_id h.symm hsymm) ⟨y, w⟩
    rw [hid' (funext φ.symm_apply_apply) rfl, Function.comp_apply, hgf] at hcomp
    rw [← hw, ContinuousLinearEquiv.symm_apply_apply]
    exact hcomp
  exact ⟨_, (g.normalComplexStructure hn J hdim hJg).contMDiff_section_fiberEquiv_symm G
      (g.contMDiff_normalComplexStructure (m := ∞) hn J (by simp) hdim hJg) hr', fun y ↦ by
        rw [ContinuousLinearEquiv.apply_symm_apply, hN, ContinuousLinearEquiv.apply_symm_apply]⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [I.Boundaryless] [I₀.Boundaryless]
  [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- **Pseudoholomorphic embeddings with the same image differ by a pseudoholomorphic
diffeomorphism** of their sources. -/
theorem exists_diffeomorph_isPseudoholomorphic_of_range_eq {f : SmoothEmbedding I I' ∞ M X}
    {g : SmoothEmbedding I₀ I' ∞ M' X} (hf : IsPseudoholomorphic j J f)
    (hg : IsPseudoholomorphic j' J g) (h : range f = range g) :
    ∃ φ : M' ≃ₘ⟮I₀, I⟯ M, f ∘ φ = g ∧ IsPseudoholomorphic j' j φ := by
  obtain ⟨φ, hφ⟩ := g.isSmoothEmbedding_toFun.exists_diffeomorph_of_range_eq
    f.isSmoothEmbedding_toFun h.symm
  have hcomp : f ∘ φ = g := funext hφ
  refine ⟨φ, hcomp, isPseudoholomorphic_iff.2 fun x ↦
    IsPseudoholomorphicAt.of_comp (v := f) ?_ (hf.isPseudoholomorphicAt (φ x))
      (f.isImmersion.mfderiv_injective (by simp) (φ x)) (φ.contMDiff.mdifferentiable (by simp) x)⟩
  rw [hcomp]
  exact hg.isPseudoholomorphicAt x

end TauCeti.SmoothEmbedding
