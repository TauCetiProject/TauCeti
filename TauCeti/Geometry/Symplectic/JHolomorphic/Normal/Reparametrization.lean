/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Map
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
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
  (`TauCeti.SmoothEmbedding.normalMap_normalComplexStructureAt_of_comp_right`).
* `N_y` is an isomorphism near `x`: `dφ_y` is injective because `dg_y = df_{φ y} ∘ dφ_y` is, hence
  bijective, the two source manifolds having the same model space, and the normal maps of such a
  square are the equivalences `TauCeti.SmoothEmbedding.normalSpaceEquiv`.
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
  (`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_of_comp_right`).

No integrability of `j`, `j'` or `J` is assumed.

## Main results

* `TauCeti.SmoothEmbedding.normalMap_normalComplexStructureAt_of_comp_right`: the normal maps of a
  reparametrization are complex linear.
* `TauCeti.SmoothEmbedding.normalMap_normalClass_normalChartLinearization_of_comp_right`:
  naturality of the chart linearizations under reparametrization.
* `TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_of_comp_right`: naturality of the
  normal Cauchy–Riemann operator under reparametrization.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator, its normal part and reparametrizations).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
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

omit [IsManifold I ∞ M] [IsManifold I₀ ∞ M'] in
/-- **The normal maps of a reparametrization are complex linear.** If `f ∘ φ = g`, the normal map
at `x` from `g` to `f`, induced by the identity of `X`, intertwines the normal complex structures
`J_N [w] = [J w]` of `g` and of `f`. -/
theorem normalMap_normalComplexStructureAt_of_comp_right (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : f ∘ φ = g) {x : M'}
    (hJg : MapsTo (J (g x)) (g.isImmersion.tangentRange x hn') (g.isImmersion.tangentRange x hn'))
    (hJf : MapsTo (J (f (φ x))) (f.isImmersion.tangentRange (φ x) hn)
      (f.isImmersion.tangentRange (φ x) hn))
    (a : g.isImmersion.NormalSpace x hn') :
    g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
        (g.normalComplexStructureAt hn' J x hJg a) =
      f.normalComplexStructureAt hn J (φ x) hJf
        (g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) a) := by
  obtain ⟨w, rfl⟩ := g.isImmersion.normalClass_surjective x hn' a
  rw [normalComplexStructureAt_normalClass, normalMap_normalClass, normalMap_normalClass,
    normalComplexStructureAt_normalClass, mfderiv_id]
  -- Both sides are normal classes of `J (f (φ x)) w`, once `g x` is read as `f (φ x)`.
  congr 1
  rw [← h, Function.comp_apply]
  rfl

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [IsManifold I ∞ M] [IsManifold I₀ ∞ M']
  [IsManifold I' ∞ X] [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- If `f ∘ φ = g` and `φ` is differentiable at `y`, the normal map at `y` from `g` to `f` is
injective: `dφ_y` is injective since `dg_y = df_{φ y} ∘ dφ_y` is, hence surjective, and the normal
maps of a square with surjective base differential and invertible ambient differential are
equivalences. -/
private theorem normalMap_injective_of_comp (hn : n ≠ 0) (hn' : n' ≠ 0) (h : f ∘ φ = g) {y : M'}
    (hφ : MDifferentiableAt I₀ I φ y) :
    Function.Injective
      (g.normalMap f (u := φ) (v := _root_.id) (x := y) hn' hn (.of_eq h.symm)) := by
  have hinj : Function.Injective (mfderiv I₀ I φ y) := by
    have hg := g.isImmersion.mfderiv_injective hn' y
    rw [← h, mfderiv_comp y (f.contMDiff.mdifferentiableAt hn (x := φ y)) hφ,
      ContinuousLinearMap.coe_comp] at hg
    exact hg.of_comp
  -- Both tangent spaces are the model space `E`, so injectivity gives surjectivity.
  have : FiniteDimensional ℝ (TangentSpace I₀ y) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I (φ y)) := inferInstanceAs (FiniteDimensional ℝ E)
  have hsurj : Function.Surjective (mfderiv I₀ I φ y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (f :=
      (mfderiv I₀ I φ y).toLinearMap) rfl).1 hinj
  have hid : (mfderiv I' I' (_root_.id : X → X) (g y)).IsInvertible := by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  rw [← normalSpaceEquiv_toContinuousLinearMap g f hn' hn hid hsurj]
  exact (g.normalSpaceEquiv f hn' hn hid hsurj _).injective

omit [IsManifold I ∞ M] [IsManifold I₀ ∞ M'] [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- Near the chart centre, the chart lift of a normal section `ν` of `f` at `φ x`, composed with
the coordinate expression of `φ`, is a vector field along the coordinate expression of `g` that
lifts any normal section `ν'` of `g` corresponding to `ν` under the normal maps. -/
private theorem eventually_normalClass_trivializationAt_symm_normalChartLift_comp (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : f ∘ φ = g) {x : M'} (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt I₀ I φ y)
    (ν : Π x, f.isImmersion.NormalSpace x hn) {ν' : Π x, g.isImmersion.NormalSpace x hn'}
    (hrel : ∀ᶠ y in 𝓝 x,
      g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) (ν' y) = ν (φ y)) :
    ∀ᶠ z in 𝓝 (extChartAt I₀ x x),
      g.isImmersion.normalClass ((extChartAt I₀ x).symm z) hn'
        ((trivializationAt V (TangentSpace I') (g x)).symm (g ((extChartAt I₀ x).symm z))
          (f.normalChartLift hn ν (φ x) (writtenInExtChartAt I₀ I x φ z))) =
        ν' ((extChartAt I₀ x).symm z) := by
  have hφc : ContinuousAt φ x := hφ.self_of_nhds.continuousAt
  have hsrc : φ ⁻¹' (extChartAt I (φ x)).source ∈ 𝓝 x :=
    hφc.preimage_mem_nhds (extChartAt_source_mem_nhds (φ x))
  have hsrc' : (f ∘ φ) ⁻¹' (chartAt H' (f (φ x))).source ∈ 𝓝 x :=
    (f.contMDiff.continuous.continuousAt.comp hφc).preimage_mem_nhds
      (chart_source_mem_nhds H' (f (φ x)))
  filter_upwards [extChartAt_preimage_mem_nhds hsrc, extChartAt_preimage_mem_nhds hsrc',
    extChartAt_preimage_mem_nhds hφ, extChartAt_preimage_mem_nhds hrel] with z hzs hzf hzd hzr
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
  apply normalMap_injective_of_comp hn hn' h hzd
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
    have hc := writtenInExtChartAt_comp (I := I₀) (I' := I) (I'' := I') (g := f) (s := univ)
      hφ.continuousAt.continuousWithinAt
    simp only [preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
      nhdsWithin_univ] at hc
    rwa [← h]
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
        (hφ.mono fun _ hy ↦ hy.mdifferentiableAt) ν hrel) w,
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
theorem fiberEquiv_normalCauchyRiemannOperator_of_comp_right (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : f ∘ φ = g) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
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
    map_smul, normalMap_normalComplexStructureAt_of_comp_right hn hn' h (hJg x) (hJf (φ x)),
    normalMap_normalClass_normalChartLinearization_of_comp_right hn hn' h h2 h2' hdim hf hφ hνr
      hνr' hrel w]

end TauCeti.SmoothEmbedding
