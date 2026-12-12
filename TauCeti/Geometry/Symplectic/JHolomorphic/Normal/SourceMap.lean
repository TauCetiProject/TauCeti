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
# The normal Cauchy–Riemann operator under pseudoholomorphic maps of the source

Let `f : M → X` be a pseudoholomorphic embedding of a manifold with almost complex structure `j`
into `(X, J)`, let `φ : M' → M` be a map, pseudoholomorphic from `(M', j')` to `(M, j)` near a
point `x`, and let `g = f ∘ φ` be an embedding of `M'` into `X`. The square `id ∘ g = f ∘ φ`
induces the normal maps `N_y : T_{g y} X ⧸ range (dg_y) → T_{f (φ y)} X ⧸ range (df_(φ y))`, the
identity on ambient tangent vectors (`TauCeti.SmoothEmbedding.normalMap`). This file shows that
they intertwine the normal Cauchy–Riemann operators of `g` and `f`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`):

`N (D_N^g ν') = (D_N^f ν) ∘ dφ`

at `x`, for normal sections `ν` of `f` and `ν'` of `g` differentiable at `φ x` and `x` and related
by `N ν' = ν ∘ φ` near `x`. When `dφ` is invertible, `N` is an isomorphism
(`TauCeti.SmoothEmbedding.normalSpaceEquiv`), and the normal operator of `g` is that of `f`,
reparametrized along `φ`.

The case of interest is a covering of the domain of a curve. A covering map `φ` restricted to a
small open disc is an embedding, and if `f` is an embedded torus, `f ∘ φ` restricted to the disc
is an embedding of the disc. Together with the naturality of the operator under restriction to
open subsets, which is the case where `φ` is the inclusion of an open subset, this computes the
normal operator of an embedded curve on a cover of its domain.

* `N` intertwines the normal complex structures `J_N [w] = [J w]` of `g` and `f`, because it is
  the identity on representatives.
* The chart linearizations of `g` and `f` correspond under `N` and `dφ`
  (`TauCeti.SmoothEmbedding.normalMap_normalClass_normalChartLinearization`). In the charts at
  `x` and `φ x`, the coordinate expression of `g` is `u ∘ ψ` near the chart centre, where `u` and
  `ψ` are those of `f` and `φ`. The chart lift `ξ` of `ν` at `φ x`, composed with `ψ`, is a lift
  of `ν'`, so the normal class of the linearization of `g` may be computed in its direction
  (`TauCeti.SmoothEmbedding.normalClass_cauchyRiemannLinearization_eq_of_lift`). The derivative
  `dψ` intertwines the chart structures of `j'` and `j` at the chart centres, and the
  linearization is natural under such a change of source coordinate
  (`TauCeti.cauchyRiemannLinearization_comp_right`).
* Together these give the statement for the normal Cauchy–Riemann operators on the complex normal
  bundles (`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator`).

No integrability of `j`, `j'` or `J` is assumed.

## Main results

* `TauCeti.SmoothEmbedding.normalMap_normalClass_normalChartLinearization`: naturality of the
  chart linearizations under a pseudoholomorphic map of the source.
* `TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator`: naturality of the
  normal Cauchy–Riemann operator under a pseudoholomorphic map of the source.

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

namespace TauCeti.SmoothEmbedding

variable {E E' V H H₁ H' M M' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace H₁] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I₁ : ModelWithCorners ℝ E' H₁} {I' : ModelWithCorners ℝ V H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H₁ M'] [IsManifold I₁ ∞ M']
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {n n' : ℕ∞ω} {f : SmoothEmbedding I I' n M X} {g : SmoothEmbedding I₁ I' n' M' X} {φ : M' → M}
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure I₁ M'}
  {J : SmoothAlmostComplexStructure I' X}

omit [IsManifold I ∞ M] [IsManifold I₁ ∞ M'] in
/-- The normal maps of the square `id ∘ g = f ∘ φ` are complex linear: they intertwine the normal
complex structures `J_N [w] = [J w]` of `g` and of `f`, since they are the identity on ambient
representatives. -/
private theorem normalMap_normalComplexStructureAt_of_comp_eq (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : (f : M → X) ∘ φ = g) {x : M'}
    (hJ : MapsTo (J (f (φ x))) (f.isImmersion.tangentRange (φ x) hn)
      (f.isImmersion.tangentRange (φ x) hn))
    (hJ' : MapsTo (J (g x)) (g.isImmersion.tangentRange x hn') (g.isImmersion.tangentRange x hn'))
    (a : g.isImmersion.NormalSpace x hn') :
    g.normalMap f (v := _root_.id) hn' hn (.of_eq h.symm)
        (g.normalComplexStructureAt hn' J x hJ' a) =
      f.normalComplexStructureAt hn J (φ x) hJ
        (g.normalMap f (v := _root_.id) hn' hn (.of_eq h.symm) a) := by
  obtain ⟨w, rfl⟩ := g.isImmersion.normalClass_surjective x hn' a
  rw [normalComplexStructureAt_normalClass, normalMap_normalClass, normalMap_normalClass,
    normalComplexStructureAt_normalClass, mfderiv_id]
  -- Both sides are normal classes of `J (g x) w`, once `g x` is read as `f (φ x)`.
  congr 1
  rw [← h, Function.comp_apply]
  rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V]
  [I.Boundaryless] [I₁.Boundaryless] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]

omit [IsManifold I ∞ M] [IsManifold I₁ ∞ M'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [I.Boundaryless] [I₁.Boundaryless] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- Near the chart centre at `x`, the chart lift at `φ x` of a normal section `ν` of `f`, read
through the coordinate expression of `φ`, is a vector field along the coordinate expression of
`g = f ∘ φ` that lifts the normal section `ν'` of `g` whose normal maps are `ν ∘ φ`. -/
private theorem eventually_normalClass_trivializationAt_symm_normalChartLift_comp
    (hn : n ≠ 0) (hn' : n' ≠ 0) (h : (f : M → X) ∘ φ = g) {x : M'}
    (hφ : ContinuousAt φ x) (hsurj : ∀ᶠ y in 𝓝 x, Function.Surjective (mfderiv I₁ I φ y))
    (ν : Π y, f.isImmersion.NormalSpace y hn) {ν' : Π y, g.isImmersion.NormalSpace y hn'}
    (hνν' : ∀ᶠ y in 𝓝 x, g.normalMap f (v := _root_.id) hn' hn (.of_eq h.symm) (ν' y) = ν (φ y)) :
    ∀ᶠ z in 𝓝 (extChartAt I₁ x x),
      g.isImmersion.normalClass ((extChartAt I₁ x).symm z) hn'
        ((trivializationAt V (TangentSpace I') (g x)).symm (g ((extChartAt I₁ x).symm z))
          ((f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₁ I x φ) z)) =
        ν' ((extChartAt I₁ x).symm z) := by
  have hgx : g x = f (φ x) := by rw [← h, Function.comp_apply]
  have hsrc : φ ⁻¹' (extChartAt I (φ x)).source ∈ 𝓝 x :=
    hφ.preimage_mem_nhds (extChartAt_source_mem_nhds (φ x))
  have hsrcf : (g : M' → X) ⁻¹' (chartAt H' (g x)).source ∈ 𝓝 x :=
    g.contMDiff.continuous.continuousAt.preimage_mem_nhds (chart_source_mem_nhds H' (g x))
  filter_upwards [extChartAt_preimage_mem_nhds hsrc, extChartAt_preimage_mem_nhds hsrcf,
    extChartAt_preimage_mem_nhds hνν', extChartAt_preimage_mem_nhds hsurj] with z hzφ hzg hzν hzs
  set y := (extChartAt I₁ x).symm z
  have hgy : g y = f (φ y) := by rw [← h, Function.comp_apply]
  -- The coordinate expression of `φ` at `z` is the chart image of `φ y`.
  have hψz : (extChartAt I (φ x)).symm (writtenInExtChartAt I₁ I x φ z) = φ y :=
    (extChartAt I (φ x)).left_inv hzφ
  have hfy : f ((extChartAt I (φ x)).symm (writtenInExtChartAt I₁ I x φ z)) ∈
      (chartAt H' (f (φ x))).source := by
    rw [hψz, ← hgy, ← hgx]
    exact hzg
  have hlift := f.normalClass_trivializationAt_symm_normalChartLift ν hfy
  rw [hψz] at hlift
  -- The normal map at `y` is injective, as `dφ` is onto at `y`.
  have hinv : (mfderiv I' I' (_root_.id : X → X) (g y)).IsInvertible := by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  apply (g.normalSpaceEquiv f hn' hn hinv hzs (.of_eq h.symm)).injective
  rw [← ContinuousLinearEquiv.coe_coe (g.normalSpaceEquiv f hn' hn hinv hzs _),
    normalSpaceEquiv_toContinuousLinearMap, normalMap_normalClass, hzν, ← hlift, mfderiv_id]
  -- The two sides differ only by the identifications of `g x` with `f (φ x)` and of `g y` with
  -- `f (φ y)` in the base points of the trivialization and of the tangent spaces.
  simp only [Function.comp_apply, y]
  rw [hgx, hgy]
  rfl

omit [IsManifold I ∞ M] [IsManifold I₁ ∞ M'] [IsManifold I' ∞ X] [FiniteDimensional ℝ V]
  [I.Boundaryless] [I₁.Boundaryless] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- Where `φ` is differentiable, the differential of `φ` is onto when `g = f ∘ φ` is an immersion
and the source and target of `φ` have the same dimension: `dg = df ∘ dφ` is injective, so `dφ` is
injective. -/
private theorem eventually_surjective_mfderiv (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : (f : M → X) ∘ φ = g) (hdimE : finrank ℝ E' = finrank ℝ E) {x : M'}
    (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt I₁ I φ y) :
    ∀ᶠ y in 𝓝 x, Function.Surjective (mfderiv I₁ I φ y) := by
  filter_upwards [hφ] with y hy
  have hg : mfderiv I₁ I' g y = (mfderiv I I' f (φ y)).comp (mfderiv I₁ I φ y) := by
    rw [← h]
    exact mfderiv_comp y (f.contMDiff.mdifferentiableAt hn) hy
  have hinj : Function.Injective (mfderiv I₁ I φ y) := fun a b hab ↦
    g.isImmersion.mfderiv_injective hn' y (by rw [hg]; exact congrArg (mfderiv I I' f (φ y)) hab)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv I₁ I φ y : E' →L[ℝ] E).toLinearMap) hdimE).1 hinj

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- At the chart centre at `x`, the Cauchy–Riemann linearization of the coordinate expression of
`g = f ∘ φ`, in the direction of the chart lift at `φ x` of `ν` read through the coordinate
expression of `φ`, is the chart linearization of `f` at `φ x` in the direction of `ν`, composed
with `dφ`. -/
private theorem cauchyRiemannLinearization_normalChartLift_comp (hn : n ≠ 0)
    (h : (f : M → X) ∘ φ = g) (h2 : 2 ≤ n) {x : M'} (hφ : IsPseudoholomorphicAt j' j φ x)
    {ν : Π y, f.isImmersion.NormalSpace y hn}
    (hξ : DifferentiableAt ℝ (f.normalChartLift hn ν (φ x)) (extChartAt I (φ x) (φ x)))
    (w : E') :
    cauchyRiemannLinearization (j'.inChart x (extChartAt I₁ x x)) (J.inChart (g x))
        (writtenInExtChartAt I₁ I' x g)
        (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₁ I x φ) (extChartAt I₁ x x) w =
      f.normalChartLinearization hn j J ν (φ x) (mfderiv I₁ I φ x w) := by
  have hφd : MDifferentiableAt I₁ I φ x := hφ.mdifferentiableAt
  -- The coordinate expression of `g` is that of `f` composed with that of `φ` near the centre.
  have hc := writtenInExtChartAt_comp (I := I₁) (I' := I) (I'' := I') (g := f) (s := univ)
    (hφd.continuousAt.continuousWithinAt (x := x))
  simp only [preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
    nhdsWithin_univ] at hc
  rw [h] at hc
  set c' := extChartAt I₁ x x
  set ψ := writtenInExtChartAt I₁ I x φ
  set u := writtenInExtChartAt I I' (φ x) f
  have hψc : ψ c' = extChartAt I (φ x) (φ x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hdψ : fderiv ℝ ψ c' = mfderiv I₁ I φ x := hφd.fderiv_writtenInExtChartAt
  have hu : DifferentiableAt ℝ u (ψ c') := by
    rw [hψc]
    exact ((f.contMDiff (φ x)).of_le h2).mdifferentiableAt two_ne_zero
      |>.differentiableAt_writtenInExtChartAt
  have hgx : g x = f (φ x) := by rw [← h, Function.comp_apply]
  -- `dψ` intertwines the structures of `j'` at `x` and of `j` at `φ x`, read at the chart centres.
  have hj : (fderiv ℝ ψ c').comp (j'.inChart x c') =
      (j.inChart (φ x) (ψ c')).comp (fderiv ℝ ψ c') := by
    rw [hψc, hdψ, j'.inChart_extChartAt_self, j.inChart_extChartAt_self]
    exact ContinuousLinearMap.ext fun w ↦ hφ.mfderiv_apply_commute w
  have hcomp := cauchyRiemannLinearization_comp_right (j'.inChart x c') (j.inChart (φ x) (ψ c'))
    (J.inChart (f (φ x))) u (f.normalChartLift hn ν (φ x)) ψ c' hu (hψc ▸ hξ)
    hφd.differentiableAt_writtenInExtChartAt hj
  have hcongr : cauchyRiemannLinearization (j'.inChart x c') (J.inChart (g x))
      (writtenInExtChartAt I₁ I' x g) (f.normalChartLift hn ν (φ x) ∘ ψ) c' =
      cauchyRiemannLinearization (j'.inChart x c') (J.inChart (f (φ x))) (u ∘ ψ)
        (f.normalChartLift hn ν (φ x) ∘ ψ) c' := by
    ext w
    simp only [cauchyRiemannLinearization_apply]
    rw [hc.fderiv_eq, hc.eq_of_nhds]
    -- The structures read in the charts at `g x` and at `f (φ x)` are the same.
    rw [hgx]
  rw [hcongr, hcomp, ContinuousLinearMap.comp_apply, hψc, hdψ, normalChartLinearization_def]
  -- `u` is the coordinate expression of `f` at `φ x`.
  rfl

variable {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']

/-- **Naturality of the chart linearizations under a map of the source.** Let `f` be a `C²`
embedding pseudoholomorphic near `φ x`, `φ` a map pseudoholomorphic near `x` between manifolds of
the same dimension, and `g = f ∘ φ` a `C²` embedding. Let `ν` and `ν'` be normal sections of
`f` and `g`, differentiable at `φ x` and at `x`, and related by the normal maps `N` of the square
`id ∘ g = f ∘ φ`: `N ν' = ν ∘ φ` near `x`. Then the normal class of the chart linearization of `g`
at `x`, in the direction of `ν'`, is carried by `N` to the normal class of the chart linearization
of `f` at `φ x`, in the direction of `ν`, composed with `dφ`. -/
theorem normalMap_normalClass_normalChartLinearization (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : (f : M → X) ∘ φ = g) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hdim' : finrank ℝ P' = finrank ℝ V - finrank ℝ E') {x : M'}
    (hf : ∀ᶠ y in 𝓝 (φ x), IsPseudoholomorphicAt j J f y)
    (hφ : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' j φ y)
    (hdimE : finrank ℝ E' = finrank ℝ E)
    {ν : Π y, f.isImmersion.NormalSpace y hn} {ν' : Π y, g.isImmersion.NormalSpace y hn'}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν y)) (φ x))
    (hν' : letI := g.normalSpaceFiberBundle hn' hdim'
      MDifferentiableAt I₁ (I₁.prod 𝓘(ℝ, P')) (fun y ↦ TotalSpace.mk' P' y (ν' y)) x)
    (hνν' : ∀ᶠ y in 𝓝 x, g.normalMap f (v := _root_.id) hn' hn (.of_eq h.symm) (ν' y) = ν (φ y))
    (w : TangentSpace I₁ x) :
    g.normalMap f (v := _root_.id) hn' hn (.of_eq h.symm)
        (g.isImmersion.normalClass x hn' (g.normalChartLinearization hn' j' J ν' x w)) =
      f.isImmersion.normalClass (φ x) hn
        (f.normalChartLinearization hn j J ν (φ x) (mfderiv I₁ I φ x w)) := by
  have hφx := hφ.self_of_nhds
  have hφc : ContinuousAt φ x := hφx.continuousAt
  have hξ := differentiableAt_normalChartLift h2 hdim hν
  have hξψ : DifferentiableAt ℝ (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₁ I x φ)
      (extChartAt I₁ x x) := by
    have hψc : writtenInExtChartAt I₁ I x φ (extChartAt I₁ x x) = extChartAt I (φ x) (φ x) :=
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
    exact (hψc ▸ hξ).comp _ hφx.mdifferentiableAt.differentiableAt_writtenInExtChartAt
  -- `g = f ∘ φ` is pseudoholomorphic near `x`.
  have hg : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' J g y := by
    filter_upwards [hφ, hφc.eventually hf] with y hy hfy
    rw [← h]
    exact hfy.comp hy
  rw [← normalClass_cauchyRiemannLinearization_eq_of_lift h2' hdim' hg hν' hξψ
      (eventually_normalClass_trivializationAt_symm_normalChartLift_comp hn hn' h hφc
        (eventually_surjective_mfderiv hn hn' h hdimE (hφ.mono fun _ hy ↦ hy.mdifferentiableAt))
        ν hνν') w,
    cauchyRiemannLinearization_normalChartLift_comp hn h h2 hφx hξ w]
  refine (normalMap_normalClass g f (v := _root_.id) hn' hn (.of_eq h.symm) _).trans ?_
  rw [mfderiv_id]
  -- The normal map acts by the identity on ambient representatives.
  rfl

variable {G G' : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ P = 2 * finrank ℂ G)] [Fact (finrank ℝ P' = 2 * finrank ℂ G')]

/-- **Naturality of the normal Cauchy–Riemann operator under a map of the source.** Let `f` be a
`C²` embedding with `J`-invariant tangent spaces, pseudoholomorphic near `φ x`, let `φ` be a map
pseudoholomorphic near `x` between manifolds of the same dimension, and let `g = f ∘ φ` be a `C²`
embedding with `J`-invariant tangent spaces. Let `ν` and `ν'` be sections of the complex normal
bundles of `f` and `g`, differentiable at `φ x` and at `x`, and related by the normal maps `N` of
the square `id ∘ g = f ∘ φ`: `N ν' = ν ∘ φ` near `x`. Then `N` carries the normal Cauchy–Riemann
operator of `g` at `x` on `ν'` to the normal Cauchy–Riemann operator of `f` at `φ x` on `ν`,
composed with `dφ`. The complex normal fibres are read as the real normal spaces through
`fiberEquiv`. -/
theorem normalMap_fiberEquiv_normalCauchyRiemannOperator (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : (f : M → X) ∘ φ = g) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hdim' : finrank ℝ P' = finrank ℝ V - finrank ℝ E') {x : M'}
    (hf : ∀ᶠ y in 𝓝 (φ x), IsPseudoholomorphicAt j J f y)
    (hφ : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' j φ y)
    (hdimE : finrank ℝ E' = finrank ℝ E)
    (hJ : ∀ y, MapsTo (J (f y)) (f.isImmersion.tangentRange y hn)
      (f.isImmersion.tangentRange y hn))
    (hJ' : ∀ y, MapsTo (J (g y)) (g.isImmersion.tangentRange y hn')
      (g.isImmersion.tangentRange y hn'))
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π y, (f.normalComplexStructure hn J hdim hJ).Fiber y}
    {ν' : letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      Π y, (g.normalComplexStructure hn' J hdim' hJ').Fiber y}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) (φ x))
    (hν' : letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      MDifferentiableAt I₁ (I₁.prod 𝓘(ℝ, G')) (fun y ↦ TotalSpace.mk' G' y (ν' y)) x)
    (hνν' : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      ∀ᶠ y in 𝓝 x,
        g.normalMap f (v := _root_.id) hn' hn (.of_eq h.symm)
            ((g.normalComplexStructure hn' J hdim' hJ').fiberEquiv y (ν' y)) =
          (f.normalComplexStructure hn J hdim hJ).fiberEquiv (φ y) (ν (φ y)))
    (w : TangentSpace I₁ x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    g.normalMap f (v := _root_.id) hn' hn (.of_eq h.symm)
        ((g.normalComplexStructure hn' J hdim' hJ').fiberEquiv x
          (g.normalCauchyRiemannOperator P' hn' j' J hdim' hJ' ν' x w)) =
      (f.normalComplexStructure hn J hdim hJ).fiberEquiv (φ x)
        (f.normalCauchyRiemannOperator P hn j J hdim hJ ν (φ x) (mfderiv I₁ I φ x w)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  -- `ν` and `ν'`, read in the real normal bundles, are differentiable at `φ x` and at `x`.
  have hJN := ((f.contMDiff_normalComplexStructure (m := 1) hn J
    (by rw [one_add_one_eq_two]; exact h2) hdim hJ) (φ x)).mdifferentiableAt one_ne_zero
  have hJN' := ((g.contMDiff_normalComplexStructure (m := 1) hn' J
    (by rw [one_add_one_eq_two]; exact h2') hdim' hJ') x).mdifferentiableAt one_ne_zero
  have hνR := (f.normalComplexStructure hn J hdim hJ).mdifferentiableAt_section_fiberEquiv G
    hJN hν
  have hνR' := (g.normalComplexStructure hn' J hdim' hJ').mdifferentiableAt_section_fiberEquiv G'
    hJN' hν'
  rw [fiberEquiv_normalCauchyRiemannOperator_apply, fiberEquiv_normalCauchyRiemannOperator_apply,
    map_smul, normalMap_normalComplexStructureAt_of_comp_eq hn hn' h (hJ (φ x)) (hJ' x),
    normalMap_normalClass_normalChartLinearization hn hn' h h2 h2' hdim hdim' hf hφ hdimE hνR hνR'
      hνν' w]

end TauCeti.SmoothEmbedding
