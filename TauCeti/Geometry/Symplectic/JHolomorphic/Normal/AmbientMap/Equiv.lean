/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.AmbientMap
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.LineFrame

/-!
# The complex normal bundle under pseudoholomorphic maps of the target

Let `f : M → X` be an embedding into an almost complex manifold `(X, J)` with `J`-invariant tangent
spaces, let `v : X → X'` be a map to `(X', K)`, pseudoholomorphic and with invertible differential
along `f`, and suppose that `g = v ∘ f` is an embedding with `K`-invariant tangent spaces. The
differential of `v` induces complex linear isomorphisms

`N_f x ≃ N_g x`, `[w] ↦ [dv w]`

of the normal spaces (`TauCeti.SmoothEmbedding.normalEquivOfComp`). This file shows that they depend
smoothly on `x` (`TauCeti.SmoothEmbedding.contMDiff_normalEquivOfComp`), so that they form an
isomorphism of the complex normal bundles over the identity of `M`, and that for a pseudoholomorphic
`f` this isomorphism carries the normal Cauchy–Riemann operator of `f` to that of `g`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_normalEquivOfComp`). So every invariant of the
normal operator, such as its determinant signs, is the same for `f` and for `g`. In particular, for
a curve with framed normal line, the operators of `f` and `g` on functions agree when the frames
correspond (`TauCeti.SmoothEmbedding.lineFrameOperator_normalEquivOfComp`).

This is the counterpart for maps of the target of the isomorphism
`TauCeti.SmoothEmbedding.normalCompEquiv` for reparametrizations of the source.

## Main definitions

* `TauCeti.SmoothEmbedding.normalEquivOfComp`: the complex linear isomorphism `N_f x ≃ N_g x`.

## Main results

* `TauCeti.SmoothEmbedding.contMDiff_normalEquivOfComp`: it is `C^m` on total spaces when `v`, `f`
  and `g` are `C^(m + 1)` and `m ≤ ∞`.
* `TauCeti.SmoothEmbedding.contMDiff_hom_normalEquivOfComp`: it is a `C^m` section of the bundle of
  real linear maps between the complex normal bundles.
* `TauCeti.SmoothEmbedding.contMDiff_section_normalEquivOfComp`: it preserves `C^m` sections.
* `TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_normalEquivOfComp`: it intertwines the normal
  Cauchy–Riemann operators.
* `TauCeti.SmoothEmbedding.lineFrameOperator_normalEquivOfComp`: the normal operators of `f` and `g`
  read in corresponding frames agree.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 (the normal bundle of an embedded curve).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {E V V' P P' H H' H'' M X X' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V H'} {I'' : ModelWithCorners ℝ V' H''}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [TopologicalSpace X'] [ChartedSpace H'' X'] [IsManifold I'' ∞ X']
  {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ P = 2 * finrank ℂ G)] [Fact (finrank ℝ P' = 2 * finrank ℂ G')]
  {n n' : ℕ∞ω} {f : SmoothEmbedding I I' n M X} {g : SmoothEmbedding I I'' n' M X'} {v : X → X'}
  {J : SmoothAlmostComplexStructure I' X} {K : SmoothAlmostComplexStructure I'' X'}
  (hn : n ≠ 0) (hn' : n' ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
  (hdim' : finrank ℝ P' = finrank ℝ V' - finrank ℝ E)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  (hK : ∀ x, MapsTo (K (g x)) (g.isImmersion.tangentRange x hn')
    (g.isImmersion.tangentRange x hn'))
  (h : v ∘ f = g) (hvi : ∀ x, (mfderiv I' I'' v (f x)).IsInvertible)
  (hvJ : ∀ x, IsPseudoholomorphicAt J K v (f x))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The complex structure `K_N` on the normal bundle of `g`. -/
local notation "KN" => (g.normalComplexStructure hn' K hdim' hK)

include hvJ in
/-- The normal equivalences of the square `v ∘ f = g` intertwine the normal complex structures. -/
private theorem normalSpaceEquivOfComp_normalComplexStructure (x : M)
    (w : f.isImmersion.NormalSpace x hn) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    f.normalSpaceEquivOfComp g hn hn' h x (hvi x) (JN x w) =
      KN x (f.normalSpaceEquivOfComp g hn hn' h x (hvi x) w) := by
  rw [normalSpaceEquivOfComp_apply, normalSpaceEquivOfComp_apply, normalComplexStructure_apply,
    normalComplexStructure_apply]
  exact normalMap_normalComplexStructureAt hn hn' (.of_eq h) (hvJ x) (hJ x) (hK x) w

/-- **The complex normal bundle under a pseudoholomorphic map of the target**: for `g = v ∘ f`, the
complex linear isomorphisms `N_f x ≃ N_g x` induced by the differential of `v`. -/
def normalEquivOfComp (x : M) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    (JN).Fiber x ≃L[ℂ] (KN).Fiber x :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := g.normalSpaceFiberBundle hn' hdim'
  letI := g.normalSpaceVectorBundle hn' hdim'
  (JN).fiberEquivOfIntertwines (KN) (f := fun x ↦ x)
    (fun x ↦ f.normalSpaceEquivOfComp g hn hn' h x (hvi x))
    (normalSpaceEquivOfComp_normalComplexStructure hn hn' hdim hdim' hJ hK h hvi hvJ) x

/-- Read in the real normal spaces, the isomorphism `N_f x ≃ N_g x` is the normal map induced by the
differential of `v`. -/
@[simp]
theorem fiberEquiv_normalEquivOfComp (x : M)
    (w : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (JN).Fiber x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    (KN).fiberEquiv x (normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ x w) =
      f.normalMap g (u := fun x ↦ x) hn hn' (.of_eq h) ((JN).fiberEquiv x w) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  exact (Bundle.ContinuousComplexStructure.fiberEquiv_fiberEquivOfIntertwines (JN) (KN)
    (f := fun x ↦ x) _ _ x w).trans (normalSpaceEquivOfComp_apply f g hn hn' h (hvi x) _)

/-- The normal map `N_f x → N_g x` induced by the differential of `v` undoes the inverse of the
isomorphism `N_f x ≃ N_g x`. -/
theorem normalMap_fiberEquiv_normalEquivOfComp_symm (x : M)
    (w : letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      (KN).Fiber x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    f.normalMap g (u := fun x ↦ x) hn hn' (.of_eq h)
        ((JN).fiberEquiv x ((normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ x).symm w)) =
      (KN).fiberEquiv x w := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  exact (fiberEquiv_normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ x _).symm.trans
    (congrArg ((KN).fiberEquiv x)
      ((normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ x).apply_symm_apply w))

/-- Read in the real normal spaces, the inverse isomorphism `N_g x ≃ N_f x` is the inverse of the
normal map induced by the differential of `v`. -/
@[simp]
theorem fiberEquiv_normalEquivOfComp_symm (x : M)
    (w : letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      (KN).Fiber x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    (JN).fiberEquiv x ((normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ x).symm w) =
      (f.normalSpaceEquivOfComp g hn hn' h x (hvi x)).symm ((KN).fiberEquiv x w) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  refine (ContinuousLinearEquiv.eq_symm_apply _).2 ?_
  exact (normalSpaceEquivOfComp_apply f g hn hn' h (hvi x) _).trans
    (normalMap_fiberEquiv_normalEquivOfComp_symm hn hn' hdim hdim' hJ hK h hvi hvJ x w)

section Smooth

variable {m : ℕ∞ω} [ENat.LEInfty m] (hm : m + 1 ≤ n) (hm' : m + 1 ≤ n')
  (hv : ContMDiff I' I'' (m + 1) v)

variable (G G') in
include hm hm' hv in
/-- The isomorphism of the complex normal bundles of `f` and `g = v ∘ f` is `C^m` on total spaces
when `v` is `C^(m + 1)`, `f` is `C^n` and `g` is `C^n'` with `m + 1 ≤ n`, `m + 1 ≤ n'` and
`m ≤ ∞`. -/
theorem contMDiff_normalEquivOfComp :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G')) m (fun p : TotalSpace G (JN).Fiber ↦
      TotalSpace.mk' G' p.proj
        (normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ p.proj p.snd)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  have hN := f.contMDiff_normalBundleMap (P := P) (P' := P') (r := m) g hn hn' hm hm' hdim hdim'
    (u := fun x ↦ x) hv h
  exact (JN).contMDiff_totalSpace_fiberEquivOfIntertwines G
    (f.contMDiff_normalComplexStructure hn J hm hdim hJ) G'
    (g.contMDiff_normalComplexStructure hn' K hm' hdim' hK) (f := fun x ↦ x)
    (normalSpaceEquivOfComp_normalComplexStructure hn hn' hdim hdim' hJ hK h hvi hvJ)
    (hN.congr fun p ↦ by rw [normalBundleMap_apply, normalSpaceEquivOfComp_apply])

variable (G G') in
include hm hm' hv in
/-- The isomorphisms `N_f x ≃ N_g x` of the complex normal bundles of `f` and `g = v ∘ f` form a
`C^m` section of the bundle of real linear maps from the complex normal bundle of `f` to that of
`g`, the identity of `M` being read as a continuous map, when `v` is `C^(m + 1)`, `f` is `C^n` and
`g` is `C^n'` with `m + 1 ≤ n`, `m + 1 ≤ n'` and `m ≤ ∞`. -/
theorem contMDiff_hom_normalEquivOfComp :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G' (KN).Fiber
    ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] G')) m (fun x ↦
      TotalSpace.mk' (G →L[ℝ] G')
        (E := fun x ↦ (JN).Fiber x →L[ℝ] ((ContinuousMap.id M : M → M) *ᵖ (KN).Fiber) x) x
        ((normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ x).restrictScalars' ℝ :
          (JN).Fiber x →L[ℝ] (KN).Fiber x)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G' (KN).Fiber
  have hN := f.contMDiff_normalBundleMap (P := P) (P' := P') (r := m) g hn hn' hm hm' hdim hdim'
    (u := fun x ↦ x) hv h
  exact (JN).contMDiff_hom_fiberEquivOfIntertwines G
    (f.contMDiff_normalComplexStructure hn J hm hdim hJ) G'
    (g.contMDiff_normalComplexStructure hn' K hm' hdim' hK) (f := ContinuousMap.id M)
    (normalSpaceEquivOfComp_normalComplexStructure hn hn' hdim hdim' hJ hK h hvi hvJ)
    (hN.congr fun p ↦ by
      -- The base point on the left is `ContinuousMap.id M p.proj`, which is `p.proj` only by
      -- unfolding the coercion of `ContinuousMap.id M`. The fibre depends on it, so neither
      -- `rw [ContinuousMap.coe_id]` nor `rw [normalSpaceEquivOfComp_apply]` applies there.
      rw [normalBundleMap_apply]
      exact congrArg (TotalSpace.mk' P' p.proj)
        (normalSpaceEquivOfComp_apply f g hn hn' h (hvi _) _))

include hm hm' hv in
/-- The isomorphism of the complex normal bundles of `f` and `g = v ∘ f` carries `C^m` sections to
`C^m` sections. -/
theorem contMDiff_section_normalEquivOfComp
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ContMDiff I (I.prod 𝓘(ℝ, G)) m (fun x ↦ TotalSpace.mk' G x (ν x))) :
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    ContMDiff I (I.prod 𝓘(ℝ, G')) m (fun x ↦ TotalSpace.mk' G' x
      (normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ x (ν x))) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  exact (contMDiff_normalEquivOfComp G G' hn hn' hdim hdim' hJ hK h hvi hvJ hm hm' hv).comp hν

end Smooth

section Operator

variable [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)]
  {j : SmoothAlmostComplexStructure I M}

/-- **The normal Cauchy–Riemann operators of `f` and `g = v ∘ f` correspond** under the isomorphism
`Φ` of the complex normal bundles: `D_N^g (Φ ν) = Φ (D_N^f ν)` at `x`, for a section `ν` of the
complex normal bundle of `f` differentiable at `x`, when `f` is pseudoholomorphic near `x` and `v`
near `f x`. -/
theorem normalCauchyRiemannOperator_normalEquivOfComp (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hv : ContMDiff I' I'' 2 v) {x : M} (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y)
    (hvJx : ∀ᶠ y in 𝓝 (f x), IsPseudoholomorphicAt J K v y)
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) x)
    (w : TangentSpace I x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    g.normalCauchyRiemannOperator P' hn' j K hdim' hK
        (fun y ↦ normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ y (ν y)) x w =
      normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ x
        (f.normalCauchyRiemannOperator P hn j J hdim hJ ν x w) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  have hΦ (y : M) (a : (JN).Fiber y) : normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ y a =
      ((KN).fiberEquiv y).symm (f.normalMap g (u := fun y ↦ y) hn hn' (.of_eq h)
        ((JN).fiberEquiv y a)) :=
    (ContinuousLinearEquiv.eq_symm_apply _).2
      (fiberEquiv_normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi hvJ y a)
  refine ((KN).fiberEquiv x).injective ?_
  rw [fiberEquiv_normalEquivOfComp, funext fun y ↦ hΦ y (ν y)]
  exact fiberEquiv_normalCauchyRiemannOperator_normalMap hn hn' h h2 h2' hdim hdim' hv
    hf hvJx hJ hK hν w

end Operator

section LineFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [I'.Boundaryless] [I''.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] [Fact (finrank ℝ P' = 2 * finrank ℂ ℂ)]

/-- **The normal operators of a framed curve and of its image agree.** Let `f` be a
pseudoholomorphic embedding of a Riemann surface, `v` a `C²` pseudoholomorphic map with invertible
differential along `f`, and `g = v ∘ f`. If `e` is a differentiable nowhere vanishing section of the
complex normal line of `f` and `e' = Φ e` the corresponding section for `g`, then the normal
operators of `f` in the frame `e` and of `g` in the frame `e'` agree on functions differentiable at
the point considered. -/
theorem lineFrameOperator_normalEquivOfComp {f : SmoothEmbedding 𝓘(ℝ, ℂ) I' n S X}
    {g : SmoothEmbedding 𝓘(ℝ, ℂ) I'' n' S X'}
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
    (hdim' : finrank ℝ P' = finrank ℝ V' - finrank ℝ ℂ)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hK : ∀ x, MapsTo (K (g x)) (g.isImmersion.tangentRange x hn')
      (g.isImmersion.tangentRange x hn'))
    (h : v ∘ f = g) (hvi : ∀ x, (mfderiv I' I'' v (f x)).IsInvertible)
    (h2 : 2 ≤ n) (h2' : 2 ≤ n') (hv : ContMDiff I' I'' 2 v)
    (hf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    (hvJ : IsPseudoholomorphic J K v)
    {e : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x}
    {e' : letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      Π x, (g.normalComplexStructure hn' K hdim' hK).Fiber x}
    (he : ∀ x, e x ≠ 0) (he' : ∀ x, e' x ≠ 0)
    (hee' : ∀ x, e' x = normalEquivOfComp hn hn' hdim hdim' hJ hK h hvi
      (fun x ↦ hvJ.isPseudoholomorphicAt (f x)) x (e x))
    {x : S}
    (hes : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (e y)) x)
    {σ : S → ℂ} (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    lineFrameOperator e' he' (g.normalCauchyRiemannOperator P' hn'
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) K hdim' hK) σ x =
      lineFrameOperator e he (f.normalCauchyRiemannOperator P hn
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J hdim hJ) σ x := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  ext w : 1
  have hD := normalCauchyRiemannOperator_normalEquivOfComp (G := ℂ)
    (j := SmoothAlmostComplexStructure.ofComplexManifold ℂ S) hn hn' hdim hdim' hJ hK h hvi
    (fun x ↦ hvJ.isPseudoholomorphicAt (f x)) h2 h2' hv
    (.of_forall hf.isPseudoholomorphicAt) (.of_forall hvJ.isPseudoholomorphicAt)
    (hσ.smul_totalSpace hes) w
  simp only [map_smul, ← hee'] at hD
  rw [apply_smul_eq_lineFrameOperator_smul e' he',
    apply_smul_eq_lineFrameOperator_smul e he, map_smul, ← hee'] at hD
  exact smul_left_injective ℂ (he' x) hD

end LineFrame

end TauCeti.SmoothEmbedding
