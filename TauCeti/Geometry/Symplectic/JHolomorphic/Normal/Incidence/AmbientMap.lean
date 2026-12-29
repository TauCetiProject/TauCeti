/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.AmbientMap.Equiv
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.BundleEquiv

/-!
# The incidence sign under pseudoholomorphic maps of the target

Let `f : S → X` be a smooth pseudoholomorphic embedding of a closed Riemann surface into an almost
complex manifold `(X, J)`, let `v : X → X'` be a smooth map to `(X', K)`, pseudoholomorphic near the
image of `f`, whose differential is invertible along `f`, and suppose that `g = v ∘ f` is an
embedding. The incidence signs of `f` and `g` through the same points of `S` agree
(`TauCeti.SmoothEmbedding.normalIncidenceSign_of_comp_left_eq`). For the identity `v` of `X = X'`
this says that the incidence sign of `f` depends only on the almost complex structure near its
image (`TauCeti.SmoothEmbedding.normalIncidenceSign_eq_of_eventuallyEq`).

The differential of `v` induces an isomorphism of the complex normal bundle of `f` with that of `g`
over the identity of `S` (`TauCeti.SmoothEmbedding.normalEquivOfComp`), which carries the normal
Cauchy–Riemann operator of `f` to that of `g`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_normalEquivOfComp`), and the incidence sign is
invariant under such isomorphisms of complex normal bundles
(`TauCeti.SmoothEmbedding.normalIncidenceSign_eq_of_bundleEquiv`). The metrics on `X` and `X'`
through which the two operators are defined are unrelated.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 (the normal bundle of an embedded curve) and
  Appendix A.2 (determinant lines).
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V V' P P' H' H'' S X X' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ V' H''} [I''.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [TopologicalSpace X'] [ChartedSpace H'' X'] [IsManifold I'' ∞ X']
  {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ P = 2 * finrank ℂ G)] [Fact (finrank ℝ P' = 2 * finrank ℂ G')]
  {f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X} {g : SmoothEmbedding 𝓘(ℝ, ℂ) I'' ∞ S X'} {v : X → X'}
  {J : SmoothAlmostComplexStructure I' X} {K : SmoothAlmostComplexStructure I'' X'}
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hdim' : finrank ℝ P' = finrank ℝ V' - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  (hK : ∀ x, MapsTo (K (g x)) (g.isImmersion.tangentRange x hn) (g.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The complex structure `K_N` on the normal bundle of `g`. -/
local notation "KN" => (g.normalComplexStructure hn K hdim' hK)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' ∞ V' (fun y : X' ↦ TangentSpace I'' y)]

/-- **The incidence sign of a curve is invariant under pseudoholomorphic maps of the target.** Let
`f : S → X` be a smooth pseudoholomorphic embedding of a closed Riemann surface, and let `v` be a
smooth map, pseudoholomorphic near the image of `f` and with invertible differential along `f`, such
that `g = v ∘ f` is an embedding. Then the incidence signs of `g` and `f` through the same points of
`S` agree. -/
theorem normalIncidenceSign_of_comp_left_eq (h : v ∘ f = g) (hv : ContMDiff I' I'' ∞ v)
    (hvi : ∀ x, (mfderiv I' I'' v (f x)).IsInvertible)
    (hvJ : ∀ᶠ y in 𝓝ˢ (range f), IsPseudoholomorphicAt J K v y)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hg : IsPseudoholomorphic (ofComplexManifold ℂ S) K g) {ι : Type*} [Finite ι] (x : ι → S) :
    g.normalIncidenceSign P' G' K hn hdim' hK hg x =
      f.normalIncidenceSign P G J hn hdim hJ hf x := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim'
  let := g.normalSpaceVectorBundle hn hdim'
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G' (KN).Fiber
  have hvJ' (x : S) : ∀ᶠ y in 𝓝 (f x), IsPseudoholomorphicAt J K v y :=
    hvJ.filter_mono (nhds_le_nhdsSet (mem_range_self x))
  have hvJf (x : S) : IsPseudoholomorphicAt J K v (f x) := (hvJ' x).self_of_nhds
  let φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := .refl _ _ _
  -- `Φ` and `hΦ` are stated over the pullback along `φ`, but are given by terms stated over the
  -- plain fibre and over `ContinuousMap.id S`. The coercions of `Diffeomorph.refl` and of
  -- `ContinuousMap.id` are both the identity only by unfolding, and the fibres depend on the
  -- point, so `Diffeomorph.coe_refl` cannot be rewritten inside them. The last step reads `φ y`
  -- as `y` through the same identification.
  let Φ : ∀ x, (JN).Fiber x ≃L[ℂ] ((φ : S → S) *ᵖ (KN).Fiber) x :=
    normalEquivOfComp hn hn hdim hdim' hJ hK h hvi hvJf
  -- The isomorphism `Φ`, over the identity `φ` of `S`, depends smoothly on the point.
  have hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] G')) ∞ fun x ↦
      TotalSpace.mk' (G →L[ℝ] G')
        (E := fun x ↦ (JN).Fiber x →L[ℝ] ((φ : S → S) *ᵖ (KN).Fiber) x) x
        ((Φ x).restrictScalars' ℝ : (JN).Fiber x →L[ℝ] ((φ : S → S) *ᵖ (KN).Fiber) x) :=
    contMDiff_hom_normalEquivOfComp G G' hn hn hdim hdim' hJ hK h hvi hvJf (m := ∞) (by simp)
      (by simp) hv
  -- `Φ` carries the normal operator of `f` to that of `g`, so the sign of `f` through `x` is that
  -- of `g` through `φ ∘ x = x`.
  have key := normalIncidenceSign_eq_of_bundleEquiv (Φ := Φ) hn hdim' hdim hK hJ hg hf
    (isPseudoholomorphic_id _) hΦ (fun s _ hs y w ↦ ?_) x
  · rw [Diffeomorph.coe_refl, Function.id_comp] at key
    exact key.symm
  have hD := normalCauchyRiemannOperator_normalEquivOfComp (G := G) hn hn hdim hdim' hJ hK
    h hvi hvJf (by simp) (by simp) (hv.of_le (by simp)) (.of_forall hf.isPseudoholomorphicAt)
    (hvJ' y) ((hs y).mdifferentiableAt one_ne_zero) w
  -- `Φ ∘ Φ⁻¹ ∘ s = s`, and the differential of the identity is the identity.
  have hs' : (fun y ↦ Φ y ((Φ y).symm (s y))) = s := funext fun y ↦ (Φ y).apply_symm_apply (s y)
  have hφ : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y w = w := by
    rw [show (φ : S → S) = _root_.id from Diffeomorph.coe_refl .., mfderiv_id,
      ContinuousLinearMap.id_apply]
  exact hD.symm.trans ((congrArg (fun t ↦ g.normalCauchyRiemannOperator P' hn
    (ofComplexManifold ℂ S) K hdim' hK t y w) hs').trans (congrArg _ hφ.symm))

omit [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' ∞ V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- **The incidence sign of a curve depends only on the almost complex structure near it.** If `J'`
agrees with `J` near the image of the pseudoholomorphic embedding `f`, then the incidence signs of
`f` for `J'` and for `J` through the same points agree. -/
theorem normalIncidenceSign_eq_of_eventuallyEq {J' : SmoothAlmostComplexStructure I' X}
    (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (h : ∀ᶠ y in 𝓝ˢ (range f), J'.toEndomorphism y = J.toEndomorphism y)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hf' : IsPseudoholomorphic (ofComplexManifold ℂ S) J' f) {ι : Type*} [Finite ι] (x : ι → S) :
    f.normalIncidenceSign P G J' hn hdim hJ' hf' x =
      f.normalIncidenceSign P G J hn hdim hJ hf x :=
  normalIncidenceSign_of_comp_left_eq hn hdim hdim hJ hJ' (Function.id_comp f) contMDiff_id
    (fun x ↦ by rw [mfderiv_id]; exact ContinuousLinearMap.isInvertible_id)
    (h.mono fun y hy ↦ (isPseudoholomorphicAt_id J y).congr_target hy.symm) hf hf' x

end TauCeti.SmoothEmbedding
