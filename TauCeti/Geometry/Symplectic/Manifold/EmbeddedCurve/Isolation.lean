/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.IncidenceSign
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Isolation.Basic

/-!
# Embedded curves with nonzero incidence sign are isolated

Let `u : Σ → X` be an embedded pseudoholomorphic curve in an almost complex four-manifold `(X, J)`,
and let `x : ι → Σ` be finitely many points at which the incidence sign of `u` is nonzero, that is,
the normal Cauchy–Riemann operator is surjective and evaluation at the points is an isomorphism on
its kernel. Then `u` is isolated among the pseudoholomorphic curves through the points `u (x i)`:

* every `J`-holomorphic map `w : (Σ, j) → X` close to `u` in the weak Whitney topology whose image
  contains the points `u (x i)` has the same image as `u`, for whatever almost complex structure `j`
  on `Σ`, which need not be close to that of `u`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.eventually_range_eq_of_isPseudoholomorphic`);
* every embedded pseudoholomorphic curve `u' : Σ' → X` through the points `u (x i)` such that
  `u' ∘ ψ` is close to `u` for some diffeomorphism `ψ : Σ → Σ'` has the same image as `u`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.eventually_range_eq_of_comp_diffeomorph`).

Each connected embedded curve counted by Taubes has nonzero incidence sign, so this is the local
isolation used to prove that the counted set is discrete. The discreteness itself also needs a
compactness theorem, to make nearby counted curves close in the weak Whitney topology, and a
treatment of disconnected and multiply covered curves; neither is part of this file.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Sections 3.1 and 3.4.
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.EmbeddedPseudoholomorphicCurve

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  {ι : Type*} [Finite ι]

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexCurveIsolation : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

/-- Maps with `J`-invariant tangent planes near a curve with nonzero incidence sign, through its
points, have the image of the curve. -/
private theorem eventually_range_eq_of_mapsTo (C : EmbeddedPseudoholomorphicCurve J)
    (hE : finrank ℝ E = 4) {x : ι → C.carrier} (h : C.incidenceSign hE x ≠ 0) :
    ∀ᶠ w : C^∞⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in 𝓝 C.toSmoothEmbedding.toContMDiffMap,
      (∀ y, MapsTo (J (w y)) (range (mfderiv 𝓘(ℝ, ℂ) I w y)) (range (mfderiv 𝓘(ℝ, ℂ) I w y))) →
      (∀ i, C.toFun (x i) ∈ range w) → range w = range C.toFun := by
  rw [incidenceSign_def] at h
  filter_upwards [C.toSmoothEmbedding.eventually_exists_diffeomorph_of_normalIncidenceSign_ne_zero J
    _ _ _ _ h] with w hw hinv hx
  obtain ⟨φ, hφ⟩ := hw hinv (by simpa only [coe_toSmoothEmbedding] using hx)
  rw [funext hφ, ← coe_toSmoothEmbedding]
  exact φ.surjective.range_comp C.toSmoothEmbedding

/-- **An embedded curve with nonzero incidence sign is isolated among pseudoholomorphic maps.** Let
`u : Σ → X` be an embedded pseudoholomorphic curve in an almost complex four-manifold whose
incidence sign at the points `x i` of `Σ` is nonzero. Every smooth map `w : Σ → X` close enough to
`u` in the weak Whitney topology which is pseudoholomorphic for _some_ almost complex structure on
`Σ`, and whose image contains the points `u (x i)`, has the same image as `u`. -/
theorem eventually_range_eq_of_isPseudoholomorphic (C : EmbeddedPseudoholomorphicCurve J)
    (hE : finrank ℝ E = 4) {x : ι → C.carrier} (h : C.incidenceSign hE x ≠ 0) :
    ∀ᶠ w : C^∞⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in 𝓝 C.toSmoothEmbedding.toContMDiffMap,
      ∀ j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) C.carrier, IsPseudoholomorphic j J w →
        (∀ i, C.toFun (x i) ∈ range w) → range w = range C.toFun := by
  filter_upwards [C.eventually_range_eq_of_mapsTo hE h] with w hw j hj
  exact hw fun y ↦ (hj.isPseudoholomorphicAt y).mapsTo_range_mfderiv

/-- **An embedded curve with nonzero incidence sign is isolated among embedded curves.** Let
`u : Σ → X` be an embedded pseudoholomorphic curve in an almost complex four-manifold whose
incidence sign at the points `x i` of `Σ` is nonzero. If `u' : Σ' → X` is an embedded
pseudoholomorphic curve through the points `u (x i)`, and `u' ∘ ψ` is close enough to `u` in the
weak Whitney topology for a diffeomorphism `ψ : Σ → Σ'`, then `u'` has the same image as `u`. -/
theorem eventually_range_eq_of_comp_diffeomorph (C : EmbeddedPseudoholomorphicCurve J)
    (hE : finrank ℝ E = 4) {x : ι → C.carrier} (h : C.incidenceSign hE x ≠ 0) :
    ∀ᶠ w : C^∞⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in 𝓝 C.toSmoothEmbedding.toContMDiffMap,
      ∀ (C' : EmbeddedPseudoholomorphicCurve J)
        (ψ : C.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.carrier), ⇑w = C'.toFun ∘ ψ →
        (∀ i, C.toFun (x i) ∈ range C'.toFun) → range C'.toFun = range C.toFun := by
  filter_upwards [C.eventually_range_eq_of_mapsTo hE h] with w hw C' ψ hψ hx
  have hr : range w = range C'.toFun := by rw [hψ]; exact ψ.surjective.range_comp _
  rw [← hr] at hx ⊢
  refine hw (fun y ↦ ?_) hx
  rw [hψ]
  exact (J.mapsTo_range_mfderiv_comp_diffeomorph_iff (by simp) ψ y).2
    (C'.isPseudoholomorphic.isPseudoholomorphicAt (ψ y)).mapsTo_range_mfderiv

end TauCeti.EmbeddedPseudoholomorphicCurve
