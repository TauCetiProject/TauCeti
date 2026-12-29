/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.IncidenceSign
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Immersion
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Coincidence
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Isolation.Basic

/-!
# Isolation of embedded pseudoholomorphic curves through points

Let `u : Σ → X` be an embedded pseudoholomorphic curve in an almost complex four-manifold `(X, J)`,
and let `x : ι → Σ` be finitely many points such that no nonzero solution of the normal
Cauchy–Riemann equation of `u` vanishes at all of them. Then `u` is isolated among the
pseudoholomorphic curves through the points `u (x i)`:

* every `J`-holomorphic map `w : (Σ, j) → X` of class `C^m`, `1 ≤ m ≤ ∞`, close to `u` in the weak
  Whitney topology on `C^m` maps, whose image contains the points `u (x i)`, has the same image as
  `u`, for whatever almost complex structure `j` on `Σ`, which need not be close to that of `u`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.eventually_range_eq_of_isPseudoholomorphic`);
* every embedded pseudoholomorphic curve `u' : Σ' → X` through the points `u (x i)` such that
  `u' ∘ ψ` is close to `u` for some `C^m` diffeomorphism `ψ : Σ → Σ'` has the same image as `u`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.eventually_range_eq_of_comp_diffeomorph`);
* every embedded pseudoholomorphic curve `u' : Σ' → X` whose image contains that of a `C^m` map
  `w : Σ → X` through the points `u (x i)` and close to `u` has the same image as `u`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.eventually_range_eq_of_range_subset`). Here `w` is an
  immersion, so its tangent planes are those of `u'`; the surfaces `Σ` and `Σ'` are not assumed to
  be diffeomorphic.

The hypothesis holds when the incidence sign of `u` at the points is nonzero, that is, when the
normal operator is surjective and evaluation at the points is an isomorphism on its kernel. This
gives `TauCeti.EmbeddedPseudoholomorphicCurve.`
`eventually_range_eq_of_isPseudoholomorphic_of_incidenceSign_ne_zero`,
`TauCeti.EmbeddedPseudoholomorphicCurve.`
`eventually_range_eq_of_comp_diffeomorph_of_incidenceSign_ne_zero` and
`TauCeti.EmbeddedPseudoholomorphicCurve.`
`eventually_range_eq_of_range_subset_of_incidenceSign_ne_zero`.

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

variable (C : EmbeddedPseudoholomorphicCurve J) {x : ι → C.carrier} {m : ℕ∞ω}
  [ENat.LEInfty m] (hm : 1 ≤ m)

include hm

section Injective

variable {hn : (∞ : ℕ∞ω) ≠ 0} {hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ}
  {hJ : ∀ x, MapsTo (J (C.toSmoothEmbedding x)) (C.toSmoothEmbedding.isImmersion.tangentRange x hn)
    (C.toSmoothEmbedding.isImmersion.tangentRange x hn)}

/-- The complex structure on the normal bundle of `C`. -/
local notation "JN" => (C.toSmoothEmbedding.normalComplexStructure hn J hdim hJ)

/-- Maps with `J`-invariant tangent planes near a curve, through points at which no nonzero normal
solution vanishes, have the image of the curve. -/
private theorem eventually_range_eq_of_mapsTo
    (hreg : letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
      letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ ν : Π y, (JN).Fiber y,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (ν y)) →
        C.toSmoothEmbedding.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ C.carrier) J hdim
          hJ ν = 0 →
        (∀ i, ν (x i) = 0) → ν = 0) :
    ∀ᶠ w : C^m⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in
        𝓝 ⟨C.toSmoothEmbedding, C.toSmoothEmbedding.contMDiff.of_le ENat.LEInfty.out⟩,
      (∀ y, MapsTo (J (w y)) (range (mfderiv 𝓘(ℝ, ℂ) I w y)) (range (mfderiv 𝓘(ℝ, ℂ) I w y))) →
      (∀ i, C.toFun (x i) ∈ range w) → range w = range C.toFun := by
  filter_upwards [C.toSmoothEmbedding.eventually_exists_diffeomorph_of_mapsTo_range_mfderiv J hn
    hdim hJ hm C.isPseudoholomorphic_toSmoothEmbedding hreg] with w hw hinv hx
  obtain ⟨φ, hφ⟩ := hw hinv (by simpa only [coe_toSmoothEmbedding] using hx)
  rw [funext hφ, ← coe_toSmoothEmbedding]
  exact φ.surjective.range_comp C.toSmoothEmbedding

/-- **Isolation of an embedded curve among pseudoholomorphic maps.** Let `u : Σ → X` be an embedded
pseudoholomorphic curve in an almost complex four-manifold, and let `x i` be finitely many points of
`Σ` such that no nonzero smooth solution of the normal Cauchy–Riemann equation `D_N ν = 0` vanishes
at all of them. Let `1 ≤ m ≤ ∞`. Every `C^m` map `w : Σ → X` close enough to `u` in the weak Whitney
topology on `C^m` maps which is pseudoholomorphic for _some_ almost complex structure on `Σ`, and
whose image contains the points `u (x i)`, has the same image as `u`. -/
theorem eventually_range_eq_of_isPseudoholomorphic
    (hreg : letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
      letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ ν : Π y, (JN).Fiber y,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (ν y)) →
        C.toSmoothEmbedding.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ C.carrier) J hdim
          hJ ν = 0 →
        (∀ i, ν (x i) = 0) → ν = 0) :
    ∀ᶠ w : C^m⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in
        𝓝 ⟨C.toSmoothEmbedding, C.toSmoothEmbedding.contMDiff.of_le ENat.LEInfty.out⟩,
      ∀ j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) C.carrier, IsPseudoholomorphic j J w →
        (∀ i, C.toFun (x i) ∈ range w) → range w = range C.toFun := by
  filter_upwards [C.eventually_range_eq_of_mapsTo hm hreg] with w hw j hj
  exact hw fun y ↦ (hj.isPseudoholomorphicAt y).mapsTo_range_mfderiv

/-- **Isolation of an embedded curve among embedded curves.** Let `u : Σ → X` be an embedded
pseudoholomorphic curve in an almost complex four-manifold, and let `x i` be finitely many points of
`Σ` such that no nonzero smooth solution of the normal Cauchy–Riemann equation `D_N ν = 0` vanishes
at all of them. If `u' : Σ' → X` is an embedded pseudoholomorphic curve through the points
`u (x i)`, and `u' ∘ ψ` is close enough to `u` in the weak Whitney topology on `C^m` maps,
`1 ≤ m ≤ ∞`, for a `C^m` diffeomorphism `ψ : Σ → Σ'`, then `u'` has the same image as `u`. -/
theorem eventually_range_eq_of_comp_diffeomorph
    (hreg : letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
      letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ ν : Π y, (JN).Fiber y,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (ν y)) →
        C.toSmoothEmbedding.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ C.carrier) J hdim
          hJ ν = 0 →
        (∀ i, ν (x i) = 0) → ν = 0) :
    ∀ᶠ w : C^m⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in
        𝓝 ⟨C.toSmoothEmbedding, C.toSmoothEmbedding.contMDiff.of_le ENat.LEInfty.out⟩,
      ∀ (C' : EmbeddedPseudoholomorphicCurve J)
        (ψ : C.carrier ≃ₘ^m⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.carrier), ⇑w = C'.toFun ∘ ψ →
        (∀ i, C.toFun (x i) ∈ range C'.toFun) → range C'.toFun = range C.toFun := by
  filter_upwards [C.eventually_range_eq_of_mapsTo hm hreg] with w hw C' ψ hψ hx
  have hr : range w = range C'.toFun := by rw [hψ]; exact ψ.surjective.range_comp _
  rw [← hr] at hx ⊢
  refine hw (fun y ↦ ?_) hx
  rw [hψ]
  exact (J.mapsTo_range_mfderiv_comp_iff (ENat.one_le_iff_ne_zero_withTop.1 hm)
    (ψ.isLocalDiffeomorph y)).2
    (C'.isPseudoholomorphic.isPseudoholomorphicAt (ψ y)).mapsTo_range_mfderiv

/-- **Isolation of an embedded curve among curves containing nearby maps.** Let `u : Σ → X` be an
embedded pseudoholomorphic curve in an almost complex four-manifold, and let `x i` be finitely many
points of `Σ` such that no nonzero smooth solution of the normal Cauchy–Riemann equation `D_N ν = 0`
vanishes at all of them. Let `1 ≤ m ≤ ∞`. If a `C^m` map `w : Σ → X`, close enough to `u` in the
weak Whitney topology on `C^m` maps, passes through the points `u (x i)` and maps into the image of
an embedded pseudoholomorphic curve `u'`, then `u'` has the same image as `u`. No diffeomorphism
between the surfaces of `u` and `u'` is given, and `w` need not be pseudoholomorphic. -/
theorem eventually_range_eq_of_range_subset
    (hreg : letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
      letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ ν : Π y, (JN).Fiber y,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (ν y)) →
        C.toSmoothEmbedding.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ C.carrier) J hdim
          hJ ν = 0 →
        (∀ i, ν (x i) = 0) → ν = 0) :
    ∀ᶠ w : C^m⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in
        𝓝 ⟨C.toSmoothEmbedding, C.toSmoothEmbedding.contMDiff.of_le ENat.LEInfty.out⟩,
      ∀ C' : EmbeddedPseudoholomorphicCurve J, range w ⊆ range C'.toFun →
        (∀ i, C.toFun (x i) ∈ range w) → range C'.toFun = range C.toFun := by
  have himm := (isOpen_setOf_forall_injective_mfderiv (I := 𝓘(ℝ, ℂ)) (M := C.carrier) (J := I)
    (N := X) hm isCompact_univ).mem_nhds
      (x := ⟨C.toSmoothEmbedding, C.toSmoothEmbedding.contMDiff.of_le ENat.LEInfty.out⟩)
      fun y _ ↦ C.toSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
  filter_upwards [C.eventually_range_eq_of_mapsTo hm hreg, himm] with w hw hinj C' hwC' hx
  have hwC := hw (fun y ↦ C'.mapsTo_range_mfderiv_of_range_subset (w.contMDiff.of_le hm) hwC'
    (hinj y (mem_univ y))) hx
  exact (C.isEmbeddedPseudoholomorphicImage.eq_of_subset C'.isEmbeddedPseudoholomorphicImage
    (hwC ▸ hwC')).symm

end Injective

/-- **An embedded curve with nonzero incidence sign is isolated among pseudoholomorphic maps.** If
the incidence sign of `u : Σ → X` at the points `x i` is nonzero and `1 ≤ m ≤ ∞`, every `C^m` map
`w : Σ → X` close enough to `u` in the weak Whitney topology on `C^m` maps which is
pseudoholomorphic for _some_ almost complex structure on `Σ`, and whose image contains the points
`u (x i)`, has the same image as `u`. -/
theorem eventually_range_eq_of_isPseudoholomorphic_of_incidenceSign_ne_zero
    (hE : finrank ℝ E = 4) (h : C.incidenceSign hE x ≠ 0) :
    ∀ᶠ w : C^m⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in
        𝓝 ⟨C.toSmoothEmbedding, C.toSmoothEmbedding.contMDiff.of_le ENat.LEInfty.out⟩,
      ∀ j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) C.carrier, IsPseudoholomorphic j J w →
        (∀ i, C.toFun (x i) ∈ range w) → range w = range C.toFun := by
  rw [incidenceSign_def] at h
  exact C.eventually_range_eq_of_isPseudoholomorphic hm fun _ hν hν0 hx ↦
    SmoothEmbedding.eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero
      C.toSmoothEmbedding J _ _ _ _ h (hν.of_le (by simp)) hν0 hx

/-- **An embedded curve with nonzero incidence sign is isolated among embedded curves.** If the
incidence sign of `u : Σ → X` at the points `x i` is nonzero, `u' : Σ' → X` is an embedded
pseudoholomorphic curve through the points `u (x i)`, and `u' ∘ ψ` is close enough to `u` in the
weak Whitney topology on `C^m` maps, `1 ≤ m ≤ ∞`, for a `C^m` diffeomorphism `ψ : Σ → Σ'`, then `u'`
has the same image as `u`. -/
theorem eventually_range_eq_of_comp_diffeomorph_of_incidenceSign_ne_zero
    (hE : finrank ℝ E = 4) (h : C.incidenceSign hE x ≠ 0) :
    ∀ᶠ w : C^m⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in
        𝓝 ⟨C.toSmoothEmbedding, C.toSmoothEmbedding.contMDiff.of_le ENat.LEInfty.out⟩,
      ∀ (C' : EmbeddedPseudoholomorphicCurve J)
        (ψ : C.carrier ≃ₘ^m⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.carrier), ⇑w = C'.toFun ∘ ψ →
        (∀ i, C.toFun (x i) ∈ range C'.toFun) → range C'.toFun = range C.toFun := by
  rw [incidenceSign_def] at h
  exact C.eventually_range_eq_of_comp_diffeomorph hm fun _ hν hν0 hx ↦
    SmoothEmbedding.eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero
      C.toSmoothEmbedding J _ _ _ _ h (hν.of_le (by simp)) hν0 hx

/-- **An embedded curve with nonzero incidence sign is isolated among curves containing nearby
maps.** If the incidence sign of `u : Σ → X` at the points `x i` is nonzero and `1 ≤ m ≤ ∞`, and a
`C^m` map `w : Σ → X`, close enough to `u` in the weak Whitney topology on `C^m` maps, passes
through the points `u (x i)` and maps into the image of an embedded pseudoholomorphic curve `u'`,
then `u'` has the same image as `u`. -/
theorem eventually_range_eq_of_range_subset_of_incidenceSign_ne_zero
    (hE : finrank ℝ E = 4) (h : C.incidenceSign hE x ≠ 0) :
    ∀ᶠ w : C^m⟮𝓘(ℝ, ℂ), C.carrier; I, X⟯ in
        𝓝 ⟨C.toSmoothEmbedding, C.toSmoothEmbedding.contMDiff.of_le ENat.LEInfty.out⟩,
      ∀ C' : EmbeddedPseudoholomorphicCurve J, range w ⊆ range C'.toFun →
        (∀ i, C.toFun (x i) ∈ range w) → range C'.toFun = range C.toFun := by
  rw [incidenceSign_def] at h
  exact C.eventually_range_eq_of_range_subset hm fun _ hν hν0 hx ↦
    SmoothEmbedding.eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero
      C.toSmoothEmbedding J _ _ _ _ h (hν.of_le (by simp)) hν0 hx

end TauCeti.EmbeddedPseudoholomorphicCurve
