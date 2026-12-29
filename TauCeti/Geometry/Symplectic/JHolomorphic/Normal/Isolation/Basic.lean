/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Isolation.Graph
import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.WeakWhitney
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.TubularNeighborhood

/-!
# Isolation of pseudoholomorphic curves through points

Let `f : S → X` be an embedding of a compact Riemann surface in an almost complex manifold `(X, J)`
which is pseudoholomorphic, and let `x i` be finitely many points of `S` such that no nonzero
solution of the normal Cauchy–Riemann equation of `f` vanishes at all of them. We show that `f` is
isolated: a `C^m` map `w : S → X`, `1 ≤ m ≤ ∞`, close to `f` in the weak Whitney topology, with
`J`-invariant tangent planes, whose image contains the points `f (x i)`, is a reparametrization of
`f` (`TauCeti.SmoothEmbedding.eventually_exists_diffeomorph_of_mapsTo_range_mfderiv`). The
hypothesis holds if the incidence sign of `f` at the points is nonzero
(`TauCeti.SmoothEmbedding.eventually_exists_diffeomorph_of_normalIncidenceSign_ne_zero`). It also
allows more points than a nonzero incidence sign does: if `n` is the complex rank of the normal
bundle, each point imposes `2n` real conditions, and `2n · #ι` may be larger than the index of the
normal operator. The incidence operator is then injective but not surjective.

A tubular neighbourhood of `f` is parametrized by the total space of the complex normal bundle
(`TauCeti.SmoothEmbedding.exists_diffeomorph_complexNormalBundle_subset`). A map `w` near `f` is, up
to a diffeomorphism of `S`, the graph of a section `s` of that bundle whose coordinates are
`C¹`-small. The tangent planes of the graph are `J`-invariant, and `s` vanishes at the points `x i`,
so `s = 0` (`TauCeti.SmoothEmbedding.exists_pos_forall_eq_zero_of_mapsTo_range_mfderiv`).

The hypothesis on `w` concerns only its tangent planes. It holds if `w` is pseudoholomorphic for
some almost complex structure on `S`, and no closeness of the complex structures is needed.

## Main results

* `TauCeti.SmoothEmbedding.eventually_exists_diffeomorph_of_mapsTo_range_mfderiv`: a curve is
  isolated among the curves through points at which no nonzero normal solution vanishes.
* `TauCeti.SmoothEmbedding.eventually_exists_diffeomorph_of_normalIncidenceSign_ne_zero`: a curve
  with nonzero incidence sign is isolated among the curves through its points.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Sections 3.1 and 3.4.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module Filter TauCeti.SmoothAlmostComplexStructure TopologicalSpace
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.SmoothEmbedding

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [T2Space X] [SecondCountableTopology X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- **Curves rigid relative to points are isolated.** Let `f` be an embedding of a compact Riemann
surface `S` in an almost complex manifold `(X, J)` which is pseudoholomorphic, and let `x i` be
finitely many points of `S` such that no nonzero smooth solution of the normal Cauchy–Riemann
equation `D_N ν = 0` vanishes at all of them. Let `1 ≤ m ≤ ∞`. Every `C^m` map `w : S → X` close
enough to `f` in the weak Whitney topology on `C^m` maps, whose tangent planes are invariant under
`J` and whose image contains the points `f (x i)`, is a reparametrization of `f` by a `C^m`
diffeomorphism. In particular it has the same image. The tangent planes of a map are invariant when
it is pseudoholomorphic for some almost complex structure on `S`. -/
theorem eventually_exists_diffeomorph_of_mapsTo_range_mfderiv [CompactSpace S]
    {m : ℕ∞ω} [ENat.LEInfty m] (hm : 1 ≤ m)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {ι : Type*} [Finite ι] {x : ι → S}
    (hreg : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      ∀ ν : Π y, (JN).Fiber y,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) ∞ (fun y ↦ TotalSpace.mk' G y (ν y)) →
        f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ ν = 0 →
        (∀ i, ν (x i) = 0) → ν = 0) :
    ∀ᶠ w : C^m⟮𝓘(ℝ, ℂ), S; I', X⟯ in 𝓝 ⟨f, f.contMDiff.of_le ENat.LEInfty.out⟩,
      (∀ y, MapsTo (J (w y)) (range (mfderiv 𝓘(ℝ, ℂ) I' w y)) (range (mfderiv 𝓘(ℝ, ℂ) I' w y))) →
      (∀ i, f (x i) ∈ range w) → ∃ φ : S ≃ₘ^m⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, ∀ y, w y = f (φ y) := by
  have : T2Space S := f.isEmbedding.t2Space
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
  have hm' : m ≤ ∞ := ENat.LEInfty.out
  have : ContMDiffVectorBundle m G (JN).Fiber 𝓘(ℝ, ℂ) := .of_le hm'
  obtain ⟨W, -, Φ, hΦ, c, hc, hcΦ⟩ := f.exists_diffeomorph_complexNormalBundle_subset (F := G) J hn
    hdim hJ isOpen_univ (subset_univ _)
  obtain ⟨A, r, hr, hrig⟩ := f.exists_pos_forall_eq_zero_of_mapsTo_range_mfderiv J hn hdim hJ hf
    hreg
    ((contMDiff_subtypeVal.comp Φ.contMDiff).of_le (by simp)) hΦ fun y v w hvw ↦
      smul_right_injective _ (hc y).ne' ((hcΦ y v).symm.trans (hvw.trans (hcΦ y w)))
  -- Near `f`, a map is a reparametrized graph of a small section `s` of the normal bundle.
  filter_upwards [A.eventually_exists_diffeomorph_eq_section hm (Φ.ofLE hm')
    (f := ⟨f, f.contMDiff.of_le hm'⟩) (by simpa using hΦ) hr] with w ⟨φ, s, hs, hsr, hw⟩ hinv hx
  simp only [Diffeomorph.coe_ofLE] at hw
  have hgraph : (fun y ↦ (Φ ⟨y, s y⟩ : X)) = w ∘ φ.symm := funext fun y ↦ by
    rw [Function.comp_apply, hw, φ.apply_symm_apply]
  have hs0 : s = 0 := by
    refine hrig s (hs.of_le hm) hsr ?_ fun i ↦ ?_
    · suffices ∀ F : S → X, F = w ∘ φ.symm → ∀ y,
          MapsTo (J (F y)) (range (mfderiv 𝓘(ℝ, ℂ) I' F y)) (range (mfderiv 𝓘(ℝ, ℂ) I' F y)) from
        this _ hgraph
      rintro _ rfl
      exact fun y ↦ (J.mapsTo_range_mfderiv_comp_iff (ENat.one_le_iff_ne_zero_withTop.1 hm)
        (φ.symm.isLocalDiffeomorph y)).2 (hinv _)
    · -- The point `f (x i)` is on the graph of `s`, over `x i`.
      obtain ⟨y, hy⟩ := hx i
      have h1 := Φ.injective (Subtype.ext ((hw y).symm.trans (hy.trans (hΦ (x i)).symm)))
      have h2 : φ y = x i := congrArg TotalSpace.proj h1
      rw [h2] at h1
      exact TotalSpace.mk_injective _ h1
  refine ⟨φ, fun y ↦ ?_⟩
  rw [hw, hs0]
  exact hΦ (φ y)

/-- **A curve with nonzero incidence sign is isolated.** If the incidence sign of `f` at finitely
many points `x i` is nonzero and `1 ≤ m ≤ ∞`, every `C^m` map `w : S → X` close enough to `f` in the
weak Whitney topology on `C^m` maps, whose tangent planes are invariant under `J` and whose image
contains the points `f (x i)`, is a reparametrization of `f` by a `C^m` diffeomorphism. -/
theorem eventually_exists_diffeomorph_of_normalIncidenceSign_ne_zero [T2Space S] [CompactSpace S]
    {m : ℕ∞ω} [ENat.LEInfty m] (hm : 1 ≤ m)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {ι : Type*} [Finite ι] {x : ι → S}
    (h : f.normalIncidenceSign P G J hn hdim hJ hf x ≠ 0) :
    ∀ᶠ w : C^m⟮𝓘(ℝ, ℂ), S; I', X⟯ in 𝓝 ⟨f, f.contMDiff.of_le ENat.LEInfty.out⟩,
      (∀ y, MapsTo (J (w y)) (range (mfderiv 𝓘(ℝ, ℂ) I' w y)) (range (mfderiv 𝓘(ℝ, ℂ) I' w y))) →
      (∀ i, f (x i) ∈ range w) → ∃ φ : S ≃ₘ^m⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, ∀ y, w y = f (φ y) :=
  f.eventually_exists_diffeomorph_of_mapsTo_range_mfderiv J hn hdim hJ hm hf fun _ hν hν0 hx ↦
    eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero f J hn hdim hJ hf
      h (hν.of_le (by simp)) hν0 hx

end TauCeti.SmoothEmbedding
