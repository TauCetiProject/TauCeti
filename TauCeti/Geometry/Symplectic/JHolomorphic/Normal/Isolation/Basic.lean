/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Isolation.Graph
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.WeakWhitney

/-!
# Isolation of pseudoholomorphic curves through points

Let `f : S → X` be an embedding of a compact Riemann surface in an almost complex manifold `(X, J)`
which is pseudoholomorphic, and let `x i` be finitely many points of `S` such that no nonzero
solution of the normal Cauchy–Riemann equation of `f` vanishes at all of them. We show that `f` is
isolated: a map `w : S → X` close to `f` in the weak Whitney topology, with `J`-invariant tangent
planes, whose image contains the points `f (x i)`, is a reparametrization of `f`
(`TauCeti.SmoothEmbedding.eventually_exists_diffeomorph_of_mapsTo_range_mfderiv`). The hypothesis
holds if the incidence sign of `f` at the points is nonzero
(`TauCeti.SmoothEmbedding.eventually_exists_diffeomorph_of_normalIncidenceSign_ne_zero`). It also
allows more points than a nonzero incidence sign does: if `n` is the complex rank of the normal
bundle, each point imposes `2n` real conditions, and `2n · #ι` may be larger than the index of the
normal operator. The incidence operator is then injective but not surjective.

A tubular neighbourhood of `f` is parametrized by the total space of the complex normal bundle. A
map `w` near `f` is, up to a diffeomorphism of `S`, the graph of a section `s` of that bundle whose
coordinates are `C¹`-small. The tangent planes of the graph are `J`-invariant, and `s` vanishes at
the points `x i`, so `s = 0`
(`TauCeti.SmoothEmbedding.exists_pos_forall_eq_zero_of_mapsTo_range_mfderiv`).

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

/-- A tubular neighbourhood of `f` parametrized by the complex normal bundle, whose vertical
derivative along the zero section is injective modulo the tangent planes of `f`. -/
private theorem exists_diffeomorph_complexNormalBundle :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ∃ W : Opens X, ∃ Φ : TotalSpace G (JN).Fiber ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, G), I'⟯ W,
      (∀ y, (Φ (zeroSection G (JN).Fiber y) : X) = f y) ∧
      ∀ y, Function.Injective fun v ↦ f.isImmersion.normalClass y hn
        (verticalDeriv 𝓘(ℝ, ℂ) I' f.toContMDiffMap (fun p ↦ (Φ p : X)) y v) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have hm : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  have : IsManifold 𝓘(ℝ, ℂ) ((∞ : ℕ∞ω) + 1) S := .of_le hm
  have : IsManifold I' ((∞ : ℕ∞ω) + 1) X := .of_le hm
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  have := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
  have hJN := f.contMDiff_normalComplexStructure hn J hm hdim hJ
  obtain ⟨W, -, Φ, hΦ, c, hc, hcΦ⟩ :=
    f.exists_diffeomorph_normalBundle_subset (P := P) hdim isOpen_univ (subset_univ _)
  let Ψ := (JN).totalSpaceDiffeomorph G hJN
  have hΨ₀ (y : S) : Ψ (zeroSection G (JN).Fiber y) =
      zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) y :=
    ((JN).totalSpaceDiffeomorph_apply G hJN _).trans
      (congrArg (TotalSpace.mk' P y) (map_zero ((JN).fiberEquiv y)))
  refine ⟨W, Ψ.trans Φ, fun y ↦ (congrArg (fun p ↦ (Φ p : X)) (hΨ₀ y)).trans (hΦ y),
    fun y v w hvw ↦ ?_⟩
  have key (v : (JN).Fiber y) : f.isImmersion.normalClass y hn
      (verticalDeriv 𝓘(ℝ, ℂ) I' f.toContMDiffMap (fun p ↦ ((Ψ.trans Φ) p : X)) y v) =
        c y • (JN).fiberEquiv y v := by
    have h1 := (contMDiff_subtypeVal.comp Φ.contMDiff : ContMDiff _ I' ∞ fun p ↦ (Φ p : X))
      |>.mdifferentiable (by simp) (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) y)
    have h2 := Ψ.contMDiff.mdifferentiable (by simp) (zeroSection G (JN).Fiber y)
    exact (congrArg (f.isImmersion.normalClass y hn) ((verticalDeriv_comp f.toContMDiffMap hΨ₀
      (L := ((JN).fiberEquiv y : (JN).Fiber y →ₗ[ℝ] _))
      (fun v ↦ (JN).totalSpaceDiffeomorph_apply G hJN _) h1 h2 v).trans
        (verticalDeriv_apply _ _ _ _))).trans (hcΦ y ((JN).fiberEquiv y v))
  have h : c y • (JN).fiberEquiv y v = c y • (JN).fiberEquiv y w :=
    (key v).symm.trans (hvw.trans (key w))
  exact ((JN).fiberEquiv y).injective (smul_right_injective _ (hc y).ne' h)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- **Curves rigid relative to points are isolated.** Let `f` be an embedding of a compact Riemann
surface `S` in an almost complex manifold `(X, J)` which is pseudoholomorphic, and let `x i` be
finitely many points of `S` such that no nonzero smooth solution of the normal Cauchy–Riemann
equation `D_N ν = 0` vanishes at all of them. Every smooth map `w : S → X` close enough to `f` in
the weak Whitney topology, whose tangent planes are invariant under `J` and whose image contains the
points `f (x i)`, is a reparametrization of `f`. In particular it has the same image. The tangent
planes of a map are invariant when it is pseudoholomorphic for some almost complex structure
on `S`. -/
theorem eventually_exists_diffeomorph_of_mapsTo_range_mfderiv [CompactSpace S]
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {ι : Type*} [Finite ι] {x : ι → S}
    (hreg : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      ∀ ν : Π y, (JN).Fiber y,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) ∞ (fun y ↦ TotalSpace.mk' G y (ν y)) →
        f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ ν = 0 →
        (∀ i, ν (x i) = 0) → ν = 0) :
    ∀ᶠ w : C^∞⟮𝓘(ℝ, ℂ), S; I', X⟯ in 𝓝 f.toContMDiffMap,
      (∀ y, MapsTo (J (w y)) (range (mfderiv 𝓘(ℝ, ℂ) I' w y)) (range (mfderiv 𝓘(ℝ, ℂ) I' w y))) →
      (∀ i, f (x i) ∈ range w) → ∃ φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, ∀ y, w y = f (φ y) := by
  have : T2Space S := f.isEmbedding.t2Space
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
  obtain ⟨W, Φ, hΦ, hinj⟩ := f.exists_diffeomorph_complexNormalBundle (G := G) J hn hdim hJ
  obtain ⟨A, r, hr, hrig⟩ := f.exists_pos_forall_eq_zero_of_mapsTo_range_mfderiv J hn hdim hJ hf
    hreg
    ((contMDiff_subtypeVal).comp Φ.contMDiff) hΦ hinj
  -- Near `f`, a map is a reparametrized graph of a small section `s` of the normal bundle.
  filter_upwards [A.eventually_exists_diffeomorph_eq_section (by simp) Φ
    (f := f.toContMDiffMap) hΦ hr] with w ⟨φ, s, hs, hsr, hw⟩ hinv hx
  have hgraph : (fun y ↦ (Φ ⟨y, s y⟩ : X)) = w ∘ φ.symm := funext fun y ↦ by
    rw [Function.comp_apply, hw, φ.apply_symm_apply]
  have hs0 : s = 0 := by
    refine hrig s (hs.of_le (by simp)) hsr ?_ fun i ↦ ?_
    · suffices ∀ F : S → X, F = w ∘ φ.symm → ∀ y,
          MapsTo (J (F y)) (range (mfderiv 𝓘(ℝ, ℂ) I' F y)) (range (mfderiv 𝓘(ℝ, ℂ) I' F y)) from
        this _ hgraph
      rintro _ rfl
      exact fun y ↦ (J.mapsTo_range_mfderiv_comp_iff (by simp)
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
many points `x i` is nonzero, every smooth map `w : S → X` close enough to `f` in the weak Whitney
topology, whose tangent planes are invariant under `J` and whose image contains the points
`f (x i)`, is a reparametrization of `f`. -/
theorem eventually_exists_diffeomorph_of_normalIncidenceSign_ne_zero [T2Space S] [CompactSpace S]
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {ι : Type*} [Finite ι] {x : ι → S}
    (h : f.normalIncidenceSign P G J hn hdim hJ hf x ≠ 0) :
    ∀ᶠ w : C^∞⟮𝓘(ℝ, ℂ), S; I', X⟯ in 𝓝 f.toContMDiffMap,
      (∀ y, MapsTo (J (w y)) (range (mfderiv 𝓘(ℝ, ℂ) I' w y)) (range (mfderiv 𝓘(ℝ, ℂ) I' w y))) →
      (∀ i, f (x i) ∈ range w) → ∃ φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, ∀ y, w y = f (φ y) :=
  f.eventually_exists_diffeomorph_of_mapsTo_range_mfderiv J hn hdim hJ hf fun _ hν hν0 hx ↦
    eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero f J hn hdim hJ hf
      h (hν.of_le (by simp)) hν0 hx

end TauCeti.SmoothEmbedding
