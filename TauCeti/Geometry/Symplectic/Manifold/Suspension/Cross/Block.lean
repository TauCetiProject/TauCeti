/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.BlockCurve
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Class
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Basic

/-!
# Curves in the cross summand for `Ω`-tame block structures

Let `φ` be a diffeomorphism of a Hausdorff `σ`-compact smooth manifold `M`, modelled on a
finite-dimensional space, preserving a closed two-form `σ`. Let `Y_φ` be its smooth mapping torus,
with suspension vector field `T = ∂_t`, and let `X_φ = (ℝ / ℤ)_s × Y_φ` carry
`Ω = ds ∧ dt + ω_v`, where `ω_v` is the fiber form `σ_v` pulled back along the projection
`X_φ → Y_φ`, and the vertical subbundle `V = pr_Y^* ker dp`.

The classification of compact pseudoholomorphic curves whose class lies in the cross summand
`[S¹_s] × H₁(Y_φ; ℤ)`, in `TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Class`, takes
three hypotheses on the almost complex structure `J` along the curve: `J ∂_s = T`, `J` preserves
`V`, and `ω_v` tames the restriction of `J` to `V`. The almost complex structures on `X_φ` built
from a symplectic form are of a different shape: they are tamed by, or compatible with, the full
form `Ω`, send `∂_s` to `T` and preserve `V` everywhere. This holds for the block structure of an
`ω_v`-compatible complex structure on `V`
(`TauCeti.SmoothMappingTorus.exists_compatible_suspensionForm`) and for the seam structure
`TauCeti.SmoothMappingTorus.seamAlmostComplexStructure` built from a single `σ`-compatible almost
complex structure `J₀` on `M`.

On `V` the form `Ω` is `ω_v`, so an `Ω`-tame structure preserving `V` has a vertical restriction
tamed by `ω_v` (`TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_pos_of_tames`). This file
states the classification for every such structure, and for the seam structure with no hypothesis
beyond the compatibility of `J₀`. Let `u : C → X_φ` be a smooth pseudoholomorphic map from a
compact connected boundaryless surface `C`, oriented so that the frames `(e, j e)` are positive,
whose fundamental class is sent to a cross product `α × a` of a class `α` of positive degree of the
circle with a class `a` of `Y_φ`. If `u` is not constant, its image is the orbit torus
`(ℝ / ℤ) × γ` over the primitive closed orbit `γ` of the suspension flow through any of its points.
When `C` is modelled on the plane, `u` covers that torus with positive degree `m` and has `Ω`-area
`m d`, `d` the period of `γ`. If `u` is an embedding, it is the orbit torus composed with an
orientation-preserving diffeomorphism, and its `Ω`-area is `d`. Neither compactness of `M` nor a
`φ`-invariant almost complex structure on `M` is needed.

## Main results

All declarations are in the namespace `TauCeti.SmoothMappingTorus`.

* `range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_tames`,
  `range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_seamAlmostComplexStructure`: the image
  of a nonconstant pseudoholomorphic closed surface in the cross summand is an orbit torus over a
  primitive closed orbit.
* `exists_degree_pos_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_tames`,
  `exists_degree_pos_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_seamAlmostComplexStructure`:
  such a surface modelled on the plane covers that torus with positive degree `m`, and its
  `Ω`-area is `m d`.
* `exists_singularHomologyMap_eq_degree_smul_orbitTorusHomologyClass_of_tames`,
  `exists_singularHomologyMap_eq_degree_smul_orbitTorusHomologyClass_of_seamAlmostComplexStructure`:
  its integral class is `± m` times the class of that orbit torus.
* `exists_diffeomorph_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_tames`,
  `exists_diffeomorph_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_seamAlmostComplexStructure`:
  an embedded one is parametrized by the orbit torus through an orientation-preserving
  diffeomorphism.
* an embedded one has `Ω`-area the least period of its closed orbit:
  `integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_eq_of_tames` and
  `integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_eq_of_seamAlmostComplexStructure`

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures and
  holomorphic curves on which `ω_φ` vanishes).
* Eleny-Nicoleta Ionel and Thomas H. Parker, *Gromov invariants and symplectic maps*,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  `S¹ × Y_φ`).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {i k : ℕ} {α : ((singularChains ℤ).obj (TopCat.of UnitAddCircle)).homology i}
  {a : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology k}

/-! ### `Ω`-tame block structures -/

section Tame

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  (hJ : (suspensionForm φ σ hσ).Tames J)
  (hS : ∀ q : UnitAddCircle × SmoothMappingTorus φ,
    J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
  (hV : ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q),
    ξ ∈ suspensionVerticalSubspace φ q → J q ξ ∈ suspensionVerticalSubspace φ q)

section Surface

variable {E' H' C : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {o : Manifold.Orientation I' C (Fin 2)} {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
  {u : C → UnitAddCircle × SmoothMappingTorus φ} {j : SmoothAlmostComplexStructure I' C}

include hJ hS hV

/-- **A nonconstant pseudoholomorphic closed surface in the cross summand fills one orbit torus,
for an `Ω`-tame block structure.** Let `J` be an almost complex structure on `X_φ` tamed by
`Ω = ds ∧ dt + σ_v`, sending `∂_s` to `T` and preserving the vertical subbundle. Let `u` be a
smooth `J`-holomorphic map from a compact connected boundaryless surface `C`, oriented so that the
frames `(e, j e)` are positive, that is not constant, and suppose that the image `u_* μ` of an
integral fundamental class `μ` of `C` is the cross product `α × a` of a class `α` of positive
degree of the circle with a class `a` of the mapping torus. Then for every value `(s, [t, x])` of
`u`, the image of `u` is the orbit torus `(ℝ / ℤ) × γ` of the primitive closed orbit `γ` through
`[0, x]`. -/
theorem range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_tames
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    {c₀ : C} (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c₀ ≠ 0)
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) :
    range u = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x)) :=
  range_eq_range_orbitTorus_of_singularHomologyMap_eq hσc hμ hu h hi hu₂ ho hhol
    (fun c ↦ hS (u c)) (fun c ↦ hV (u c))
    (fun _ _ hv hv₀ ↦ eval₂_mpullback_snd_fiberForm_pos_of_tames hJ hv (hV _ _ hv) hv₀) hne hc

/-- **The oriented parametrization of an embedded pseudoholomorphic closed surface in the cross
summand, for an `Ω`-tame block structure.** Under the hypotheses of
`range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_tames`, let `u` moreover be an embedding:
injective, with injective differential. Let `(s, [t, x])` be a value of `u`, where `x` has least
period `d`. Then `u = τ ∘ Φ` for the orbit torus `τ` of `x` and a diffeomorphism
`Φ : C ≃ (ℝ / ℤ) × (ℝ / dℤ)` that preserves orientation at every point, for the product of the
positive orientations of the two circles. -/
theorem exists_diffeomorph_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_tames
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (hu₁ : Injective u) (h : i + k = 2)
    (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    (hinj : ∀ c, Injective (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c))
    {c : C} {t : ℝ} {x : M} {d : ℕ} [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x)
    (hc : (u c).2 = mk φ t x) (hd : minimalPeriod φ x = d) :
    ∃ Φ : C ≃ₘ⟮I', 𝓘(ℝ).prod 𝓘(ℝ)⟯ UnitAddCircle × AddCircle (d : ℝ),
      orbitTorus φ hx ∘ Φ = u ∧ ∀ c, Manifold.Orientation.IsOrientationPreservingAt o
        ((AddCircle.orientation (1 : ℝ)).prod (AddCircle.orientation (d : ℝ))) Φ c :=
  exists_diffeomorph_orbitTorus_comp_eq_of_singularHomologyMap_eq hσc hμ hu hu₁ h hi hu₂ ho hhol
    (fun c ↦ hS (u c)) (fun c ↦ hV (u c))
    (fun _ _ hv hv₀ ↦ eval₂_mpullback_snd_fiberForm_pos_of_tames hJ hv (hV _ _ hv) hv₀) hinj hx hc
    hd

/-- **The `Ω`-area of an embedded pseudoholomorphic closed surface in the cross summand, for an
`Ω`-tame block structure.** Under the hypotheses of
`range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_tames`, let `u` moreover be an embedding:
injective, with injective differential. Then for every value `(s, [t, x])` of `u`, the `Ω`-area of
`u` is the least period of `x`, the period of the primitive closed orbit `γ` whose orbit torus
`(ℝ / ℤ) × γ` is the image of `u`. -/
theorem integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_eq_of_tames
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (hu₁ : Injective u) (h : i + k = 2)
    (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    (hinj : ∀ c, Injective (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c))
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) :
    integralTopForm o (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val =
      minimalPeriod φ x :=
  integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_eq_of_injective hσc hμ hu hu₁ h hi
    hu₂ ho hhol (fun c ↦ hS (u c)) (fun c ↦ hV (u c))
    (fun _ _ hv hv₀ ↦ eval₂_mpullback_snd_fiberForm_pos_of_tames hJ hv (hV _ _ hv) hv₀) hinj hc

end Surface

section Plane

variable {H' C : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (ℝ × ℝ) H'} [I'.Boundaryless]
  [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C]
  [ConnectedSpace C] {o : Manifold.Orientation I' C (Fin 2)}
  {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
  {u : C → UnitAddCircle × SmoothMappingTorus φ} {j : SmoothAlmostComplexStructure I' C}

include hJ hS hV

/-- **A nonconstant pseudoholomorphic closed surface in the cross summand covers one orbit torus,
for an `Ω`-tame block structure.** Under the hypotheses of
`range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_tames`, with `C` modelled on the plane
`ℝ × ℝ`, let `(s, [t, x])` be a value of `u`, where `x` has least period `d`. Then `u = τ ∘ v` for
the orbit torus `τ` of `x` and a smooth map `v` of positive degree `m` from `C` to the parameter
torus `(ℝ / ℤ) × (ℝ / dℤ)`, oriented as the product of the positive orientations of its circles,
and the `Ω`-area of `u` is `m d`. -/
theorem exists_degree_pos_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_tames
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    {c₀ : C} (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c₀ ≠ 0)
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) {d : ℕ}
    [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x) (hd : minimalPeriod φ x = d) :
    ∃ v : C → UnitAddCircle × AddCircle (d : ℝ),
      ContMDiff I' (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v ∧ orbitTorus φ hx ∘ v = u ∧
      0 < degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v ∧
      integralTopForm o (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val =
        degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v * d :=
  exists_degree_pos_orbitTorus_comp_eq_of_singularHomologyMap_eq hσc hμ hu h hi hu₂ ho hhol
    (fun c ↦ hS (u c)) (fun c ↦ hV (u c))
    (fun _ _ hv hv₀ ↦ eval₂_mpullback_snd_fiberForm_pos_of_tames hJ hv (hV _ _ hv) hv₀) hne hc hx
    hd

/-- **The class of a pseudoholomorphic closed surface in the cross summand is a multiple of an
orbit-torus class, for an `Ω`-tame block structure.** Under the hypotheses of
`exists_degree_pos_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_tames`,
`u = τ ∘ v` for the orbit torus `τ` of `x` and a smooth map `v` of positive degree `m` to the
parameter torus, such that `u_* μ = ± m • [ℝ / ℤ] × [γ]` for the orbit-torus class of `x`
(`orbitTorusHomologyClass`), and the `Ω`-area of `u` is `m d`. -/
theorem exists_singularHomologyMap_eq_degree_smul_orbitTorusHomologyClass_of_tames
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    {c₀ : C} (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c₀ ≠ 0)
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) {d : ℕ}
    [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x) (hd : minimalPeriod φ x = d) :
    ∃ v : C → UnitAddCircle × AddCircle (d : ℝ),
      ContMDiff I' (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v ∧ orbitTorus φ hx ∘ v = u ∧
      0 < degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v ∧
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
          (s * degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v) •
            orbitTorusHomologyClass hx) ∧
      integralTopForm o (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val =
        degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v * d :=
  exists_singularHomologyMap_eq_degree_smul_orbitTorusHomologyClass hσc hμ hu h hi hu₂ ho hhol
    (fun c ↦ hS (u c)) (fun c ↦ hV (u c))
    (fun _ _ hv hv₀ ↦ eval₂_mpullback_snd_fiberForm_pos_of_tames hJ hv (hV _ _ hv) hv₀) hne hc hx
    hd

end Plane

end Tame

/-! ### The seam structure -/

section Seam

variable {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : σ.Compatible J₀)

section Surface

variable {E' H' C : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {o : Manifold.Orientation I' C (Fin 2)} {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
  {u : C → UnitAddCircle × SmoothMappingTorus φ} {j : SmoothAlmostComplexStructure I' C}

include hJ₀

/-- **A nonconstant pseudoholomorphic closed surface in the cross summand fills one orbit torus,
for the seam structure.** Let `J` be the seam structure on `X_φ` built from a `σ`-compatible
almost complex structure `J₀` on `M`, and let `u` be a smooth `J`-holomorphic map from a compact
connected boundaryless surface `C`, oriented so that the frames `(e, j e)` are positive, that is
not constant. Suppose that the image `u_* μ` of an integral fundamental class `μ` of `C` is the
cross product `α × a` of a class `α` of positive degree of the circle with a class `a` of the
mapping torus. Then for every value `(s, [t, x])` of `u`, the image of `u` is the orbit torus
`(ℝ / ℤ) × γ` of the primitive closed orbit `γ` through `[0, x]`. -/
theorem range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_seamAlmostComplexStructure
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j (seamAlmostComplexStructure hσ hJ₀) u c)
    {c₀ : C} (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c₀ ≠ 0)
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) :
    range u = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x)) :=
  range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_tames
    (compatible_seamAlmostComplexStructure hσ hJ₀).tames
    (seamAlmostComplexStructure_apply_symm_one_zero hσ hJ₀)
    (fun q _ ↦ seamAlmostComplexStructure_apply_mem_suspensionVerticalSubspace hσ hJ₀ q) hσc hμ hu
    h hi hu₂ ho hhol hne hc

/-- **The oriented parametrization of an embedded pseudoholomorphic closed surface in the cross
summand, for the seam structure.** Under the hypotheses of
`range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_seamAlmostComplexStructure`, let `u`
moreover be an embedding: injective, with injective differential. Let `(s, [t, x])` be a value of
`u`, where `x` has least period `d`. Then `u = τ ∘ Φ` for the orbit torus `τ` of `x` and a
diffeomorphism `Φ : C ≃ (ℝ / ℤ) × (ℝ / dℤ)` that preserves orientation at every point, for the
product of the positive orientations of the two circles. -/
theorem
    exists_diffeomorph_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_seamAlmostComplexStructure
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (hu₁ : Injective u) (h : i + k = 2)
    (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j (seamAlmostComplexStructure hσ hJ₀) u c)
    (hinj : ∀ c, Injective (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c))
    {c : C} {t : ℝ} {x : M} {d : ℕ} [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x)
    (hc : (u c).2 = mk φ t x) (hd : minimalPeriod φ x = d) :
    ∃ Φ : C ≃ₘ⟮I', 𝓘(ℝ).prod 𝓘(ℝ)⟯ UnitAddCircle × AddCircle (d : ℝ),
      orbitTorus φ hx ∘ Φ = u ∧ ∀ c, Manifold.Orientation.IsOrientationPreservingAt o
        ((AddCircle.orientation (1 : ℝ)).prod (AddCircle.orientation (d : ℝ))) Φ c :=
  exists_diffeomorph_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_tames
    (compatible_seamAlmostComplexStructure hσ hJ₀).tames
    (seamAlmostComplexStructure_apply_symm_one_zero hσ hJ₀)
    (fun q _ ↦ seamAlmostComplexStructure_apply_mem_suspensionVerticalSubspace hσ hJ₀ q) hσc hμ hu
    hu₁ h hi hu₂ ho hhol hinj hx hc hd

/-- **The `Ω`-area of an embedded pseudoholomorphic closed surface in the cross summand, for the
seam structure.** Under the hypotheses of
`range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_seamAlmostComplexStructure`, let `u`
moreover be an embedding: injective, with injective differential. Then for every value
`(s, [t, x])` of `u`, the `Ω`-area of `u` is the least period of `x`. -/
theorem
    integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_eq_of_seamAlmostComplexStructure
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (hu₁ : Injective u) (h : i + k = 2)
    (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j (seamAlmostComplexStructure hσ hJ₀) u c)
    (hinj : ∀ c, Injective (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c))
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) :
    integralTopForm o (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val =
      minimalPeriod φ x :=
  integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_eq_of_tames
    (compatible_seamAlmostComplexStructure hσ hJ₀).tames
    (seamAlmostComplexStructure_apply_symm_one_zero hσ hJ₀)
    (fun q _ ↦ seamAlmostComplexStructure_apply_mem_suspensionVerticalSubspace hσ hJ₀ q) hσc hμ hu
    hu₁ h hi hu₂ ho hhol hinj hc

end Surface

section Plane

variable {H' C : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (ℝ × ℝ) H'} [I'.Boundaryless]
  [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C]
  [ConnectedSpace C] {o : Manifold.Orientation I' C (Fin 2)}
  {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
  {u : C → UnitAddCircle × SmoothMappingTorus φ} {j : SmoothAlmostComplexStructure I' C}

include hJ₀

/-- **A nonconstant pseudoholomorphic closed surface in the cross summand covers one orbit torus,
for the seam structure.** Under the hypotheses of
`range_eq_range_orbitTorus_of_singularHomologyMap_eq_of_seamAlmostComplexStructure`, with `C`
modelled on the plane `ℝ × ℝ`, let `(s, [t, x])` be a value of `u`, where `x` has least period
`d`. Then `u = τ ∘ v` for the orbit torus `τ` of `x` and a smooth map `v` of positive degree `m`
from `C` to the parameter torus `(ℝ / ℤ) × (ℝ / dℤ)`, oriented as the product of the positive
orientations of its circles, and the `Ω`-area of `u` is `m d`. -/
theorem
    exists_degree_pos_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_seamAlmostComplexStructure
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j (seamAlmostComplexStructure hσ hJ₀) u c)
    {c₀ : C} (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c₀ ≠ 0)
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) {d : ℕ}
    [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x) (hd : minimalPeriod φ x = d) :
    ∃ v : C → UnitAddCircle × AddCircle (d : ℝ),
      ContMDiff I' (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v ∧ orbitTorus φ hx ∘ v = u ∧
      0 < degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v ∧
      integralTopForm o (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val =
        degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v * d :=
  exists_degree_pos_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_tames
    (compatible_seamAlmostComplexStructure hσ hJ₀).tames
    (seamAlmostComplexStructure_apply_symm_one_zero hσ hJ₀)
    (fun q _ ↦ seamAlmostComplexStructure_apply_mem_suspensionVerticalSubspace hσ hJ₀ q) hσc hμ hu
    h hi hu₂ ho hhol hne hc hx hd

/-- **The class of a pseudoholomorphic closed surface in the cross summand is a multiple of an
orbit-torus class, for the seam structure.** Under the hypotheses of
`exists_degree_pos_orbitTorus_comp_eq_of_singularHomologyMap_eq_of_seamAlmostComplexStructure`,
`u = τ ∘ v` for the orbit torus `τ` of `x` and a smooth map `v` of positive degree `m` to the
parameter torus, such that `u_* μ = ± m • [ℝ / ℤ] × [γ]` for the orbit-torus class of `x`
(`orbitTorusHomologyClass`), and the `Ω`-area of `u` is `m d`. -/
theorem
    exists_singularHomologyMap_eq_degree_smul_orbitTorusHomologyClass_of_seamAlmostComplexStructure
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j (seamAlmostComplexStructure hσ hJ₀) u c)
    {c₀ : C} (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c₀ ≠ 0)
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) {d : ℕ}
    [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x) (hd : minimalPeriod φ x = d) :
    ∃ v : C → UnitAddCircle × AddCircle (d : ℝ),
      ContMDiff I' (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v ∧ orbitTorus φ hx ∘ v = u ∧
      0 < degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v ∧
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
          (s * degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v) •
            orbitTorusHomologyClass hx) ∧
      integralTopForm o (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val =
        degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v * d :=
  exists_singularHomologyMap_eq_degree_smul_orbitTorusHomologyClass_of_tames
    (compatible_seamAlmostComplexStructure hσ hJ₀).tames
    (seamAlmostComplexStructure_apply_symm_one_zero hσ hJ₀)
    (fun q _ ↦ seamAlmostComplexStructure_apply_mem_suspensionVerticalSubspace hσ hJ₀ q) hσc hμ hu
    h hi hu₂ ho hhol hne hc hx hd

end Plane

end Seam

end TauCeti.SmoothMappingTorus
