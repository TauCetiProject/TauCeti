/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Cap
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Class

/-!
# Positive pseudoholomorphic cycles in a symplectic suspension

Let `φ` be a diffeomorphism of a Hausdorff `σ`-compact smooth manifold `M`, modelled on a
finite-dimensional space, preserving a closed two-form `σ`. Let `Y_φ` be its smooth mapping torus,
with suspension vector field `T = ∂_t`, and let `X_φ = (ℝ / ℤ)_s × Y_φ` carry
`Ω = ds ∧ dt + ω_v`, where `ω_v` is the fiber form `σ_v` pulled back along the projection
`X_φ → Y_φ`. Let `J` be an almost complex structure on `X_φ`, of block form along the curves
considered (`J ∂_s = T`, `J` preserves the vertical subbundle `V`) and with vertical restriction
tamed by `ω_v`.

A *positive cycle* here is a finite family of smooth pseudoholomorphic maps `u i : C i → X_φ`
from surfaces, each oriented so that the frames `(e, j e)` are positive, with classes `μ i`, the
fundamental classes of these complex orientations, and multiplicities `m i`; its class is
`∑ m i (u i)_* (μ i) ∈ H₂(X_φ; ℤ)`. This file shows that if `ω_v` has zero period on that class,
as it does on the Poincaré dual of a class pulled back from `Y_φ`, then every component of nonzero
multiplicity is horizontal, and a nonconstant one has as its image an orbit torus `(ℝ / ℤ) × γ`
over a primitive closed orbit `γ` of the suspension flow; for surfaces modelled on the plane it
covers that torus with positive degree.

**Orientations.** For a closed connected surface `C` with an integral fundamental class `μ`, the
period of a closed two-form `β` on `u_* μ` is `± ∫_C u^* β`, with one sign for all `β`
(`TauCeti.exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm`). The sign
is detected by any closed form taming `J` along `u`
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_eq_integralTopForm`,
`TauCeti.closedFormHomologyPeriod_singularHomologyMap_ne_zero`), and `Ω` is such a form
(`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_apply_pos`): the `Ω`-area of `u` is
nonnegative, and positive unless `u` has zero differential. So a nonconstant `u` has nonzero
`Ω`-period, and on the image of the fundamental class `μ` with nonnegative `Ω`-period every
period is the integral over the oriented surface. That class is the fundamental class matching
the complex orientation under integration, in the sense of
`TauCeti.SmoothAlmostComplexStructure.IsCurveClass`: minus the fundamental class of the homological
orientation of the complex orientation.

**Horizontal components.** For a positive cycle the `ω_v`-period of each component is its
vertical area `∫_(C i) (u i)^* ω_v`, which is nonnegative because `ω_v` is nonnegative on complex
tangent planes. So if `ω_v` has zero period on the class of the cycle, every component of nonzero
multiplicity has zero vertical area, and the classification of compact pseudoholomorphic curves of
zero vertical area applies: a nonconstant component has image an orbit torus, and, for surfaces
modelled on the plane, it factors through that orbit torus by a map of positive degree `k`, with
`Ω`-area `k d` for the least period `d` of the orbit.

**Pulled-back classes.** `ω_v` has zero period on the cross summand `[S¹_s] × H₁(Y_φ; ℤ)`
(`SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero`).
For a class `ψ` of `Y_φ` and a class `y` of complementary degree, the cap product
`([ℝ / ℤ] × y) ⌢ pr₂^* ψ` is `± [ℝ / ℤ] × (y ⌢ ψ)`
(`TopCat.singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_addCircle`), so `ω_v`
has zero period on it as well. When `[ℝ / ℤ] × y` is the fundamental class of `X_φ`, as for the
fundamental class `y` of a closed oriented three-manifold `Y_φ`, this class is the Poincaré dual of
the pulled-back class `pr₂^* ψ`.

## Main results

All declarations are in the namespace `TauCeti.SmoothMappingTorus`.

* `closedFormHomologyPeriod_verticalForm_singularCapLinearMap_eq_zero`: `ω_v` has zero period on
  `([ℝ / ℤ] × y) ⌢ pr₂^* ψ`.
* `integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_closedFormHomologyPeriod_sum`: if
  `ω_v` has zero period on the class of a positive cycle, every component of nonzero multiplicity
  has zero vertical area.
* `range_eq_range_orbitTorus_of_closedFormHomologyPeriod_sum`,
  `exists_degree_pos_orbitTorus_comp_eq_of_closedFormHomologyPeriod_sum`: such a component, if not
  constant, fills an orbit torus and covers it with positive degree.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (nonnegativity of `ω_φ` on holomorphic curves
  and the curves on which it vanishes).
* Eleny-Nicoleta Ionel and Thomas H. Parker, *Gromov invariants and symplectic maps*,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  `S¹ × Y_φ`).
-/

public section

noncomputable section

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}

/-! ### The Poincaré dual of a class pulled back from the mapping torus -/

section Dual

-- The cap product is developed over a commutative ring `k`, with the linear structure of
-- `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable [SigmaCompactSpace M]

/-- **`ω_v` has zero period on the Poincaré dual of a class pulled back from `Y_φ`.** For a class
`y ∈ H_(k+1)(Y_φ; ℤ)` and a class `ψ ∈ Hᵏ(Y_φ; ℤ)`, the period of `ω_v` on the cap product
`([ℝ / ℤ] × y) ⌢ pr₂^* ψ` vanishes. For a closed oriented three-manifold `Y_φ` with fundamental
class `y = [Y_φ]` and `k = 2`, this class is the Poincaré dual of the pulled-back class `pr₂^* ψ`
with respect to the fundamental class `[ℝ / ℤ] × [Y_φ]` of `X_φ`. It is `(-1)ᵏ` times the cross
product `[ℝ / ℤ] × (y ⌢ ψ)`
(`TopCat.singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_addCircle`), and
`ω_v` has zero period on the cross summand. -/
theorem closedFormHomologyPeriod_verticalForm_singularCapLinearMap_eq_zero (hσc : σ.IsClosed)
    {k : ℕ} (y : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology (k + 1))
    (ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) k) :
    closedFormHomologyPeriod (verticalForm hσ hσc)
      ((TopCat.of (UnitAddCircle × SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := k) (q := 2)
        (by omega)
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
          (TopCat.of (SmoothMappingTorus φ)) 1 (k + 1) (k + 2) (by omega)
          (AddCircle.fundamentalClass 1) y)
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of UnitAddCircle)
          (TopCat.of (SmoothMappingTorus φ))) k ψ)) = 0 := by
  -- The cap product is `(-1)ᵏ [ℝ / ℤ] × (y ⌢ ψ)`, a multiple of a class of the cross summand.
  rw [TopCat.singularHomologyCrossBilinear_apply]
  refine (congrArg (closedFormHomologyPeriod (verticalForm hσ hσc))
    (TopCat.singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_addCircle
      (p := 1) (TopCat.of (SmoothMappingTorus φ)) (by omega : 1 + (k + 1) = k + 2)
      (by omega : 1 + 1 = 2) y ψ)).trans ?_
  exact (map_zsmul _ _ _).trans (smul_eq_zero_of_right _
    ((congrArg (closedFormHomologyPeriod (verticalForm hσ hσc))
      (TopCat.singularHomologyCrossBilinear_apply ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl _ _)).symm.trans
      (closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero hσc rfl
        one_ne_zero _ _)))

end Dual

/-! ### Positive cycles of pseudoholomorphic surfaces -/

section Cycle

variable [SigmaCompactSpace M]
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {ι : Type*} [Fintype ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)]
  [∀ i, ChartedSpace H' (C i)] [∀ i, IsManifold I' ∞ (C i)]
  {o : ∀ i, Manifold.Orientation I' (C i) (Fin 2)}
  {μ : ∀ i, ((singularChains ℤ).obj (TopCat.of (C i))).homology 2}
  {u : ∀ i, C i → UnitAddCircle × SmoothMappingTorus φ}
  {j : ∀ i, SmoothAlmostComplexStructure I' (C i)} {m : ι → ℕ}

/-- **Every component of a positive pseudoholomorphic cycle with zero `ω_v`-period is
horizontal.** Let `u i : C i → X_φ`, for `i` in a finite type, be smooth pseudoholomorphic maps from
surfaces, each oriented so that the frames `(e, j e)` are positive, into `X_φ` with an almost
complex structure of block form along their images whose vertical restriction is tamed by `ω_v`.
Let `μ i` be classes of the `C i` on whose images the `ω_v`-period is the vertical area
`∫_(C i) (u i)^* ω_v`, as for the fundamental class of a closed surface that matches its complex
orientation under integration, on whose image every period is the integral over the oriented
surface (`TauCeti.closedFormHomologyPeriod_singularHomologyMap_eq_integralTopForm`). That class is
minus the fundamental class of the homological orientation of the complex orientation
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`).
Let `m i` be multiplicities. Suppose that `ω_v` has zero period on the class
`∑ m i (u i)_* (μ i)` of the cycle, as it does on the cross summand `[S¹_s] × H₁(Y_φ; ℤ)`
(`closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero`) and on the Poincaré
dual of a class pulled back from `Y_φ`
(`closedFormHomologyPeriod_verticalForm_singularCapLinearMap_eq_zero`). Then every component of
nonzero multiplicity has zero vertical area `∫_(C i) (u i)^* ω_v`: the vertical areas are the
`ω_v`-periods of the components, which are nonnegative and add up to zero. -/
theorem integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_closedFormHomologyPeriod_sum
    (hσc : σ.IsClosed) (hu : ∀ i, ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (u i))
    (ho : ∀ i c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j i c (b 0) →
      b.orientation = (o i).orientationAt c)
    (hhol : ∀ i c, IsPseudoholomorphicAt (j i) J (u i) c)
    (hS : ∀ i c, J (u i c) ((Manifold.tangentSpaceProdEquiv (u i c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u i c)).symm ((0 : ℝ), timeVectorField φ (u i c).2))
    (hV : ∀ i c, ∀ v ∈ suspensionVerticalSubspace φ (u i c),
      J (u i c) v ∈ suspensionVerticalSubspace φ (u i c))
    (htame : ∀ i c, ∀ v ∈ suspensionVerticalSubspace φ (u i c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u i c) v (J (u i c) v))
    (hper : ∀ i, closedFormHomologyPeriod (verticalForm hσ hσc)
      (ContinuousMap.singularHomologyMap ℤ 2 ⟨u i, (hu i).continuous⟩ (μ i)) =
        integralTopForm (o i) (SmoothForm.mpullback (u i) (hu i)
          (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))).val)
    (hvert : closedFormHomologyPeriod (verticalForm hσ hσc)
      (∑ i, m i • ContinuousMap.singularHomologyMap ℤ 2 ⟨u i, (hu i).continuous⟩ (μ i)) = 0)
    {i : ι} (hi : m i ≠ 0) :
    integralTopForm (o i) (SmoothForm.mpullback (u i) (hu i)
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))).val = 0 := by
  -- The `ω_v`-period of each component is its vertical area, which is nonnegative.
  have hnn (i : ι) := integralTopForm_mpullback_mpullback_snd_fiberForm_nonneg (hu i) (ho i)
    (hhol i) (hS i) (hV i) (htame i)
  simp only [map_sum, map_nsmul, hper, nsmul_eq_mul] at hvert
  have hi' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (hnn i)).1 hvert i (Finset.mem_univ i)
  exact (mul_eq_zero.1 hi').resolve_left (Nat.cast_ne_zero.2 hi)

/-- **The components of a positive pseudoholomorphic cycle with zero `ω_v`-period fill orbit
tori.** Under the hypotheses of
`integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_closedFormHomologyPeriod_sum`, with
compact connected boundaryless surfaces `C i`, let `u i` be a component of nonzero multiplicity
that is not constant. Then for every value `(s, [t, x])` of `u i`, the image of `u i` is exactly
the image `(ℝ / ℤ) × γ` of the orbit torus of the primitive closed orbit `γ` through `[0, x]`. -/
theorem range_eq_range_orbitTorus_of_closedFormHomologyPeriod_sum [I.Boundaryless]
    [I'.Boundaryless] [∀ i, T2Space (C i)] [∀ i, CompactSpace (C i)]
    [∀ i, PreconnectedSpace (C i)]
    (hσc : σ.IsClosed) (hu : ∀ i, ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (u i))
    (ho : ∀ i c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j i c (b 0) →
      b.orientation = (o i).orientationAt c)
    (hhol : ∀ i c, IsPseudoholomorphicAt (j i) J (u i) c)
    (hS : ∀ i c, J (u i c) ((Manifold.tangentSpaceProdEquiv (u i c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u i c)).symm ((0 : ℝ), timeVectorField φ (u i c).2))
    (hV : ∀ i c, ∀ v ∈ suspensionVerticalSubspace φ (u i c),
      J (u i c) v ∈ suspensionVerticalSubspace φ (u i c))
    (htame : ∀ i c, ∀ v ∈ suspensionVerticalSubspace φ (u i c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u i c) v (J (u i c) v))
    (hper : ∀ i, closedFormHomologyPeriod (verticalForm hσ hσc)
      (ContinuousMap.singularHomologyMap ℤ 2 ⟨u i, (hu i).continuous⟩ (μ i)) =
        integralTopForm (o i) (SmoothForm.mpullback (u i) (hu i)
          (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))).val)
    (hvert : closedFormHomologyPeriod (verticalForm hσ hσc)
      (∑ i, m i • ContinuousMap.singularHomologyMap ℤ 2 ⟨u i, (hu i).continuous⟩ (μ i)) = 0)
    {i : ι} (hi : m i ≠ 0) {c₀ : C i}
    (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (u i) c₀ ≠ 0)
    {c : C i} {t : ℝ} {x : M} (hc : (u i c).2 = mk φ t x) :
    range (u i) = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x)) :=
  range_eq_range_orbitTorus_of_integralTopForm_eq_zero_of_mfderiv_ne_zero (hu i) (ho i) (hhol i)
    (hS i) (hV i) (htame i)
    (integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_closedFormHomologyPeriod_sum hσc
      hu ho hhol hS hV htame hper hvert hi) hne hc

end Cycle

section Degree

variable [SigmaCompactSpace M] [I.Boundaryless]
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (ℝ × ℝ) H'} [I'.Boundaryless]
  {ι : Type*} [Fintype ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)]
  [∀ i, ChartedSpace H' (C i)] [∀ i, IsManifold I' ∞ (C i)]
  {o : ∀ i, Manifold.Orientation I' (C i) (Fin 2)}
  {μ : ∀ i, ((singularChains ℤ).obj (TopCat.of (C i))).homology 2}
  {u : ∀ i, C i → UnitAddCircle × SmoothMappingTorus φ}
  {j : ∀ i, SmoothAlmostComplexStructure I' (C i)} {m : ι → ℕ}
  [∀ i, T2Space (C i)] [∀ i, CompactSpace (C i)] [∀ i, PreconnectedSpace (C i)]

/-- **The components of a positive pseudoholomorphic cycle with zero `ω_v`-period cover orbit
tori.** Under the hypotheses of
`integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_closedFormHomologyPeriod_sum`, with
compact connected boundaryless surfaces `C i` modelled on the plane `ℝ × ℝ`, let `u i` be a
component of nonzero multiplicity that is not constant, and let `(s, [t, x])` be a value of `u i`,
where `x` has least period `d`. Then `u i = τ ∘ v` for the orbit torus `τ` of `x` and a smooth map
`v` of positive degree `k` from `C i` to the parameter torus `(ℝ / ℤ) × (ℝ / dℤ)`, oriented as the
product of the positive orientations of its circles, and the `Ω`-area of `u i` is `k d`. -/
theorem exists_degree_pos_orbitTorus_comp_eq_of_closedFormHomologyPeriod_sum
    (hσc : σ.IsClosed) (hu : ∀ i, ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (u i))
    (ho : ∀ i c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j i c (b 0) →
      b.orientation = (o i).orientationAt c)
    (hhol : ∀ i c, IsPseudoholomorphicAt (j i) J (u i) c)
    (hS : ∀ i c, J (u i c) ((Manifold.tangentSpaceProdEquiv (u i c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u i c)).symm ((0 : ℝ), timeVectorField φ (u i c).2))
    (hV : ∀ i c, ∀ v ∈ suspensionVerticalSubspace φ (u i c),
      J (u i c) v ∈ suspensionVerticalSubspace φ (u i c))
    (htame : ∀ i c, ∀ v ∈ suspensionVerticalSubspace φ (u i c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u i c) v (J (u i c) v))
    (hper : ∀ i, closedFormHomologyPeriod (verticalForm hσ hσc)
      (ContinuousMap.singularHomologyMap ℤ 2 ⟨u i, (hu i).continuous⟩ (μ i)) =
        integralTopForm (o i) (SmoothForm.mpullback (u i) (hu i)
          (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))).val)
    (hvert : closedFormHomologyPeriod (verticalForm hσ hσc)
      (∑ i, m i • ContinuousMap.singularHomologyMap ℤ 2 ⟨u i, (hu i).continuous⟩ (μ i)) = 0)
    {i : ι} (hi : m i ≠ 0) {c₀ : C i}
    (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (u i) c₀ ≠ 0)
    {c : C i} {t : ℝ} {x : M} (hc : (u i c).2 = mk φ t x) {d : ℕ} [Fact (0 < (d : ℝ))]
    (hx : IsPeriodicPt φ d x) (hd : minimalPeriod φ x = d) :
    ∃ v : C i → UnitAddCircle × AddCircle (d : ℝ),
      ContMDiff I' (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v ∧ orbitTorus φ hx ∘ v = u i ∧
      0 < degree (o i) ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v ∧
      integralTopForm (o i) (SmoothForm.mpullback (u i) (hu i) (suspensionForm φ σ hσ)).val =
        degree (o i) ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v * d :=
  exists_degree_pos_orbitTorus_comp_eq_of_integralTopForm_eq_zero (hu i) (ho i) (hhol i) (hS i)
    (hV i) (htame i)
    (integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_closedFormHomologyPeriod_sum hσc
      hu ho hhol hS hV htame hper hvert hi) hne hc hx hd

end Degree

end TauCeti.SmoothMappingTorus
