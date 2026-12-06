/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Class
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area

/-!
# Configurations of embedded curves of zero vertical period in a symplectic suspension

Let `φ` be a diffeomorphism of a Hausdorff `σ`-compact boundaryless smooth manifold `M`, modelled
on a finite-dimensional space, preserving a closed two-form `σ`. Let `Y_φ` be its smooth mapping
torus, with suspension vector field `T = ∂_t`, and let `X_φ = (ℝ / ℤ)_s × Y_φ`, with `ω_v` the fiber
form `σ_v` pulled back along the projection `X_φ → Y_φ`. Let `J` be an almost complex structure on
`X_φ` of block form everywhere: `J ∂_s = T`, `J` preserves the vertical subbundle `V`, and `ω_v`
tames the restriction of `J` to `V`.

Taubes's count of embedded pseudoholomorphic curves in a class `A ∈ H₂(X_φ; ℤ)` runs over the
configurations `TauCeti.embeddedCurveConfigurations J A`: finite families of pairwise disjoint
embedded `J`-holomorphic images `S` with positive multiplicities `l S` and `∑ l S • [S] = A`. This
file shows that if `ω_v` has zero period on `A`, then every component of every such configuration
is an orbit torus `(ℝ / ℤ) × γ` over a primitive closed orbit `γ` of the suspension flow
(`TauCeti.SmoothMappingTorus.eq_range_orbitTorus_of_mem_embeddedCurveConfigurations`). So the
configurations in class `A` are exactly the configurations of the orbit-torus images
(`TauCeti.SmoothMappingTorus.compatibleConfigurations_orbitTorus_eq_embeddedCurveConfigurations`),
and the weighted count in class `A` may be computed over the orbit tori alone
(`TauCeti.SmoothMappingTorus.configurationCount_orbitTorus_eq`), whatever the weights. The
hypothesis holds on the Poincaré dual of a class pulled back from `Y_φ`
(`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularCapLinearMap_eq_zero`).

**Proof.** The periods of a closed two-form on the classes of embedded curves are the integrals
over their complex-oriented parametrizing surfaces, up to one sign `ε = ±1` that depends neither
on the curve nor on the form
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`exists_forall_closedFormHomologyPeriod_homologyClass_eq_mul_integralTopForm`). The vertical area
`∫_Σ u^* ω_v` of a pseudoholomorphic map is nonnegative, since `ω_v` is nonnegative on complex
tangent planes
(`TauCeti.SmoothMappingTorus.integralTopForm_mpullback_mpullback_snd_fiberForm_nonneg`).
So `ε ⟨[ω_v], A⟩ = ∑ l S ∫_(Σ_S) u_S^* ω_v` is a sum of nonnegative terms, and if it vanishes,
every component has zero vertical area. An embedded curve is a smooth immersion, and a compact
immersed pseudoholomorphic curve of zero vertical area has image an orbit torus
(`TauCeti.SmoothMappingTorus.range_eq_range_orbitTorus_of_integralTopForm_eq_zero`).

## Main results

All declarations are in the namespace `TauCeti.SmoothMappingTorus`.

* `eq_range_orbitTorus_of_mem_embeddedCurveConfigurations`: if `ω_v` has zero period on `A`, each
  component of a configuration in class `A` is the orbit torus through any of its points.
* `compatibleConfigurations_orbitTorus_eq_embeddedCurveConfigurations`: the configurations in such
  a class are the configurations of the orbit-torus images.
* `configurationCount_orbitTorus_eq`: the weighted count in such a class is the count over the
  orbit-torus images.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §1 (configurations of embedded curves).
* Eleny-Nicoleta Ionel and Thomas H. Parker, *Gromov invariants and symplectic maps*,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  `S¹ × Y_φ`).
* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (nonnegativity of `ω_φ` on holomorphic curves
  and the curves on which it vanishes).
-/

public section

noncomputable section

open Set Function Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}

omit [SigmaCompactSpace M] in
/-- The vertical area `∫_Σ u^* ω_v` of an embedded pseudoholomorphic curve `u : Σ → X_φ`, over `Σ`
with its complex orientation, is nonnegative when `J` has block form with vertical restriction
tamed by `ω_v`. -/
private theorem integralTopForm_verticalForm_nonneg (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (C : EmbeddedPseudoholomorphicCurve J) :
    0 ≤ integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (mpullback 𝓘(ℝ, ℂ) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) C.toFun
        (verticalForm hσ hσc).val.val) := by
  rw [coe_verticalForm, ← SmoothForm.coe_mpullback C.toFun C.contMDiff]
  exact integralTopForm_mpullback_mpullback_snd_fiberForm_nonneg C.contMDiff
    (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)
    (isPseudoholomorphic_iff.1 C.isPseudoholomorphic) (fun c ↦ hJs _) (fun c ↦ hJV _)
    (fun c ↦ hJtame _)

open EmbeddedPseudoholomorphicCurve in
/-- **Components of a configuration of zero vertical period are orbit tori.** Let `J` be an almost
complex structure on `X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere (`J ∂_s = T`, `J` preserves
the vertical subbundle `V`) with vertical restriction tamed by `ω_v`, and let `A ∈ H₂(X_φ; ℤ)` be a
class on which `ω_v` has zero period, such as the Poincaré dual of a class pulled back from `Y_φ`
(`closedFormHomologyPeriod_verticalForm_singularCapLinearMap_eq_zero`). Then every component `S`
of a configuration of embedded `J`-holomorphic curves in class `A` is the image `(ℝ / ℤ) × γ` of the
orbit torus of the primitive closed orbit `γ` through `[0, x]`, for every point `(s, [t, x])` of
`S`. -/
theorem eq_range_orbitTorus_of_mem_embeddedCurveConfigurations (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0)
    {l : Set (UnitAddCircle × SmoothMappingTorus φ) →₀ ℕ}
    (hl : l ∈ embeddedCurveConfigurations J A) {S : Set (UnitAddCircle × SmoothMappingTorus φ)}
    (hS : S ∈ l.support) {q : UnitAddCircle × SmoothMappingTorus φ} (hq : q ∈ S) {t : ℝ} {x : M}
    (hqx : q.2 = mk φ t x) :
    S = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x)) := by
  obtain ⟨himg, -, hsum⟩ := mem_embeddedCurveConfigurations.1 hl
  obtain ⟨ε, hε, hper⟩ :=
    exists_forall_closedFormHomologyPeriod_homologyClass_eq_mul_integralTopForm (J := J)
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- `ε` times the vertical period is additive, and on the class of a component it is the vertical
  -- area, which is nonnegative.
  let f : secondHomology (UnitAddCircle × SmoothMappingTorus φ) →+ ℝ :=
    (ε : ℝ) • (closedFormHomologyPeriod (verticalForm hσ hσc)).comp
      (LinearMap.toAddMonoidHom
        (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom)
  -- The codomain of `uliftIntHomologyIso` is `((singularChains ℤ).obj X).homology 2` only up to
  -- unfolding, so `AddMonoidHom.comp_apply` does not fire; the value of `f` is unfolded here, once.
  have hf (B : secondHomology (UnitAddCircle × SmoothMappingTorus φ)) : f B = ε *
      closedFormHomologyPeriod (verticalForm hσ hσc)
        ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom B) :=
    rfl
  have hfC (C : EmbeddedPseudoholomorphicCurve J) : f (embeddedCurveClass J (range C.toFun)) =
      integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (mpullback 𝓘(ℝ, ℂ) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) C.toFun (verticalForm hσ hσc).val.val) := by
    rw [hf, embeddedCurveClass_range, hper, ← mul_assoc, hεε, one_mul]
  have hnn : ∀ T ∈ l.support, 0 ≤ (l T : ℝ) * f (embeddedCurveClass J T) := fun T hT ↦ by
    obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 (himg T hT)
    exact mul_nonneg (Nat.cast_nonneg _)
      ((hfC C).symm ▸ integralTopForm_verticalForm_nonneg hσc hJs hJV hJtame C)
  -- These areas, weighted by the multiplicities, add up to `ε` times the vertical period of `A`.
  have h0 : ∑ T ∈ l.support, (l T : ℝ) * f (embeddedCurveClass J T) = 0 := by
    have hA' : f A = 0 := by rw [hf, hA, mul_zero]
    rw [← hsum, map_sum] at hA'
    simpa only [map_nsmul, nsmul_eq_mul] using hA'
  have hfS : f (embeddedCurveClass J S) = 0 :=
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 S hS)).resolve_left
      (Nat.cast_ne_zero.2 (Finsupp.mem_support_iff.1 hS))
  -- An embedded curve is an immersion, so a component of zero vertical area fills an orbit torus.
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 (himg S hS)
  obtain ⟨c, rfl⟩ := hq
  rw [hfC, coe_verticalForm, ← SmoothForm.coe_mpullback C.toFun C.contMDiff] at hfS
  exact range_eq_range_orbitTorus_of_integralTopForm_eq_zero C.contMDiff
    (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)
    (isPseudoholomorphic_iff.1 C.isPseudoholomorphic) (fun c ↦ hJs _) (fun c ↦ hJV _)
    (fun c ↦ hJtame _) hfS (fun c ↦ C.isImmersion.mfderiv_injective one_ne_zero c) hqx

/-- **The configurations of zero vertical period are configurations of orbit tori.** Let `J` be an
almost complex structure on `X_φ` of block form everywhere with vertical restriction tamed by `ω_v`,
and let `ω_v` have zero period on `A ∈ H₂(X_φ; ℤ)`. Then the configurations of embedded
`J`-holomorphic curves in class `A` are exactly the configurations in class `A` whose components
are images of orbit tori `(ℝ / ℤ) × γ` of primitive closed orbits `γ`. -/
theorem compatibleConfigurations_orbitTorus_eq_embeddedCurveConfigurations (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0) :
    compatibleConfigurations Disjoint (embeddedCurveClass J)
      {S ∈ {S | IsEmbeddedPseudoholomorphicImage J S} |
        ∃ x : M, S = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x))} A =
      embeddedCurveConfigurations J A := by
  rw [embeddedCurveConfigurations_def]
  refine compatibleConfigurations_eq_of_forall_support_subset (fun _ hS ↦ hS.1) fun l hl S hS ↦ ?_
  rw [← embeddedCurveConfigurations_def] at hl
  have hSimg := (mem_embeddedCurveConfigurations.1 hl).1 S hS
  -- Every point of `S` has the form `(s, [t, x])`.
  obtain ⟨⟨s, y⟩, hq⟩ := hSimg.nonempty
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  exact ⟨hSimg, x,
    eq_range_orbitTorus_of_mem_embeddedCurveConfigurations hσc hJs hJV hJtame hA hl hS hq rfl⟩

/-- **The count in a class of zero vertical period runs over orbit tori.** Let `J` be an almost
complex structure on `X_φ` of block form everywhere with vertical restriction tamed by `ω_v`, and
let `ω_v` have zero period on `A ∈ H₂(X_φ; ℤ)`. Then for all weights `w`, the weighted count of the
configurations of embedded `J`-holomorphic curves in class `A` equals the weighted count of the
configurations of the orbit-torus images `(ℝ / ℤ) × γ` in class `A`. -/
theorem configurationCount_orbitTorus_eq {R : Type*} [CommSemiring R]
    {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R} (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0) :
    configurationCount Disjoint (embeddedCurveClass J) w
      {S ∈ {S | IsEmbeddedPseudoholomorphicImage J S} |
        ∃ x : M, S = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x))} A =
      configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} A := by
  rw [configurationCount_def, configurationCount_def,
    compatibleConfigurations_orbitTorus_eq_embeddedCurveConfigurations hσc hJs hJV hJtame hA,
    embeddedCurveConfigurations_def]

end TauCeti.SmoothMappingTorus
