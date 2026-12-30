/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.IsotopyInvariance
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.PerturbedZeta
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.PeriodCutoff
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import TauCeti.Geometry.Symplectic.Manifold.PeriodPerturbation

/-!
# Taubes's count on the suspension of a perturbation does not depend on the perturbation

Let `φ` be a diffeomorphism of a closed surface `M`, possibly with degenerate periodic points.
Taubes's count of embedded curves on the suspension `X_φ = (ℝ / ℤ) × Y_φ` is then not available
directly: a degenerate orbit gives an orbit torus whose normal operator has a kernel. It is
computed instead on the suspension `X_ψ` of a perturbation `ψ` of `φ` in its isotopy class,
`ψ ∘ Φ₁ = φ` for a diffeotopy `Φ`, with `ψ` preserving a symplectic form `σ` and its periodic
points nondegenerate up to a period cutoff `C`; only `ψ`, not `φ`, has to preserve `σ`. Once one
perturbation preserving `σ` is given, such perturbations exist for every `C`
(`TauCeti.SmoothTwoForm.IsSymplectic.`
`exists_mul_final_eq_isNondegenerateUpToPeriod_of_mul_final_eq`).
When `φ` itself preserves `σ`, they come from a diffeotopy `Φ` whose final map `Φ₁` lies in the
compactly supported Hamiltonian group `Ham_c(M, σ)`, with `ψ = φ ∘ Φ₁⁻¹`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_mul_final_eq_isNondegenerateUpToPeriod`). This file
shows that the count below `C` does not depend on which one is chosen, class by class in
`H₁(Y_φ; ℤ)`.

**The count of one perturbation, in `H₁(Y_φ; ℤ)`.** The diffeotopy induces a diffeomorphism
`F : Y_φ ≃ Y_ψ` of mapping tori over the circle (`TauCeti.SmoothMappingTorus.congrDiffeotopy`).
Let `J` be an almost complex structure on `X_ψ` of block form everywhere with vertical restriction
tamed by `ω_v`, and let every orbit torus of period at most `C` carry the four-twist weights of the
label that its linearized return map prescribes. For a class `g ∈ H₁(Y_φ; ℤ)` of time period at
most `C`, Taubes's count `Gr_J(χ (F_* g))` is the coefficient at `g` of the orbit zeta function of
the closed orbits of `ψ` of period at most `C`, carried to `H₁(Y_φ; ℤ)` by `F⁻¹`
(`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_congrDiffeotopy_eq_coeff_orbitZeta`).
This combines the count of `X_ψ` below a cutoff, for one point on each periodic orbit of `ψ`
(`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_orbitZeta_of_existsUnique_`
`of_le`)
with the transport of orbit zeta functions along `F⁻¹`, which preserves time periods
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_symm_congrDiffeotopy_of_finite`).

**Independence of the perturbation.** For two such perturbations `ψ ∘ Φ₁ = φ` and `ψ' ∘ Φ'₁ = φ`,
with structures `J` and `J'` and weights of this kind, the counts agree in every class of time
period at most `C`:

`Gr_J(χ (F_* g)) = Gr_J'(χ (F'_* g))`

(`TauCeti.SmoothMappingTorus.`
`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_congrDiffeotopy_eq`).
Indeed the transported orbit zeta functions of `ψ` and `ψ'` agree in every period at most `C`
(`TauCeti.SmoothMappingTorus.`
`orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration`), since
the signed counts of the fixed points of their iterates in each class of `H₁(Y_φ; ℤ)` are
fixed-point indices of the iterates of `φ`. No condition is imposed on `H₁(Y_φ; ℤ)`: torsion
classes and classes of equal period are kept apart. Summed over the classes of one period, the
count is the coefficient of the Lefschetz zeta function of `φ`
(`TauCeti.SmoothMappingTorus.`
`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le`); the
statement here keeps the classes apart, as the refinement by `H₁` requires.

**The count of `φ`.** Since the count does not depend on the perturbation, it is a function of `φ`
alone on all of `H₁(Y_φ; ℤ)`: the coefficients of the orbit zeta function of `φ` through its
perturbations (`TauCeti.SmoothMappingTorus.perturbedOrbitZeta`), the limit of the transported orbit
zeta functions of perturbations nondegenerate up to growing cutoffs. For every perturbation
nondegenerate up to `C` and every class `g` of time period at most `C`, Taubes's count
`Gr_J(χ (F_* g))` is the coefficient at `g` of that series
(`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_perturbedOrbitZeta`).

As for the counts this file combines, the labels of the orbit tori are those that their return
maps prescribe. For block almost complex structures not depending on `s` along the orbit tori, the
weights of Taubes's count have these labels, and
`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.TaubesCount.Perturbation` states the results
for that count.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_isEmbeddedPseudoholomorphicImage_congrDiffeotopy_eq_coeff_orbitZeta`:
  the count on `X_ψ` in the class `χ (F_* g)` is a coefficient of the transported orbit zeta
  function.
* `TauCeti.SmoothMappingTorus.`
  `configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_congrDiffeotopy_eq`:
  two perturbations have the same count in every class of `H₁(Y_φ; ℤ)` of time period at most `C`.
* `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_perturbedOrbitZeta`: that
  count is the coefficient at `g` of the orbit zeta function of `φ` through its perturbations.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, §3 (perturbations of a symplectic map and their zeta functions).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
-/

public section

noncomputable section

open Function Module Set
open scoped Manifold ContDiff

/-! ### The count of a perturbation, read in `H₁(Y_φ; ℤ)` -/

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {φ ψ : M ≃ₘ⟮I, I⟯ M} {hσ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus ψ)}
  (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField ψ q.2))
  (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, J q v ∈ suspensionVerticalSubspace ψ q)
  (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, v ≠ 0 →
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
      (fiberForm ψ σ hσ)) q v (J q v))
  {C : ℕ} {w : Set (UnitAddCircle × SmoothMappingTorus ψ) → ℕ → ℤ}
  (hw : ∀ ⦃x : M⦄ ⦃n : ℕ⦄ (hx : IsPeriodicPt ψ n x), minimalPeriod ψ x = n → 0 < n → n ≤ C →
    w (range (orbitTorus ψ hx)) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑ψ)^[n] ⟨x, hx.eq⟩)))
        (if LinearMap.det (LinearMap.id + fixedPointDerivative I (⇑ψ)^[n] ⟨x, hx.eq⟩) < 0
          then 1 else 0))
  (hE : finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
  (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) (hψ : IsNondegenerateUpToPeriod I ψ C)

include hJs hJV hJtame hw hE hσc hσn hψ in
/-- **The count on the suspension of a perturbation, in the homology of `Y_φ`.** Let `ψ ∘ Φ₁ = φ`
for a diffeotopy `Φ` of a compact surface, with `ψ` preserving a closed nondegenerate two-form `σ`
and nondegenerate up to period `C`, and let `F : Y_φ ≃ Y_ψ` be the diffeomorphism of mapping tori
induced by `Φ`. Let `J` be an almost complex structure on `X_ψ = (ℝ / ℤ) × Y_ψ` of block form
everywhere with vertical restriction tamed by `ω_v`, and let the orbit torus of every periodic point
of least period at most `C` carry the four-twist weights of the label read off from its linearized
return map. Let `x i` be points of least periods `d i > 0`, one on each periodic orbit of `ψ`. Then
over every `ℚ`-algebra `K`, for every class `g ∈ H₁(Y_φ; ℤ)` of time period at most `C`, Taubes's
count of the configurations of embedded `J`-holomorphic curves in the class `χ (F_* g)` is the
coefficient at `g` of the orbit zeta function of the closed orbits of the `x i` with `d i ≤ C`,
carried to `H₁(Y_φ; ℤ)` by `F⁻¹`. -/
theorem
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_congrDiffeotopy_eq_coeff_orbitZeta
    {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i))
    (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : timePeriodHom φ g ≤ C) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S}
        (circleCrossHom ψ (ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph.toContinuousMap g)) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i : {i // d i ≤ C} ↦ ContinuousMap.singularHomologyMap
          ℤ 1 (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff g := by
  set e := (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph
  -- Finitely many orbits have period at most `C`.
  have : Finite {i // d i ≤ C} := (finite_setOf_le_of_finite_ptsOfPeriod
    (fun _ hm hmC ↦ hψ.finite_ptsOfPeriod ψ.continuous hm hmC) (injective_of_existsUnique_iterate
      (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep) hxd hd).to_subtype
  -- `F⁻¹` undoes `F` on homology, and `F` lies over the circle, so `F_* g` has the period of `g`.
  have hsymm : ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
        (ContinuousMap.singularHomologyMap ℤ 1 e.toContinuousMap g) = g := by
    rw [Diffeomorph.symm_toHomeomorph]
    exact e.singularHomologyMap_symm_apply_apply g
  have hinj : Injective (ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap) := by
    rw [Diffeomorph.symm_toHomeomorph]
    exact LeftInverse.injective e.symm.singularHomologyMap_symm_apply_apply
  have hc : timePeriodHom ψ (ContinuousMap.singularHomologyMap ℤ 1 e.toContinuousMap g) ≤ C :=
    (timePeriodHom_singularHomologyMap_of_forall_proj_eq _
      (proj_congrDiffeotopy hΦ le_rfl) g).trans_le hg
  -- The count is a coefficient of the orbit zeta function of `ψ`, which `F⁻¹` transports.
  rw [
intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_orbitZeta_of_existsUnique_of_le
      hJs hJV hJtame hxd hd hmin hrep (fun i hi ↦ hw (hxd i) (hmin i) (hd i) hi) hψ hE hσc hσn K hc,
    ← mapRingHom_orbitZeta_symm_congrDiffeotopy_of_finite Φ hΦ (fun i : {i // d i ≤ C} ↦ hxd i)
      (fun i ↦ hd i) K, mapRingHom_apply]
  -- Read `g` as `F⁻¹_* (F_* g)`; the exponent map of the pushforward is `F⁻¹_*` as an additive map.
  conv_rhs => rw [← hsymm]
  exact (coeff_map_of_injective (RingHom.id K : K →+ K) (ContinuousMap.singularHomologyMap ℤ 1
    (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap).toAddMonoidHom _ hinj _ _).symm

include hJs hJV hJtame hw hE hσc hσn hψ in
/-- **Taubes's count on the suspension of a perturbation does not depend on the perturbation.**
Let `φ` be a diffeomorphism of a compact surface, possibly with degenerate periodic points, and
let `ψ ∘ Φ₁ = φ` and `ψ' ∘ Φ'₁ = φ` for diffeotopies `Φ` and `Φ'`, with `ψ` and `ψ'` preserving a
closed nondegenerate two-form `σ` and nondegenerate up to period `C`, inducing diffeomorphisms
`F : Y_φ ≃ Y_ψ` and `F' : Y_φ ≃ Y_ψ'` of mapping tori. Let `J` and `J'` be almost complex structures
on `X_ψ` and `X_ψ'` of block form everywhere with vertical restrictions tamed by `ω_v`, and let the
orbit tori of the periodic points of least period at most `C` carry the four-twist weights of the
labels read off from their linearized return maps. Then for every class `g ∈ H₁(Y_φ; ℤ)` of time
period at most `C`, torsion classes included, Taubes's counts of embedded curves in the classes
`χ (F_* g)` and `χ (F'_* g)` agree. -/
theorem configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_congrDiffeotopy_eq
    {ψ' : M ≃ₘ⟮I, I⟯ M} {hσ' : SmoothForm.mpullback ψ' ψ'.contMDiff σ = σ}
    {J' : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus ψ')}
    (hJs' : ∀ q, J' q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField ψ' q.2))
    (hJV' : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ' q, J' q v ∈ suspensionVerticalSubspace ψ' q)
    (hJtame' : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ' q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm ψ' σ hσ')) q v (J' q v))
    {w' : Set (UnitAddCircle × SmoothMappingTorus ψ') → ℕ → ℤ}
    (hw' : ∀ ⦃x : M⦄ ⦃n : ℕ⦄ (hx : IsPeriodicPt ψ' n x), minimalPeriod ψ' x = n → 0 < n →
      n ≤ C → w' (range (orbitTorus ψ' hx)) =
        torusWeight
          (decide (0 < LinearMap.det
            (LinearMap.id - fixedPointDerivative I (⇑ψ')^[n] ⟨x, hx.eq⟩)))
          (if LinearMap.det (LinearMap.id + fixedPointDerivative I (⇑ψ')^[n] ⟨x, hx.eq⟩) < 0
            then 1 else 0))
    (Φ' : Diffeotopy I ∞ M) (hΦ' : ψ' * Φ'.final = φ) (hψ' : IsNondegenerateUpToPeriod I ψ' C)
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : timePeriodHom φ g ≤ C) :
    configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S}
        (circleCrossHom ψ (ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph.toContinuousMap g)) =
      configurationCount Disjoint (embeddedCurveClass J') w'
        {S | IsEmbeddedPseudoholomorphicImage J' S}
        (circleCrossHom ψ' (ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ' hΦ' le_rfl).toHomeomorph.toContinuousMap g)) := by
  -- One point on each periodic orbit of `ψ` and of `ψ'`.
  obtain ⟨x, hx, hrep⟩ := exists_forall_mem_periodicPts_existsUnique_iterate_eq ψ
  obtain ⟨x', hx', hrep'⟩ := exists_forall_mem_periodicPts_existsUnique_iterate_eq ψ'
  have hxd (o : _) := isPeriodicPt_minimalPeriod ψ (x o)
  have hxd' (o : _) := isPeriodicPt_minimalPeriod ψ' (x' o)
  have hd (o : _) := minimalPeriod_pos_of_mem_periodicPts (hx o)
  have hd' (o : _) := minimalPeriod_pos_of_mem_periodicPts (hx' o)
  -- Both counts are coefficients at `g` of orbit zeta functions which agree below the cutoff.
  refine Int.cast_injective (α := ℚ) ?_
  rw [
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_congrDiffeotopy_eq_coeff_orbitZeta
      hJs hJV hJtame hw hE hσc hσn Φ hΦ hψ hxd hd (fun _ ↦ rfl) hrep ℚ hg,
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_congrDiffeotopy_eq_coeff_orbitZeta
      hJs' hJV' hJtame' hw' hE hσc hσn Φ' hΦ' hψ' hxd' hd' (fun _ ↦ rfl) hrep' ℚ hg,
    ← sub_eq_zero, ← coeff_sub]
  refine mem_periodFiltration.1
    (orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration ℚ Φ hΦ
      hxd hd (fun _ ↦ rfl) hrep hψ Φ' hΦ' hxd' hd' (fun _ ↦ rfl) hrep' hψ') g ?_
  linarith

include hJs hJV hJtame hw hE hσc hσn hψ in
/-- **Taubes's count on the suspension of a perturbation is a coefficient of the orbit zeta
function of `φ` through its perturbations.** Let `φ` be a diffeomorphism of a compact surface,
possibly with degenerate periodic points, and let `ψ ∘ Φ₁ = φ` for a diffeotopy `Φ`, with `ψ`
preserving a closed nondegenerate two-form `σ` and nondegenerate up to period `C`,
inducing `F : Y_φ ≃ Y_ψ`. Let `J` be an almost complex structure on `X_ψ` of block form everywhere
with vertical restriction tamed by `ω_v`, and let the orbit tori of the periodic points of least
period at most `C` carry the four-twist weights of the labels read off from their linearized
return maps. Then over every `ℚ`-algebra `K`, for every class `g ∈ H₁(Y_φ; ℤ)` of time period at
most `C`, torsion classes included, Taubes's count of embedded curves in the class `χ (F_* g)` is
the coefficient at `g` of the orbit zeta function of `φ` through its perturbations, which depends on
`φ` alone. The map `φ` need not preserve `σ`. -/
theorem intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_perturbedOrbitZeta
    (K : Type*) [CommRing K] [Algebra ℚ K]
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : timePeriodHom φ g ≤ C) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S}
        (circleCrossHom ψ (ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph.toContinuousMap g)) : ℤ) : K) =
      (perturbedOrbitZeta K φ).coeff g := by
  -- One point on each periodic orbit of `ψ`.
  obtain ⟨x, hx, hrep⟩ := exists_forall_mem_periodicPts_existsUnique_iterate_eq ψ
  have hxd (o : _) := isPeriodicPt_minimalPeriod ψ (x o)
  have hd (o : _) := minimalPeriod_pos_of_mem_periodicPts (hx o)
  -- Perturbations of `φ` nondegenerate up to every cutoff exist, through `ψ`.
  have hex (C' : ℕ) : ∃ (ψ' : M ≃ₘ⟮I, I⟯ M) (Φ' : Diffeotopy I ∞ M), ψ' * Φ'.final = φ ∧
      IsNondegenerateUpToPeriod I ψ' C' := by
    have hσs : σ.IsSymplectic := ⟨hσc, hσn⟩
    obtain ⟨ψ', Φ', hΦ', -, hψ'⟩ :=
      hσs.exists_mul_final_eq_isNondegenerateUpToPeriod_of_mul_final_eq hE Φ hΦ hσ C'
    exact ⟨ψ', Φ', hΦ', hψ'⟩
  rw [
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_congrDiffeotopy_eq_coeff_orbitZeta
      hJs hJV hJtame hw hE hσc hσn Φ hΦ hψ hxd hd (fun _ ↦ rfl) hrep K hg,
    coeff_perturbedOrbitZeta K hex Φ hΦ hxd hd (fun _ ↦ rfl) hrep hψ hg]

end TauCeti.SmoothMappingTorus
