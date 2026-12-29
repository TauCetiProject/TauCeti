/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.PeriodSpecialization
public import TauCeti.Geometry.Symplectic.Manifold.PeriodPerturbation
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Perturbation
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.TaubesCount
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar

/-!
# Taubes's count for a degenerate surface map

Let `φ` be a diffeomorphism of a closed surface `M` preserving a symplectic form `σ`, possibly with
degenerate periodic points; the identity is an example. A degenerate periodic orbit gives an orbit
torus in the symplectic suspension `X_φ = (ℝ / ℤ)_s × Y_φ` whose normal operator has a kernel, so
Taubes's weighted count `Gr_J(A)` of embedded curves
(`TauCeti.SmoothAlmostComplexStructure.taubesCount`) is taken instead on the suspension `X_ψ` of a
perturbation `ψ` of `φ`: a diffeomorphism preserving `σ`, nondegenerate up to a period cutoff `C`,
with `ψ ∘ Φ₁ = φ` for a diffeotopy `Φ`. The diffeotopy induces a diffeomorphism `F : Y_φ ≃ Y_ψ` of
mapping tori over the circle (`TauCeti.SmoothMappingTorus.congrDiffeotopy`), through which the
classes of `X_ψ` are labelled by those of `H₁(Y_φ; ℤ)`.

This file computes that count. Let `J` be an almost complex structure on `X_ψ` of block form with
vertical restriction tamed by `ω_v`, not depending on `s` along the orbit tori of period at most
`C`. Then for every class `g ∈ H₁(Y_φ; ℤ)` of time period at most `C`,

`Gr_J([ℝ / ℤ] × F_* g) = coefficient at g of ζ_φ`,

where `ζ_φ` is the orbit zeta function of `φ` through its perturbations
(`TauCeti.SmoothMappingTorus.perturbedOrbitZeta`), which depends on `φ` alone. In particular the
count depends neither on the perturbation, nor on `J`, nor on the metrics used to define it, and
its sum over the classes of period `a ≤ C` is the coefficient of `tᵃ` in the Lefschetz zeta function
of `φ`, which is homological.

The counts of `TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Perturbation` hold for all
weights with prescribed values on the orbit tori. The point here is that the weights of `Gr_J`,
which are defined by the orientation by `J` and by the determinant signs of the twisted normal
operators, have these values
(`TauCeti.SmoothMappingTorus.embeddedCurveWeight_range_orbitTorus_of_block`).

The hypotheses can always be met. Hamiltonian perturbations nondegenerate up to every cutoff exist
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_mul_final_eq_isNondegenerateUpToPeriod`), and the seam
structure on `X_ψ` built from any `σ`-compatible almost complex structure on `M`
(`TauCeti.SmoothMappingTorus.seamAlmostComplexStructure`) is of block form, compatible with the
suspension form, and nowhere depends on `s`. So for every `φ` and every `C` there are `ψ`, `Φ` and
`J` for which the formula holds.

These are counts at a block almost complex structure on the suspension of the perturbation. They are
not a statement about the counts at a generic `J`, nor about curves in `X_φ` when `φ` is degenerate.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `intCast_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_perturbedOrbitZeta`: `Gr_J` in the
  class `[ℝ / ℤ] × F_* g` is the coefficient of `ζ_φ` at `g`.
* `TauCeti.SmoothMappingTorus.intCast_taubesCount_circleCrossHom_eq_coeff_perturbedOrbitZeta`: a
  map nondegenerate up to `C` needs no perturbation.
* `TauCeti.SmoothMappingTorus.taubesCount_circleCrossHom_congrDiffeotopy_eq`: two perturbations
  have the same counts.
* `TauCeti.SmoothMappingTorus.`
  `finsum_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_lefschetzZeta`: summed over the
  classes of a period, the counts are a coefficient of the Lefschetz zeta function.
* `TauCeti.SmoothMappingTorus.`
  `intCast_taubesCount_secondPoincareDualEquiv_eq_coeff_perturbedOrbitZeta`: the count in the
  Poincaré dual of a class pulled back from `Y_ψ`.
* `TauCeti.SmoothMappingTorus.`
  `intCast_taubesCount_seamAlmostComplexStructure_eq_coeff_perturbedOrbitZeta`: the count at the
  seam structure.
* `TauCeti.SmoothMappingTorus.exists_forall_intCast_taubesCount_eq_coeff_perturbedOrbitZeta`:
  every `φ` has, for every `C`, a Hamiltonian perturbation and a compatible `J` whose counts below
  `C` are the coefficients of `ζ_φ`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, §3 (perturbations of a symplectic map and their zeta functions).
-/

public section

open Bundle Function Module Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

-- `taubesCount` is defined for manifolds charted on the model vector space. These read the product
-- model and the product charts of the suspension in the normed space `ℝ × (ℝ × E)`.
attribute [local instance low] chartedSpaceOfModelProd
attribute [local instance] boundaryless_prod_of_boundaryless isManifold_prod_chartedSpaceOfModelProd

-- The cap product is developed over a commutative ring `k`, with the linear structure of
-- `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {φ ψ : M ≃ₘ⟮I, I⟯ M}

/-! ### The count of a perturbation for a block almost complex structure -/

section Block

variable {hσ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus ψ)}
  (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField ψ q.2))
  (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, J q v ∈ suspensionVerticalSubspace ψ q)
  (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, v ≠ 0 →
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
      (fiberForm ψ σ hσ)) q v (J q v))
  [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus ψ ↦
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
    (fun y : UnitAddCircle × SmoothMappingTorus ψ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  (hW : finrank ℝ (ℝ × (ℝ × E)) = 4) {C : ℕ}
  (hJx : ∀ x ∈ periodicPts ψ, minimalPeriod ψ x ≤ C → ∀ s t,
    verticalFamily J hJV ((s, t), x) = verticalFamily J hJV ((0, t), x))
  {P : Type*} [IsEmpty P] (y : P → UnitAddCircle × SmoothMappingTorus ψ)
  (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) (hψ : IsNondegenerateUpToPeriod I ψ C)

include hJs hJtame hJx hψ in
/-- **Taubes's count on the suspension of a perturbation is a coefficient of the orbit zeta
function of `φ`.** Let `φ` be a diffeomorphism of a compact surface preserving a two-form `σ`,
possibly with degenerate periodic points, and let `ψ ∘ Φ₁ = φ` for a diffeotopy `Φ`, with `ψ`
preserving `σ` and nondegenerate up to period `C`, inducing `F : Y_φ ≃ Y_ψ`. Let `J` be an almost
complex structure on `X_ψ = (ℝ / ℤ) × Y_ψ` of block form everywhere with vertical restriction tamed
by `ω_v`, so that `σ` is a symplectic form, and suppose that along the orbit tori of least period at
most `C` the vertical restriction of `J` does not depend on `s`. Then over every `ℚ`-algebra `K`,
for every class `g ∈ H₁(Y_φ; ℤ)` of time period at most `C`, torsion classes included, Taubes's
count (`TauCeti.SmoothAlmostComplexStructure.taubesCount`) without points of the class
`[ℝ / ℤ] × F_* g` is the coefficient at `g` of the orbit zeta function of `φ` through its
perturbations, which depends on `φ` alone. -/
theorem intCast_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_perturbedOrbitZeta
    (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (K : Type*) [CommRing K] [Algebra ℚ K]
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : timePeriodHom φ g ≤ C) :
    (J.taubesCount hW y (circleCrossHom ψ (ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph.toContinuousMap g)) : K) =
      (perturbedOrbitZeta K φ).coeff g := by
  have hσs := isSymplectic_of_block hJV hJtame hW
  rw [J.taubesCount_of_isEmpty hW y]
  exact intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_perturbedOrbitZeta
    hJs hJV hJtame (fun x n hx hmin hn hnC ↦ embeddedCurveWeight_range_orbitTorus_of_block hJs hJV
      hJtame hW hx hn hmin (hJx x (mk_mem_periodicPts hn hx) (hmin.trans_le hnC)) _)
    (finrank_eq_two_of_finrank_prod_prod hW) hσs.isClosed hσs.isNondegenerate Φ hΦ hψ hφσ K hg

include hJs hJtame hJx hψ in
/-- **A map nondegenerate up to `C` needs no perturbation.** Let `ψ` be a diffeomorphism of a
compact surface preserving `σ` and nondegenerate up to period `C`, and let `J` be a block almost
complex structure on `X_ψ` as in
`TauCeti.SmoothMappingTorus.`
`intCast_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_perturbedOrbitZeta`. Then for every
class `c ∈ H₁(Y_ψ; ℤ)` of time period at most `C`, Taubes's count without points of the class
`[ℝ / ℤ] × c` is the coefficient at `c` of the orbit zeta function of `ψ` itself through its
perturbations. -/
theorem intCast_taubesCount_circleCrossHom_eq_coeff_perturbedOrbitZeta
    (K : Type*) [CommRing K] [Algebra ℚ K]
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1}
    (hc : timePeriodHom ψ c ≤ C) :
    (J.taubesCount hW y (circleCrossHom ψ c) : K) = (perturbedOrbitZeta K ψ).coeff c := by
  -- The constant diffeotopy exhibits `ψ` as a perturbation of itself.
  have h := intCast_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_perturbedOrbitZeta hJs hJV
    hJtame hW hJx y (Diffeotopy.refl I ∞ M) (by simp [← Diffeomorph.one_def]) hψ hσ K hc
  have hrefl : (Diffeomorph.refl (𝓘(ℝ).prod I) (SmoothMappingTorus ψ) ∞).toHomeomorph =
      Homeomorph.refl _ := by
    ext; simp
  rwa [congrDiffeotopy_refl, hrefl, Homeomorph.toContinuousMap_refl,
    ContinuousMap.singularHomologyMap_id] at h

include hJs hJtame hJx hψ in
/-- **Taubes's count on the suspension of a perturbation does not depend on the perturbation.**
Let `φ` be a diffeomorphism of a compact surface, possibly with degenerate periodic points, and let
`ψ ∘ Φ₁ = φ` and `ψ' ∘ Φ'₁ = φ` for diffeotopies `Φ` and `Φ'`, with `ψ` and `ψ'` preserving a
two-form `σ` and nondegenerate up to period `C`, inducing `F : Y_φ ≃ Y_ψ` and `F' : Y_φ ≃ Y_ψ'`. Let
`J` and `J'` be almost complex structures on `X_ψ` and `X_ψ'` of block form everywhere with vertical
restrictions tamed by `ω_v`, not depending on `s` along the orbit tori of least period at most `C`.
Then for every class `g ∈ H₁(Y_φ; ℤ)` of time period at most `C`, torsion classes included, Taubes's
counts without points of the classes `[ℝ / ℤ] × F_* g` and `[ℝ / ℤ] × F'_* g`, for any smooth
metrics on `X_ψ` and `X_ψ'`, agree. The map `φ` need not preserve `σ`. -/
theorem taubesCount_circleCrossHom_congrDiffeotopy_eq
    {ψ' : M ≃ₘ⟮I, I⟯ M} {hσ' : SmoothForm.mpullback ψ' ψ'.contMDiff σ = σ}
    {J' : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus ψ')}
    (hJs' : ∀ q, J' q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField ψ' q.2))
    (hJV' : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ' q, J' q v ∈ suspensionVerticalSubspace ψ' q)
    (hJtame' : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ' q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm ψ' σ hσ')) q v (J' q v))
    [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus ψ' ↦
      TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
      (fun y : UnitAddCircle × SmoothMappingTorus ψ' ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
    (hJx' : ∀ x ∈ periodicPts ψ', minimalPeriod ψ' x ≤ C → ∀ s t,
      verticalFamily J' hJV' ((s, t), x) = verticalFamily J' hJV' ((0, t), x))
    {P' : Type*} [IsEmpty P'] (y' : P' → UnitAddCircle × SmoothMappingTorus ψ')
    (Φ' : Diffeotopy I ∞ M) (hΦ' : ψ' * Φ'.final = φ) (hψ' : IsNondegenerateUpToPeriod I ψ' C)
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : timePeriodHom φ g ≤ C) :
    J.taubesCount hW y (circleCrossHom ψ (ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph.toContinuousMap g)) =
      J'.taubesCount hW y' (circleCrossHom ψ' (ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ' hΦ' le_rfl).toHomeomorph.toContinuousMap g)) := by
  have hσs := isSymplectic_of_block hJV hJtame hW
  rw [J.taubesCount_of_isEmpty hW y, J'.taubesCount_of_isEmpty hW y']
  exact configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_congrDiffeotopy_eq
    hJs hJV hJtame (fun x n hx hmin hn hnC ↦ embeddedCurveWeight_range_orbitTorus_of_block hJs hJV
      hJtame hW hx hn hmin (hJx x (mk_mem_periodicPts hn hx) (hmin.trans_le hnC)) _)
    (finrank_eq_two_of_finrank_prod_prod hW) hσs.isClosed hσs.isNondegenerate Φ hΦ hψ
    hJs' hJV' hJtame' (fun x n hx hmin hn hnC ↦ embeddedCurveWeight_range_orbitTorus_of_block hJs'
      hJV' hJtame' hW hx hn hmin (hJx' x (mk_mem_periodicPts hn hx) (hmin.trans_le hnC)) _)
    Φ' hΦ' hψ' hg

include hJs hJtame hJx hψ in
/-- **Taubes's count for a degenerate map, summed over a period, is homological.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_perturbedOrbitZeta`, let `φ` be
homotopic to a continuous map `f`. Then over a field `k` of characteristic zero, for every `a ≤ C`,
the sum of Taubes's counts without points of the classes `[ℝ / ℤ] × F_* g`, over the classes
`g ∈ H₁(Y_φ; ℤ)` of time period `a`, is the coefficient of `tᵃ` in the Lefschetz zeta function
`exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` of `f`. -/
theorem finsum_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_lefschetzZeta
    (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (k : Type) [Field k] [Algebra ℚ k]
    {f : C(M, M)} (hf : (⟨φ, φ.continuous⟩ : C(M, M)).Homotopic f) {a : ℕ} (ha : a ≤ C) :
    ∑ᶠ g ∈ intTimePeriodHom φ ⁻¹' {(a : ℤ)},
        (J.taubesCount hW y (circleCrossHom ψ (ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph.toContinuousMap g)) : k) =
      PowerSeries.coeff a (f.lefschetzZeta k) := by
  have hσs := isSymplectic_of_block hJV hJtame hW
  rw [← finsum_coeff_perturbedOrbitZeta_eq_coeff_lefschetzZeta k (fun C' ↦
    let ⟨ψ', Φ', hΦ', _, _, hψ'⟩ := hσs.exists_mul_final_eq_isNondegenerateUpToPeriod
      (finrank_eq_two_of_finrank_prod_prod hW) φ hφσ C'
    ⟨ψ', Φ', hΦ', hψ'⟩) hf a]
  refine finsum_mem_congr rfl fun g hg ↦ ?_
  refine intCast_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_perturbedOrbitZeta hJs hJV
    hJtame hW hJx y Φ hΦ hψ hφσ k ?_
  rw [← intCast_intTimePeriodHom, mem_singleton_iff.1 (mem_preimage.1 hg)]
  exact_mod_cast ha

include hJs hJtame hJx hψ in
/-- **Taubes's count for a degenerate map in the Poincaré dual of a pulled-back class.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_perturbedOrbitZeta`, orient `Y_ψ` by
`dt` followed by the symplectic orientation of `σ`, and `X_ψ` by `J`. Let `a ∈ H²(Y_ψ; ℤ)`, and let
`g ∈ H₁(Y_φ; ℤ)` be the class with `F_* g = PD_Y(a)`, of time period at most `C`. Then over every
`ℚ`-algebra `K`, Taubes's count without points of the class `PD_X(pr₂^* a)` is the coefficient at
`g` of the orbit zeta function of `φ` through its perturbations. -/
theorem intCast_taubesCount_secondPoincareDualEquiv_eq_coeff_perturbedOrbitZeta
    (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσn : σ.IsNondegenerate)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (a : (TopCat.of (SmoothMappingTorus ψ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2)
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hga : ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph.toContinuousMap g =
      (TopCat.of (SmoothMappingTorus ψ)).singularCapLinearMap ℤ (p := 2) (q := 1) rfl
        (((orientation ψ (hσn.orientation (finrank_eq_two_of_finrank_prod_prod hW))
          (hσn.isOrientationPreservingAt_orientation (finrank_eq_two_of_finrank_prod_prod hW) hσn
            (finrank_eq_two_of_finrank_prod_prod hW) ψ.contMDiff hσ)).toHomologicalOrientation
              (n := 2) (by simp [finrank_eq_two_of_finrank_prod_prod hW])).intFundamentalClass
                (by simp [finrank_eq_two_of_finrank_prod_prod hW])) a)
    (hg : timePeriodHom φ g ≤ C) :
    (J.taubesCount hW y
        (((J.orientation hW).toHomologicalOrientation hW).secondPoincareDualEquiv hW rfl
          (TopCat.singularCohomologyMap (TopCat.ofHom
            (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus ψ, SmoothMappingTorus ψ)))
              2 a)) : K) =
      (perturbedOrbitZeta K φ).coeff g := by
  rw [← intCast_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_perturbedOrbitZeta hJs hJV
    hJtame hW hJx y Φ hΦ hψ hφσ K hg, hga]
  congr 2
  rw [toHomologicalOrientation_orientation_eq_prod_of_tames
    (tames_suspensionForm_of_block hJV hJs hJtame) hσn hW]
  exact secondPoincareDualEquiv_singularCohomologyMap_snd_eq_circleCrossHom _ _ a

end Block

/-! ### The seam structure, and existence -/

/-- **Taubes's count at the seam structure of a perturbation.** Let `φ` be a diffeomorphism of a
compact surface preserving `σ`, possibly with degenerate periodic points, and let `ψ ∘ Φ₁ = φ` for a
diffeotopy `Φ`, with `ψ` preserving `σ` and nondegenerate up to period `C`, inducing
`F : Y_φ ≃ Y_ψ`. Let `J₀` be an almost complex structure on the surface compatible with `σ`. Then
for the seam structure on `X_ψ` built from `J₀`, with no condition on the orbit tori, and for every
class `g ∈ H₁(Y_φ; ℤ)` of time period at most `C`, Taubes's count without points of the class
`[ℝ / ℤ] × F_* g` is the coefficient at `g` of the orbit zeta function of `φ` through its
perturbations. -/
theorem intCast_taubesCount_seamAlmostComplexStructure_eq_coeff_perturbedOrbitZeta
    (hσ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : σ.Compatible J₀)
    [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus ψ ↦
      TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
      (fun y : UnitAddCircle × SmoothMappingTorus ψ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
    (hW : finrank ℝ (ℝ × (ℝ × E)) = 4) {P : Type*} [IsEmpty P]
    (y : P → UnitAddCircle × SmoothMappingTorus ψ)
    (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) {C : ℕ} (hψ : IsNondegenerateUpToPeriod I ψ C)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (K : Type*) [CommRing K] [Algebra ℚ K]
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : timePeriodHom φ g ≤ C) :
    ((seamAlmostComplexStructure hσ hJ₀).taubesCount hW y
        (circleCrossHom ψ (ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph.toContinuousMap g)) : K) =
      (perturbedOrbitZeta K φ).coeff g :=
  intCast_taubesCount_circleCrossHom_congrDiffeotopy_eq_coeff_perturbedOrbitZeta
    (seamAlmostComplexStructure_apply_symm_one_zero hσ hJ₀)
    (fun q _ hξ ↦ seamAlmostComplexStructure_apply_mem_suspensionVerticalSubspace hσ hJ₀ q hξ)
    (fun q _ hξ hξ₀ ↦
      eval₂_mpullback_snd_fiberForm_seamAlmostComplexStructure_pos hσ hJ₀ q hξ hξ₀) hW
    (fun x _ _ s t ↦ by
      rw [verticalFamily_seamAlmostComplexStructure, seamFamily_congr_fst hσ hJ₀ s 0 t x])
    y Φ hΦ hψ hφσ K hg

/-- **Every area-preserving surface map has Taubes counts below every period cutoff.** Let `φ` be
a diffeomorphism of a compact surface preserving a symplectic form `σ`, with no condition on its
periodic points, and let `C` be a period cutoff. Then there are a diffeomorphism `ψ` preserving `σ`
and nondegenerate up to period `C`, a diffeotopy `Φ` with `ψ ∘ Φ₁ = φ` and `Φ₁` in the compactly
supported Hamiltonian group of `σ`, inducing `F : Y_φ ≃ Y_ψ`, and an almost complex structure `J` on
`X_ψ` compatible with the suspension form of `ψ`, such that for every smooth metric on `X_ψ` and
every class `g ∈ H₁(Y_φ; ℤ)` of time period at most `C`, Taubes's count without points of the class
`[ℝ / ℤ] × F_* g` is the coefficient at `g` of the orbit zeta function of `φ` through its
perturbations. -/
theorem exists_forall_intCast_taubesCount_eq_coeff_perturbedOrbitZeta (hσ : σ.IsSymplectic)
    (hW : finrank ℝ (ℝ × (ℝ × E)) = 4) (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (C : ℕ) :
    ∃ (ψ : M ≃ₘ⟮I, I⟯ M) (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ)
      (hψσ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ)
      (J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus ψ)),
      Φ.final ∈ SmoothForm.compactHamiltonianGroup σ ∧ IsNondegenerateUpToPeriod I ψ C ∧
      (suspensionForm ψ σ hψσ).Compatible J ∧
      ∀ [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus ψ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
        [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
          (fun y : UnitAddCircle × SmoothMappingTorus ψ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
        {P : Type*} [IsEmpty P] (y : P → UnitAddCircle × SmoothMappingTorus ψ)
        (K : Type*) [CommRing K] [Algebra ℚ K]
        {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1},
        timePeriodHom φ g ≤ C →
          (J.taubesCount hW y (circleCrossHom ψ (ContinuousMap.singularHomologyMap ℤ 1
            (congrDiffeotopy Φ hΦ le_rfl).toHomeomorph.toContinuousMap g)) : K) =
          (perturbedOrbitZeta K φ).coeff g := by
  obtain ⟨ψ, Φ, hΦ, hΦσ, hψσ, hψ⟩ := hσ.exists_mul_final_eq_isNondegenerateUpToPeriod
    (finrank_eq_two_of_finrank_prod_prod hW) φ hφσ C
  obtain ⟨J₀, hJ₀⟩ := hσ.isNondegenerate.exists_compatible
  exact ⟨ψ, Φ, hΦ, hψσ, seamAlmostComplexStructure hψσ hJ₀, hΦσ, hψ,
    compatible_seamAlmostComplexStructure hψσ hJ₀, fun y K _ _ _ hg ↦
      intCast_taubesCount_seamAlmostComplexStructure_eq_coeff_perturbedOrbitZeta hψσ hJ₀ hW y Φ hΦ
        hψ hφσ K hg⟩

end TauCeti.SmoothMappingTorus
