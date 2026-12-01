/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# The limit of PSS planes in a closed manifold has an asymptotic orbit at its end

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K` be the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a PSS plane `p` with end
sign `ε`, given by a period-one `C³` Hamiltonian `H` with `|H| ≤ B`. A sequence of smooth PSS
planes `uₖ : ℂ → M`, solutions of `(du - X_K)^{0,1} = 0` whose capped end actions `aₖ` satisfy
`ε aₖ ≤ A`, has a subsequence which converges in `C¹` off a finite set `Z` of bubbling points to a
solution `v` of the same equation, of finite energy off `Z` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity`).

This file proves that the limit `v` breaks off a one-periodic orbit at its end: there are a
one-periodic orbit `x` of the Hamiltonian vector field of `H` and radii `R_n → ∞` such that the
loops `t ↦ v(φ(ε R_n + i t))` along the circles `‖w‖ = exp (2π R_n)`, where `φ` is the end lift
of `p`, converge to `x`, pointwise in `M` and uniformly after applying an injective `C¹` immersion
`e : M → F` into a finite-dimensional normed space, such as the Whitney embedding.

* **Solutions off a bounded set.** The orbit exists for every map `v` that is `C¹` and solves the
  Floer equation off a bounded set `Z` of the plane, with finite energy off `Z`
  (`exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_isBounded`). This is
  the end-orbit theorem for a finite-energy PSS plane in a closed manifold
  (`exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation`), applied to `v` beyond a
  radius that exceeds `Z`. Its uniform tameness hypothesis comes from the structures being
  cylindrical on the end beyond the height `T₀`: `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where
  `φ` is the end lift of the positive plane. Beyond the circle `‖w‖ = exp (2π T₀)` they are the
  structures of that circle, which lies in the closed disc of radius `exp (2π T₀)`, and uniform
  tameness on that compact disc
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le`) gives one
  constant `c > 0` with `c ‖d e w‖² ≤ ω(w, J(z, x) w)` on the whole end.
* **The limit of PSS planes.** The limit of the energy theorem is such a map, off its finite set
  of bubbling points
  (`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation`). The
  statement keeps the whole conclusion of the energy theorem along the same subsequence, so
  the orbit belongs to the limit configuration whose bubbling points and masses it describes.

All names are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. The Floer cylinders that
break off between the solutions and the limit along the end, the convergence of the loops of `v`
along the whole end, and the bubbles at the points of `Z` are not treated here.

## Main results

* `exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_isBounded`: a
  finite-energy PSS plane off a bounded set, for structures cylindrical on the end, breaks off a
  one-periodic orbit at its end.
* `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation`: along
  a subsequence, PSS planes in a closed manifold converge in `C¹` off finitely many bubbling points
  to a PSS plane of finite energy, whose loops along a sequence of circles going to the end
  converge to a one-periodic orbit.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  asymptotics of the perturbed planes of the PSS maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart)
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- Structures that are tamed by `ω`, continuous read in the charts of the compact manifold `M`,
and cylindrical on the end beyond the height `T₀` are uniformly tame on the end: there is `c > 0`
with `c ‖d e w‖² ≤ ω(w, J(z, x) w)` at every point `z` beyond the circle `‖z‖ = exp (2π T₀)`. -/
private theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_end (hω : ω.IsNondegenerate)
    (hJ : ∀ α, ContinuousOn (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ z : ℝ × ℝ, Real.exp (2 * π * T₀) < ‖equivRealProdCLM.symm z‖ →
      ∀ x (w : TangentSpace I x),
        c * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w) := by
  -- One constant serves the closed disc of radius `exp (2π T₀)`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le
    (isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * π * T₀))) isCompact_univ
    (fun α _ ↦ (hJ α).mono (prod_mono (subset_univ _) subset_rfl))
    (fun z _ x _ ↦ hJt z x) he
  refine ⟨c, hc, fun z hz x w ↦ ?_⟩
  -- Beyond `T₀` the structures are those of the circle `t ↦ φ(T₀, t)`, which bounds that disc.
  obtain ⟨ζ, hζ, -, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
  rw [endSign_positive, one_mul] at hζ
  rw [hJe ζ.1 ζ.2 x hζ.le, ← hJe T₀ ζ.2 x le_rfl]
  refine hJc _ ?_ x (mem_univ x) w
  simp only [mem_ofPred_eq, positive.norm_symm_realChart_cylindricalEndLift, endSign_positive,
    one_mul, le_refl]

omit [I.Boundaryless] in
/-- **The asymptotic orbit at the end of a finite-energy PSS plane off a bounded set.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, and let `K` be the perturbation of a PSS plane `p`
given by a period-one `C¹` Hamiltonian `H`. Let `J(z, x)` be structures on the tangent spaces of
`M`, tamed by `ω` and continuous read in the chart at every point of `M`, which far out on the end
are structures `J_∞(t, x)` in the end coordinates: `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where
`φ` is the end lift of the positive plane in real coordinates. Let `e : M → F` be an injective `C¹`
map with injective differential into a finite-dimensional normed space. Let `v` be `C¹` off a
bounded set `Z` of the plane, solving `(dv - X_K)^{0,1} = 0` there for `J(z, v)`, with finite energy
off `Z`. Then there are a one-periodic orbit `x` of the Hamiltonian vector field of `H` and radii
`R_n → ∞` such that the loops `t ↦ v(φ_p(ε R_n + i t))`, where `φ_p` is the end lift
`p.cylindricalEndLift` and `ε = p.endSign`, converge to `x`, pointwise in `M` and uniformly after
applying `e`. This applies to the limits of PSS planes, which are such solutions off their finite
sets of bubbling points. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_isBounded
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hJ : ∀ α, ContinuousOn (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) {Z : Set (ℝ × ℝ)} (hZ : Bornology.IsBounded Z)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Zᶜ)
    (hvfl : ∀ y ∈ Zᶜ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap)
    (hE : ∫⁻ z in Zᶜ, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (equivRealProdCLM
          (p.cylindricalEndLift (↑(p.endSign * R n) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (equivRealProdCLM
          (p.cylindricalEndLift (↑(p.endSign * R n) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  obtain ⟨c, hc, hJc⟩ := exists_pos_forall_mul_norm_mvfderiv_sq_le_end hω hJ hJt hJe he
  -- Beyond a radius `r` exceeding `Z` and the circle `‖w‖ = exp (2π T₀)`, the map `v` is a
  -- finite-energy Floer solution for uniformly tame structures.
  obtain ⟨r₀, hr₀⟩ := isBounded_iff_forall_norm_le.1
    ((ContinuousLinearMap.lipschitzWith (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)).isBounded_image hZ)
  set r := max r₀ (Real.exp (2 * π * T₀))
  have hsub : {z : ℝ × ℝ | r < ‖equivRealProdCLM.symm z‖} ⊆ Zᶜ := fun z hz hzZ ↦
    (hr₀ _ (mem_image_of_mem _ hzZ)).not_gt ((le_max_left _ _).trans_lt hz)
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation p hH hHs he he_inj
    hde (hv.mono hsub) (fun z ↦ J z (v z)) hc
    (fun z hz ↦ hJc z ((le_max_right _ _).trans_lt hz) (v z)) (fun z hz ↦ hvfl z (hsub hz))
    (ne_top_of_le_ne_top hE (lintegral_mono_set hsub))

/-- **The limit of PSS planes in a closed manifold has an asymptotic orbit at its end.** Let `ω`
be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold, let `K`
be the perturbation of a PSS plane `p` with end sign `ε` given by a period-one `C³` Hamiltonian `H`
with `|H| ≤ B`, and let `J(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` and `C²`
read in the chart at every point of `M`, which far out on the end are structures `J_∞(t, x)` in the
end coordinates: `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `φ` is the end lift of the
positive plane in real coordinates. Let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space, such as the Whitney embedding. There is a
threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of
`(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, whose end loops along the circles
`‖w‖ = exp (2πR)`, each capped by the disc `uₖ ∘ endDisc R` of the plane that it bounds, have capped
actions converging to `aₖ` as `R → ∞`, with `ε aₖ ≤ A`. Then there are a subsequence `φ`, a finite
set `Z` of the plane, a map `v` and masses `m` with the properties of
`…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after applying
  `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` off `Z` for `J(z, v)`;
* the energy density of `v` is integrable off `Z`, every point `z ∈ Z` carries a mass `m z ≥ δ`,
  the limit of the energies over small discs about `z` minus the energy of `v` over the punctured
  disc, and the energy of `v` off `Z` and the masses together are at most `A + B`;

and moreover there are a one-periodic orbit `x` of the Hamiltonian vector field of `H` and radii
`R_n → ∞` such that the loops `t ↦ v(φ_p(ε R_n + i t))` of the limit, where `φ_p` is the end lift
`p.cylindricalEndLift`, converge to `x`, pointwise in `M` and uniformly after applying `e`. -/
theorem
exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, p.endSign * a k ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, m z ≤ A + B ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (equivRealProdCLM
              (p.cylindricalEndLift (↑(p.endSign * R n) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (equivRealProdCLM
              (p.cylindricalEndLift (↑(p.endSign * R n) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  -- The name of the energy theorem fills a whole line, so it starts at the first column.
  obtain ⟨δ, hδ, h0⟩ :=
exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation
    hω p hH hHs hB hJ hJt hJe he he_inj
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE⟩ :=
    h0 hu hfl ha hA
  exact ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE,
    exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_isBounded hω p hH
      (hHs.of_le (by norm_num)) (fun α ↦ (hJ α).continuousOn) hJt hJe he he_inj hde
      Z.finite_toSet.isBounded hv hvfl hint.setLIntegral_lt_top.ne⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
