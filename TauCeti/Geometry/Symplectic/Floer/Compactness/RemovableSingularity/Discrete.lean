/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Topology.Codiscrete

/-!
# Removal of a discrete set of finite-energy punctures in a closed manifold

Let `ω` be a nondegenerate two-form on a compact Hausdorff manifold `M` without boundary, such as a
closed symplectic manifold, and let `u` be a `C¹` solution of the Floer equation
`(du - X_K)^{0,1} = 0` on `U \ Z`, for an open set `U` of `ℝ × ℝ` and a set `Z` without accumulation
points in `U` (`Zᶜ ∈ Filter.codiscreteWithin U`), for instance a finite set, with perturbation
`K = K_s ds + K_t dt` and structures `J(z, x)` tamed by `ω`. Read in the chart at every point of
`M`, the structures `J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t` are of class
`C^ℓ`, `ℓ ≥ 3`, over all of `U`. If the energy density of `u` is locally integrable on `U`, then `u`
extends across the points of `Z` in `U` to a `C^ℓ` solution on all of `U`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy`). For a finite
set `Z ⊆ U`, the extension also has the energy of `u` over `U`, and over small discs about the
points of `Z` it has the energy of `u` over the punctured discs
(`SmoothTwoForm.IsNondegenerate.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite`).

This is the form in which the removal of singularities is applied to the limits of Gromov–Floer
compactness, which converge off the finitely many bubbling points. The limit of a sequence of Floer
solutions, such as the core of a broken configuration, solves the Floer equation off the bubbling
points, and extends to a solution across them, which is still the limit of the sequence off these
points, with the same masses lost at them
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_limit_of_finite_energy_of_finite`). The
limit of rescaled solutions at a bubbling point is holomorphic for the smooth structure frozen there
off its own bubbling points, and extends across them to a smooth holomorphic map; this is the case
of zero perturbation and a fixed structure (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_eventuallyEq_and_contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero_of_finite`).

Each point `z` of `Z` in `U` has a punctured disc `B_R(z) \ {z}` in `U \ Z`, across which the
removal of one puncture
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`) fills `u`
with its limit at `z`. Doing this at every such point gives a map which near each point of `U`
agrees either with `u`, which is `C^ℓ` off `Z` by elliptic regularity, or with one of these
fillings. It solves the Floer equation because the equation only depends on the germ of the map
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 8.1 (the inhomogeneous Cauchy–Riemann equation).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ℓ : ℕ∞} {U : Set (ℝ × ℝ)}

open Classical in
/-- **Removal of a discrete set of finite-energy punctures of a Floer solution in a closed
manifold.** Let `ω` be a nondegenerate two-form on a compact Hausdorff manifold `M` without
boundary. Let `U` be an open set of `ℝ × ℝ`, and let the structures `J(z, x)` and the Hamiltonian
vector fields of `K_s` and `K_t`, read in the chart at every point of `M`, be of class `C^ℓ`,
`ℓ ≥ 3`, over `U`, with `J(z, x)` tamed by `ω`. Let `Z` be a set without accumulation points in `U`,
such as a finite set, and let `u` be `C¹` and solve the Floer equation `(du - X_K)^{0,1} = 0` on
`U \ Z`, with energy density locally integrable on `U`. Then there is a map `v`, equal to `u` on
`U \ Z`, which is `C^ℓ` and solves the Floer equation on `U`. -/
theorem IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy (hω : ω.IsNondegenerate)
    (hℓ : 3 ≤ ℓ) (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ ℓ (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M} {Z : Set (ℝ × ℝ)}
    (hZ : Zᶜ ∈ codiscreteWithin U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (U \ Z))
    (hfl : ∀ z ∈ U \ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : LocallyIntegrableOn (ω.floerEnergyDensity Ks Kt u) U) :
    ∃ v : ℝ × ℝ → M, EqOn v u (U \ Z) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ v U ∧
      ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv Ks Kt v z).toLinearMap := by
  have : Nonempty M := ⟨u 0⟩
  have hsub {S : Set (ℝ × ℝ)} (hS : S ⊆ U) (α : M) :
      S ×ˢ (extChartAt I α).target ⊆ U ×ˢ (extChartAt I α).target := prod_mono hS subset_rfl
  -- `U \ Z` is open, and `u` is `C^ℓ` on it by elliptic regularity.
  have hUZ : IsOpen (U \ Z) := hU.sdiff_of_compl_mem_codiscreteWithin hZ
  have hreg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ u (U \ Z) :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv hUZ
      (fun α ↦ (hJ α).mono (hsub sdiff_subset α)) (fun α ↦ (hXs α).mono (hsub sdiff_subset α))
      (fun α ↦ (hXt α).mono (hsub sdiff_subset α)) hu hfl
  -- At each point of `Z` in `U`, the filling of `u` by its limit is a solution on a small disc.
  have hfill (z : ℝ × ℝ) (hz : z ∈ U ∩ Z) : ∃ q : M, ∃ R > 0,
      (∀ y ∈ ball z R, y ≠ z → y ∉ Z) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ (update u z q) (ball z R) ∧
      ∀ y ∈ ball z R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (update u z q y)) (ω.perturbedMFDeriv Ks Kt (update u z q) y).toLinearMap := by
    obtain ⟨N, hN, hNint⟩ := hint z hz.1
    rw [hU.nhdsWithin_eq hz.1] at hN
    obtain ⟨R, hR, hRN⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem
      (hU.sdiff_mem_nhdsNE_of_compl_mem_codiscreteWithin hZ hz.1) (nhdsWithin_le_nhds hN))
    have hRs : ball z R ∩ {z}ᶜ ⊆ U \ Z := fun y hy ↦ (hRN hy).1
    have hRU : ball z R ⊆ U := fun y hy ↦ by
      by_cases hyz : y = z
      · exact hyz ▸ hz.1
      · exact (hRs ⟨hy, hyz⟩).1
    obtain ⟨q, -, hq⟩ := hω.exists_contMDiffOn_update_of_finite_energy hℓ hR
      (fun α ↦ (hJ α).mono (hsub hRU α)) (fun α ↦ (hXs α).mono (hsub hRU α))
      (fun α ↦ (hXt α).mono (hsub hRU α)) (fun y hy ↦ hJt y (hRU hy)) (hu.mono hRs)
      (fun y hy ↦ hfl y (hRs hy)) (hNint.mono_set fun y hy ↦ by
        by_cases hyz : y = z
        · exact hyz ▸ mem_of_mem_nhds hN
        · exact (hRN ⟨hy, hyz⟩).2)
    exact ⟨q, R, hR, fun y hy hyz ↦ (hRs ⟨hy, hyz⟩).2, hq⟩
  choose! q R hR hRZ hqC hqfl using hfill
  set v : ℝ × ℝ → M := fun y ↦ if y ∈ Z then q y else u y with hv
  have hvu : EqOn v u (U \ Z) := fun y hy ↦ by simp [hv, hy.2]
  -- Near a point of `U \ Z` the map `v` is `u`; near a point `z` of `U ∩ Z` it is the filling.
  have hout (y : ℝ × ℝ) (hy : y ∈ U \ Z) : v =ᶠ[𝓝 y] u :=
    (hUZ.eventually_mem hy).mono fun _ hy' ↦ hvu hy'
  have hin (z : ℝ × ℝ) (hz : z ∈ U ∩ Z) : v =ᶠ[𝓝 z] update u z (q z) := by
    filter_upwards [ball_mem_nhds z (hR z hz)] with y hy
    by_cases hyz : y = z
    · subst hyz
      simp [hv, hz.2]
    · simp [hv, hRZ z hz y hy hyz, hyz]
  refine ⟨v, hvu, fun y hy ↦ ContMDiffAt.contMDiffWithinAt ?_, fun y hy ↦ ?_⟩ <;>
    by_cases hyZ : y ∈ Z
  · exact ((hqC y ⟨hy, hyZ⟩).contMDiffAt (ball_mem_nhds y (hR y ⟨hy, hyZ⟩))).congr_of_eventuallyEq
      (hin y ⟨hy, hyZ⟩)
  · exact (hreg.contMDiffAt (hUZ.mem_nhds ⟨hy, hyZ⟩)).congr_of_eventuallyEq (hout y ⟨hy, hyZ⟩)
  · exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hin y ⟨hy, hyZ⟩)
      (hqfl y ⟨hy, hyZ⟩ y (mem_ball_self (hR y ⟨hy, hyZ⟩)))
  · exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hout y ⟨hy, hyZ⟩)
      (hfl y ⟨hy, hyZ⟩)

/-- **Removal of finitely many finite-energy punctures of a Floer solution, with energies.** This is
the form of `IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy` for a finite set of
punctures, keeping track of the energies. Let `U` be an open set of `ℝ × ℝ`, and let the structures
`J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every point of
`M`, be of class `C^ℓ`, `ℓ ≥ 3`, over `U`, with `J(z, x)` tamed by `ω`. Let `v` be `C¹` and solve
the Floer equation on `U \ Z` for a finite set `Z ⊆ U`, with integrable energy density there. Then
`v` has the germ, off `Z`, of a map `w` which is `C^ℓ` and solves the Floer
equation on `U`. The energy density of `w` is integrable on `U`, its energy there is that of `v` on
`U \ Z`, and for small `r > 0` its energy over `B_r(z)`, `z ∈ Z`, is nonnegative and is that of `v`
over the punctured disc `B_r(z) \ {z}`. -/
theorem IsNondegenerate.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite
    (hω : ω.IsNondegenerate) (hℓ : 3 ≤ ℓ) (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ ℓ (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {Z : Finset (ℝ × ℝ)}
    (hZ : ↑Z ⊆ U) {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (U \ ↑Z))
    (hfl : ∀ y ∈ U \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
      (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (U \ ↑Z)) :
    ∃ w : ℝ × ℝ → M, (∀ y ∈ U \ ↑Z, w =ᶠ[𝓝 y] v) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ w U ∧
      (∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w y))
        (ω.perturbedMFDeriv Ks Kt w y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt w) U ∧
      ∫ y in U, ω.floerEnergyDensity Ks Kt w y = ∫ y in U \ ↑Z, ω.floerEnergyDensity Ks Kt v y ∧
      ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∫ y in ball z r \ {z}, ω.floerEnergyDensity Ks Kt v y =
          ∫ y in ball z r, ω.floerEnergyDensity Ks Kt w y ∧
        0 ≤ ∫ y in ball z r, ω.floerEnergyDensity Ks Kt w y := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hZc : (↑Z : Set (ℝ × ℝ))ᶜ ∈ codiscreteWithin U :=
    compl_finite_mem_codiscreteWithin Z.finite_toSet
  have hZnull : volume (↑Z : Set (ℝ × ℝ)) = 0 := Z.finite_toSet.measure_zero _
  obtain ⟨w, hwv, hwC, hwfl⟩ := hω.exists_eqOn_and_contMDiffOn_of_finite_energy hℓ hU hJ
    hXs hXt hJt hZc hv hfl
    (hint.congr_set_ae (sdiff_null_ae_eq_self hZnull).symm).locallyIntegrableOn
  have hS : IsOpen (U \ ↑Z) := hU.sdiff Z.finite_toSet.isClosed
  have hwv' (y : ℝ × ℝ) (hy : y ∈ U \ ↑Z) : w =ᶠ[𝓝 y] v :=
    (hS.eventually_mem hy).mono fun _ h ↦ hwv h
  -- Off `Z`, the energy density only depends on the germ of the map.
  have hdens : EqOn (ω.floerEnergyDensity Ks Kt w) (ω.floerEnergyDensity Ks Kt v)
      (U \ ↑Z) := fun y hy ↦ ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hwv' y hy)
  -- Removing a null set `N` from `T` with `T \ N` off `Z` changes no energy.
  have henergy {T N : Set (ℝ × ℝ)} (hT : MeasurableSet T) (hNm : MeasurableSet N)
      (hN : volume N = 0) (hTN : T \ N ⊆ U \ ↑Z) :
      ∫ y in T, ω.floerEnergyDensity Ks Kt w y =
        ∫ y in T \ N, ω.floerEnergyDensity Ks Kt v y := by
    rw [← setIntegral_congr_set (sdiff_null_ae_eq_self hN)]
    exact setIntegral_congr_fun (hT.diff hNm) (hdens.mono hTN)
  refine ⟨w, hwv', hwC, hwfl, (hint.congr_fun hdens.symm hS.measurableSet).congr_set_ae
    (sdiff_null_ae_eq_self hZnull).symm,
    henergy hU.measurableSet Z.finite_toSet.measurableSet hZnull subset_rfl, fun z hz ↦ ?_⟩
  -- A small disc about `z` lies in `U` and meets `Z` only at `z`.
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.isOpen_iff.1
    (hU.inter (Z.finite_toSet.sdiff (t := {z})).isClosed.isOpen_compl) z
    ⟨hZ hz, fun h ↦ h.2 rfl⟩
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
  have hsub : ball z r ⊆ U ∩ (↑Z \ {z})ᶜ := (ball_subset_ball hr.2).trans hr₀s
  refine ⟨(henergy measurableSet_ball (measurableSet_singleton z) (measure_singleton z)
    fun y hy ↦ ⟨(hsub hy.1).1, fun hyZ ↦ (hsub hy.1).2 ⟨hyZ, hy.2⟩⟩).symm,
    setIntegral_nonneg measurableSet_ball fun y hy ↦ ?_⟩
  exact floerEnergyDensity_nonneg hω (hJt y (hsub hy).1 _) (hwfl y (hsub hy).1)

namespace IsNondegenerate

/-- **Limits of Floer solutions extend over their bubbling points.** Let `ω`, `J`, `K_s`, `K_t` and
`U` be as in `exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite`, and let `v` be a `C¹`
solution of the Floer equation on `U \ Z`, for a finite set `Z ⊆ U`, with integrable energy density,
which is the limit there of maps `u i`: locally uniformly after a map `e` into a uniform space, and
pointwise in `M`. Suppose that energies `g z ε i`, such as those of the `u i` over the discs
`B_ε(z)` about the points `z ∈ Z`, converge for small `ε` to a mass `m z` plus the energy of `v`
over the punctured disc, and that the energy of `v` and the masses together are at most `A`. Then
there is a map `w` with the germ of `v` at every point of `U \ Z` which is a `C^ℓ` solution on all
of `U`, with integrable energy density. The `u i` converge to it on `U \ Z`, the energies converge
to `m z` plus its energy over the whole disc, and its energy over `U` and the masses together are at
most `A`. -/
theorem exists_contMDiffOn_limit_of_finite_energy_of_finite
    (hω : ω.IsNondegenerate) (hℓ : 3 ≤ ℓ) (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ ℓ (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {Z : Finset (ℝ × ℝ)}
    (hZ : ↑Z ⊆ U) {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (U \ ↑Z))
    (hfl : ∀ y ∈ U \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
      (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (U \ ↑Z))
    {ι F : Type*} [UniformSpace F] {e : M → F} {l : Filter ι} {u : ι → ℝ × ℝ → M}
    (hconv : TendstoLocallyUniformlyOn (fun i ↦ e ∘ u i) (e ∘ v) l (U \ ↑Z))
    (hpt : ∀ z ∈ U \ ↑Z, Tendsto (fun i ↦ u i z) l (𝓝 (v z)))
    {g : ℝ × ℝ → ℝ → ι → ℝ} {m : ℝ × ℝ → ℝ} {A : ℝ}
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (g z ε) l
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y)))
    (hmA : (∫ y in U \ ↑Z, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ A) :
    ∃ w : ℝ × ℝ → M, (∀ y ∈ U \ ↑Z, w =ᶠ[𝓝 y] v) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ w U ∧
      TendstoLocallyUniformlyOn (fun i ↦ e ∘ u i) (e ∘ w) l (U \ ↑Z) ∧
      (∀ z ∈ U \ ↑Z, Tendsto (fun i ↦ u i z) l (𝓝 (w z))) ∧
      (∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w y))
        (ω.perturbedMFDeriv Ks Kt w y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt w) U ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (g z ε) l
        (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt w y))) ∧
      (∫ y in U, ω.floerEnergyDensity Ks Kt w y) + ∑ z ∈ Z, m z ≤ A := by
  obtain ⟨w, hwv, hw, hwfl, hwint, hwE, hball⟩ :=
    hω.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite hℓ hU hJ hXs hXt hJt hZ hv
      hfl hint
  have hvw : EqOn v w (U \ ↑Z) := fun y hy ↦ (hwv y hy).eq_of_nhds.symm
  refine ⟨w, hwv, hw, hconv.congr_right fun y hy ↦ congrArg e (hvw hy),
    fun z hz ↦ hvw hz ▸ hpt z hz, hwfl, hwint, fun z hz ↦ ?_, hwE ▸ hmA⟩
  filter_upwards [hm z hz, hball z hz] with ε hε hε'
  exact hε'.1 ▸ hε

/-- **Smooth removal of finitely many finite-energy punctures of a pseudoholomorphic map, with
areas.** This is `IsNondegenerate.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite`
for the zero perturbation and a fixed smooth structure `J₀`, tamed by `ω`. Let `v` be `C¹` and
`J₀`-holomorphic with integrable area density on `U \ Z`, for an open set `U` of `ℝ × ℝ` and a
finite set `Z ⊆ U`. Then `v` has the germ, off `Z`, of a map `w` which is smooth and
`J₀`-holomorphic on `U`, with the area of `v`, and with the area of `v` over small punctured discs
about the points of `Z`. -/
theorem exists_eventuallyEq_and_contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero_of_finite
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) (hU : IsOpen U)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ U) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (U \ ↑Z))
    (hhol : ∀ y ∈ U \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (U \ ↑Z)) :
    ∃ w : ℝ × ℝ → M, (∀ y ∈ U \ ↑Z, w =ᶠ[𝓝 y] v) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w U ∧
      (∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (w y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w) U ∧
      ∫ y in U, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y =
        ∫ y in U \ ↑Z, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ∧
      ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y =
          ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y ∧
        0 ≤ ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y :=
  hω.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite
    (J := fun _ ↦ J₀.almostComplexStructureAt) le_top hU
    (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_const J₀ α).mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α)
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) (fun _ _ ↦ hJ₀) hZ hv hhol hint

end IsNondegenerate

end TauCeti.SmoothTwoForm
