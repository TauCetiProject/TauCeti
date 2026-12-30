/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of Floer solutions with bubbling confined to a compact set

Let `uₖ` be Floer solutions of bounded energy in a closed manifold, on an open set `Ω` of the plane
which need not be relatively compact. Along a subsequence they converge in `C¹` off a discrete set
of bubbling points (`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). In general there may be infinitely many such points in
`Ω`, and the energy which concentrates at them has no common lower bound.

If the energy densities are eventually bounded near every point off a compact set `D ⊆ Ω`, then no
energy concentrates off `D`. So there are finitely many bubbling points, all in `D`. The limit then
extends over them to a solution on all of `Ω`, and the energy lost at every bubbling point is a
positive mass. The energy of the limit and the masses together are at most the energy bound. This is
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_subseq_contMDiffOn_limit_of_isCompact`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6, on bubbling off finitely many points.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open TauCeti.Floer
open scoped Manifold

namespace TauCeti

/-- **Concentration points off which the densities are bounded are finitely many.** Let energy of
the functions `f n` over `Ω` concentrate at every point of `Z ⊆ Ω`, and let the `f n` be eventually
bounded above near every point of `Ω` off `D`. If `Z` has finitely many points in `D`, then it is a
finite subset of `D`, and at least one amount `δ > 0` concentrates at each of its points. -/
private theorem exists_finset_coe_eq_and_exists_pos_of_concentration {f : ℕ → ℝ × ℝ → ℝ}
    {Ω D Z : Set (ℝ × ℝ)} (hZΩ : Z ⊆ Ω) (hZD : (Z ∩ D).Finite)
    (hconc : ∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, f n y)
    (hbd : ∀ z ∈ Ω \ D, ∃ N ∈ 𝓝 z, ∃ A, ∀ᶠ n in atTop, ∀ y ∈ N, f n y ≤ A) :
    ∃ Z' : Finset (ℝ × ℝ), ↑Z' = Z ∧ Z ⊆ D ∧
      ∃ δ > 0, ∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, f n y := by
  have hsub : Z ⊆ D := fun z hz ↦ by_contra fun hzD ↦
    have ⟨δ, hδ, h⟩ := hconc z hz
    have ⟨N, hN, A, hA⟩ := hbd z ⟨hZΩ hz, hzD⟩
    not_forall_eventually_le_setIntegral_ball_of_eventually_eqOn hδ
      (by rw [Measure.volume_eq_prod]; exact measure_singleton z)
      ⟨1, one_pos, measure_ball_lt_top.ne⟩ hN (.of_forall fun _ ↦ eqOn_refl _ _) hA h
  obtain ⟨Z, rfl⟩ := (inter_eq_left.2 hsub ▸ hZD).exists_finset_coe
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_of_forall_exists_pos fun z : Z ↦
    have ⟨δ, hδ, h⟩ := hconc z z.property
    ⟨δ, hδ, fun η _ hη ε hε ↦ (h ε hε).mono fun _ ↦ hη.le.trans⟩
  exact ⟨Z, rfl, hsub, δ / 2, half_pos hδ, fun z hz ↦ h _ (half_pos hδ) (half_lt_self hδ) ⟨z, hz⟩⟩

namespace SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- **Floer solutions whose bubbling is confined to a compact set converge off finitely many points
to a solution on the whole domain.** Let `ω` be a nondegenerate two-form on a closed manifold `M`,
and let `J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t` be `C³` in the charts of `M`
over an open set `Ω` of the plane, with `J(z, x)` tamed by `ω`, uniformly over compact parts of `Ω`
with respect to an injective `C¹` map `e : M → F`, and with the vector fields bounded there. Let
`uₖ` be smooth solutions on `Ω` of the Floer equation, of integrable energy density and energy at
most `E₀`. Suppose that every point of `Ω` off a compact set `D` has a neighbourhood on which the
energy densities are eventually bounded.

Then along a subsequence `φ` the solutions converge off a finite set `Z ⊆ D ∩ Ω`, locally uniformly
after applying `e` and pointwise in `M`, to a map `v` which is a `C³` solution of finite energy on
all of `Ω`. Every point `z ∈ Z` carries a mass `m z > 0`: for small `ε > 0` the energies of
`u_(φ n)` over `B_ε(z)` converge to `m z` plus the energy of `v` over the disc. The energy of `v`
and the masses add up to at most `E₀`. -/
theorem exists_subseq_contMDiffOn_limit_of_isCompact (hω : ω.IsNondegenerate)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (Ω ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (Ω ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (Ω ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) Ω)
    (hfl : ∀ k, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u k y))
      (ω.perturbedMFDeriv Ks Kt (u k) y).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω)
    (hE : ∀ k, ∫ y in Ω, ω.floerEnergyDensity Ks Kt (u k) y ≤ E₀)
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDΩ : D ⊆ Ω)
    (hbd : ∀ z ∈ Ω \ D, ∃ N ∈ 𝓝 z, ∃ A, ∀ᶠ k in atTop, ∀ y ∈ N,
      ω.floerEnergyDensity Ks Kt (u k) y ≤ A) :
    ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
      ↑Z ⊆ D ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
      (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt v) Ω ∧ (∀ z ∈ Z, 0 < m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto
        (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt v y))) ∧
      (∫ y in Ω, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ := by
  have := T2Space.of_injective_continuous he_inj he.continuous
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ Ω) ×ˢ (extChartAt I α).target) (Ω ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  -- Over compact parts of `Ω` the data are uniformly tame and bounded.
  have hbounds (C : Set (ℝ × ℝ)) (hC : IsCompact C) (hCΩ : C ⊆ Ω) :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le hC isCompact_univ
      (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hCΩ subset_rfl))
      (fun α _ ↦ (hXs α).continuousOn.mono (prod_mono hCΩ subset_rfl))
      (fun α _ ↦ (hXt α).continuousOn.mono (prod_mono hCΩ subset_rfl))
      (fun z hz x _ ↦ hJt z (hCΩ hz) x) he
  obtain ⟨φ, Z, v, hφ, hZΩ, hZC, hconc, -, hv, hconv, hpt, hdconv, hvfl, -⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hΩ (fun α ↦ (hJ α).of_le (by norm_num))
      (fun α ↦ (hXs α).of_le (by norm_num)) (fun α ↦ (hXt α).of_le (by norm_num)) hJt
      (fun C hC hCΩ ↦ have ⟨c, hc, _, h, _⟩ := hbounds C hC hCΩ
        ⟨c, hc, fun z hz x ↦ h z hz x (mem_univ x)⟩)
      (fun C hC hCΩ ↦ have ⟨_, _, B, _, h⟩ := hbounds C hC hCΩ
        ⟨B, fun z hz x ↦ h z hz x (mem_univ x)⟩)
      (U := fun _ ↦ Ω) (fun _ ↦ hΩ) (fun _ ↦ subset_rfl) (fun C _ hCΩ ↦ .of_forall fun _ ↦ hCΩ)
      hu hfl hint hE
  -- No energy concentrates off `D`, so there are finitely many bubbling points, all in `D`.
  obtain ⟨Z, rfl, hZD, δ, hδ, hconc⟩ := exists_finset_coe_eq_and_exists_pos_of_concentration hZΩ
    (hZC D hD hDΩ) hconc fun z hz ↦ have ⟨N, hN, A, hA⟩ := hbd z hz
      ⟨N, hN, A, hφ.tendsto_atTop.eventually hA⟩
  obtain ⟨ψ, m, hψ, hvint, -, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (P := Unit) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (J := fun _ ↦ J) (W := univ ×ˢ Ω)
      (p := fun _ ↦ ()) (p₀ := ()) isCompact_univ
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α)
        (hπ α)).continuousOn)
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α)
        (hπ α)).continuousOn)
      he.continuous.continuousOn he_inj.injOn hΩ hZΩ tendsto_const_nhds
      (fun z hz ↦ (isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, hz.1⟩) (fun _ ↦ hJt)
      (u := fun n ↦ u (φ n)) (fun n ↦ (hu _).mdifferentiableOn (by simp))
      (fun _ ↦ mapsTo_univ _ _) (fun n ↦ hfl _) (fun n ↦ hint _) (fun n ↦ hE _) hconc hv
      (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  -- The limit extends over the bubbling points.
  obtain ⟨w, -, hw, hwconv, hwpt, hwfl, hwint, hwm, hwE⟩ :=
    hω.exists_contMDiffOn_limit_of_finite_energy_of_finite le_rfl hΩ hJ hXs hXt hJt hZΩ hv hvfl
      hvint (hconv.comp_tendsto hψ.tendsto_atTop)
      (fun z hz ↦ (hpt z hz).comp hψ.tendsto_atTop) hm hmE
  exact ⟨φ ∘ ψ, Z, w, m, hφ.comp hψ, hZD, hw, hwconv, hwpt, hwfl, hwint,
    fun z hz ↦ hδ.trans_le (hδm z hz), hwm, hwE⟩

end SmoothTwoForm.IsNondegenerate

end TauCeti
