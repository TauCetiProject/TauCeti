/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.Compact

/-!
# Compactness of Floer trajectories in a closed manifold off finitely many bubbling points

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold. A Floer trajectory in `M` is a map `u : ℝ × ℝ → M` of period one in `t`,
that is, a map on the cylinder `ℝ × S¹`, solving the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` for the cylindrical perturbation `K = H_t dt`. Its energy is
the integral of the Floer energy density over the strip `ℝ × [0, 1)`. Floer cylinders are counted
by the Floer differential, and they are the levels that break off along the ends of a pair of pants.

Compactness off finitely many bubbling points in a closed manifold is known on one compact window
of the domain at a time, with a threshold depending on the window
(`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset`, in the
namespace `TauCeti.SmoothTwoForm`).
This file proves it on the whole cylinder with a single threshold `δ`, for data invariant under the
translations of the domain by the integer points `(m, n)`, and for data of period one in `t` which
are independent of `s` for `s ≤ a` and for `s ≥ b`, such as the data of continuation cylinders:
there is a subsequence converging off the translates `Z + (0, n)` of a finite set `Z` in the strip
with `#Z * δ ≤ E`. As there, sizes in
`M` are measured through an injective differentiable map `e : M → F` into a normed space, such as
the Whitney embedding, with respect to which the structures are uniformly tame and the Hamiltonian
vector fields are bounded; the solutions converge locally uniformly after applying `e`, and
pointwise in `M`. This is the closed-manifold counterpart of
`TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic`
for a symplectic vector space.

The translate `z ↦ u(z + (m, n))` of a solution solves the same equation
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`) and has the
translated energy density (`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_add_right`). For doubly
periodic data the threshold of the window theorem on the closed unit disc about the origin serves
for the open unit disc about every integer point. For data independent of `s` for `s ≤ a` and for
`s ≥ b`, the data on the unit disc about `(m, n)` are the translates of the data on the unit disc
about `(r, 0)`, where `r` is `m` moved into the segment from `⌊a⌋ - 1` to `⌈b⌉ + 1`; so the least of
the finitely many thresholds of the closed unit discs about these points serves for every integer
point. The energy over such a disc is at most twice the energy over the strip
(`TauCeti.setIntegral_ball_intCast_le_two_mul_of_periodic`), and the windows are assembled into one
statement on the cylinder by
`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic`, which accounts for the
threshold `δ / 2` of the result. The limit is read back in `M` through `e`
(`IsCompact.exists_tendsto_of_tendsto_comp`).

The three results, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, are:

* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_periodic`:
  compactness off finitely many bubbling points on the cylinder, for data invariant under integer
  translations, with the tameness and boundedness constants as hypotheses.
* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical`:
  the case of Floer trajectories, `K = H_t dt` with `J_t` depending on `t` only, both of period
  one; the constants then come from the compactness of `M`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends`:
  compactness off finitely many bubbling points on the cylinder, for `C³` perturbations `K` and
  structures `J` of period one in `t` and independent of `s` for `s ≤ a` and for `s ≥ b`; the
  constants come from the compactness of `M` and of the closed unit discs. Its case of continuation
  cylinders is in `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Closed`.

The data `J_t` and `H_t dt` of a Floer cylinder are `C²` in the charts of `M`
(`contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical`,
in the same namespace).

The convergence is locally uniform. Energy may escape along the cylinder as `s → ±∞`, which is how
broken trajectories arise; that is not treated here. For smooth Floer cylinders, the regularity of
the limit (it is a `C¹` Floer cylinder off the translates of `Z`, and the solutions converge to it
in `C¹`) and the energy accounting at the points of `Z` are in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity`; the bubbles at the points of
`Z` are not treated.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- The Floer energy density of a `C¹` map on the plane is continuous when the Hamiltonian vector
fields of `K_s` and `K_t`, read in the charts of `M`, are `C²`. -/
private theorem continuous_floerEnergyDensity_of_contDiffOn_inChartAt {u : ℝ × ℝ → M}
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) : Continuous (ω.floerEnergyDensity Ks Kt u) :=
  continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_univ
    hu.contMDiffOn (fun α ↦ (hXs α).continuousOn) fun α ↦ (hXt α).continuousOn)

namespace IsNondegenerate

/-- The compactness theorem on the closed unit disc about the origin for the data translated by
`w`, applied to any data `K'_s`, `K'_t`, `J'` which agree with these translates on the open unit
disc. The threshold `δ` depends only on the translates and on the constants `c` and `B` of
tameness and boundedness, with respect to `e`, on the closed unit disc about `w`. -/
private theorem exists_pos_forall_subseq_ball_of_eqOn_comp_add (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) (w : ℝ × ℝ) {c B : ℝ} (hc : 0 < c)
    (hcB : ∀ z ∈ closedBall w 1, ∀ x,
      (∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃Ks' Kt' : ℝ × ℝ → M → ℝ⦄
      ⦃J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ z ∈ ball (0 : ℝ × ℝ) 1, Ks' z = Ks (z + w) ∧ Kt' z = Kt (z + w) ∧ J' z = J (z + w)) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (ball 0 1)) →
      (∀ k, ∀ y ∈ ball (0 : ℝ × ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' y (u k y)) (ω.perturbedMFDeriv Ks' Kt' (u k) y).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks' Kt' (u k)) (ball 0 1)) →
      (∀ k, ∫ y in ball (0 : ℝ × ℝ) 1, ω.floerEnergyDensity Ks' Kt' (u k) y ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ ball 0 1, ω.floerEnergyDensity Ks' Kt' (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ ball 0 1 \ ↑Z →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks' Kt' (u (φ n)) y ≤ A) ∧
        ∃ v : ℝ × ℝ → M, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (ball 0 1 \ ↑Z) := by
  -- Translating the first argument keeps the data in the charts `C²`.
  have hT : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × E ↦ (p.1 + w, p.2)) univ :=
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
  have hTm (α : M) : MapsTo (fun p : (ℝ × ℝ) × E ↦ (p.1 + w, p.2))
      (univ ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have hmem {z : ℝ × ℝ} (hz : z ∈ closedBall (0 : ℝ × ℝ) 1) : z + w ∈ closedBall w 1 := by
    simpa [mem_closedBall, dist_eq_norm] using hz
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (Ks := fun z ↦ Ks (z + w)) (Kt := fun z ↦ Kt (z + w)) (J := fun z ↦ J (z + w)) he he_inj
    isOpen_univ (isCompact_closedBall (0 : ℝ × ℝ) 1) (subset_univ _)
    (fun α ↦ by
      rw [funext (Floer.almostComplexInChartAt_comp (I := I) (α := α) (J := J) (· + w))]
      exact (hJ α).comp (hT.mono (subset_univ _)) (hTm α))
    (fun α ↦ by
      rw [funext (ω.hamiltonianVectorFieldInChartAt_comp α Ks (· + w))]
      exact (hXs α).comp (hT.mono (subset_univ _)) (hTm α))
    (fun α ↦ by
      rw [funext (ω.hamiltonianVectorFieldInChartAt_comp α Kt (· + w))]
      exact (hXt α).comp (hT.mono (subset_univ _)) (hTm α))
    (fun z _ ↦ hJt _) hc (fun z hz x ↦ (hcB _ (hmem hz) x).1)
    (fun z hz x ↦ (hcB _ (hmem hz) x).2.1) fun z hz x ↦ (hcB _ (hmem hz) x).2.2
  refine ⟨δ, hδ, fun Ks' Kt' J' u E₀ hdat hu hfl hint hE ↦ ?_⟩
  -- On the open unit disc the data `K'`, `J'` are the translates, and so are the densities.
  have hf (k : ℕ) (y : ℝ × ℝ) (hy : y ∈ ball (0 : ℝ × ℝ) 1) :
      ω.floerEnergyDensity Ks' Kt' (u k) y =
        ω.floerEnergyDensity (fun z ↦ Ks (z + w)) (fun z ↦ Kt (z + w)) (u k) y :=
    ω.floerEnergyDensity_congr_perturbation _ (hdat y hy).1 (hdat y hy).2.1
  obtain ⟨φ, hφ, Z, -, -, hconc, hbd, v, -, hlim, -⟩ := hconv isOpen_ball ball_subset_closedBall hu
    (fun k y hy ↦ by
      obtain ⟨hs, ht, hJy⟩ := hdat y hy
      rw [← hJy, ← ω.perturbedMFDeriv_congr_perturbation _ hs ht]
      exact hfl k y hy)
    (fun k ↦ (hint k).congr_fun (hf k) isOpen_ball.measurableSet)
    (fun k ↦ by rw [← setIntegral_congr_fun isOpen_ball.measurableSet (hf k)]; exact hE k)
  refine ⟨φ, hφ, Z, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦ ?_,
    fun C hC hCZ ↦ ?_, v, hlim⟩
  · rwa [setIntegral_congr_fun (measurableSet_ball.inter isOpen_ball.measurableSet)
      fun y hy ↦ hf (φ n) y hy.2]
  · obtain ⟨A, hA⟩ := hbd C hC hCZ
    exact ⟨A, fun n y hy ↦ (hf (φ n) y (hCZ hy).1).trans_le (hA n y hy)⟩

/-- The windows of the compactness theorems on the cylinder. Let `R` be a finite set of integer
points such that on the unit disc about every integer point `c = (m, n)` the data `K_s`, `K_t` and
`J` are the translates of the data on the unit disc about some point `r ∈ R`, and let the
structures be uniformly tame with respect to `e`, and the pushforwards through `e` of the
Hamiltonian vector fields bounded, on the closed unit disc about every point of `R`. Then one
threshold `δ`, the least of the thresholds of the closed unit discs about the points of `R`, serves
for the open unit disc about every integer point. Solutions with energy at most `E₀` over each of
these discs have a subsequence and a finite set `Z` in the unit disc `ball 0 1` such that, off the
translate `Z + c` of `Z`, the energy densities are uniformly bounded on compact subsets of the disc
about `c` and the solutions read through `e` converge locally uniformly there, and energy at least
`δ` concentrates at the points of `Z + c`. -/
private theorem exists_pos_forall_subseq_ball_add_int (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {R : Finset (ℤ × ℤ)}
    (hcB : ∀ r ∈ R, ∃ c > 0, ∃ B, ∀ z ∈ closedBall ((r.1 : ℝ), (r.2 : ℝ)) 1, ∀ x,
      (∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hR : ∀ m : ℤ × ℤ, ∃ r ∈ R, ∀ z ∈ ball (0 : ℝ × ℝ) 1,
      Ks (z + ((m.1 : ℝ), (m.2 : ℝ))) = Ks (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      Kt (z + ((m.1 : ℝ), (m.2 : ℝ))) = Kt (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      J (z + ((m.1 : ℝ), (m.2 : ℝ))) = J (z + ((r.1 : ℝ), (r.2 : ℝ)))) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k (m : ℤ × ℤ),
        ∫ z in ball ((m.1 : ℝ), (m.2 : ℝ)) 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∀ m : ℤ × ℤ, ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → F), StrictMono ψ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop, δ ≤ ∫ y in ball (z + ((m.1 : ℝ), (m.2 : ℝ))) ε,
          ω.floerEnergyDensity Ks Kt (u (ψ k)) y) ∧
        (∀ C, IsCompact C → C ⊆ (· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z) →
          ∃ A, ∀ k, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (ψ k)) y ≤ A) ∧
        TendstoLocallyUniformlyOn (fun k ↦ e ∘ u (ψ k)) v atTop
          ((· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z)) := by
  -- The threshold of the closed unit disc about each point of `R`; the least of them serves.
  choose! c hc B hcB using hcB
  choose! δ hδ hconv using fun r hr ↦ hω.exists_pos_forall_subseq_ball_of_eqOn_comp_add he he_inj
    hJ hXs hXt hJt ((r.1 : ℝ), (r.2 : ℝ)) (hc r hr) (hcB r hr)
  obtain ⟨r₀, hr₀, -⟩ := hR 0
  have hRne : R.Nonempty := ⟨r₀, hr₀⟩
  refine ⟨R.inf' hRne δ, (Finset.lt_inf'_iff hRne).2 hδ, fun u E₀ hu hfl hE m ↦ ?_⟩
  obtain ⟨r, hr, hdat⟩ := hR m
  set c : ℝ × ℝ := ((m.1 : ℝ), (m.2 : ℝ))
  -- The window `z ↦ u k (z + c)` solves the Floer equation of the translated data, whose energy
  -- density is a translate; on the unit disc these are the data translated by `r`.
  have hint (k : ℕ) (z : ℝ × ℝ) (ε : ℝ) :
      IntegrableOn (fun y ↦ ω.floerEnergyDensity Ks Kt (u k) (y + c)) (ball z ε) :=
    ((continuous_floerEnergyDensity_of_contDiffOn_inChartAt hXs hXt
      ((hu k).of_le (by norm_num))).comp (continuous_id.add continuous_const)
      |>.continuousOn.integrableOn_compact (isCompact_closedBall z ε)).mono_set
        ball_subset_closedBall
  have hfw (k : ℕ) :
      ω.floerEnergyDensity (fun y ↦ Ks (y + c)) (fun y ↦ Kt (y + c)) (fun y ↦ u k (y + c)) =
        fun y ↦ ω.floerEnergyDensity Ks Kt (u k) (y + c) :=
    funext (ω.floerEnergyDensity_comp_add_right Ks Kt (u k) c)
  obtain ⟨ψ, hψ, Z, hconc, hbd, v, hlim⟩ := hconv r hr (Ks' := fun y ↦ Ks (y + c))
    (Kt' := fun y ↦ Kt (y + c)) (J' := fun y ↦ J (y + c)) (u := fun k y ↦ u k (y + c))
    (E₀ := E₀) hdat
    (fun k ↦ ((hu k).comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn)
    (fun k y _ ↦ by rw [ω.perturbedMFDeriv_comp_add_right]; exact hfl k (y + c))
    (fun k ↦ by rw [hfw]; exact hint k 0 1)
    (fun k ↦ by
      simp only [hfw]
      rw [setIntegral_ball_comp_add_right, zero_add]
      exact hE k m)
  -- Carry the conclusions back from the window to the plane.
  refine ⟨ψ, Z, fun y ↦ e (v (y - c)), hψ, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun k hk ↦ ?_,
    fun C hC hCZ ↦ ?_, (hlim.comp (· - c) (mapsTo_preimage _ _)
      (continuous_sub_right _).continuousOn).congr fun k y _ ↦ ?_⟩
  · simp only [hfw] at hk
    refine (Finset.inf'_le δ hr).trans <| (hk.trans (setIntegral_mono_set (hint _ z ε)
      (Eventually.of_forall fun y ↦ floerEnergyDensity_nonneg hω (hJt _ _) (hfl _ _))
      inter_subset_left.eventuallySubset)).trans_eq (setIntegral_ball_comp_add_right _ z c ε)
  · obtain ⟨A, hA⟩ := hbd _ (hC.image (continuous_sub_right c)) (image_subset_iff.2 hCZ)
    refine ⟨A, fun k y hy ↦ ?_⟩
    simpa [hfw] using hA k (y - c) (mem_image_of_mem _ hy)
  · simp
/-- **Assembly of the windows on the cylinder.** For data of period one in `t` whose restrictions
to the unit discs about the integer points are translates of their restrictions to the discs about
the points of a finite set `R`, with the constants of tameness and boundedness on the closed unit
discs about the points of `R`, the conclusion of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_periodic` holds. The two
compactness theorems on the cylinder below are its cases `R = {0}`, for data invariant under all
integer translations, and `R` a finite segment of the real axis, for data independent of `s` near
the two ends of the cylinder. -/
private theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_ball_add_int
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    {R : Finset (ℤ × ℤ)}
    (hcB : ∀ r ∈ R, ∃ c > 0, ∃ B, ∀ z ∈ closedBall ((r.1 : ℝ), (r.2 : ℝ)) 1, ∀ x,
      (∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hR : ∀ m : ℤ × ℤ, ∃ r ∈ R, ∀ z ∈ ball (0 : ℝ × ℝ) 1,
      Ks (z + ((m.1 : ℝ), (m.2 : ℝ))) = Ks (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      Kt (z + ((m.1 : ℝ), (m.2 : ℝ))) = Kt (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      J (z + ((m.1 : ℝ), (m.2 : ℝ))) = J (z + ((r.1 : ℝ), (r.2 : ℝ)))) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hwin⟩ := hω.exists_pos_forall_subseq_ball_add_int he he_inj hJ hXs hXt hJt hcB hR
  refine ⟨δ / 2, half_pos hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  set f : ℕ → ℝ × ℝ → ℝ := fun k ↦ ω.floerEnergyDensity Ks Kt (u k)
  have hf0 (k : ℕ) (y : ℝ × ℝ) : 0 ≤ f k y := floerEnergyDensity_nonneg hω (hJt y _) (hfl k y)
  -- The energy densities are `1`-periodic in `t`.
  have hfk (k : ℕ) (s t : ℝ) : f k (s, t + 1) = f k (s, t) := by
    have hu1 : (fun w ↦ u k (w + ((0 : ℝ), (1 : ℝ)))) = u k :=
      funext fun ⟨s, t⟩ ↦ by simpa using hper k s t
    have hKs1 : (fun w ↦ Ks (w + ((0 : ℝ), (1 : ℝ)))) = Ks :=
      funext fun ⟨s, t⟩ ↦ by simpa using hKsper s t
    have hKt1 : (fun w ↦ Kt (w + ((0 : ℝ), (1 : ℝ)))) = Kt :=
      funext fun ⟨s, t⟩ ↦ by simpa using hKtper s t
    have h := ω.floerEnergyDensity_comp_add_right Ks Kt (u k) ((0 : ℝ), (1 : ℝ)) (s, t)
    rw [hKs1, hKt1, hu1] at h
    simpa using h.symm
  -- The energy over the unit disc about each integer point is at most `2 * E₀`, so the windows
  -- apply to every subsequence; they are assembled into one subsequence on the cylinder.
  have hE2 (k : ℕ) (m : ℤ × ℤ) : ∫ z in ball ((m.1 : ℝ), (m.2 : ℝ)) 1, f k z ≤ 2 * E₀ :=
    setIntegral_ball_intCast_le_two_mul_of_periodic (μ := volume) (hf0 k) (hfk k) (hint k) (hE k)
      (m.1 : ℝ) m.2
  obtain ⟨φ, Z, w, hφ, hZ, hcard, hconc, hbd, -, hlim⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic (F := fun k ↦ e ∘ u k)
      hδ hf0 hfk hint hE (fun k s t ↦ by simp [hper])
      (fun k ↦ continuous_floerEnergyDensity_of_contDiffOn_inChartAt hXs hXt
        ((hu k).of_le (by norm_num))) fun m ψ _ ↦ by
        obtain ⟨φ, Z, v, hφ, hconc, hbd, hlim⟩ := hwin (u := fun k ↦ u (ψ k)) (fun k ↦ hu _)
          (fun k ↦ hfl _) (fun k ↦ hE2 _) m
        exact ⟨φ, hφ, Z, v, hconc, hbd, hlim⟩
  -- The limit is read back in `M` through `e`; as a pointwise limit it has period one in `t`.
  have hec : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have hw : ContinuousOn w {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} :=
    hlim.continuousOn (Frequently.of_forall fun n ↦ (hec.comp (hu (φ n)).continuous).continuousOn)
  obtain ⟨v, hv, -, hev, hpt⟩ := isCompact_univ.exists_tendsto_of_tendsto_comp hec.continuousOn
    he_inj.injOn (fun _ _ ↦ .of_forall fun _ ↦ mem_univ _) hw fun z hz ↦ hlim.tendsto_at hz
  have : T2Space M := .of_injective_continuous he_inj hec
  have : Nonempty M := ⟨u 0 0⟩
  have hvv : EqOn (fun y ↦ limUnder atTop fun n ↦ u (φ n) y) v
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := fun y hy ↦ (hpt y hy).limUnder_eq
  refine ⟨φ, Z, fun y ↦ limUnder atTop fun n ↦ u (φ n) y, hφ, hZ, by linarith,
    fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦ (half_le_self hδ.le).trans hn, hbd,
    hv.congr hvv, fun s t ↦ by simp only [hper], hlim.congr_right fun y hy ↦ ?_,
    fun y hy ↦ hvv hy ▸ hpt y hy⟩
  simp only [comp_apply, hvv hy]
  exact (hev hy).symm

/-- **Floer cylinders in a closed manifold with doubly periodic data converge off finitely many
bubbling points.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let
`e : M → F` be an injective differentiable map into a normed space, and let `K = K_s ds + K_t dt`
and `J(z, x)` be invariant under the translations of the domain by the integer points `(m, n)`.
Let `J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every
point, be `C²`, with `J(z, x)` tamed by `ω`, uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` at most
`B`. There is a threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be `C³`
solutions of the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, of period one in `t` (that
is, maps on the cylinder `ℝ × S¹`), with integrable Floer energy density over the strip
`ℝ × [0, 1)` and Floer energy `∫_{ℝ × [0, 1)} ω(∂ₛuₖ - X_{K_s}, ∂ₜuₖ - X_{K_t}) ≤ E₀`. Then there
are a subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period
one in `t`, continuous off the translates `Z + (0, n)` of `Z`, such that along `φ`

* every disc about a point of `Z` eventually carries Floer energy at least `δ`;
* the energy densities are uniformly bounded on every compact set disjoint from the translates
  of `Z`;
* the solutions converge to `v` off the translates of `Z`, locally uniformly after applying `e`
  and pointwise in `M`.

No condition is put on the images of the solutions. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_periodic
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hKsper : ∀ (m n : ℤ) z, Ks (z + ((m : ℝ), (n : ℝ))) = Ks z)
    (hKtper : ∀ (m n : ℤ) z, Kt (z + ((m : ℝ), (n : ℝ))) = Kt z)
    (hJper : ∀ (m n : ℤ) z, J (z + ((m : ℝ), (n : ℝ))) = J z) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  exact exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_ball_add_int hω he
    he_inj hJ hXs hXt hJt (fun s t ↦ by simpa using hKsper 0 1 (s, t))
    (fun s t ↦ by simpa using hKtper 0 1 (s, t)) (R := {0})
    (fun _ _ ↦ ⟨c, hc, B, fun z _ x ↦ ⟨hJc z x, hBs z x, hBt z x⟩⟩)
    fun m ↦ ⟨0, Finset.mem_singleton_self _, fun z _ ↦ by
      simp [hKsper, hKtper, hJper, Prod.mk_zero_zero]⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- The data `J_t` and `H_t dt` of a Floer cylinder, read in the chart at `α` as functions of
`(s, t)`, are `C²`. -/
theorem contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
    (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (α : M) :
    ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target) ∧
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target) := by
  have hp : ContDiff ℝ 2 fun p : (ℝ × ℝ) × E ↦ (p.1.2, p.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨?_, hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ (hH.comp
    ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α⟩
  rw [funext (Floer.almostComplexInChartAt_comp (I := I) (α := α) (J := J) Prod.snd)]
  exact (hJ α).comp hp.contDiffOn fun p hp ↦ ⟨mem_univ _, hp.2⟩

/-- **Floer trajectories in a closed manifold converge off finitely many bubbling points.** Let `ω`
be a nondegenerate two-form on a compact boundaryless manifold `M`, let `H` be a `C³` Hamiltonian
of period one in time, and let `J_t(x)` be almost complex structures on the tangent spaces of `M`,
of period one in `t`, tamed by `ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective
`C¹` map into a normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the
following property. Let `uₖ : ℝ × ℝ → M` be `C³` solutions of the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t` (that is, Floer cylinders
`ℝ × S¹ → M`), with integrable Floer energy density over the strip `ℝ × [0, 1)` and Floer energy
over it at most `E₀`. Then there are a subsequence `φ`, a finite set `Z` in the strip with
`#Z * δ ≤ E₀`, and a map `v` of period one in `t`, continuous off the translates `Z + (0, n)` of
`Z`, such that along `φ` every disc about a point of `Z` eventually carries Floer energy at least
`δ`, the energy densities are uniformly bounded on every compact set disjoint from the translates
of `Z`, and the solutions converge to `v` off the translates of `Z`, locally uniformly after
applying `e` and pointwise in `M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- The data `J_t`, `H_t dt` as functions of `(s, t)`, read in the charts of `M`.
  have hJ' (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical hH hJ α).1
  have hX (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical hH hJ α).2
  -- One tameness constant serves the circle `{0} × [0, 1]`, hence every `t` by periodicity.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le
    (J := fun z : ℝ × ℝ ↦ J z.2) (isCompact_singleton.prod (isCompact_Icc (a := 0) (b := 1)))
    isCompact_univ (fun α _ ↦ (hJ' α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun z _ x _ ↦ hJt z.2 x) he
  have hJc' (z : ℝ × ℝ) (x : M) (v : TangentSpace I x) :
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z.2 x v) := by
    obtain ⟨t, ht, heq⟩ := hJper.exists_mem_Ico₀ one_pos z.2
    rw [heq]
    exact hJc (0, t) ⟨rfl, Ico_subset_Icc_self ht⟩ x (mem_univ x) v
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le
    (hH.of_le (by norm_num)) hHper he
  have hBs (x : M) : ‖mvfderiv I e x (ω.hamiltonianVectorField (fun _ ↦ 0) x)‖ ≤ max B 0 := by
    rw [hamiltonianVectorField_const, Pi.zero_apply, map_zero, norm_zero]
    exact le_max_right B 0
  exact exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_periodic
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) hω
    (he.mdifferentiable one_ne_zero) he_inj hJ'
    (fun α ↦ by rw [hamiltonianVectorFieldInChartAt_zero]; exact contDiffOn_const) hX
    (fun z ↦ hJt z.2) hc hJc' (B := max B 0) (fun _ ↦ hBs)
    (fun z x ↦ (hB z.2 x).trans (le_max_left _ _)) (fun _ _ _ ↦ rfl)
    (fun _ n z ↦ by simpa using hHper.int_mul n z.2)
    (fun _ n z ↦ by simpa using hJper.int_mul n z.2)

/-- The integer point of the real axis about which the data of a cylinder, independent of `s` for
`s ≤ a` and for `s ≥ b`, are read on the unit disc about `(m, n)`: `m` itself, moved to the end
`⌊a⌋ - 1` or `⌈b⌉ + 1` of the segment between them when it lies beyond that end. -/
private def endWindowIndex (a b : ℝ) (m : ℤ) : ℤ :=
  if m < ⌊a⌋ - 1 then ⌊a⌋ - 1 else if ⌈b⌉ + 1 < m then ⌈b⌉ + 1 else m

private theorem endWindowIndex_mem (a b : ℝ) (m : ℤ) :
    endWindowIndex a b m ∈ Finset.Icc (min (⌊a⌋ - 1) (⌈b⌉ + 1)) (max (⌊a⌋ - 1) (⌈b⌉ + 1)) := by
  rw [Finset.mem_Icc]
  unfold endWindowIndex
  split_ifs <;> omega

/-- Data on the plane of period one in `t`, and independent of `s` for `s ≤ a` and for `s ≥ b`,
take on the unit disc about an integer point `(m, n)` the values they take on the unit disc about
`(endWindowIndex a b m, 0)`. -/
private theorem apply_add_eq_apply_add_endWindowIndex {X : Type*} {f : ℝ × ℝ → X} {a b : ℝ}
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) (ha : ∀ s t, s ≤ a → f (s, t) = f (a, t))
    (hb : ∀ s t, b ≤ s → f (s, t) = f (b, t)) (m : ℤ × ℤ) {z : ℝ × ℝ}
    (hz : z ∈ ball (0 : ℝ × ℝ) 1) :
    f (z + ((m.1 : ℝ), (m.2 : ℝ))) = f (z + ((endWindowIndex a b m.1 : ℝ), ((0 : ℤ) : ℝ))) := by
  have hz1 : |z.1| < 1 := by
    simpa [Real.norm_eq_abs] using (norm_fst_le z).trans_lt (mem_ball_zero_iff.1 hz)
  obtain ⟨hl, hr⟩ := abs_lt.1 hz1
  -- Integer translations in `t` do not change the data.
  have ht (s : ℝ) (n : ℤ) (t : ℝ) : f (s, t + n) = f (s, t) := by
    simpa using (show Periodic (fun t ↦ f (s, t)) 1 from fun t ↦ hper s t).int_mul n t
  obtain ⟨x, y⟩ := z
  simp only [Prod.mk_add_mk, Int.cast_zero, add_zero, ht] at hl hr ⊢
  unfold endWindowIndex
  split_ifs with h₁ h₂
  · -- Both points lie in the part `s ≤ a`.
    have hm : (m.1 : ℝ) ≤ ⌊a⌋ - 2 := by exact_mod_cast (by omega : m.1 ≤ ⌊a⌋ - 2)
    rw [ha (x + m.1) y (by linarith [Int.floor_le a]),
      ha (x + ((⌊a⌋ - 1 : ℤ) : ℝ)) y (by push_cast; linarith [Int.floor_le a])]
  · -- Both points lie in the part `s ≥ b`.
    have hm : (⌈b⌉ : ℝ) + 2 ≤ m.1 := by exact_mod_cast (by omega : ⌈b⌉ + 2 ≤ m.1)
    rw [hb (x + m.1) y (by linarith [Int.le_ceil b]),
      hb (x + ((⌈b⌉ + 1 : ℤ) : ℝ)) y (by push_cast; linarith [Int.le_ceil b])]
  · rfl

/-- **Floer cylinders in a closed manifold with data independent of `s` near the ends converge off
finitely many bubbling points.** Let `ω` be a nondegenerate two-form on a compact boundaryless
manifold `M`. Let `K = K_s ds + K_t dt` have `C³` components and let `J(z, x)` be almost complex
structures tamed by `ω` and `C²` in the charts of `M`, all of period one in `t` and independent of
`s` for `s ≤ a` and for `s ≥ b`: there they are the data at `(a, t)` and at `(b, t)`. The
continuation homotopy between two Floer data is such a datum, with `a = 0` and `b = 1`. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a
threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be `C³` solutions of the Floer
equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, of period one in `t`, with integrable Floer energy
density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period one in
`t`, continuous off the translates `Z + (0, n)` of `Z`, such that along `φ` every disc about a point
of `Z` eventually carries Floer energy at least `δ`, the energy densities are uniformly bounded on
every compact set disjoint from the translates of `Z`, and the solutions converge to `v` off the
translates of `Z`, locally uniformly after applying `e` and pointwise in `M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) :
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α K) (univ ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt) α
  -- On every closed unit disc the structures are uniformly tame and the vector fields bounded.
  have hcB (r : ℤ × ℤ) : ∃ c > 0, ∃ B, ∀ z ∈ closedBall ((r.1 : ℝ), (r.2 : ℝ)) 1, ∀ x,
      (∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B := by
    have hD := isCompact_closedBall ((r.1 : ℝ), (r.2 : ℝ)) 1
    obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le hD isCompact_univ
      (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun z _ x _ ↦ hJt z x) he
    obtain ⟨Bs, hBs⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD
      he fun _ _ _ ↦ hKs.contMDiffAt.of_le (by norm_num)
    obtain ⟨Bt, hBt⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD
      he fun _ _ _ ↦ hKt.contMDiffAt.of_le (by norm_num)
    exact ⟨c, hc, max Bs Bt, fun z hz x ↦ ⟨hJc z hz x (mem_univ x),
      (hBs z hz x).trans (le_max_left _ _), (hBt z hz x).trans (le_max_right _ _)⟩⟩
  -- The windows are read about the finitely many integer points of the real axis between the
  -- ends, moved there by `endWindowIndex`.
  exact exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_ball_add_int hω
    (he.mdifferentiable one_ne_zero) he_inj hJ (hX hKs) (hX hKt) hJt hKsper hKtper
    (R := Finset.Icc (min (⌊a⌋ - 1) (⌈b⌉ + 1)) (max (⌊a⌋ - 1) (⌈b⌉ + 1)) ×ˢ {0})
    (fun r _ ↦ hcB r) fun m ↦ ⟨(endWindowIndex a b m.1, 0),
      Finset.mem_product.2 ⟨endWindowIndex_mem a b m.1, Finset.mem_singleton_self _⟩,
      fun z hz ↦ ⟨apply_add_eq_apply_add_endWindowIndex hKsper hKsa hKsb m hz,
        apply_add_eq_apply_add_endWindowIndex hKtper hKta hKtb m hz,
        apply_add_eq_apply_add_endWindowIndex hJper hJa hJb m hz⟩⟩

end IsNondegenerate

end TauCeti.SmoothTwoForm
