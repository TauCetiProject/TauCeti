/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Finite
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Global
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# The pair of pants at the long-neck end of the capping families: energy and end orbits

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. As `L → ∞` the capped cylinder breaks into the pair of
pants and the inserted plane. In a closed manifold `M`, when the structures agree on the truncations
with one structure `J` on `S` that is cylindrical on the three ends, two compactness statements for
the pair-of-pants piece are known:

* a subsequence converges in `C⁰` on `S` off a *finite* set `Z` of bubbling points, with
  `#Z * δ ≤ E₀` for a threshold `δ > 0` depending only on the data (the theorem
  `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_pairOfPants` in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Finite`);
* for smooth solutions, a subsequence converges in `C¹` off a set of bubbling points that is only
  known to meet each compact subset of `S` in finitely many points, to a Floer pair of pants whose
  energy is at most the energy bound `E₀` of the solutions
  (`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_pants`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Global`).

This file puts the two together along one subsequence, and deduces that the limit breaks off a
periodic orbit of `H_r` at each of the three ends `r` of `S`, the end `q` at which the neck was
inserted included.

* **One subsequence.** Apply the finite theorem, then the `C¹` theorem to the subsequence it gives.
  The second set `Z'` of bubbling points lies in the finite set `Z` of the first: near a point of
  `S \ Z` the energy densities of the pair-of-pants data are eventually bounded, while at a point of
  `Z'` energy of the pair-of-pants data concentrates on the interiors of the truncations
  `S_{(Lₖ - 2)/2}`, which eventually contain every small disc about the point; energy that
  concentrates at a point of measure zero forces the densities to blow up there
  (`TauCeti.not_forall_eventually_le_setIntegral_ball_of_eventually_eqOn`). So the limit is a `C¹`
  Floer pair of pants off the finite set `Z`, of energy on `S \ Z` at most `E₀`. This is
  `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_pairOfPants`.
* **The orbits at the ends.** The pair-of-pants datum is `H_r(t) dt` beyond the height `2` on each
  end `r` (`TauCeti.Floer.pairOfPantsPerturbation_eq_smul_endAngularForm`), where `J` is the end
  structure `J_r(t)`. A `C¹` finite-energy Floer solution of such data off finitely many points
  breaks off a periodic orbit at each end (the theorem
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset` in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset`): there are an orbit `y_r` of `H_r`
  and heights `s_n → ∞` such that the end loops `t ↦ v(φ_r(±s_n, t))` converge to `y_r`. For the
  limit at the long-neck end this is
  `exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_capping_pairOfPants`.
* **Convergence along the whole ends.** For `C⁴` Hamiltonians, structures `J` that are `C³` in the
  charts of `M` and nondegenerate orbits, the `C¹` limit is `C³` off `Z` by elliptic regularity, and
  the end loops converge, as `s → ∞`, to a single orbit along each whole end (the theorem
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset` in the same
  namespace, in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed`). For the limit at the
  long-neck end this is
  `exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_capping_pairOfPants`.

These are the asymptotic orbits of the pair-of-pants level of the limit configuration. Nothing here
links them to the orbits at which the Floer cylinders that break off along the neck begin; those
cylinders, the orbit at the end of the inserted plane and the bubbles at the points of `Z` are not
treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for the limit on the pair of pants at the
long-neck end of a capping family:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_pairOfPants`: `C¹`
  convergence off finitely many bubbling points to a Floer pair of pants of finite energy.
* `exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_capping_pairOfPants`: the
  limit breaks off an orbit at each end.
* `exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_capping_pairOfPants`: for
  nondegenerate orbits, the limit converges to a single orbit along each whole end.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold ENNReal NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

/-- **No energy concentrates on the truncations where the densities are bounded.** Let `Lₖ → ∞`,
and let the functions `gₖ` be eventually bounded above on a neighbourhood of a point `z` of
`S = ℂ ∖ {0, 1}`. Then for no `δ > 0` does every disc about `z` eventually carry an integral of
`gₖ` at least `δ` over its part in the interior of the truncation `S_{(Lₖ - 2)/2}`. -/
private theorem not_forall_eventually_le_setIntegral_ball_inter_truncation {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {g : ℕ → ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 z) {A : ℝ}
    (hbd : ∀ᶠ k in atTop, ∀ w ∈ N, g k w ≤ A) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ ε > 0, ∀ᶠ k in atTop, δ ≤
      ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2)), g k y := by
  -- A closed disc about `z` lies in `S`, hence eventually in the interiors of the truncations.
  obtain ⟨ρ, hρ, hρS⟩ :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  obtain ⟨-, -, -, hUC, -⟩ := exhaustion_interior_truncation hL
  intro hconc
  refine not_forall_eventually_le_setIntegral_ball_of_eventually_eqOn (μ := volume)
    (Ω := ball z ρ) (e := g) (g := g) hδ
    (by rw [Measure.volume_eq_prod]; exact measure_singleton z)
    ⟨1, one_pos, measure_ball_lt_top.ne⟩ hN (Eventually.of_forall fun _ ↦ eqOn_refl _ _) hbd
    fun ε hε ↦ ?_
  filter_upwards [hconc _ (lt_min hε hρ), hUC _ (isCompact_closedBall z ρ) hρS] with k hk hkU
  -- On the disc of radius `min ε ρ`, inside the truncation, the two domains of integration agree.
  have hsub : ball z (min ε ρ) ⊆
      equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2)) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right ε ρ))).trans hkU
  have heq : ball z ε ∩ ball z ρ = ball z (min ε ρ) := by
    ext y
    simp [lt_min_iff]
  rwa [inter_eq_left.2 hsub, ← heq] at hk

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- **At the long-neck end of a capping family, the limit on the whole pair of pants is a `C¹`
Floer pair of pants of finite energy off finitely many bubbling points.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `Hb` be period-one `C³` Hamiltonians, and let
`K_L` be the capping datum obtained by plumbing the negative plane with Hamiltonian `Hb q` into the
input end `q ∈ {0, 1}` of the pair of pants with Hamiltonians `Hb`, along a neck of length `L`. Let
`J` be structures on the tangent spaces of `M` over the pair of pants `S`, `C²` read in the chart at
every point of `M` and tamed by `ω`, which beyond the height `2` of each end `r`, read in its
positive end chart `φ'_r`, are the end structures `J_r(±t)`: smooth almost complex structures on `M`
tamed by `ω`, of period one in `t` and jointly `C²` on `ℝ × M`. Let `e : M → F` be an injective `C¹`
map into a normed space, such as the Whitney embedding, and over each compact subset of `S` let `J`
be uniformly tame with respect to `e` and the pushforwards through `e` of the Hamiltonian vector
fields of the two components of the pair-of-pants datum of `Hb` be bounded. There is a threshold
`δ > 0` with the following property. Let `uₖ` be smooth maps on the capped cylinder `ℂ ∖ {c_q'}` of
the other input `q'` solving the Floer equation of `K_{Lₖ}` there for structures `Jₖ`, with
`Lₖ > 4`, `Lₖ → ∞` and Floer energy at most `E₀`, and with `Jₖ = J` on the truncation
`S_{(Lₖ - 2)/2}`. Then there are a subsequence `φ`, a finite set `Z ⊆ S` with `#Z * δ ≤ E₀` and a
map `v` such that along `φ`

* every disc about a point of `Z` eventually carries Floer energy of the solutions at least `δ`;
* the energy densities of the pair-of-pants datum of `Hb` along the solutions are eventually bounded
  near every point of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` there, locally uniformly after applying
  `e`, pointwise in `M`, and in `C¹`: in the chart at every `α ∈ M`, the derivatives of the
  coordinate expressions converge locally uniformly where `v` lies in the source of the chart;
* `v` solves on `S \ Z` the Floer equation of the pair-of-pants datum of `Hb` for `J`;
* the energy density of `v` for these data is integrable on `S \ Z`, with energy there at most
  `E₀`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_pairOfPants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y ≤
            E₀ := by
  obtain ⟨δ, hδ, hfin⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_pairOfPants hq
      hHb hHbs hJ hJt hJq hJqp hJqs hJend he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hE ↦ ?_⟩
  -- A subsequence converging off a finite set `Z` of bubbling points.
  obtain ⟨φ, Z, -, hφ, hZS, hcard, hconc, hbd, -, -, -⟩ :=
    hfin hL4 hL (fun k ↦ (hu k).of_le (by norm_cast)) hfl hJΩ hE
  -- A further subsequence converging in `C¹` off a locally finite set `Z'`, with the energy bound.
  have hLφ : Tendsto (fun k ↦ L (φ k)) atTop atTop := hL.comp hφ.tendsto_atTop
  obtain ⟨ψ, Z', v, hψ, hZ'S, -, hconc', -, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_pants hq hHb hHbs hJ hJt
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hJc hB (L := fun k ↦ L (φ k))
      (u := fun k ↦ u (φ k)) (Jk := fun k ↦ Jk (φ k)) (fun k ↦ hL4 _) hLφ (fun k ↦ hu _)
      (fun k ↦ hfl _) (fun k ↦ hJΩ _) (fun k ↦ hE _)
  -- The bubbling points of the second subsequence are bubbling points of the first.
  have hZ'Z : Z' ⊆ ↑Z := fun z hz ↦ by
    by_contra hzZ
    obtain ⟨N, hN, A', hA'⟩ := hbd z ⟨hZ'S hz, hzZ⟩
    obtain ⟨δ', hδ', h⟩ := hconc' z hz
    exact not_forall_eventually_le_setIntegral_ball_inter_truncation
      (hLφ.comp hψ.tendsto_atTop) (hZ'S hz) hN (hψ.tendsto_atTop.eventually hA') hδ' h
  have hsub : thricePuncturedSphereReal \ ↑Z ⊆ thricePuncturedSphereReal \ Z' :=
    sdiff_subset_sdiff_right hZ'Z
  -- The limit has nonnegative energy density on `S \ Z'`, so its energy only drops on `S \ Z`.
  have hv0 : ∀ y ∈ thricePuncturedSphereReal \ Z', 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y :=
    fun y hy ↦ floerEnergyDensity_nonneg hω (hJt y hy.1 (v y)) (hvfl y hy)
  have hS'm : MeasurableSet (thricePuncturedSphereReal \ Z') :=
    isOpen_thricePuncturedSphereReal.measurableSet.diff (Z.finite_toSet.subset hZ'Z).measurableSet
  refine ⟨fun n ↦ φ (ψ n), Z, v, hφ.comp hψ, hZS, hcard,
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε),
    fun y hy ↦ (hbd y hy).imp fun N ⟨hN, A', hA'⟩ ↦ ⟨hN, A', hψ.tendsto_atTop.eventually hA'⟩,
    hvC1.mono hsub, hlim.mono hsub, fun y hy ↦ hpt y (hsub hy),
    fun α ↦ (hdconv α).mono (inter_subset_inter_left _ hsub),
    fun y hy ↦ hvfl y (hsub hy), hvint.mono_set hsub,
    (setIntegral_mono_set hvint (ae_restrict_of_forall_mem hS'm hv0)
      hsub.eventuallySubset).trans hvE⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- On the end `r`, beyond the height `2`, the structure `J` is the end structure `J_r(t)`, read in
the end chart `φ_r(±s, t)`. -/
private theorem eq_almostComplexStructureAt_of_endChart
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (r : Puncture) (s t : ℝ) (x : M) (hs : 2 ≤ s) :
    J (endChart r (r.endSign * s, t)) x = (Jq r t).almostComplexStructureAt x := by
  rw [endChart_eq_positiveEndChart, hJend r _ hs, endSign_mul_endSign_mul]

/-- **At the long-neck end of a capping family, the limit on the whole pair of pants breaks off a
periodic orbit at each end.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_pairOfPants`, and for `e`
with injective differential into a finite-dimensional normed space, there is a threshold `δ > 0`
such that every sequence of solutions as there has a subsequence with all the conclusions of that
theorem, whose limit `v` on `S \ Z` also breaks off a `1`-periodic orbit of `Hb r` at each of the
three ends `r` of `S`: there are heights `s_n → ∞` such that the loops `t ↦ v(φ_r(±s_n, t))`
converge to the orbit, pointwise in `M` and uniformly after applying `e`. At the end `q` this is an
orbit of the Hamiltonian `Hb q` of the neck along which the inserted plane breaks off. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_capping_pairOfPants
    [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y ≤
            E₀ ∧
        ∀ r, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
          ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart r (r.endSign * s n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart r (r.endSign * s n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_pairOfPants hq hHb
      hHbs hJ hJt hJq hJqp hJqs hJend he he_inj hJc hB
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    h hL4 hL hu hfl hJΩ hE
  refine ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE,
    fun r ↦ ?_⟩
  -- Beyond the height `2` on the end `r` the structure is the end structure, uniformly tame since
  -- the circles of the end are compact in `S`, and the datum is `Hb r (t) dt`.
  have hJe := eq_almostComplexStructureAt_of_endChart hJend r
  obtain ⟨c, hc, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  obtain ⟨y, hy, -, hys⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset r (T₀ := 2)
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hHb r)
      ((hHbs r).of_le (by norm_num)) he isCompact_univ he_inj.injOn (fun x _ ↦ hde x) hvC1
      (fun _ _ ↦ mem_univ _) hJe hc (fun t x _ w ↦ hJqc t x w) hvfl hvint.lintegral_lt_top.ne
  exact ⟨y, hy, hys⟩

/-- **At the long-neck end of a capping family, the limit on the whole pair of pants converges to an
orbit along each whole end.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_pairOfPants`, with
structures `J` that are `C³` read in the chart at every point of `M` over `S`, Hamiltonians `Hb r`
of class `C⁴`, every `1`-periodic orbit of every `Hb r` nondegenerate, and `e` with injective
differential into a finite-dimensional normed space, there is a threshold `δ > 0` such that every
sequence of solutions as there has a subsequence with all the conclusions of that theorem, whose
limit `v` on `S \ Z` also converges along each whole end to a single orbit: for every end `r` there
is a `1`-periodic orbit `y` of the Hamiltonian vector field of `Hb r` such that the loops
`t ↦ v(φ_r(±s, t))` converge to `y` as `s → ∞`, pointwise in `M` and uniformly after applying `e`.

So the pair-of-pants level of the limit configuration at the long-neck end has well-defined
asymptotic orbits at its three ends, independent of any sequence of heights. -/
theorem exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_capping_pairOfPants
    [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    (hnd : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 0 1) (y 0))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y ≤
            E₀ ∧
        ∀ r, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart r (r.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart r (r.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_pairOfPants hq hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJq hJqp
      hJqs hJend he he_inj hJc hB
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    h hL4 hL hu hfl hJΩ hE
  refine ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE,
    fun r ↦ ?_⟩
  have hSZ (α : M) : (thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target := prod_mono sdiff_subset subset_rfl
  -- The components of the pair-of-pants datum are `C⁴` on `S × M`, so their Hamiltonian vector
  -- fields are `C³` in the charts of `M`.
  have hX (w : ℂ) (α : M) : ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x w)
      ((thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 3)
      (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs hz x w) α).mono (hSZ α)
  -- Beyond the height `2` on the end `r` the structure is the end structure, uniformly tame since
  -- the circles of the end are compact in `S`, and the datum is `Hb r (t) dt`.
  have hJe := eq_almostComplexStructureAt_of_endChart hJend r
  obtain ⟨c, hc, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset r
    (T₀ := 2) (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hHb r)
    ((hHbs r).of_le (by norm_num)) hJe
    (contDiffOn_almostComplexInChartAt_of_endChart (n := 2) (fun α ↦ (hJ α).of_le (by norm_num))
      hJe)
    he he_inj hde hc (fun t x w ↦ hJqc t x w) (hnd r) (fun α ↦ (hJ α).mono (hSZ α)) (hX 1)
    (hX Complex.I) hvC1 hvfl hvint.lintegral_lt_top.ne

end TauCeti.SmoothTwoForm.IsNondegenerate
