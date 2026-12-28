/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limits at the long-neck end of the capping families are Floer solutions

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input: the points which are the capped puncture `c_q` or lie
in `ℂ ∖ {0, 1}`. As `L → ∞` the capped cylinder breaks into the pair of pants and the inserted
plane. In a closed manifold `M`, solutions `uₖ` of bounded energy for neck lengths `Lₖ` which grow
with the windows have a subsequence which converges off finitely many bubbling points on a compact
window of the pair of pants and, read through the plumbing charts `ψ_{Lₖ}`, on a compact window of
the inserted plane (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_longNeck`, of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck`).

This file proves that for smooth solutions the limits are Floer solutions of the two pieces into
which the capped cylinder breaks, and that the convergence holds in `C¹`: the derivatives of the
coordinate expressions in every chart of `M` converge locally uniformly.

* **The pair of pants.** On a window of the truncation `S_R`, once `Lₖ ≥ R + 2`, the capping datum
  is the pair-of-pants datum of the `H_q`
  (`TauCeti.Floer.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation`), so the limit `v` solves
  the Floer equation of `TauCeti.Floer.pairOfPantsPerturbation H` off its bubbling points.
* **The inserted plane.** On a window of the plane outside the circle `s_∞ = -Lₖ/2` of its end,
  `uₖ ∘ ψ_{Lₖ}` solves the Floer equation of the negative plane datum of `H_q` (in the namespace
  `TauCeti.SmoothTwoForm`,
  `isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf`), so the
  limit `v'` solves that equation off its bubbling points. The window may contain the pole `0` of
  the plane, where the capping fills in the puncture.

On each piece the data no longer depend on `Lₖ`, so the elliptic `C¹` convergence theorem for
fixed data applies
(`IsNondegenerate.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn`, in the
namespace `TauCeti.SmoothTwoForm`, of `TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling`),
with the uniform bounds on the energy densities off the bubbling points supplied by the
compactness theorems. A limit must be a Floer solution before the theorems on the convergence of
its ends to periodic orbits and on the removal of its punctures can be applied to it.

The energy of the limits, the bubbles at the bubbling points and the Floer cylinders that break off
along the neck are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_pants`: on a
  compact window of the pair of pants, the limit is a `C¹` solution of the pair-of-pants datum off
  its bubbling points, and the convergence holds in `C¹`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_plane`: the same on
  a compact window of the inserted plane, for the negative plane datum of `H_q`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_longNeck`: both
  along a single subsequence.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Complex Filter Function Metric Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- **The pair-of-pants piece at the long-neck end of a capping family is a Floer solution.**
Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_pants`, with a compact
window `D` of the truncation `S_R` of the pair of pants and structures `J` which are `C²` read in
the chart at every point of `M` over `S = ℂ ∖ {0, 1}`, there is a threshold `δ > 0` with the
following property. Let `uₖ` be smooth maps on the capped cylinder solving the Floer equation of
the capping datum `K_{Lₖ}` there for structures `Jₖ`, with Floer energy at most `E` and neck lengths
`Lₖ ≥ R + 2`, and let `Ω ⊆ D` be open, with `Jₖ = J` there. Then there are a subsequence and a
finite set `Z ⊆ Ω` with `#Z * δ ≤ E` such that, along the subsequence,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `Ω \ Z`;
* the solutions converge on `Ω \ Z` to a map `v` which is `C¹` there, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ uₖ` converge to the derivative of `extChartAt I α ∘ v` locally uniformly on the
  open set of points of `Ω \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation of the pair-of-pants datum of `Hb` on `Ω \ Z` for `J`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_pants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R : ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, R + 2 ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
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
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A) ∧
        ∃ v : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          ∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_pants hq hHb
      hHbs hD hDT hJ hJt he he_inj hc hJc hBs hBt
  refine ⟨δ, hδ, fun Ω L u Jk E₀ hΩ hΩD hLR hu hfl hJΩ hE ↦ ?_⟩
  obtain ⟨φ, hφ, Z, hZΩ, hZE, hconc, hbd, v, hv, hconv, hpt⟩ :=
    h0 hΩ hΩD hLR (fun k ↦ (hu k).of_le (by norm_cast)) hfl hJΩ hE
  have hSS : Ω \ ↑Z ⊆ thricePuncturedSphereReal :=
    sdiff_subset.trans fun z hz ↦ truncation_subset R (hDT (hΩD hz))
  -- On `S` the pair-of-pants datum is `C²` jointly in the domain and target points, so its
  -- Hamiltonian vector fields are `C¹` in every chart.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1)
    (fun z (hz : z ∈ Ω \ ↑Z) x ↦ (contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs (hSS hz) x
      w).of_le (by norm_num)) α
  obtain ⟨hvC1, hdconv, hvfl⟩ := hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn
    (hΩ.sdiff Z.finite_toSet.isClosed) isCompact_univ
    (fun α _ ↦ ((hJ α).mono (prod_mono hSS subset_rfl)).of_le one_le_two)
    (fun α _ ↦ hX 1 α) (fun α _ ↦ hX Complex.I α)
    (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn
    (fun z hz ↦ hJt z (hΩD hz.1)) (fun n ↦ (hu (φ n)).mono fun z hz ↦ Or.inr (hSS hz))
    (fun _ ↦ mapsTo_univ _ _)
    -- On the truncation `S_R` the capping datum is the pair-of-pants datum of `Hb`.
    (fun n z hz ↦ hJΩ (φ n) z hz.1 ▸ ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation
      (Ha := Pi.single inf (Hb q)) (Hb := Hb) (q := q) hq (by simp) (hLR (φ n))
      (u (φ n)) (hDT (hΩD hz.1)) ▸ hfl (φ n) z (Or.inr (hSS hz)))
    hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, Z, hZΩ, hZE, hconc, hbd, v, hvC1, hconv, hpt, fun α ↦ hdconv α (mem_univ α),
    hvfl⟩

/-- **The plane piece at the long-neck end of a capping family is a Floer solution.** Under the
hypotheses of `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_plane`,
with a compact window `D'` of the inserted plane inside the disc `‖w‖ ≤ 2 exp (2πρ)`, contained in
an open set `U'` on which structures `J'` are `C²` read in the chart at every point of `M`, there
is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps on the capped cylinder
solving the Floer equation of the capping datum `K_{Lₖ}` there for structures `Jₖ`, with Floer
energy at most `E` and neck lengths `Lₖ > 4` with `Lₖ ≥ 2ρ`, and let `Ω' ⊆ D'` be open, with
`Jₖ ∘ ψ_{Lₖ} = J'` there, for the plumbing charts `ψ_{Lₖ}` of the end `q`. Then there are a
subsequence and a finite set `Z' ⊆ Ω'` with `#Z' * δ ≤ E` such that, along the subsequence, the
maps `uₖ ∘ ψ_{Lₖ}` concentrate energy at least `δ` at every point of `Z'`, have energy densities
uniformly bounded on every compact subset of `Ω' \ Z'`, and converge on `Ω' \ Z'` to a map `v'`
which is `C¹` there, locally uniformly after applying `e`, pointwise in `M` and in `C¹` in every
chart of `M`; and `v'` solves the Floer equation of the negative plane datum of `Hb q` on
`Ω' \ Z'` for `J'`. The window `D'` may contain the pole `0` of the plane. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_plane
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {ρ : ℝ}
    {U' D' : Set (ℝ × ℝ)} (hU' : IsOpen U') (hD' : IsCompact D') (hD'U' : D' ⊆ U')
    (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hBt : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω' → Ω' ⊆ D' → (∀ k, 4 < L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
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
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z' : Finset (ℝ × ℝ), ↑Z' ⊆ Ω' ∧ Z'.card * δ ≤ E₀ ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω', ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω' \ ↑Z' → ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y ≤ A) ∧
        ∃ v' : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
            (Ω' \ ↑Z') ∧
          (∀ z ∈ Ω' \ ↑Z',
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) z) atTop
              (𝓝 (v' z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
            (fderiv ℝ (extChartAt I α ∘ v')) atTop
            ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
          ∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
            (ω.perturbedMFDeriv
              (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x
                Complex.I)
              v' y).toLinearMap := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_plane hq hHb
      hHbs hU' hD' hD'U' hD'ρ hJ' hJ't he he_inj hc hJ'c hBs hBt
  refine ⟨δ, hδ, fun Ω' L u Jk E₀ hΩ' hΩ'D hL4 hLρ hu hfl hJΩ' hE ↦ ?_⟩
  obtain ⟨φ, hφ, Z', hZΩ', hZE', hconc, hbd, v', hv', hconv, hpt⟩ :=
    h0 hΩ' hΩ'D hL4 hLρ (fun k ↦ (hu k).of_le (by norm_cast)) hfl hJΩ' hE
  have hSD : Ω' \ ↑Z' ⊆ D' := sdiff_subset.trans hΩ'D
  -- The window `D'` lies outside the circle `s_∞ = -Lₖ/2`, and `ψₖ` carries it into the capped
  -- cylinder.
  have hwL (k : ℕ) (w : ℝ × ℝ) (hw : w ∈ D') :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L k / 2 :=
    endSign_mul_re_endCoord_inf_le (by linarith [hL4 k]) (hLρ k) (hD'ρ w hw)
  have hψP (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D') :=
    equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith [hL4 k])
      (hwL k w hw)
  -- The plane datum is `C²` on the whole plane, including the pole, so its Hamiltonian vector
  -- fields are `C¹` in every chart.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1)
    (U := Ω' \ ↑Z') (fun _ _ _ ↦ (contMDiff_negativePlanePerturbation_apply (hHb q)
      ((hHbs q).of_le (by norm_num)) w).contMDiffAt) α
  obtain ⟨hvC1, hdconv, hvfl⟩ := hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn
    (hΩ'.sdiff Z'.finite_toSet.isClosed) isCompact_univ
    (fun α _ ↦ ((hJ' α).mono (prod_mono (hSD.trans hD'U') subset_rfl)).of_le one_le_two)
    (fun α _ ↦ hX 1 α) (fun α _ ↦ hX Complex.I α)
    (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn
    (fun w hw ↦ hJ't w (hSD hw))
    (fun n ↦ (hu (φ n)).comp (contDiff_realChart_plumbingMap q (L (φ n))).contMDiff.contMDiffOn
      fun w hw ↦ hψP (φ n) (hSD hw))
    (fun _ ↦ mapsTo_univ _ _) (fun n w hw ↦ by
      -- `uₖ ∘ ψₖ` solves the Floer equation of the plane datum.
      have h := hfl (φ n) _ (hψP (φ n) (hSD hw))
      rw [hJΩ' (φ n) w hw.1] at h
      exact ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf
        hq hHb (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 (φ n)) (hwL (φ n) w (hSD hw))
        (((hu (φ n)).contMDiffAt ((isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one
          q).mem_nhds (hψP (φ n) (hSD hw)))).mdifferentiableAt (by norm_num)) h)
    hbd hv' (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, Z', hZΩ', hZE', hconc, hbd, v', hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- **The limits at the long-neck end of a capping family are Floer solutions.** Combine the
settings of `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_pants`,
with a compact window `D` of the truncation `S_R` of the pair of pants, and of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_plane`, with a compact
window `D'` of the inserted plane. There is a threshold `δ > 0` with the following property. Let
`uₖ`, `Ω` and `Ω'` be as there. Then along a single subsequence

* `uₖ` converges on `Ω` off a finite set `Z` with `#Z * δ ≤ E` to a map `v`, which is `C¹` on
  `Ω \ Z` and solves the Floer equation of the pair-of-pants datum of `Hb` there for `J`;
* `uₖ ∘ ψ_{Lₖ}` converges on `Ω'` off a finite set `Z'` with `#Z' * δ ≤ E` to a map `v'`, which
  is `C¹` on `Ω' \ Z'` and solves the Floer equation of the negative plane datum of `Hb q` there
  for `J'`;

both locally uniformly after applying `e`, pointwise in `M` and in `C¹` in every chart of `M`. As
the necks stretch, the solutions of a capping family thus converge to a Floer solution on the
pair of pants and a Floer solution on the inserted plane, off finitely many bubbling points. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_longNeck
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R ρ : ℝ}
    {D U' D' : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R) (hU' : IsOpen U') (hD' : IsCompact D')
    (hD'U' : D' ⊆ U') (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hB's : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hB't : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ D → IsOpen Ω' → Ω' ⊆ D' →
      (∀ k, 4 < L k) → (∀ k, R + 2 ≤ L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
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
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z Z' : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E₀ ∧
        ↑Z' ⊆ Ω' ∧ Z'.card * δ ≤ E₀ ∧ ∃ v v' : ℝ × ℝ → M,
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
            (Ω' \ ↑Z') ∧
          (∀ z ∈ Ω' \ ↑Z',
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) z) atTop
              (𝓝 (v' z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
            (fderiv ℝ (extChartAt I α ∘ v')) atTop
            ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
          ∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
            (ω.perturbedMFDeriv
              (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x
                Complex.I)
              v' y).toLinearMap := by
  obtain ⟨δ₁, hδ₁, hconv₁⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_pants hq
      hHb hHbs hD hDT hJ hJt he he_inj hc hJc hBs hBt
  obtain ⟨δ₂, hδ₂, hconv₂⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_plane hq
      hHb hHbs hU' hD' hD'U' hD'ρ hJ' hJ't he he_inj hc hJ'c hB's hB't
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Ω Ω' L u Jk E₀ hΩ hΩD hΩ' hΩ'D hL4 hLR hLρ hu hfl hJΩ
    hJΩ' hE ↦ ?_⟩
  -- On the pair of pants.
  obtain ⟨φ, hφ, Z, hZΩ, hZE, -, -, v, hv, hlim, hpt, hdconv, hvfl⟩ :=
    hconv₁ hΩ hΩD hLR hu hfl hJΩ hE
  -- On the inserted plane, along the same subsequence.
  obtain ⟨φ', hφ', Z', hZΩ', hZE', -, -, v', hv', hlim', hpt', hdconv', hvfl'⟩ := hconv₂ hΩ' hΩ'D
    (fun n ↦ hL4 (φ n)) (fun n ↦ hLρ (φ n)) (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n))
    (fun n ↦ hJΩ' (φ n)) fun n ↦ hE (φ n)
  refine ⟨φ ∘ φ', hφ.comp hφ', Z, Z',
    hZΩ, (mul_le_mul_of_nonneg_left (min_le_left δ₁ δ₂) (Nat.cast_nonneg _)).trans hZE,
    hZΩ', (mul_le_mul_of_nonneg_left (min_le_right δ₁ δ₂) (Nat.cast_nonneg _)).trans hZE',
    v, v', hv, hlim.comp_tendsto hφ'.tendsto_atTop,
    fun z hz ↦ (hpt z hz).comp hφ'.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hφ'.tendsto_atTop, hvfl, hv', hlim', hpt', hdconv', hvfl'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
