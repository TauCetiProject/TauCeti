/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Window
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Truncation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Compact

/-!
# Finitely many bubbling points at the long-neck end of the continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the
structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data `G`, `J₁` and a
continuation cylinder on each end. In a closed manifold `M`, the solutions converge on the whole
pair of pants off a set of bubbling points meeting every compact subset of `S` in finitely many
points (`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_pantsContinuation_longNeck` in
the namespace `TauCeti.SmoothTwoForm.Compatible`), but the energy thresholds of that exhaustion
argument depend on the compact set, so it does not bound the number of bubbling points. This file
shows that the set of bubbling points is finite, with at most `(A + ∑ q, (B_q + Δ_q)) / δ` points
for a threshold `δ > 0` depending only on the data, for solutions of topological energy at most
`A`.

As for the capped comparison family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Global`), `S` is covered by
the countably many windows `TauCeti.Floer.longNeckWindow`, each in a truncation `S_T`, whose
thresholds are bounded below, and the windows are glued by the diagonal argument
(`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le`). On `S_T`, once
`T ≤ L_q` on every end, `K_L` and `J_L` are the pair-of-pants data of `G` and `J₁`
(`isComplexLinearMap_perturbedMFDeriv_pantsContinuation_iff_of_mem_truncation` in the namespace
`TauCeti.SmoothTwoForm.Compatible`), which do not depend on `L`.

* **The core.** The points of `S` whose signed longitudinal coordinate on every end is below `4`
  lie in the truncation `S_4`, where the solutions are Floer pairs of pants of `G` and `J₁` once
  every `L_q ≥ 4`, and the compactness theorem in a closed manifold
  (`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset` in the
  namespace `TauCeti.SmoothTwoForm`) applies on the compact truncation.
* **The ends.** On each end `q`, the images of the end windows `endWindow 2 b` under
  `y ↦ φ'_q(y + (m, 0))`. Each lies in some truncation `S_T`; once every `L_q ≥ T`, the translated
  ends `z ↦ uₖ(φ'_q(z + (m, 0)))` solve the cylindrical Floer equation of the end `q` with the
  inner data `G_q`, `J₁ q` on the window, whose threshold of compactness
  (`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_endHamiltonian_of_periodic`
  in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`) does not depend on `m`.

Each window needs every `L_q` large, which `L_q → ∞` gives along every subsequence after
discarding finitely many terms. The energy measures of the diagonal argument are those of the
continuation family on `S`, of total at most `A + ∑ q, (B_q + Δ_q)` by the energy identity of the
family (`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le` in the namespace
`TauCeti.SmoothTwoForm.Compatible`). Near every point of `S` the energy densities of the family and
of the pair of pants of `G` agree once every `L_q` is large, so the concentration of energy found on
the windows for the pair of pants is concentration for the family.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_pairOfPants`
  in the namespace `TauCeti.SmoothTwoForm.Compatible`: as every neck position tends to infinity, a
  subsequence of the solutions converges on the whole pair of pants off a finite set `Z` of
  bubbling points with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)`.

The energy of the limit, its orbits at the ends, the continuation cylinders on the necks, the
Floer cylinders of the inner Hamiltonians that break off between the pair of pants and the necks,
and the bubbles at the bubbling points are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere
open scoped Manifold ENNReal

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {G H : Puncture → ℝ → M → ℝ}
  {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
variable (G H J₁ J₂) in
/-- A solution of the continuation family at the neck positions `L` of topological energy at most
`A`: a `C³` map `u` of `S` solving the Floer equation of `K_L`, `J_L`, whose end loops converge
pointwise to loops `x q`, with integrable Floer energy and symplectic area densities over `S`, and
with `∫_S u^* σ + ∑ q, ±∫₀¹ H_q(t, x q t) dt ≤ A`. -/
private structure IsPantsContinuationSolution (h₀ : σ.Compatible J₀)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (L : Puncture → ℝ) (A : ℝ)
    (u : ℝ × ℝ → M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal
  isComplexLinearMap : ∀ z (hz : z ∈ thricePuncturedSphereReal),
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
      (σ.perturbedMFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
          Complex.I) u z).toLinearMap
  exists_tendsto : ∃ x : Puncture → ℝ → M, (∀ q t, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t))) ∧
    (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A
  integrableOn : IntegrableOn (σ.floerEnergyDensity
    (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I)
    u) thricePuncturedSphereReal
  integrableOn_area : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy of a member of the continuation family.** A solution of topological energy at
most `A` has nonnegative energy density on `S`, and energy at most `A + ∑ q, (B_q + Δ_q)` over every
part of `S`. -/
private theorem floerEnergyDensity_nonneg_and_setLIntegral_le (h₀ : σ.Compatible J₀)
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : Puncture → ℝ} {A : ℝ} {u : ℝ × ℝ → M}
    (hs : IsPantsContinuationSolution G H J₁ J₂ h₀ hJ₁ hJ₂ L A u) :
    (∀ z ∈ thricePuncturedSphereReal, 0 ≤ σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I)
      u z) ∧
      0 ≤ A + ∑ q, (B q + Δ q) ∧ ∀ s ⊆ thricePuncturedSphereReal, ∫⁻ z in s, ENNReal.ofReal
        (σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
            Complex.I) u z) ≤ ENNReal.ofReal (A + ∑ q, (B q + Δ q)) := by
  have hω := h₀.isNondegenerate
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  obtain ⟨x, hx, htop⟩ := hs.exists_tendsto
  have h0 (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    floerEnergyDensity_nonneg hω (hω.tames_iff.1
      (h₀.tames_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ _ _) _)
      (hs.isComplexLinearMap z hz)
  have hle := setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁
    hJ₂ hG hH hGs hHs hGB hHB hΔ (hs.contMDiffOn.of_le (by norm_num)) hx hs.integrableOn
    hs.integrableOn_area hs.isComplexLinearMap htop subset_rfl
  refine ⟨h0, (setIntegral_nonneg hS h0).trans hle, fun s hsS ↦ ?_⟩
  refine (lintegral_mono_set hsS).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hs.integrableOn (ae_restrict_of_forall_mem hS h0)]
  exact ENNReal.ofReal_le_ofReal hle

omit [I.Boundaryless] [CompactSpace M] in
/-- **On a truncation, a member of the continuation family is a Floer pair of pants.** Let
`T ≤ L_q` on every end, and let `Ω ⊆ S_T` be measurable. On `Ω` a solution of the family at `L` of
topological energy at most `A` solves the Floer equation of the pair-of-pants data of `G`, for any
structures `J'` agreeing on `S` with the pair-of-pants structure of `J₁`; its energy density for
these data is integrable on `Ω`, with integral at most `A + ∑ q, (B_q + Δ_q)`. -/
private theorem floer_pairOfPants_of_subset_truncation (h₀ : σ.Compatible J₀)
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ z (hz : z ∈ thricePuncturedSphereReal), J' z =
      (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {T : ℝ} {L : Puncture → ℝ} (hL : ∀ q, T ≤ L q)
    {A : ℝ} {u : ℝ × ℝ → M} (hs : IsPantsContinuationSolution G H J₁ J₂ h₀ hJ₁ hJ₂ L A u)
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation T) :
    (∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u z))
      (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap) ∧
    IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u) Ω ∧
    ∫ z in Ω, σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u z ≤
        A + ∑ q, (B q + Δ q) := by
  have hΩS : Ω ⊆ thricePuncturedSphereReal :=
    hΩT.trans (preimage_truncation_subset_thricePuncturedSphereReal T)
  have hρ {z : ℝ × ℝ} (hz : z ∈ Ω) :=
    σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation (G := G)
      (H := H) hL u (hΩT hz)
  obtain ⟨x, hx, htop⟩ := hs.exists_tendsto
  refine ⟨fun z hz ↦ ?_, (hs.integrableOn.mono_set hΩS).congr_fun (fun z hz ↦ hρ hz) hΩ, ?_⟩
  · rw [hJ' z (hΩS hz)]
    exact (h₀.isComplexLinearMap_perturbedMFDeriv_pantsContinuation_iff_of_mem_truncation J₁ J₂ hJ₁
      hJ₂ hL u (hΩT hz) (hΩS hz)).1 (hs.isComplexLinearMap z (hΩS hz))
  · -- The energy identity of the family bounds the energy over `Ω`.
    rw [← setIntegral_congr_fun hΩ fun z hz ↦ hρ hz]
    exact setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁ hJ₂
      hG hH hGs hHs hGB hHB hΔ (hs.contMDiffOn.of_le (by norm_num)) hx hs.integrableOn
      hs.integrableOn_area hs.isComplexLinearMap htop hΩS

/-- Along neck positions `L_k q → ∞` on every end and a subsequence `ψ`, discarding finitely many
terms gives `T ≤ L_q` on every end for every remaining term. -/
private theorem exists_forall_le_comp_add {L : ℕ → Puncture → ℝ}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (T : ℝ) :
    ∃ N₀, ∀ k q, T ≤ L (ψ (k + N₀)) q := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually
    (eventually_all.2 fun q ↦ (hL q).eventually_ge_atTop T))
  exact ⟨N₀, fun k ↦ hN₀ _ (Nat.le_add_left _ _)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Concentration for the pair-of-pants data is concentration for the continuation family.**
Along neck positions `L_k q → ∞` on every end, the energy densities of the family and of the pair
of pants of `G` agree near every point of `S` once every `L_q` is large, so energy concentrating at
a point of `S` for the pair-of-pants data concentrates there for the family. -/
private theorem eventually_le_withDensity_pantsContinuation {L : ℕ → Puncture → ℝ}
    {u : ℕ → ℝ × ℝ → M} (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) {c : ℝ≥0∞}
    (h : ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, c ≤ (volume.restrict thricePuncturedSphereReal).withDensity
      (fun y ↦ ENNReal.ofReal (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
        (u (φ n)) y)) N) :
    ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, c ≤ (volume.restrict thricePuncturedSphereReal).withDensity
      (fun y ↦ ENNReal.ofReal (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
          Complex.I) (u (φ n)) y)) N := by
  -- `z` is an interior point of a truncation `S_T`, where the two densities agree once every
  -- `L_q ≥ T`.
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation
    (isCompact_singleton (x := equivRealProdCLM.symm z))
    (singleton_subset_iff.2 (mem_thricePuncturedSphereReal_iff.1 hz))
  have hW : equivRealProdCLM.symm ⁻¹' interior (truncation T) ∈ 𝓝 z :=
    (isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds (hT rfl)
  intro N hN
  have hB : interior (N ∩ equivRealProdCLM.symm ⁻¹' interior (truncation T)) ∈ 𝓝 z :=
    interior_mem_nhds.2 (inter_mem hN hW)
  filter_upwards [h _ hB, hφ.eventually (eventually_all.2 fun q ↦ (hL q).eventually_ge_atTop T)]
    with n hn hLn
  refine hn.trans (Eq.trans_le ?_ (measure_mono (interior_subset.trans inter_subset_left :
    interior (N ∩ equivRealProdCLM.symm ⁻¹' interior (truncation T)) ⊆ N)))
  rw [withDensity_apply _ isOpen_interior.measurableSet,
    withDensity_apply _ isOpen_interior.measurableSet]
  refine setLIntegral_congr_fun isOpen_interior.measurableSet fun y hy ↦ ?_
  rw [σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation hLn (u (φ n))
    (interior_subset (interior_subset hy).2)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
variable (σ G H e) in
/-- Compactness on a window `Ω` with threshold `δ`, for maps `uₖ` at neck positions `Lₖ` along a
subsequence `ψ`: there is a further subsequence `φ` along which the maps read through `e` converge
locally uniformly on `Ω` off a set `Z`, the energy measure of the continuation family of every
neighbourhood of a point of `Z` is eventually at least `δ`, and the energy densities of the pair of
pants of `G` are eventually bounded near every point of `Ω \ Z`. -/
private abbrev ConvergesOnWindow (δ : ℝ) (L : ℕ → Puncture → ℝ) (u : ℕ → ℝ × ℝ → M)
    (ψ : ℕ → ℕ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
    (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
      (volume.restrict thricePuncturedSphereReal).withDensity (fun y ↦ ENNReal.ofReal
        (σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (ψ (φ n)))
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (ψ (φ n)))
            (equivRealProdCLM.symm z) x Complex.I) (u (ψ (φ n))) y)) N) ∧
    (∀ y ∈ Ω \ Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ x ∈ N,
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
        (u (ψ (φ n))) x ≤ A') ∧
    ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (ψ (φ n))) v atTop (Ω \ Z)

omit [I.Boundaryless] [CompactSpace M] in
/-- On the part `±s ≥ 2` of the end `q`, read in its positive end chart, the pair-of-pants
structure of `J₁` is the end structure `J₁ q (±t)`. -/
private theorem pairOfPantsAlmostComplex_positiveEndChart (h₀ : σ.Compatible J₀)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) {q : Puncture} (hJp : Periodic (J₁ q) 1) {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hζS : positiveEndChart q ζ ∈ thricePuncturedSphereReal) :
    h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm (positiveEndChart q ζ), hζS⟩ =
      J₁ q (q.endSign * ζ.2) := by
  obtain ⟨s, t⟩ := ζ
  refine (h₀.pairOfPantsAlmostComplex_cylindricalEndLift J₁ hJ₁ _ hJp
    (z := equivRealProdCLM.symm (q.endSign * s, q.endSign * t)) ?_ ?_).trans ?_
  · change equivRealProdCLM.symm (positiveEndChart q (s, t)) = _
    rw [positiveEndChart_mk, equivRealProdCLM_symm_endChart]
  · simpa [Complex.equivRealProdCLM_symm_apply, ← mul_assoc] using hζ
  · simp [Complex.equivRealProdCLM_symm_apply]

omit [I.Boundaryless] [CompactSpace M] in
/-- **The translated ends solve the equation of the end.** At a point `φ'_q(z + (m, 0))` of the
end `q` beyond `2` and inside a truncation `S_T` with `T ≤ L_r` on every end `r`, a solution `u` of
the continuation family at the neck positions `L` solves the pair-of-pants equation of `G` for the
pair-of-pants structure of `J₁`, which is the end structure `J₁ q (±t)` there. So the translated end
`z ↦ u(φ'_q(z + (m, 0)))` solves the cylindrical Floer equation of the end at `z`. -/
private theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_pantsContinuation
    (h₀ : σ.Compatible J₀) {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}
    {q : Puncture} (hJp : Periodic (J₁ q) 1) (hG : Periodic (G q) 1)
    (hGd : ∀ t, MDifferentiable I 𝓘(ℝ) (G q t)) {T m : ℝ} {L : Puncture → ℝ}
    (hL : ∀ r, T ≤ L r) {z : ℝ × ℝ} (h2 : 2 ≤ z.1 + m)
    (hzT : equivRealProdCLM.symm (positiveEndChart q (z + (m, 0))) ∈ truncation T)
    (hzS : positiveEndChart q (z + (m, 0)) ∈ thricePuncturedSphereReal) {u : ℝ × ℝ → M}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (m, 0))))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm (positiveEndChart q (z + (m, 0))), hzS⟩).almostComplexStructureAt
          (u (positiveEndChart q (z + (m, 0)))))
      (σ.perturbedMFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q (z + (m, 0)))).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J₁ q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (m, 0)))))
      (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
        (fun z ↦ u (positiveEndChart q (z + (m, 0)))) z).toLinearMap := by
  have h := (h₀.isComplexLinearMap_perturbedMFDeriv_pantsContinuation_iff_of_mem_truncation J₁ J₂
    hJ₁ hJ₂ hL u hzT hzS).1 hfl
  rw [pairOfPantsAlmostComplex_positiveEndChart h₀ hJ₁ hJp (by simpa using h2), Prod.snd_add,
    add_zero] at h
  exact SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (K := pairOfPantsPerturbation G) (T₀ := 2)
    (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hG hGd m h2 hu h

omit [I.Boundaryless] [CompactSpace M] in
/-- **The translated ends of a member of the continuation family.** Let `u` be a solution at the
neck positions `L` of topological energy at most `A`, and let the window `φ'_q(endWindow 2 b +
(m, 0))` of the end `q` lie in a truncation `S_T` with `T ≤ L_r` on every end `r`. Then the
translated end `z ↦ u(φ'_q(z + (m, 0)))` is a `C³` solution on `endWindow 2 b` of the cylindrical
Floer equation of the end `q` for the inner data `G_q` and the structures `J₁ q (±t)`, with
integrable energy density and energy at most `A + ∑ q, (B_q + Δ_q)`. -/
private theorem contMDiffOn_and_isComplexLinearMap_and_integral_le_window_some
    (h₀ : σ.Compatible J₀) {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {T : ℝ} {L : Puncture → ℝ} (hL : ∀ q, T ≤ L q)
    {q : Puncture} {m : ℕ} {b : Bool}
    (hT : longNeckWindow (some (q, m, b)) ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    {A : ℝ} {u : ℝ × ℝ → M} (hs : IsPantsContinuationSolution G H J₁ J₂ h₀ hJ₁ hJ₂ L A u) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))
        (endWindow 2 b) ∧
      (∀ z ∈ endWindow 2 b, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J₁ q (q.endSign * z.2)).almostComplexStructureAt
          (u (positiveEndChart q (z + ((m : ℝ), 0)))))
        (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
          (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z).toLinearMap) ∧
      IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
        (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))) (endWindow 2 b) ∧
      ∫ z in endWindow 2 b, σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian G q w.2)
        (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z ≤ A + ∑ q, (B q + Δ q) := by
  have hω := h₀.isNondegenerate
  have hg : ContDiff ℝ 3 fun y : ℝ × ℝ ↦ positiveEndChart q (y + ((m : ℝ), 0)) :=
    (contDiff_positiveEndChart q 3).comp (contDiff_id.add contDiff_const)
  have hgS (z : ℝ × ℝ) (hz : z ∈ endWindow 2 b) :
      positiveEndChart q (z + ((m : ℝ), 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal
      (zero_lt_two.trans_le (le_max_left _ _) |>.trans (endWindow_two_add_mem m hz).1)
  have hGd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (G q t) :=
    (hGs q).curry_right.mdifferentiable (by norm_num)
  have hud : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal :=
    hs.contMDiffOn.mdifferentiableOn (by norm_num)
  have hwC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))
      (endWindow 2 b) :=
    hs.contMDiffOn.comp hg.contMDiff.contMDiffOn hgS
  have hfl' (z : ℝ × ℝ) (hz : z ∈ endWindow 2 b) :=
    isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_pantsContinuation h₀ (hJ₁p q)
      (hG q) hGd hL (by simpa using (le_max_left (2 : ℝ) 0).trans (endWindow_two_add_mem m hz).1.le)
      (hT ⟨z, hz, rfl⟩) (hgS z hz) (hud _ (hgS z hz) |>.mdifferentiableAt
        (isOpen_thricePuncturedSphereReal.mem_nhds (hgS z hz))) (hs.isComplexLinearMap _ (hgS z hz))
  -- The energy of the translated end is the energy of the solution over the window.
  have hE := floerEnergyDensity_nonneg_and_setLIntegral_le h₀ hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) hHs hGB hHB hΔ hs
  have hlin : ∫⁻ z in endWindow 2 b, ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian G q w.2)
      (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z) ≤
        ENNReal.ofReal (A + ∑ q, (B q + Δ q)) := by
    rw [SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq
      (K := pairOfPantsPerturbation G) (T₀ := 2) q
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hG q) hGd hud (m : ℝ)
      (isOpen_endWindow 2 b).measurableSet fun z hz ↦ endWindow_two_add_mem m hz]
    refine (setLIntegral_congr_fun (isOpen_longNeckWindow (some (q, m, b))).measurableSet
      fun y hy ↦ ?_).trans_le (hE.2.2 _ fun y ⟨z, hz, hzy⟩ ↦ hzy ▸ hgS z hz)
    rw [σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation hL u (hT hy)]
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry K)) :
      ContinuousOn (fun p : (ℝ × ℝ) × M ↦
        (⟨p.2, σ.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M))
        (endWindow 2 b ×ˢ univ) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hK).continuous.continuousOn
  have hG' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (uncurry fun (w : ℝ × ℝ) x ↦ positiveEndHamiltonian G q w.2 x) :=
    ((contMDiff_uncurry_positiveEndHamiltonian (hGs q)).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).of_le (by norm_num)
  obtain ⟨hint', hE'⟩ := σ.integrableOn_and_setIntegral_floerEnergyDensity_le
    (isOpen_endWindow 2 b) subset_rfl
    (hwC.of_le (by norm_num)) (hX contMDiff_const) (hX hG')
    (fun z hz ↦ floerEnergyDensity_nonneg hω (hω.tames_iff.1 (hJ₁ q _) _) (hfl' z hz)) hE.2.1 hlin
  exact ⟨hwC, hfl', hint', hE'⟩

/-- **The windows of an end, with one threshold.** For each end `q` and each `b`, there is a
threshold `δ > 0` such that, for solutions of the continuation family at neck positions
`L_k r → ∞` on every end, of topological energy at most `A`, every subsequence has, on each window
`φ'_q(endWindow 2 b + (m, 0))` of the end, a further subsequence along which the solutions read
through `e` converge off a set at each point of which the energy measure of every neighbourhood is
eventually at least `δ`, with the energy densities of the pair of pants of `G` eventually bounded
near every other point of the window. The threshold does not depend on `m`: the translated ends
eventually solve the equation of the end there. -/
private theorem exists_pos_forall_subseq_window_some (h₀ : σ.Compatible J₀)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (q : Puncture) (b : Bool) :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ r, Tendsto (fun k ↦ L k r) atTop atTop) →
      (∀ k, IsPantsContinuationSolution G H J₁ J₂ h₀ hJ₁ hJ₂ (L k) A (u k)) →
      ∀ (m : ℕ) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ConvergesOnWindow σ G H e δ L u ψ (longNeckWindow (some (q, m, b))) := by
  have hω := h₀.isNondegenerate
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_endHamiltonian_of_periodic
      (hG q) (hGs q) (hJ₁ q) (hJ₁p q) (hJ₁s q) he he_inj
      (D := Icc (2 + 1) (2 + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
        ((bif b then 1 / 2 else 0) + 2 / 5)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨δ, hδ, fun L u A hL hs m ψ hψ ↦ ?_⟩
  -- The window lies in a truncation `S_T`; once every `L_r ≥ T`, the translated ends solve the
  -- equation of the end on the window.
  obtain ⟨D', hD', hD'S, hwD'⟩ := exists_isCompact_longNeckWindow_subset (some (q, m, b))
  obtain ⟨T, hT⟩ := exists_subset_preimage_truncation hD' hD'S
  obtain ⟨N₀, hN₀⟩ := exists_forall_le_comp_add hL hψ T
  have hk (k : ℕ) := contMDiffOn_and_isComplexLinearMap_and_integral_le_window_some h₀ hJ₁p hG hH
    hGs hHs hGB hHB hΔ (hN₀ k) (hwD'.trans hT) (hs _)
  obtain ⟨φ₀, hφ₀, Z, hZΩ, -, hconc, hbd, v, -, hv, -⟩ := hconv (Ω := endWindow 2 b)
    (v := fun k z ↦ u (ψ (k + N₀)) (positiveEndChart q (z + ((m : ℝ), 0))))
    (isOpen_endWindow 2 b) (endWindow_subset_Icc_prod_Icc 2 b) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2)
  -- Read the conclusions back on `S` through the translated end chart.
  have hGd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (G q t) :=
    (hGs q).curry_right.mdifferentiable (by norm_num)
  have hud (k : ℕ) : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u (ψ (k + N₀))) thricePuncturedSphereReal :=
    (hs _).contMDiffOn.mdifferentiableOn (by norm_num)
  have hUq (k : ℕ) (ζ : ℝ × ℝ) (hζ : max 2 0 < ζ.1) :
      positiveEndChart q ζ ∈ (fun _ : ℕ ↦ thricePuncturedSphereReal) k :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ)
  have hKG (_ : ℕ) (w : ℂ) (x : M) (hw : 2 ≤ q.endSign * (q.endCoord w).re) :=
    pairOfPantsPerturbation_eq_smul_endAngularForm (H := G) hw x
  obtain ⟨v', hv'⟩ := exists_tendstoLocallyUniformlyOn_image_positiveEndChart_add
    (isOpen_endWindow 2 b) (fun z hz ↦ endWindow_two_add_mem m hz) hZΩ
    (f := fun n ↦ e ∘ u (ψ (φ₀ n + N₀))) hv
  have hφ : StrictMono fun n ↦ φ₀ n + N₀ := fun _ _ h ↦ Nat.add_lt_add_right (hφ₀ h) N₀
  refine ⟨fun n ↦ φ₀ n + N₀, hφ, _, fun z hz ↦ ?_,
    SmoothTwoForm.exists_mem_nhds_forall_floerEnergyDensity_le_image_positiveEndChart_add
      (K := fun _ ↦ pairOfPantsPerturbation G) (T₀ := 2) hKG (hG q) hGd
      (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ isOpen_thricePuncturedSphereReal) le_rfl
      hUq hud (isOpen_endWindow 2 b) (fun z hz ↦ endWindow_two_add_mem m hz) (φ := φ₀) hbd, v',
      hv'⟩
  -- Concentration for the pair-of-pants data is concentration for the continuation family.
  have hzS : z ∈ thricePuncturedSphereReal := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact hD'S (hwD' ⟨y, hZΩ hy, rfl⟩)
  exact eventually_le_withDensity_pantsContinuation hL
    (hψ.tendsto_atTop.comp hφ.tendsto_atTop) hzS
    (SmoothTwoForm.eventually_ofReal_le_withDensity_image_positiveEndChart_add
      (K := fun _ ↦ pairOfPantsPerturbation G) (T₀ := 2) hKG (hG q) hGd
      (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ isOpen_thricePuncturedSphereReal) le_rfl
      hUq hud (isOpen_endWindow 2 b) (fun z hz ↦ endWindow_two_add_mem m hz) (φ := φ₀) hconc z hz)

omit [I.Boundaryless] [CompactSpace M] in
/-- The pair-of-pants structure of `J₁`, extended to the plane chart by `J₀`: it agrees on `S` with
the pair-of-pants structure, it is `C²` on `S` in the charts of `M`, and it is tamed by `σ` on `S`.
-/
private theorem exists_eq_pairOfPantsAlmostComplex (h₀ : σ.Compatible J₀)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2))) :
    ∃ J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x),
      (∀ z (hz : z ∈ thricePuncturedSphereReal), J' z = (h₀.pairOfPantsAlmostComplex J₁ hJ₁
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) ∧
      (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) ∧
      ∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (h₀.isNondegenerate.symplecticFormAt x).Tames (J' z x) := by
  classical
  set J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x) := fun z ↦
    if hz : z ∈ thricePuncturedSphereReal then
      (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt
    else J₀.almostComplexStructureAt
  have hJ' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : J' z =
      (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt :=
    by simp only [J', hz, ↓reduceDIte]
  refine ⟨J', hJ', h₀.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex hJ₁ hJ₁p hJ₁s hJ',
    fun z hz x ↦ ?_⟩
  rw [hJ' z hz]
  exact h₀.isNondegenerate.tames_iff.1 (h₀.tames_pairOfPantsAlmostComplex J₁ hJ₁ _) x

/-- **The core window, with one threshold.** There is a threshold `δ > 0` such that, for solutions
of the continuation family at neck positions `L_k q → ∞` on every end, of topological energy at most
`A`, every subsequence has, on the core window of `S`, a further subsequence along which the
solutions read through `e` converge off a set at each point of which the energy measure of every
neighbourhood is eventually at least `δ`, with the energy densities of the pair of pants of `G`
eventually bounded near every other point of the core. -/
private theorem exists_pos_forall_subseq_window_none (h₀ : σ.Compatible J₀)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ r, Tendsto (fun k ↦ L k r) atTop atTop) →
      (∀ k, IsPantsContinuationSolution G H J₁ J₂ h₀ hJ₁ hJ₂ (L k) A (u k)) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ConvergesOnWindow σ G H e δ L u ψ (longNeckWindow none) := by
  have hω := h₀.isNondegenerate
  obtain ⟨J', hJ', hJ'C, hJ't⟩ := exists_eq_pairOfPantsAlmostComplex h₀ hJ₁ hJ₁p hJ₁s
  -- By compactness of `S_4`, the structure there is uniformly tame and the vector fields bounded.
  have hD₀ := isCompact_preimage_truncation 4
  have hD₀S := preimage_truncation_subset_thricePuncturedSphereReal 4
  obtain ⟨c, hc, hc'⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (J := J') hD₀ isCompact_univ
    (fun α _ ↦ (hJ'C α).continuousOn.mono (prod_mono hD₀S subset_rfl))
    (fun z hz x _ ↦ hJ't z (hD₀S hz) x) he
  obtain ⟨Ls, hLs⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le hG
      (fun q ↦ (hGs q).of_le (by norm_num)) he hD₀ hD₀S 1
  obtain ⟨Lt, hLt⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le hG
      (fun q ↦ (hGs q).of_le (by norm_num)) he hD₀ hD₀S Complex.I
  obtain ⟨δ, hδ, hcore⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (he.mdifferentiable one_ne_zero) he_inj isOpen_thricePuncturedSphereReal hD₀ hD₀S hJ'C
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG hGs 1)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG hGs Complex.I)
    (fun z hz x ↦ hJ't z (hD₀S hz) x) hc (fun z hz x v ↦ hc' z hz x (mem_univ x) v)
    (fun z hz x ↦ (hLs z hz x).trans (le_max_left Ls Lt))
    (fun z hz x ↦ (hLt z hz x).trans (le_max_right Ls Lt))
  refine ⟨δ, hδ, fun L u A hL hs ψ hψ ↦ ?_⟩
  -- Pass to the indices with every `L_q ≥ 4`, where the solutions solve the pair-of-pants
  -- equation on the core.
  obtain ⟨N₀, hN₀⟩ := exists_forall_le_comp_add hL hψ 4
  have hΩ := longNeckWindow_none_subset
  have hΩS := hΩ.trans hD₀S
  have hk (k : ℕ) := floer_pairOfPants_of_subset_truncation h₀ hJ' hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) hHs hGB hHB hΔ (hN₀ k) (hs (ψ (k + N₀)))
    (isOpen_longNeckWindow none).measurableSet hΩ
  obtain ⟨φ₀, hφ₀, Z, -, -, hconc, hbd, v, -, hv, -⟩ := hcore (Ω := longNeckWindow none)
    (u := fun k ↦ u (ψ (k + N₀))) (E₀ := A + ∑ q, (B q + Δ q)) (isOpen_longNeckWindow none) hΩ
    (fun k ↦ (hs _).contMDiffOn.mono hΩS) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ (hk k).2.2)
  refine ⟨fun n ↦ φ₀ n + N₀, fun _ _ h ↦ Nat.add_lt_add_right (hφ₀ h) N₀, ↑Z,
    fun z hz N hN ↦ ?_, fun y hy ↦ ?_, e ∘ v, hv⟩
  · -- On the core the energy densities of the pair of pants and the family agree.
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    have hmeas : MeasurableSet (ball z ε ∩ longNeckWindow none) :=
      measurableSet_ball.inter (isOpen_longNeckWindow none).measurableSet
    filter_upwards [hconc z hz ε hε] with n hn
    rw [setIntegral_congr_fun hmeas fun y hy ↦
      (σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation (hN₀ _) _
        (hΩ hy.2)).symm] at hn
    exact TauCeti.MeasureTheory.ofReal_le_withDensity_of_le_setIntegral hmeas
      (inter_subset_right.trans hΩS) (inter_subset_left.trans hεN) hn
  · -- Bounds on compact sets give bounds near every point of the core off `Z`.
    exact forall_exists_mem_nhds_eventually_forall_le_of_isCompact
      ((isOpen_longNeckWindow none).sdiff Z.finite_toSet.isClosed)
      (fun K hK hKO ↦ (hbd K hK hKO).imp fun _ hA ↦ .of_forall hA) y hy

/-- **All the windows, with one threshold.** There is a threshold `δ > 0` such that, for solutions
of the continuation family at neck positions `L_k q → ∞` on every end, of topological energy at
most `A`, every subsequence has, on each window of `S`, a further subsequence along which the
solutions read through `e` converge off a set at each point of which the energy measure of every
neighbourhood is eventually at least `δ`, with the energy densities of the pair of pants of `G`
eventually bounded near every other point of the window. -/
private theorem exists_pos_forall_subseq_window (h₀ : σ.Compatible J₀)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ r, Tendsto (fun k ↦ L k r) atTop atTop) →
      (∀ k, IsPantsContinuationSolution G H J₁ J₂ h₀ hJ₁ hJ₂ (L k) A (u k)) →
      ∀ (i : Option (Puncture × ℕ × Bool)) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ConvergesOnWindow σ G H e δ L u ψ (longNeckWindow i) := by
  obtain ⟨δc, hδc, hcore⟩ :=
    exists_pos_forall_subseq_window_none h₀ hJ₁ hJ₂ hJ₁p hJ₁s hG hH hGs hHs hGB hHB hΔ he he_inj
  choose δe hδe hend using fun p : Puncture × Bool ↦
    exists_pos_forall_subseq_window_some h₀ hJ₁ hJ₂ hJ₁p hJ₁s hG hH hGs hHs hGB hHB hΔ he he_inj
      p.1 p.2
  refine ⟨min δc (Finset.univ.inf' ⟨(.zero, false), Finset.mem_univ _⟩ δe),
    lt_min hδc ((Finset.lt_inf'_iff _).2 fun p _ ↦ hδe p),
    fun L u A hL hs i ψ hψ ↦ ?_⟩
  rcases i with _ | ⟨q, m, b⟩
  · obtain ⟨φ, hφ, Z, hc, hb, v, hv⟩ := hcore hL hs hψ
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hc z hz N hN).mono fun _ hn ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hn, hb, v, hv⟩
  · obtain ⟨φ, hφ, Z, hc, hb, v, hv⟩ := hend (q, b) hL hs m hψ
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hc z hz N hN).mono fun _ hn ↦ (ENNReal.ofReal_le_ofReal
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (q, b))))).trans hn, hb, v,
      hv⟩

/-- **Compactness at the long-neck end of the continuation family on the whole pair of pants, off
finitely many bubbling points.** Let `σ` be a two-form on a closed manifold `M` compatible with a
smooth almost complex structure `J₀`, let the inner and outer end structures `J₁ q t`, `J₂ q t` be
tamed by `σ`, with `J₁ q` of period one in `t` and jointly `C²` on `ℝ × M`, and let `G_q`, `H_q` be
period-one Hamiltonians, `G_q` of class `C³` and `H_q` of class `C¹`, with `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding. There is a threshold `δ > 0` with the following property. Let `uₖ` be `C³` maps
from `S = ℂ ∖ {0, 1}` to `M` solving the Floer equation of the continuation family for neck
positions `Lₖ`, for the structures of the family, with `Lₖ q → ∞` on every end, whose end loops
converge pointwise to loops `xₖ q`, whose Floer energy and symplectic area densities are integrable
over `S`, and whose topological energy `∫_S uₖ^*σ + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`.
Then there are a subsequence `φ`, a finite set `Z ⊆ S` with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` and a
map `v`, continuous on `S \ Z`, such that along `φ`

* every disc about a point of `Z` eventually carries Floer energy of the solutions at least `δ`;
* the energy densities of the pair-of-pants perturbation of `G`, which are those of the solutions on
  every truncation `S_T` once `T ≤ L_{φ n} q` on every end, are eventually bounded near every point
  of `S \ Z`;
* the solutions converge to `v` on `S \ Z`, locally uniformly after applying `e` and pointwise in
  `M`.

No condition is put on the images of the solutions; the energy that escapes along the necks is
not seen by `v`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_pairOfPants
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ q, Tendsto (fun k ↦ L k q) atTop atTop) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- One threshold serves the core and the windows of every end.
  obtain ⟨δ, hδ, hwin⟩ :=
    exists_pos_forall_subseq_window h₀ hJ₁ hJ₂ hJ₁p hJ₁s hG hH hGs hHs hGB hHB hΔ he he_inj
  refine ⟨δ, hδ, fun L u x A hL hu hfl hx hint harea htop ↦ ?_⟩
  have hs (k : ℕ) : IsPantsContinuationSolution G H J₁ J₂ h₀ hJ₁ hJ₂ (L k) A (u k) :=
    ⟨hu k, hfl k, ⟨x k, hx k, htop k⟩, hint k, harea k⟩
  have hE (k : ℕ) := floerEnergyDensity_nonneg_and_setLIntegral_le h₀ hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) hHs hGB hHB hΔ (hs k)
  -- Assemble the windows by the diagonal argument, for the energy measures of the continuation
  -- family on `S`.
  obtain ⟨φ, Z, g, hφ, hZ, hcard, hconc, hbd, hconv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le isOpen_longNeckWindow
      (F := fun k ↦ e ∘ u k) (G := fun k ↦ σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k))
      (μ := fun k ↦ (volume.restrict thricePuncturedSphereReal).withDensity fun y ↦
        ENNReal.ofReal (σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) y))
      (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
      (fun k ↦ (measure_mono (subset_univ _)).trans (by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (hE k).2.2 _ subset_rfl))
      fun i ψ hψ ↦ hwin hL hs i hψ
  rw [iUnion_longNeckWindow] at hZ hbd hconv
  -- The limit is continuous, and it is read back in `M` through the embedding `e`.
  obtain ⟨v, hv, hev, hpt⟩ := hconv.exists_tendsto_of_comp he.continuous he_inj
    (.of_forall fun n ↦ (he.continuous.comp_continuousOn (hu _).continuousOn).mono
      sdiff_subset)
  refine ⟨φ, Z, v, hφ, hZ, (ENNReal.natCast_mul_ofReal_le_ofReal_iff (hE 0).2.1).1 hcard,
    fun z hz ε hε ↦ ?_, hbd, hv, hev, hpt⟩
  -- The energy measure of a disc is the energy over its part in `S`.
  filter_upwards [hconc z hz _ (ball_mem_nhds z hε)] with n hn
  exact TauCeti.MeasureTheory.le_setIntegral_of_ofReal_le_withDensity measurableSet_ball
    isOpen_thricePuncturedSphereReal.measurableSet ((hint _).mono_set inter_subset_right)
    (fun y hy ↦ (hE _).1 y hy.2) hn

end TauCeti.SmoothTwoForm.Compatible
