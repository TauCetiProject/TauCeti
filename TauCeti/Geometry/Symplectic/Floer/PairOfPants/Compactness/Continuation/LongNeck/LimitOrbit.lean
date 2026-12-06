/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Finite
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Global
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# The pair of pants at the long-neck end of the continuation family: energy and end orbits

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data `G`, `J₁` and a
continuation cylinder on each end. In a closed manifold `M`, two compactness statements for the
pair-of-pants piece are known:

* a subsequence converges in `C⁰` on `S` off a *finite* set `Z` of bubbling points, with
  `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` for a threshold `δ > 0` depending only on the data
  (the theorem
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_pairOfPants`
  in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Finite`);
* for smooth solutions, a subsequence converges in `C¹` off a set of bubbling points that is only
  known to meet each compact subset of `S` in finitely many points, to a Floer pair of pants of
  the inner data whose energy is at most the energy bound `A + ∑ q, (B_q + Δ_q)` of the solutions
  (`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_pantsContinuation_longNeck`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Global`).

This file puts the two together along one subsequence, and deduces that the limit breaks off a
periodic orbit of the inner Hamiltonian `G_q` at each end `q`. Both are in the namespace
`TauCeti.SmoothTwoForm.Compatible`.

* **One subsequence.** Apply the finite theorem, then the `C¹` theorem to the subsequence it gives.
  The second set `Z'` of bubbling points lies in the finite set `Z` of the first: near a point of
  `S \ Z` the energy densities of the pair-of-pants data are eventually bounded, and they are those
  of the family once the necks have passed a truncation containing a neighbourhood of the point;
  energy that concentrates at a point of measure zero forces the densities to blow up there
  (`TauCeti.exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball`). So the
  limit is a `C¹` Floer pair of pants of the inner data off the finite set `Z`, of energy on
  `S \ Z` at most `A + ∑ q, (B_q + Δ_q)`. This is the theorem
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_pairOfPants`.
* **The orbits at the ends.** The pair-of-pants data of `G` are the continuation data with equal
  inner and outer Hamiltonians (`TauCeti.Floer.pairOfPantsContinuationPerturbation_self`), which
  are `G_q(t) dt` far out on each end, where the pair-of-pants structure is the end structure
  `J₁ q t`. A finite-energy Floer solution of such data off finitely many points breaks off a
  periodic orbit at each end (the theorem
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pantsContinuation` in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`): there are an orbit `y_q` of `G_q` and heights
  `s_n → ∞` such that the end loops `t ↦ v(φ_q(±s_n, t))` converge to `y_q`. This is the theorem
`exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_pantsContinuation_pairOfPants`.

These are periodic orbits of `G_q` that the end loops of `v` approach along some sequence of
heights; nothing here makes them unique or links them to the necks. Identifying them with the
orbits at which the pair-of-pants level of the broken limit meets the levels that break off along
the necks needs convergence along each whole end to a single orbit. That convergence, the
continuation cylinders on the whole necks, the Floer cylinders of the inner Hamiltonians that break
off between the pair of pants and the necks, and the bubbles at the points of `Z` are not treated
here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I ⊤ M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F}

omit [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **No energy of the family concentrates where the pair-of-pants densities are bounded.** Let
`uₖ` be maps and `Lₖ` neck positions with `Lₖ q → ∞` on every end. Near a point `z` of `S` at which
the energy densities of the pair-of-pants data of `G` along the `uₖ` are eventually bounded, no
energy of the continuation family concentrates: for no `δ > 0` does every disc about `z`
eventually carry family energy at least `δ`. -/
private theorem not_forall_eventually_le_setIntegral_ball_pantsContinuation
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 z) {A' : ℝ}
    (hbd : ∀ᶠ k in atTop, ∀ w ∈ N, σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) w ≤ A')
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ ε > 0, ∀ᶠ k in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
      σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) y := by
  intro hconc
  -- Concentration at the point `z`, of measure zero, forces the family densities to blow up at
  -- points converging to `z`.
  obtain ⟨φ, hφ, y, -, hy, hgy⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball (μ := volume)
      (g := fun k ↦ σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k))
      hδ (by rw [Measure.volume_eq_prod]; exact measure_singleton z)
      ⟨1, one_pos, measure_ball_lt_top.ne⟩
      (fun M ↦ ⟨M, fun _ _ _ h ↦ h⟩) hconc
  -- A truncation `S_T` contains a neighbourhood of `z`, on which the two densities agree once
  -- every neck is beyond `T`.
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation (C := {equivRealProdCLM.symm z})
    isCompact_singleton (singleton_subset_iff.2 hz)
  have hNT : N ∩ equivRealProdCLM.symm ⁻¹' interior (truncation T) ∈ 𝓝 z :=
    inter_mem hN ((isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds (hT rfl))
  have hLT : ∀ᶠ k in atTop, ∀ q, T ≤ L k q :=
    eventually_all.2 fun q ↦ (hL q).eventually_ge_atTop T
  obtain ⟨k, hk, hyk, hgk⟩ := ((hφ.tendsto_atTop.eventually (hbd.and hLT)).and
    ((hy.eventually hNT).and (hgy.eventually_gt_atTop A'))).exists
  rw [σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation (G := G)
    (H := H) hk.2 _ (interior_subset hyk.2)] at hgk
  exact (hk.1 _ hyk.1).not_gt hgk

variable [I.Boundaryless] [CompactSpace M]

/-- **At the long-neck end of the continuation family, the limit on the whole pair of pants is a
`C¹` Floer pair of pants of finite energy off finitely many bubbling points.** Let `σ` be a
two-form on a closed manifold `M` compatible with a smooth almost complex structure `J₀`, let the
inner and outer end structures `J₁ q t`, `J₂ q t` be tamed by `σ`, with `J₁ q` of period one in `t`
and jointly `C²` on `ℝ × M`, and let `G_q`, `H_q` be period-one Hamiltonians, `G_q` of class `C³`
and `H_q` of class `C¹`, with `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`. Let `e : M → F` be an
injective `C¹` map into a normed space, such as the Whitney embedding, and over each compact subset
of `S` let the pair-of-pants structure of `J₁` be uniformly tame with respect to `e` and the
pushforwards through `e` of the Hamiltonian vector fields of the two components of the
pair-of-pants perturbation of `G` be bounded. There is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth maps from `S` to `M` solving the Floer equation of the continuation
family for neck positions `Lₖ`, for the structures of the family, with `Lₖ q → ∞` on every end,
whose end loops converge pointwise to loops `xₖ q`, whose symplectic area density is integrable
over `S`, and whose topological energy `∫_S uₖ^*σ + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`.
Then there are a subsequence `φ`, a finite set `Z ⊆ S` with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` and a
map `v` such that along `φ`

* every disc about a point of `Z` eventually carries Floer energy of the solutions at least `δ`;
* the energy densities of the pair-of-pants perturbation of `G` along the solutions are eventually
  bounded near every point of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` there, locally uniformly after applying
  `e`, pointwise in `M`, and in `C¹`: in the chart at every `α ∈ M`, the derivatives of the
  coordinate expressions converge locally uniformly where `v` lies in the source of the chart;
* `v` solves on `S \ Z` the Floer equation of the pair-of-pants perturbation
  `TauCeti.Floer.pairOfPantsPerturbation G` of the inner Hamiltonians, for the pair-of-pants
  structure `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J₁ hJ₁` of the inner end
  structures;
* the energy density of `v` for these data is integrable on `S \ Z`, with energy there at most
  `A + ∑ q, (B_q + Δ_q)`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_pairOfPants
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
    (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B', ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ B' ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B') :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ q, Tendsto (fun k ↦ L k q) atTop atTop) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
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
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
            ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y ≤
            A + ∑ q, (B q + Δ q) := by
  obtain ⟨δ, hδ, hfin⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_pairOfPants
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₁s hG hH hGs hHs hGB hHB hΔ he he_inj
  refine ⟨δ, hδ, fun L u x A hL hu hfl hx harea htop ↦ ?_⟩
  -- A subsequence converging off a finite set `Z` of bubbling points.
  obtain ⟨φ, Z, -, hφ, hZS, hcard, hconc, hbd, -, -, -⟩ :=
    hfin hL (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx harea htop
  -- A further subsequence converging in `C¹` off a locally finite set `Z'`, with the energy bound.
  have hLφ (q : Puncture) : Tendsto (fun k ↦ L (φ k) q) atTop atTop :=
    (hL q).comp hφ.tendsto_atTop
  obtain ⟨ψ, Z', v, hψ, hZ'S, -, hconc', -, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_pantsContinuation_longNeck h₀ J₁ J₂
      hJ₁ hJ₂ hJ₁p hJ₁s hG hH hGs hHs hGB hHB hΔ (he.mdifferentiable one_ne_zero)
      he_inj hJc hB hLφ (fun k ↦ hu (φ k)) (fun k ↦ hfl (φ k)) (fun k ↦ hx (φ k))
      (fun k ↦ harea (φ k)) (fun k ↦ htop (φ k))
  -- The bubbling points of the second subsequence are bubbling points of the first.
  have hZ'Z : Z' ⊆ ↑Z := fun z hz ↦ by
    by_contra hzZ
    obtain ⟨N, hN, A', hA'⟩ := hbd z ⟨hZ'S hz, hzZ⟩
    obtain ⟨δ', hδ', h⟩ := hconc' z hz
    exact not_forall_eventually_le_setIntegral_ball_pantsContinuation
      (fun q ↦ (hLφ q).comp hψ.tendsto_atTop) (hZ'S hz) hN (hψ.tendsto_atTop.eventually hA') hδ' h
  have hsub : thricePuncturedSphereReal \ ↑Z ⊆ thricePuncturedSphereReal \ Z' :=
    sdiff_subset_sdiff_right hZ'Z
  -- The limit has nonnegative energy density on `S \ Z'`, so its energy only drops on `S \ Z`.
  have hω := h₀.isNondegenerate
  have hv0 : ∀ y ∈ thricePuncturedSphereReal \ Z', 0 ≤ σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y :=
    fun y hy ↦ floerEnergyDensity_nonneg hω
      (hω.tames_iff.1 (h₀.tames_pairOfPantsAlmostComplex J₁ hJ₁ _) _) (hvfl y hy)
  have hS'm : MeasurableSet (thricePuncturedSphereReal \ Z') :=
    isOpen_thricePuncturedSphereReal.measurableSet.diff (Z.finite_toSet.subset hZ'Z).measurableSet
  refine ⟨φ ∘ ψ, Z, v, hφ.comp hψ, hZS, hcard,
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε),
    fun y hy ↦ (hbd y hy).imp fun N ⟨hN, A', hA'⟩ ↦ ⟨hN, A', hψ.tendsto_atTop.eventually hA'⟩,
    hvC1.mono hsub, hlim.mono hsub, fun y hy ↦ hpt y (hsub hy),
    fun α ↦ (hdconv α).mono (inter_subset_inter_left _ hsub),
    fun y hy ↦ hvfl y (hsub hy), hvint.mono_set hsub,
    (setIntegral_mono_set hvint (ae_restrict_of_forall_mem hS'm hv0)
      hsub.eventuallySubset).trans hvE⟩

omit [I.Boundaryless] in
/-- A `C¹` Floer pair of pants of the pair-of-pants data of `G`, for the pair-of-pants structure of
`J₁`, defined off finitely many points and of finite energy there, breaks off a `1`-periodic orbit
of `G_q` at each end `q`, along a sequence of heights. -/
private theorem exists_mem_periodicSolutions_endChart_of_floer_pairOfPants [FiniteDimensional ℝ F]
    (h₀ : σ.Compatible J₀) (J₁ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hfloer : ∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
        ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
      (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
        v y).toLinearMap)
    (hE : IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) (q : Puncture) :
    ∃ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
      ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * s n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * s n, t))) atTop (𝓝 (y t)) := by
  -- The pair-of-pants structure of `J₁`, extended off `S`.
  obtain ⟨J', hJ', -, -⟩ := h₀.exists_eq_pairOfPantsAlmostComplex hJ₁ hJ₁p hJ₁s
  -- Beyond the height `2` of each end `r`, it is the end structure `J₁ r t`.
  have hJe (r : Puncture) (s t : ℝ) (x : M) (hs : 2 ≤ s) :
      J' (endChart r (r.endSign * s, t)) x = (J₁ r t).almostComplexStructureAt x := by
    have hmem : endChart r (r.endSign * s, t) ∈ thricePuncturedSphereReal :=
      endChart_mem_thricePuncturedSphereReal (by simp; linarith)
    rw [hJ' _ hmem, h₀.pairOfPantsAlmostComplex_cylindricalEndLift J₁ hJ₁ _ (hJ₁p r)
      (z := equivRealProdCLM.symm (r.endSign * s, t)) (equivRealProdCLM_symm_endChart r _)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using hs)]
    simp [Complex.equivRealProdCLM_symm_apply]
  -- The pair-of-pants data of `G` are the continuation data with equal inner and outer
  -- Hamiltonians, whose limits break off an orbit at each end.
  rw [← pairOfPantsContinuationPerturbation_self G 0] at hfloer hE
  open IsNondegenerate in
  exact exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pantsContinuation
    h₀.isNondegenerate (T₀ := 2) (Jq := fun r t ↦ (J₁ r t).almostComplexStructureAt) hG hGs 0
    (fun r s t x hs ↦ hJe r s t x hs)
    (fun D hD hDS ↦ (hJc D hD hDS).imp fun c ⟨hc, h⟩ ↦
      ⟨hc, fun z hz x w ↦ by rw [hJ' z (hDS hz)]; exact h z hz x w⟩)
    he he_inj hde hv (fun y hy ↦ by rw [hJ' y hy.1]; exact hfloer y hy) hE q

/-- **At the long-neck end of the continuation family, the limit on the whole pair of pants breaks
off a periodic orbit of the inner Hamiltonian at each end.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_pairOfPants`,
and for `e` with injective differential into a finite-dimensional normed space, there is a
threshold `δ > 0` such that every sequence of solutions as there has a subsequence with all the
conclusions of that theorem, whose limit `v` on `S \ Z` also breaks off a `1`-periodic orbit of the
inner Hamiltonian `G_q` at each end `q`: there are heights `s_n → ∞` such that the loops
`t ↦ v(φ_q(±s_n, t))` converge to the orbit, pointwise in `M` and uniformly after applying `e`. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_pantsContinuation_pairOfPants
    [FiniteDimensional ℝ F]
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
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B', ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ B' ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B') :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ q, Tendsto (fun k ↦ L k q) atTop atTop) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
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
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
            ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y ≤
            A + ∑ q, (B q + Δ q) ∧
        ∀ q, ∃ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
          ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * s n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * s n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_pairOfPants
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₁s hG hH hGs hHs hGB hHB hΔ he he_inj hJc hB
  refine ⟨δ, hδ, fun L u x A hL hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    h hL hu hfl hx harea htop
  exact ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE,
    exists_mem_periodicSolutions_endChart_of_floer_pairOfPants h₀ J₁ hJ₁ hJ₁p hJ₁s hG
      (fun q ↦ (hGs q).of_le (by norm_num)) he he_inj hde hJc hvC1 hvfl hvint⟩

end TauCeti.SmoothTwoForm.Compatible
