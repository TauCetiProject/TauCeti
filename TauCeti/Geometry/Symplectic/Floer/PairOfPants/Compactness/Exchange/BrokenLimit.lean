/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Bubble.Tree
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Regularity
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.Limit
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Solutions of the input-exchange family converge to a broken configuration

Graded commutativity of the pair-of-pants product runs through the input-exchange family of Floer
data on `S = ℂ ∖ {0, 1}`: the perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`,
`c ∈ [0, 1]`, which are `H_q(t) dt` far out on the input ends `q = 0, 1` and `H_∞(t) dt` far out
on the output end recentred at `c`. Let `uₖ` be smooth solutions of the family in a closed manifold
`M`, for parameters `cₖ` in a compact window `C ⊆ [0, 1]` and structures `J_{cₖ}` which are
cylindrical on the ends with end structures independent of the parameter, of bounded topological
energy, whose loops along each end `q` all converge to the same one-periodic orbit `x_q` of `H_q`.
This file assembles the multi-level breaking limit of such solutions (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_strictMono_levels_and_tendsto_endChart_exchange`). Along one subsequence:

* the parameters converge to some `c₀ ∈ C`, and the solutions converge, off a finite set `Z` of
  bubbling points of `S`, to a `C³` solution `v` of the Floer equation of `K_{c₀}` and `J_{c₀}` on
  all of `S`: the limit found off `Z`
  (`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange`) extends
  across `Z` by the removal of singularities
  (`exists_contMDiffOn_limit_of_finite_energy_of_finite`);
* along each end the solutions break into a chain of Floer cylinders of the end data, from an orbit
  `γ 0` to the common end orbit of the solutions, sphere bubbles being allowed at the bubbling
  points of the levels (`exists_pos_forall_exists_strictMono_forall_levels_exchange`);
* each chain starts at the end orbit of `v`: the loops of `v` along the end converge to `γ 0`.

The input ends are read in their end charts `φ_q`, and the output end in the chart
`ζ ↦ φ_∞(-ζ) + (c, 0)` recentred at the parameter, in which `s → ∞` along the end; there the end
data are the reversed Hamiltonian `-H_∞(-t)` and the structures `J_∞(-t)`, and the orbit `x_∞` is
read as `t ↦ x_∞(-t)`.

The chain theorem says that its first orbit is the end orbit of every limit of the solutions along
the end. On an input end, `v` is such a limit, since the solutions converge to `v` pointwise on
`S \ Z` and the end leaves the finite set `Z`. On the output end the chart moves with the parameter:
the points `φ_∞(-s, 0) + (cₖ, 0)` converge to `φ_∞(-s, 0) + (c₀, 0)`, so the locally uniform
convergence on `S \ Z` and the continuity of `v` give the limit there
(`TauCeti.Floer.eventually_tendsto_endChart_inf_add`). The end orbits of `v` come
from the whole-end convergence of the limit
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_exchangePerturbation`,
`exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_atTop_exchangePerturbation`).

Nondegeneracy is assumed for the orbits of every `H_q`, which the whole-end convergence of the limit
uses, and for those of `-H_∞(-t)`, which the chain along the output end uses. The end structures
are not assumed separately: their regularity, tameness and periodicity follow from those of the
family along one circle of each end.

When every frozen structure `J_c(z, ·)` is a smooth almost complex structure, a variant gives,
along one subsequence of its own, the same conclusions with the lower bound on the energy of small
discs about the bubbling points of the limit on `S` replaced by the masses of those points, together
with a bubble tree at each of them, and with a mass and a bubble tree at every bubbling point of
every level along the three ends
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_exchange`, in the same namespace).
The end structures are then smooth almost complex structures too, being frozen structures of the
family far out on the ends, so the chains of levels with their trees
(`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_exchange`) apply.
It extracts its limit on `S` from the compactness theorem with bubble trees
`exists_pos_forall_exists_isBubbleTree_off_finset_exchange`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Bubble.Tree`, whose rescalings
read the data at parameters near the limit parameter, so there the structures are assumed tamed on
the whole open set `W` over `S`. Both theorems extract the chains of levels first, which then hold
along every further subsequence whose solutions converge on `S`. The energy carried by the necks
between the limit and its levels, and inside the bubble trees, is not treated here.

The statement and the proof plan follow those of the pair-of-pants broken limit for positive end
charts, `exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical`
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit`, adapted to the output
end recentred at the parameter.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and the compactness
  of the moduli spaces of pairs of pants up to breaking at the ends.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F}

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- The end structures `J_q(t)` of a family `J_c` of structures over a window `C` of parameters of
the input-exchange family, equal beyond `T₀` to `J_q(t)` in the end chart of each input end and in
the chart of the output end recentred at `c`, are those of `J_{c₁}`, for any `c₁ ∈ C`, along one
circle of each end. So they are `C³` in the charts of `M`, both over the line and read over the
strip, when the family is `C³` jointly in `(c, z)` near `C × S`, they are tamed by `ω` when the
family is on `S`, and they have period one. -/
private theorem contDiffOn_and_tames_and_periodic_exchange (hω : ω.IsNondegenerate)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q ≠ inf, ∀ s t x, T₀ ≤ s → J c (endChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    {c₁ : ℝ} (hc₁ : c₁ ∈ C) (q : Puncture) :
    (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq q z.2)
      (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q))
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jq q t x)) ∧ Periodic (Jq q) 1 := by
  have hJ₁ (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α (J c₁))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_of_uncurry (p := c₁) (hJ α) fun w hw ↦
      ⟨hCW ⟨hc₁, hw.1⟩, hw.2⟩
  by_cases hq : q = inf
  · subst hq
    -- The circle `t ↦ φ_∞(-s₀, t) + (c₁, 0)` far out on the recentred output end lies in `S`.
    obtain ⟨T₁, hT₁⟩ := exists_forall_positiveEndChart_inf_add_mem_sdiff c₁ ∅
    refine contDiffOn_and_tames_and_periodic_of_endChart_add hω hJ₁ (hJt c₁ hc₁) inf (c₁, 0)
      (le_max_left T₀ (T₁ + 1)) (fun t ↦ ?_) fun s t x hs ↦ ?_
    · have h := (hT₁ (max T₀ (T₁ + 1), -t) (by simp)).1
      simpa [positiveEndChart_mk] using h
    · rw [endSign_inf, neg_one_mul]
      exact hJe' c₁ hc₁ s t x hs
  · -- The circle `t ↦ φ_q(s₀, t)` of an input end lies in `S`.
    refine contDiffOn_and_tames_and_periodic_of_endChart_add hω hJ₁ (hJt c₁ hc₁) q 0
      (le_max_left T₀ 0) (fun t ↦ ?_) fun s t x hs ↦ ?_
    · rw [add_zero]
      exact endChart_mem_thricePuncturedSphereReal (by simp [← mul_assoc])
    · rw [add_zero, endSign_eq_one hq, one_mul]
      exact hJe c₁ hc₁ q hq s t x hs

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The end structures `J_q(t)` of a family `J_c` of structures over a window `C` of parameters of
the input-exchange family, equal beyond `T₀` to `J_q(t)` in the end chart of each input end and in
the chart of the output end recentred at `c`, are smooth almost complex structures when the frozen
structures `J_c(z, ·)`, `c ∈ C`, `z ∈ S`, are: each is the structure of `J_{c₁}`, for any
`c₁ ∈ C`, at a point far out on its end. -/
private theorem exists_smoothAlmostComplexStructure_eq_exchange
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {C : Set ℝ}
    (hJ₀ : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q ≠ inf, ∀ s t x, T₀ ≤ s → J c (endChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    {c₁ : ℝ} (hc₁ : c₁ ∈ C) (q : Puncture) (t : ℝ) :
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq q t x v = J₀ x v := by
  by_cases hq : q = inf
  · subst hq
    -- A point `φ_∞(-s₀, t) + (c₁, 0)` far out on the recentred output end lies in `S`.
    obtain ⟨T₁, hT₁⟩ := exists_forall_positiveEndChart_inf_add_mem_sdiff c₁ ∅
    have hz : endChart inf (-max T₀ (T₁ + 1), t) + (c₁, 0) ∈ thricePuncturedSphereReal := by
      have h := (hT₁ (max T₀ (T₁ + 1), -t) (by simp)).1
      simpa [positiveEndChart_mk] using h
    obtain ⟨J₀, hJ₀'⟩ := hJ₀ c₁ hc₁ _ hz
    exact ⟨J₀, fun x v ↦ by rw [← hJe' c₁ hc₁ _ t x (le_max_left _ _)]; exact hJ₀' x v⟩
  · -- A point `φ_q(s₀, t)` of an input end lies in `S`.
    obtain ⟨J₀, hJ₀'⟩ := hJ₀ c₁ hc₁ _
      (endChart_mem_thricePuncturedSphereReal_of_nonneg hq (le_max_right T₀ 0) t)
    exact ⟨J₀, fun x v ↦ by rw [← hJe c₁ hc₁ q hq _ t x (le_max_left _ _)]; exact hJ₀' x v⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy of a member of the input-exchange family with converging end loops.** Let `u` be
a `C¹` solution on `S` of the Floer equation of `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`, for structures tamed by `ω`, with `|H_q| ≤ B_q`, whose loops converge pointwise along
each input end `q` to a loop `x_q` and along the output end recentred at `c` to a loop `x_∞`, whose
symplectic area density is integrable over `S` and whose topological energy
`∫_S u^*ω + ∑ q, ±∫₀¹ H_q(t, x_q(t)) dt` is at most `A`. Then its loops converge along the end
lifts, in the form of the whole-domain limit theorem of the family, and its Floer energy is at
most `A + B₀ + B₁ + B_∞`, which is nonnegative. -/
private theorem tendsto_cylindricalEndLift_and_lintegral_le_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {x : Puncture → ℝ → M}
    (hx : ∀ q ≠ inf, ∀ t, Tendsto (fun s ↦ u (endChart q (s, t))) atTop (𝓝 (x q t)))
    (hxinf : ∀ t, Tendsto (fun s ↦ u (endChart inf (-s, t) + (c, 0))) atTop (𝓝 (x inf t)))
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {A : ℝ} (htop : (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) :
    (∀ q ≠ inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x q t))) ∧
      (∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
        (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (x inf t))) ∧
      0 ≤ A + ∑ q, B q ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x Complex.I) u z) ≤
          ENNReal.ofReal (A + ∑ q, B q) := by
  have hx' (q : Puncture) (hq : q ≠ inf) (t : ℝ) : Tendsto (fun R : ℝ ↦ u
      (equivRealProdCLM (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x q t)) := by
    simpa only [endChart_mk] using hx q hq t
  -- The recentred output end is the end lift moved by `c`.
  have hxinf' := tendsto_ofReal_add_cylindricalEndLift_inf hxinf
  -- The energy density is integrable, and the energy identity bounds the energy.
  have hint := hω.integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto_endLoop hH hHs
    hB hc₀ hc₁ hu hx' hxinf' harea (J := fun z ↦ J z (u z)) (fun z hz ↦ hJt z hz _) hfl
  have hE := hω.setIntegral_floerEnergyDensity_exchangePerturbation_le hH hHs hB hc₀ hc₁ hu hx'
    hxinf' hint harea (J := fun z ↦ J z (u z)) (fun z hz ↦ hJt z hz _) hfl htop subset_rfl
  obtain ⟨-, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω
    isOpen_thricePuncturedSphereReal.measurableSet (K := fun _ ↦ exchangePerturbation H c)
    (J := fun _ ↦ J) (u := fun _ ↦ u) (fun _ ↦ hJt)
    (fun _ ↦ hfl) (fun _ ↦ hint) fun _ ↦ hE
  exact ⟨hx', hxinf', hE0, hEl 0⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **The output orbit run backwards.** Let `x_q` be one-periodic orbits of `H_q`, and let the
loops of `u` converge pointwise along each input end `q` to `x_q` and along the output end
recentred at `c` to `x_∞`. Replacing `x_∞` by `t ↦ x_∞(-t)`, an orbit of `-H_∞(-t)`, gives the
orbits and the convergence at `t = 0` of the ends, read through `e`, in the positive end charts of
the chain theorem `exists_pos_forall_exists_strictMono_forall_levels_exchange`. -/
private theorem mem_periodicSolutions_and_tendsto_update_exchange (he : Continuous e)
    {x : Puncture → ℝ → M}
    (hxq : ∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1)
    {u : ℝ × ℝ → M} {c : ℝ}
    (hx : ∀ q ≠ inf, ∀ t, Tendsto (fun s ↦ u (endChart q (s, t))) atTop (𝓝 (x q t)))
    (hxinf : ∀ t, Tendsto (fun s ↦ u (endChart inf (-s, t) + (c, 0))) atTop (𝓝 (x inf t))) :
    (∀ q ≠ inf, update x inf (fun t ↦ x inf (-t)) q ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) ∧
      update x inf (fun t ↦ x inf (-t)) inf ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 ∧
      (∀ q ≠ inf, Tendsto (fun s ↦ e (u (endChart q (s, 0)))) atTop
        (𝓝 (e (update x inf (fun t ↦ x inf (-t)) q 0)))) ∧
      Tendsto (fun s ↦ e (u (endChart inf (-(s, 0)) + (c, 0)))) atTop
        (𝓝 (e (update x inf (fun t ↦ x inf (-t)) inf 0))) := by
  refine ⟨fun q hq ↦ by rw [update_of_ne hq]; exact hxq q, ?_,
    fun q hq ↦ by rw [update_of_ne hq]; exact (he.tendsto _).comp (hx q hq 0), ?_⟩
  · rw [update_self]
    exact (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω
      fun t y ↦ -H inf (-t) y).2 (by simpa only [neg_neg] using hxq inf)
  · simpa only [update_self, Prod.neg_mk, neg_zero, Function.comp_def] using
      (he.tendsto _).comp (hxinf 0)

/-- **The chain along an input end starts at the end orbit of the limit on `S`.** Let `v` be a
`C¹` solution of the Floer equation of `K_{c₀}`, `0 ≤ c₀ ≤ 1`, on `S \ Z` for a finite set `Z`,
of integrable energy density, for structures `J` uniformly tame with respect to `e` over compact
parts of `S` and equal beyond `T₀` to `C³` end structures `J_q(t)` in the end chart `φ_q` of an
input end `q`, with `H_q` `C⁴`, of period one and with nondegenerate one-periodic orbits, and let
solutions `uₙ` converge to `v` pointwise on `S \ Z`. Let `γ₀` be equal to every one-periodic orbit
`x` of `H_q` that is the end orbit of a limit `g` of the `uₙ` at the points `φ_q(s, 0)` far out
along the end, measured through `e`, as the first orbit of the chain of levels along `q` is. Then
the loops `t ↦ v(φ_q(s, t))` converge to `γ₀`, pointwise in `M` and uniformly after applying
`e`. -/
private theorem tendstoUniformly_and_tendsto_endChart_of_forall_eq (hω : ω.IsNondegenerate)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) {q : Puncture} (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (s, t)) x = Jq t x)
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hvfl : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z))
    {u : ℕ → ℝ × ℝ → M}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart q (s, 0)))) atTop
        (𝓝 (e (g (endChart q (s, 0)))))) →
      ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 →
      Tendsto (fun s ↦ e (g (endChart q (s, 0)))) atTop (𝓝 (e (x 0))) → γ₀ = x) :
    TendstoUniformly (fun s t ↦ e (v (endChart q (s, t)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart q (s, t))) atTop (𝓝 (γ₀ t)) := by
  -- The limit converges to an orbit `y` of `H_q` along the whole end.
  obtain ⟨y, hy, hyu, hyp⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_exchangePerturbation hc₀ hc₁
      hq hH hHs hnd hJc (T₀ := T₀) (fun s t x hs ↦ by
        rw [endSign_eq_one hq, one_mul]
        exact hJe s t x hs) hJq he he_inj hde hv hvfl hint
  -- Far out along the end, the `uₙ` converge to `v` at the points `φ_q(s, 0)`.
  have hγ₀ : γ₀ = y := by
    refine hbase (g := v) ?_ hy ((he.continuous.tendsto _).comp (hyp 0))
    refine (eventually_tendsto_positiveEndChart hpt q).mono fun s hs ↦ ?_
    rw [← positiveEndChart_of_endSign_eq_one (endSign_eq_one hq)]
    exact (he.continuous.tendsto _).comp (hs 0)
  subst hγ₀
  exact ⟨hyu, hyp⟩

/-- **The chain along the recentred output end starts at the end orbit of the limit on `S`.** Let
`v` be a `C¹` solution of the Floer equation of `K_{c₀}`, `0 ≤ c₀ ≤ 1`, on `S \ Z` for a finite
set `Z`, of integrable energy density, for structures `J` uniformly tame with respect to `e` over
compact parts of `S` and equal beyond `T₀` to `C³` end structures `J_∞(t)` in the chart
`(s, t) ↦ φ_∞(-s, t) + (c₀, 0)` of the output end recentred at `c₀`, with `H_∞` `C⁴`, of period one
and with nondegenerate one-periodic orbits. Let solutions `uₙ` converge to `v` on `S \ Z`, locally
uniformly after applying `e`, and let parameters `cₙ` converge to `c₀`. Let `γ₀` be equal to every
one-periodic orbit `x` of `-H_∞(-t)` that is the end orbit of a limit `g` of the `uₙ` at the
points `φ_∞(-s, 0) + (cₙ, 0)` far out along the end recentred at `cₙ`, measured through `e`, as
the first orbit of the chain of levels along the output end is. Then the loops
`t ↦ v(φ_∞(-s, -t) + (c₀, 0))` converge to `γ₀`, pointwise in `M` and uniformly after applying
`e`. -/
private theorem tendstoUniformly_and_tendsto_endChart_inf_add_of_forall_eq
    (hω : ω.IsNondegenerate) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H inf)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H inf t)) 0 1) (y 0))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {T₀ : ℝ} {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c₀, 0)) x = Jout t x)
    (hJout : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hvfl : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z))
    {u : ℕ → ℝ × ℝ → M} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      (thricePuncturedSphereReal \ ↑Z))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart inf (-(s, 0)) + (c n, 0)))) atTop
        (𝓝 (e (g (s, 0))))) →
      ∀ ⦃x : ℝ → M⦄,
      x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
      Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ₀ = x) :
    TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ₀ t)) := by
  -- The limit converges to an orbit `y` of `H_∞` along the whole end; run backwards, `y` is an
  -- orbit of `-H_∞(-t)`.
  obtain ⟨y, hy, hyu, hyp⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_atTop_exchangePerturbation
      hc₀ hc₁ hH hHs hnd hJc hJe hJout he he_inj hde hv hvfl hint
  have hx : (fun t ↦ y (-t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 :=
    (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω fun t y ↦ -H inf (-t) y).2
      (by simpa only [neg_neg] using hy)
  -- Far out along the end recentred at `c₀`, the points lie in the open set `S \ Z`.
  obtain ⟨T₁, hT₁⟩ := exists_forall_positiveEndChart_inf_add_mem_sdiff c₀ Z
  have hSZ : IsOpen (thricePuncturedSphereReal \ ↑Z) :=
    isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed
  have hγ₀ : γ₀ = fun t ↦ y (-t) := by
    refine hbase (g := fun ζ ↦ v (endChart inf (-ζ) + (c₀, 0))) ?_ hx ?_
    · -- The recentred points converge to a point of `S \ Z`, where the convergence is locally
      -- uniform and the limit is continuous.
      refine eventually_tendsto_endChart_inf_add hSZ hconv
        (he.continuous.comp_continuousOn hv.continuousOn) hc ?_
      filter_upwards [eventually_gt_atTop T₁] with s hs
      simpa only [positiveEndChart_apply, endSign_inf, neg_one_smul] using hT₁ (s, 0) hs
    · simpa only [Prod.neg_mk, neg_zero, Function.comp_def] using
        (he.continuous.tendsto _).comp (hyp 0)
  subst hγ₀
  refine ⟨?_, fun t ↦ by simpa only [Prod.neg_mk] using hyp (-t)⟩
  simpa only [Prod.neg_mk, Function.comp_def] using hyu.comp fun t : ℝ ↦ -t

/-- **The chains of levels along the three ends, for every limit on `S`.** Let `ω`, `H_q`, `K_c`,
`J_c`, `C`, `W`, `T₀`, `J_q` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_endChart_exchange`, with the structures
`J_c(z, ·)` tamed by `ω` for `c ∈ C` and `z ∈ S`. There are constants `δ'_q > 0`, `ℓ_q > 0` and
`κ_q > 0` for the ends with the following property. For solutions `uₖ` as in that theorem there is
a subsequence `φ` such that, along every further subsequence `φ ∘ ψ` whose parameters converge to
some `c₀ ∈ C` and whose solutions converge on `S \ Z`, for a finite set `Z`, to a `C¹` solution `v`
of the Floer equation of `K_{c₀}` and `J_{c₀}`, of integrable energy density, locally uniformly
after applying `e` and pointwise in `M`, the chains of levels along the three ends of that theorem
hold, each starting at the end orbit of `v`, when the structures `J_{c₀}(z, ·)` are uniformly tame
with respect to `e` over compact parts of `S`. The broken limits of the family, with and without
bubble trees, extract the limit on `S` along `φ`. -/
private theorem exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hC₀₁ : C ⊆ Icc 0 1)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q ≠ inf, ∀ s t x, T₀ ≤ s → J c (endChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hndinf : ∀ y ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -H inf (-t) x)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -H inf (-t) x)) 0 1) (y 0)) :
    ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k, ∀ q ≠ inf, ∀ t, Tendsto (fun s ↦ u k (endChart q (s, t))) atTop (𝓝 (x q t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (x inf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ ⦃c₀ : ℝ⦄, c₀ ∈ C →
        Tendsto (fun n ↦ c (φ (ψ n))) atTop (𝓝 c₀) → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄,
        (∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ b > 0, ∀ z ∈ D, ∀ x v,
          b * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c₀ z x v)) →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) →
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ (ψ n))) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) →
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ (ψ n)) z) atTop (𝓝 (v z))) →
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) →
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) →
        (∀ q ≠ inf, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (u (φ (ψ n)) ∘ endChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                (u (φ (ψ n)) ∘ endChart q) z) < ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x q ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ q ≤ A + ∑ q, B q ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                (w i) y ≤ A + ∑ q, B q ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' inf) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ inf) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ inf) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
              ENNReal.ofReal (δ' inf)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ x inf (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ inf ≤ A + ∑ q, B q ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦
                  u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i) y ≤
                  A + ∑ q, B q ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ 0 t)) := by
  -- With no parameter there is no solution; else the end structures are those of some `J_{c₁}`.
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨one_pos, one_pos, one_pos⟩,
      fun c _ _ _ hcC ↦ absurd (hcC 0) (notMem_empty _)⟩
  have hJq := contDiffOn_and_tames_and_periodic_exchange hω hCW hJ hJt hJe hJe' hc₁
  -- The chains of levels along the three ends.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_exchange hH hHs (fun q ↦ (hJq q).2.1)
      (fun q ↦ (hJq q).2.2.1) (fun q ↦ (hJq q).2.2.2) he he_inj hde (fun q _ ↦ hnd q) hndinf
  refine ⟨δ', ℓ, κ, hpos, fun c u x A hcC hu hfl hxq hx hxinf harea htop ↦ ?_⟩
  have hc₀₁ (k : ℕ) := hC₀₁ (hcC k)
  -- Each solution's energy bound and orbits for the chains.
  have hen (k : ℕ) := tendsto_cylindricalEndLift_and_lintegral_le_exchange hω hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB (hc₀₁ k).1 (hc₀₁ k).2 ((hu k).of_le (by norm_cast))
    (hJt _ (hcC k)) (hfl k) (hx k) (hxinf k) (harea k) (htop k)
  have hupd (k : ℕ) :=
    mem_periodicSolutions_and_tendsto_update_exchange he.continuous hxq (hx k) (hxinf k)
  obtain ⟨φ, hφ, hin, hout⟩ := hlev (fun k ↦ (hc₀₁ k).1) (fun k ↦ (hc₀₁ k).2)
    (fun k q hq ↦ hJe (c k) (hcC k) q hq) (fun k ↦ hJe' (c k) (hcC k)) hu hfl (hen 0).2.2.1
    (fun k ↦ (hen k).2.2.2) (hupd 0).1 (hupd 0).2.1 (fun k ↦ (hupd k).2.2.1) fun k ↦ (hupd k).2.2.2
  refine ⟨φ, hφ, fun ψ hψ c₀ hc₀ hcψ Z v hJc₀ hv hconv hpt hvfl hint_v ↦ ⟨fun q hq ↦ ?_, ?_⟩⟩
  -- Each chain starts at the end orbit of the limit `v`.
  · obtain ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hin q hq hψ
    rw [update_of_ne hq] at hγm
    exact ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_of_forall_eq hω (hC₀₁ hc₀).1 (hC₀₁ hc₀).2 hq (hH q)
        (hHs q) (hnd q) hJc₀ (hJe c₀ hc₀ q hq) (hJq q).1 he he_inj hde hv hvfl hint_v hpt
        fun g hg y hy hgy ↦ hbase strictMono_id hg hy hgy⟩
  · obtain ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hout hψ
    rw [update_self] at hγm
    exact ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_inf_add_of_forall_eq hω (hC₀₁ hc₀).1 (hC₀₁ hc₀).2
        (hH inf) (hHs inf) (hnd inf) hJc₀ (hJe' c₀ hc₀) (hJq inf).1 he he_inj hde hv hvfl hint_v
        hcψ hconv fun g hg y hy hgy ↦ hbase strictMono_id hg hy hgy⟩

/-- **The chains of levels along the three ends with their bubble trees, for every limit on
`S`.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_exchange`, with moreover every
frozen structure `J_c(z, ·)`, `c ∈ C`, `z ∈ S`, a smooth almost complex structure, its conclusion
holds with masses `μ i` at the bubbling points of every level and a bubble tree at each of them,
as in
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_exchange`. The broken limit of
the family with bubble trees extracts the limit on `S` along its subsequence. -/
private theorem exists_forall_levels_and_isBubbleTree_of_tendsto_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hC₀₁ : C ⊆ Icc 0 1)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJ₀ : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q ≠ inf, ∀ s t x, T₀ ≤ s → J c (endChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hndinf : ∀ y ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -H inf (-t) x)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -H inf (-t) x)) 0 1) (y 0)) :
    ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k, ∀ q ≠ inf, ∀ t, Tendsto (fun s ↦ u k (endChart q (s, t))) atTop (𝓝 (x q t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (x inf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ ⦃c₀ : ℝ⦄, c₀ ∈ C →
        Tendsto (fun n ↦ c (φ (ψ n))) atTop (𝓝 c₀) → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄,
        (∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ b > 0, ∀ z ∈ D, ∀ x v,
          b * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c₀ z x v)) →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) →
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ (ψ n))) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) →
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ (ψ n)) z) atTop (𝓝 (v z))) →
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) →
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) →
        (∀ q ≠ inf, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (u (φ (ψ n)) ∘ endChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                (u (φ (ψ n)) ∘ endChart q) z) < ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = x q ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ q ≤ A + ∑ q, B q ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (w i))
                (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Zq i, κ q ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                    (fun w ↦ u (φ (ψ n)) (endChart q (w + (σ i n, 0)))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ H q w.2) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                (w i) y) + ∑ z ∈ Zq i, μ i z ≤ A + ∑ q, B q ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq q z.2 x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H q w.2) J₀ e η
                  (fun n w ↦ u (φ (ψ n)) (endChart q (w + (σ i n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1)
                  z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' inf) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ inf) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ inf) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
              ENNReal.ofReal (δ' inf)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = (fun t ↦ x inf (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ inf ≤ A + ∑ q, B q ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦
                  u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Zq i, κ inf ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (fun w ↦ u (φ (ψ n)) (endChart inf (-(w + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                    y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w x ↦ -H inf (-w.2) x) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i) y) +
                  ∑ z ∈ Zq i, μ i z ≤ A + ∑ q, B q ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq inf (-z.2) x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w x ↦ -H inf (-w.2) x) J₀ e η
                  (fun n w ↦ u (φ (ψ n)) (endChart inf (-(w + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                  (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ 0 t)) := by
  -- With no parameter there is no solution; else the end structures are those of some `J_{c₁}`.
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨one_pos, one_pos, one_pos⟩,
      fun c _ _ _ hcC ↦ absurd (hcC 0) (notMem_empty _)⟩
  have hJq := contDiffOn_and_tames_and_periodic_exchange hω hCW hJ hJt hJe hJe' hc₁
  -- The chains of levels along the three ends, with their masses and trees.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_exchange hH hHs
      (fun q ↦ (hJq q).2.1) (fun q ↦ (hJq q).2.2.1) (fun q ↦ (hJq q).2.2.2)
      (exists_smoothAlmostComplexStructure_eq_exchange hJ₀ hJe hJe' hc₁) he he_inj hde
      (fun q _ ↦ hnd q) hndinf
  refine ⟨δ', ℓ, κ, hpos, fun c u x A hcC hu hfl hxq hx hxinf harea htop ↦ ?_⟩
  have hc₀₁ (k : ℕ) := hC₀₁ (hcC k)
  -- Each solution's energy bound and orbits for the chains.
  have hen (k : ℕ) := tendsto_cylindricalEndLift_and_lintegral_le_exchange hω hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB (hc₀₁ k).1 (hc₀₁ k).2 ((hu k).of_le (by norm_cast))
    (hJt _ (hcC k)) (hfl k) (hx k) (hxinf k) (harea k) (htop k)
  have hupd (k : ℕ) :=
    mem_periodicSolutions_and_tendsto_update_exchange he.continuous hxq (hx k) (hxinf k)
  obtain ⟨φ, hφ, hin, hout⟩ := hlev (fun k ↦ (hc₀₁ k).1) (fun k ↦ (hc₀₁ k).2)
    (fun k q hq ↦ hJe (c k) (hcC k) q hq) (fun k ↦ hJe' (c k) (hcC k)) hu hfl (hen 0).2.2.1
    (fun k ↦ (hen k).2.2.2) (hupd 0).1 (hupd 0).2.1 (fun k ↦ (hupd k).2.2.1) fun k ↦ (hupd k).2.2.2
  refine ⟨φ, hφ, fun ψ hψ c₀ hc₀ hcψ Z v hJc₀ hv hconv hpt hvfl hint_v ↦ ⟨fun q hq ↦ ?_, ?_⟩⟩
  -- Each chain starts at the end orbit of the limit `v`.
  · obtain ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw, hbase⟩ := hin q hq hψ
    rw [update_of_ne hq] at hγm
    exact ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_of_forall_eq hω (hC₀₁ hc₀).1 (hC₀₁ hc₀).2 hq (hH q)
        (hHs q) (hnd q) hJc₀ (hJe c₀ hc₀ q hq) (hJq q).1 he he_inj hde hv hvfl hint_v hpt
        fun g hg y hy hgy ↦ hbase strictMono_id hg hy hgy⟩
  · obtain ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw, hbase⟩ := hout hψ
    rw [update_self] at hγm
    exact ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_inf_add_of_forall_eq hω (hC₀₁ hc₀).1 (hC₀₁ hc₀).2
        (hH inf) (hHs inf) (hnd inf) hJc₀ (hJe' c₀ hc₀) (hJq inf).1 he he_inj hde hv hvfl hint_v
        hcψ hconv fun g hg y hy hgy ↦ hbase strictMono_id hg hy hgy⟩

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The limit of the input-exchange family extends over its bubbling points.** Let `v` be a `C¹`
solution of the Floer equation of the member `K_{c₀}` of the input-exchange family and of tamed
structures `J`, `C³` in the charts of `M` over `S = ℂ ∖ {0, 1}`, off a finite set `Z ⊆ S`, of
integrable energy density, and the limit there of maps `u n`, with masses `m z` at the points of
`Z`, the limits of energies `g z ε` near `z`. Then the `u n` converge off `Z` to a `C³` solution
`v'` on all of `S`, of integrable energy density, with the same masses and the same energy bound. -/
private theorem exists_contMDiffOn_limit_exchange (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q))) {c₀ : ℝ}
    {S : Set (ℝ × ℝ)} (hS : S = thricePuncturedSphereReal) {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKs : Ks = fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
    (hKt : Kt = fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (S ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ S, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : Continuous e) (he_inj : Injective e)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {u : ℕ → ℝ × ℝ → M} {g : ℝ × ℝ → ℝ → ℕ → ℝ}
    {m : ℝ × ℝ → ℝ} {E₀ : ℝ}
    (hZ : ↑Z ⊆ S) (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (S \ ↑Z))
    (hvfl : ∀ y ∈ S \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J y (v y)) (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (S \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop (S \ ↑Z))
    (hpt : ∀ z ∈ S \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (g z ε) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y)))
    (hmE : (∫ y in S \ ↑Z, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀) :
    ∃ v' : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v' S ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v') atTop (S \ ↑Z) ∧
      (∀ z ∈ S \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v' z))) ∧
      (∀ y ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (v' y)) (ω.perturbedMFDeriv Ks Kt v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt v') S ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (g z ε) atTop
        (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt v' y))) ∧
      (∫ y in S, ω.floerEnergyDensity Ks Kt v' y) + ∑ z ∈ Z, m z ≤ E₀ := by
  subst hS hKs hKt
  have := T2Space.of_injective_continuous he_inj he
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry (p := c₀)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_exchangePerturbation (n := 3) hH hHs w α)
    (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) fun q h ↦ ⟨⟨trivial, h.1⟩, h.2⟩
  obtain ⟨v', -, h⟩ := hω.exists_contMDiffOn_limit_of_finite_energy_of_finite (ℓ := 3) le_rfl
    isOpen_thricePuncturedSphereReal hJ (hX 1) (hX Complex.I) hJt hZ hv hvfl hint hconv hpt hm hmE
  exact ⟨v', h⟩

/-- **Solutions of the input-exchange family converge to a broken configuration.** Let `ω` be a
nondegenerate two-form on a closed smooth manifold `M`, let the Hamiltonians `H_q` be `C⁴`, of
period one and bounded by `B_q`, with every one-periodic orbit of every `H_q` and of the reversed
Hamiltonian `-H_∞(-t)` nondegenerate, and let
`K_c = TauCeti.Floer.exchangePerturbation H c` be the input-exchange family. Let `J_c(z, x)` be
structures on the tangent spaces of `M` for parameters `c` in a compact window `C ⊆ [0, 1]`, `C³`
in the charts of `M` jointly in `(c, z)` on an open `W ⊇ C × S`, tamed by `ω` on `S`, uniformly with
respect to `e` over compact parts of `S`, and equal beyond `T₀` to structures `J_q(t)` independent
of `c`, in the end chart `φ_q` of each input end and in the chart `(s, t) ↦ φ_∞(-s, t) + (c, 0)` of
the output end recentred at `c`. Let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space. Then there are a threshold `δ > 0` and
constants `δ'_q > 0`, `ℓ_q > 0` and `κ_q > 0` for the ends with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of `K_{cₖ}` for `J_{cₖ}`, with `cₖ ∈ C`,
whose loops converge pointwise along each input end `q` to a one-periodic orbit `x_q` of `H_q`, and
along the output end recentred at `cₖ` to a one-periodic orbit `x_∞` of `H_∞`, whose symplectic
area densities are integrable over `S`, and whose topological energy
`∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, x_q(t)) dt` is at most `A`. Then along a subsequence `φ`:

* the parameters converge to some `c₀ ∈ C`, and the solutions converge, locally uniformly after
  applying `e` and pointwise in `M`, on `S \ Z` for a finite set `Z ⊆ S`, to a `C³` solution `v` of
  the Floer equation of `K_{c₀}` and `J_{c₀}` on all of `S`, of integrable energy density, with
  `#Z * δ ≤ A + B₀ + B₁ + B_∞`, every disc about a point of `Z` eventually carrying energy at least
  `δ`;
* along every input end `q` there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along
  the end and drifting apart, at which the energy of `u_(φ n) ∘ φ_q` for the datum `H_q(t) dt`
  concentrates, with the window conditions of
  `exists_pos_forall_exists_strictMono_forall_levels_endChart_exchange` for the constants `δ'_q` and
  `ℓ_q`, and levels `w i`, `C³` Floer cylinders of `H_q(t) dt` and `J_q(t)` on the whole plane of
  energy at most `A + B₀ + B₁ + B_∞`, to which the ends translated by the heights converge off
  finite sets `Zq i` with `#(Zq i) * κ_q ≤ A + B₀ + B₁ + B_∞`, running between orbits
  `γ 0, …, γ m = x_q` of `H_q`; the chain starts at the end orbit of the limit: the loops
  `t ↦ v(φ_q(s, t))` converge to `γ 0` as `s → ∞`, pointwise in `M` and uniformly after applying
  `e`;
* along the output end, read in the chart `ζ ↦ φ_∞(-ζ) + (c, 0)` recentred at the parameter, the
  same holds for the datum `-H_∞(-t) dt` and the structures `J_∞(-t)`, with the window conditions
  of `exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_exchange`, between orbits
  `γ 0, …, γ m` of `-H_∞(-t)` with `γ m = x_∞(-t)`, and the loops `t ↦ v(φ_∞(-s, -t) + (c₀, 0))` of
  the limit converge to `γ 0`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_endChart_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ c ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q ≠ inf, ∀ s t x, T₀ ≤ s → J c (endChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hndinf : ∀ y ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -H inf (-t) x)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -H inf (-t) x)) 0 1) (y 0)) :
    ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k, ∀ q ≠ inf, ∀ t, Tendsto (fun s ↦ u k (endChart q (s, t))) atTop (𝓝 (x q t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (x inf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          thricePuncturedSphereReal ∧
        (∀ q ≠ inf, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (u (φ n) ∘ endChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                (u (φ n) ∘ endChart q) z) < ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x q ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ q ≤ A + ∑ q, B q ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                (w i) y ≤ A + ∑ q, B q ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' inf) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ inf) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ inf) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z) <
              ENNReal.ofReal (δ' inf)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ x inf (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ inf ≤ A + ∑ q, B q ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦
                  u (φ n) (endChart inf (-(z + (σ i n, 0))) + (c (φ n), 0)))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i) y ≤
                  A + ∑ q, B q ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ 0 t)) := by
  -- The limit on `S` with its bubbling points, for the topological energy.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB hW hC hC₀₁ hCW
      (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJc (fun c hc q hq s t x hs ↦ by
        rw [endSign_eq_one hq, one_mul]
        exact hJe c hc q hq s t x hs) hJe' he he_inj
  -- The chains of levels along the three ends.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_exchange
      hω hH hHs hB hC₀₁ hCW hJ hJt hJe hJe' he he_inj hde hnd hndinf
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun c u x A hcC hu hfl hxq hx hxinf harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, hends⟩ := hlev hcC hu hfl hxq hx hxinf harea htop
  -- Each solution's end loops for the limit theorem.
  have hen (k : ℕ) := tendsto_cylindricalEndLift_and_lintegral_le_exchange hω hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
    ((hu k).of_le (by norm_cast)) (hJt _ (hcC k)) (hfl k) (hx k) (hxinf k) (harea k) (htop k)
  -- Along `φ`, a further subsequence `ψ` converges on `S` off the bubbling points.
  obtain ⟨ψ, hψ, c₀, hc₀, hcψ, Z, v, m, hZ, hconc, hv, hconv, hpt, -, hvfl, hint_v, hδm, hm, hmE⟩ :=
    hlim (c := fun k ↦ c (φ k)) (u := fun k ↦ u (φ k)) (x := fun _ ↦ x) (fun k ↦ hcC _)
      (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ (hen _).1) (fun k ↦ (hen _).2.1) (fun k ↦ harea _)
      fun k ↦ htop _
  -- The limit extends across the bubbling points to a solution `v'` on all of `S`.
  obtain ⟨v', hv', hconv', hpt', hv'fl, hint_v', -, -⟩ :=
    exists_contMDiffOn_limit_exchange hω hH hHs rfl rfl rfl (fun α ↦
      contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun q hq ↦ ⟨hCW ⟨hc₀, hq.1⟩, hq.2⟩)
      (hJt c₀ hc₀) he.continuous he_inj hZ hv hvfl hint_v hconv hpt hm hmE
  -- Each chain starts at the end orbit of `v'`.
  exact ⟨φ ∘ ψ, hφ.comp hψ, c₀, hc₀, hcψ, Z, v', hZ,
    card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le hω
      isOpen_thricePuncturedSphereReal.measurableSet (fun z hz ↦ hJt c₀ hc₀ z hz.1 _) hvfl hδm
      hmE, hconc, hv', hconv', hpt', hv'fl, hint_v',
    hends hψ hc₀ hcψ (fun D hD hDS ↦ (hJc D hD hDS).imp fun _ h ↦ ⟨h.1, h.2 c₀ hc₀⟩)
      ((hv'.mono sdiff_subset).of_le (by norm_num)) hconv' hpt'
      (fun y hy ↦ hv'fl y hy.1) (hint_v'.mono_set sdiff_subset)⟩

/-- **Solutions of the input-exchange family converge to a broken configuration with bubble
trees.** Let `ω`, `H_q`, `K_c`, `J_c`, `C`, `W`, `T₀`, `J_q` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_endChart_exchange`, except that the
structures `J_c(z, ·)` are tamed by `ω` at every point `(c, z)` of `W` with `z ∈ S` and uniformly
tame with respect to `e` over the compact subsets of `W` lying over `S`, and let moreover every
frozen structure `J_c(z, ·)`, `c ∈ C`, `z ∈ S`, be a smooth almost complex structure. Then the
conclusions of that theorem hold along one subsequence `φ`, except that the energy near each
bubbling point of `S`, and the energy of each level along an end, are recorded together with the
masses at their bubbling points rather than by a lower bound on small discs and a bound on the
level alone, and moreover every bubbling point, of `S` and of every level, carries a bubble tree:

* every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_(φ n)` over `B_ε(z)`
  converge to `m z` plus the energy of `v` over the disc, and
  `∫_S ρ(v) + ∑ m z ≤ A + B₀ + B₁ + B_∞`;
* every `z ∈ Z` carries a bubble tree of mass `m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) along
  `u ∘ φ`, for the energies of the data at the parameters `c_(φ n)` and the smooth structure
  `J_{c₀}(z, ·)` frozen at the limit parameter and at `z`, with a mass gap `η > 0`;
* every bubbling point `z = (s, t)` of every level `w i` along an end carries a mass
  `μ i z ≥ κ_q`, the limit of the energies of the translated ends over small discs about `z` minus
  that of `w i`, with `∫_{ℝ × [0, 1)} ρ(w i) + ∑ μ i z ≤ A + B₀ + B₁ + B_∞`, and a bubble tree of
  mass `μ i z` along the translated ends, for the smooth structure frozen at `z` (`J_q(t)` on an
  input end, `J_∞(-t)` on the recentred output end), with a mass gap `η > 0`.

The rescalings at a bubbling point read the data at parameters near `c₀`, possibly outside `C`,
which is why taming is assumed on `W`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q ≠ inf, ∀ s t x, T₀ ≤ s → J c (endChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hndinf : ∀ y ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -H inf (-t) x)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -H inf (-t) x)) 0 1) (y 0)) :
    ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k, ∀ q ≠ inf, ∀ t, Tendsto (fun s ↦ u k (endChart q (s, t))) atTop (𝓝 (x q t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (x inf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + ∑ q, B q ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J c₀ y (v y)) (ω.perturbedMFDeriv
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          thricePuncturedSphereReal ∧
        (∀ z ∈ Z, δ ≤ m z) ∧ (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦
            ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J c₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        (∀ q ≠ inf, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (u (φ n) ∘ endChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                (u (φ n) ∘ endChart q) z) < ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = x q ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ q ≤ A + ∑ q, B q ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (w i))
                (univ ×ˢ Ico 0 1) ∧ (∀ z ∈ Zq i, κ q ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                    (fun w ↦ u (φ n) (endChart q (w + (σ i n, 0)))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ H q w.2) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                (w i) y) + ∑ z ∈ Zq i, μ i z ≤ A + ∑ q, B q ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq q z.2 x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H q w.2) J₀ e η
                  (fun n w ↦ u (φ n) (endChart q (w + (σ i n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1)
                  z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' inf) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ inf) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ inf) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z) <
              ENNReal.ofReal (δ' inf)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = (fun t ↦ x inf (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ inf ≤ A + ∑ q, B q ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦
                  u (φ n) (endChart inf (-(z + (σ i n, 0))) + (c (φ n), 0)))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧ (∀ z ∈ Zq i, κ inf ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (fun w ↦ u (φ n) (endChart inf (-(w + (σ i n, 0))) + (c (φ n), 0)))
                    y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w x ↦ -H inf (-w.2) x) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i) y) +
                  ∑ z ∈ Zq i, μ i z ≤ A + ∑ q, B q ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq inf (-z.2) x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w x ↦ -H inf (-w.2) x) J₀ e η
                  (fun n w ↦ u (φ n) (endChart inf (-(w + (σ i n, 0))) + (c (φ n), 0)))
                  (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ 0 t)) := by
  have hJtC (c : ℝ) (hc : c ∈ C) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    hJt (c, z) (hCW (mk_mem_prod hc hz)) hz
  -- The limit on `S` with the masses of its bubbling points and a bubble tree at each of them.
  obtain ⟨δ, hδ, hlim⟩ := hω.exists_pos_forall_exists_isBubbleTree_off_finset_exchange hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB hW hC hC₀₁ hCW (fun α ↦ (hJ α).of_le (by norm_num))
    hJt hJc hJ₀ hJe hJe' he he_inj
  -- The chains of levels along the three ends, with their masses and trees.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    exists_forall_levels_and_isBubbleTree_of_tendsto_exchange
      hω hH hHs hB hC₀₁ hCW hJ hJtC hJ₀ hJe hJe' he he_inj hde hnd hndinf
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun c u x A hcC hu hfl hxq hx hxinf harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, hends⟩ := hlev hcC hu hfl hxq hx hxinf harea htop
  -- Each solution's end loops for the limit theorem.
  have hen (k : ℕ) := tendsto_cylindricalEndLift_and_lintegral_le_exchange hω hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
    ((hu k).of_le (by norm_cast)) (hJtC _ (hcC k)) (hfl k) (hx k) (hxinf k) (harea k) (htop k)
  -- Along `φ`, a further subsequence `ψ` converges on `S` off the bubbling points, which carry
  -- bubble trees.
  obtain ⟨ψ, hψ, c₀, hc₀, hcψ, Z, v, m, hZ, hcard, hv, hconv, hpt, hvfl, hint_v, hδm, hm, hmE,
    htree⟩ := hlim (c := fun k ↦ c (φ k)) (u := fun k ↦ u (φ k)) (x := fun _ ↦ x) (fun _ ↦ hcC _)
      (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ (hen _).1) (fun _ ↦ (hen _).2.1) (fun _ ↦ harea _)
      fun _ ↦ htop _
  have hJc₀ (D : Set (ℝ × ℝ)) (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) :=
    (hJc _ (isCompact_singleton.prod hD) ((prod_mono (singleton_subset_iff.2 hc₀) hDS).trans hCW)
      fun q hq ↦ hDS hq.2).imp fun _ h ↦ And.intro h.1 fun z hz ↦ h.2 (c₀, z) ⟨rfl, hz⟩
  -- The limit extends across the bubbling points to a solution `v'` on all of `S`.
  obtain ⟨v', hv', hconv', hpt', hv'fl, hint_v', hm', hmE'⟩ :=
    exists_contMDiffOn_limit_exchange hω hH hHs rfl rfl rfl (fun α ↦
      contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun q hq ↦ ⟨hCW ⟨hc₀, hq.1⟩, hq.2⟩)
      (hJtC c₀ hc₀) he.continuous he_inj hZ hv hvfl hint_v hconv hpt hm hmE
  -- Each chain starts at the end orbit of `v'`.
  exact ⟨φ ∘ ψ, hφ.comp hψ, c₀, hc₀, hcψ, Z, v', m, hZ, hcard, hv', hconv', hpt', hv'fl, hint_v',
    hδm, hm', hmE', htree, hends hψ hc₀ hcψ hJc₀ ((hv'.mono sdiff_subset).of_le (by norm_num))
      hconv' hpt' (fun y hy ↦ hv'fl y hy.1) (hint_v'.mono_set sdiff_subset)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
