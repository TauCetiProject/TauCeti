/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Convergence
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori

/-!
# Floer pairs of pants that converge without breaking converge in `W^{1,p}`

Let `w_k` be Floer pairs of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, that
converge to a map `u` in `C¹`, locally uniformly on `S`. Such a sequence may lose energy at the
ends, where Floer cylinders break off. Suppose that the ends of the `w_k` take values in a compact
set `K`, that the `1`-periodic orbits in `K` of the end Hamiltonians are nondegenerate, and that the
suspended Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz. This file shows
that if no energy is lost at the ends, that is, if along every end the actions of the loops of `w_k`
have the same limit as those of `u`, then the convergence is global: the orthonormal jets of
`w_k - u` tend to zero in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ` and `1 ≤ p < ∞`.

The equality of the actions makes the ends of `w_k` thin, with energy tending to zero beyond a large
height, so by nondegeneracy the `w_k` converge exponentially in `C¹` along each end to the
asymptotic orbit, with constants independent of `k`. These bounds pass to the limit `u`. Hence the
jets of `w_k - u` are small on the ends, uniformly in `k`, and they tend to zero uniformly on the
compact part of `S`.

The counterpart for sequences breaking at one end, with `u` replaced by pre-glued pairs of pants, is
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Limit`.

## Main results

* `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub`: convergence of the jets
  from exponential bounds at the ends.
* `TauCeti.SymplecticForm.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_tendsto`:
  convergence of the jets for Floer pairs of pants that lose no energy at the ends, whose ends take
  values in a compact set in which the `1`-periodic orbits of the end Hamiltonians are
  nondegenerate.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 4.7, on long cylinders with small
  energy.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* D. Salamon, *Lectures on Floer homology*, in: Symplectic geometry and topology, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the decay of solutions at the ends.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev ContinuousLinearMap
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace Floer

open Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The orthonormal jets of `w_k - u` tend to zero when no end breaks.** Let `w_k` and `u` be
`C¹` on the pair of pants `S = ℂ ∖ {0, 1}`, with `w_k → u` in `C¹` locally uniformly on `S`. Suppose
that along every end `r`, read in its positive end chart `φ'_r`, `u` and, beyond the height `T₁` and
with constants independent of `k`, the maps `w_k` converge exponentially in `C¹` to a loop `y_r`.
Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - u` eventually lie in `Lᵖ(S, ρ ds dt)` for the
cylindrical weight `ρ`, and their `Lᵖ` norms tend to zero. The counterpart for a sequence breaking
at one end is `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub {ι : Type*} {l : Filter ι}
    {y : Puncture → ℝ → V} {u : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {C κ T₁ : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (huy : ∀ r, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
        C * exp (-(κ * s)))
    (hwy : ∀ r, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - u)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (w k - u)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hF (k : ι) : AEStronglyMeasurable (orthonormalJet cylindricalWeight (w k - u))
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) :=
    ConformalSobolev.aestronglyMeasurable_orthonormalJet isWeight_cylindricalWeight
      ((hw k).sub hu)
  -- The norms tend to zero on the core, by uniform convergence, and on each of the ends.
  exact eventually_memLp_and_tendsto_eLpNorm_of_tendsto_eLpNorm_indicator
    (by simpa using (isWeight_cylindricalWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub
      (isCompact_preimage_truncation 1) (preimage_truncation_subset_thricePuncturedSphereReal 1) p
      hu hw (.of_forall hF) hwu hdwu (.of_forall fun _ _ _ ↦ .rfl)))
    fun r ↦ tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_positiveEndChart r hp hκ
      one_pos hu hw (.of_forall fun k ↦ (hw k).sub hu) (.of_forall fun _ _ _ _ ↦ .rfl) hwu hdwu
      (huy r) (hwy r)

end Floer

namespace SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- **Pairs of pants converging without breaking converge in `W^{1,p}`.** Let the end data
`(J_r, H_r)` and the compact set `K` be as in `TauCeti.SymplecticForm.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`, with every
one-periodic orbit of every `H_r` in `K` nondegenerate, and let `y_r` be a one-periodic orbit of
`H_r` in `K` for every end `r`. Let `w_k` be `C³` on `S` whose readings in the positive end charts,
beyond the height `R₁`, lie in `K` and solve the Floer equation of the end data. Suppose that
`w_k → u` in `C¹` locally uniformly on `S`, that the readings of `u` converge to `y_r` at `t = 0`
and in action along every end `r`, and that no energy is lost at the ends: the actions of the loops
of `w_k` tend to `A_{H_r}(y_r)` along every end `r`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - u` eventually lie in `Lᵖ(S, ρ ds dt)` for the
cylindrical weight `ρ`, and their `Lᵖ` norms tend to zero. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {H : Puncture → ℝ → V → ℝ}
    {J : Puncture → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r))) (hHper : ∀ r, Periodic (H r) 1) (hW : IsOpen W)
    (hJ : ∀ r, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r t, ∀ y ∈ K, ω.Tames (J r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r) (ω.timeDependentHamiltonianSuspension (H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H r t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H r) (hL r) 0 1) (y 0))
    {y : Puncture → ℝ → V}
    (hy : ∀ r t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hyper : ∀ r, Periodic (y r) 1) (hyK : ∀ r t, y r t ∈ K)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huy : ∀ r, Tendsto (fun s ↦ (u ∘ positiveEndChart r) (s, 0)) atTop (𝓝 (y r 0)))
    (hAuy : ∀ r, Tendsto
      (fun s ↦ ω.hamiltonianAction (H r) (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H r) (y r))))
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ} (hwK : ∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwF : ∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J r ζ.2 ((w k ∘ positiveEndChart r) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    (hAwy : ∀ r, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H r) (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - u)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (w k - u)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hS (r : Puncture) (z : ℝ × ℝ) (hz : 0 < z.1) :
      positiveEndChart r z ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal hz
  -- No end breaks, so every end is thin, and the `w_k` converge exponentially to the `y_r`, with
  -- constants independent of `k`.
  obtain ⟨C, κ, hκ, ρ, -, hwy⟩ :=
    exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_ends (E := univ)
      finite_univ (fun r _ ↦ hH r) (fun r _ ↦ hHper r) hW (fun r _ ↦ hJ r) (fun r _ ↦ hJper r) hK
      hKW (fun r _ ↦ hJt r) (fun r _ ↦ hy r) (fun r _ ↦ by simpa using hyper r 0)
      (fun r _ _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL r)
        ((hH r).of_le (by norm_num)) (hy r) (hnd r _ (hyper r) (hy r) (hyK r)))
      (fun r _ ↦ contDiff_positiveEndChart r 3) (fun r _ ↦ hS r)
      (fun r _ ↦ positiveEndChart_add_one r) hw (fun r _ ↦ hwK r) (fun r _ ↦ hwF r) fun r _ ↦
        eventually_eventually_forall_norm_comp_sub_le_and_integral_le
          isOpen_thricePuncturedSphereReal (contDiff_positiveEndChart r 3) (hS r)
          (positiveEndChart_add_one r) (hH r) (hHper r) hW (hJ r) (hJper r) hK hKW (hJt r) (hL r)
          (hnd r) (hyper r) (hy r) (hyK r) hu (huy r) (hAuy r) hw (hwK r) (hwF r) (hAwy r) hwu
          hdwu
  -- These bounds pass to the limit `u`.
  have huy' (r : Puncture) : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤
            C * exp (-(κ * s)) := by
    filter_upwards [eventually_ge_atTop ρ, eventually_gt_atTop 0] with s hs hs0 t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk, hk'⟩ := ((eventually_forall_norm_comp_sub_add_norm_fderiv_comp_sub_le
      isOpen_thricePuncturedSphereReal (fun k ↦ (hw k).differentiableOn (by norm_num))
      (hu.differentiableOn one_ne_zero) (contDiff_positiveEndChart r 1) hwu hdwu
      (isCompact_singleton (x := (s, t))) (by simpa using hS r (s, t) hs0) hε).and
        (hwy r (mem_univ r))).exists
    have h₁ := hk (s, t) rfl
    have h₂ := hk' s hs t ht
    have h₃ := norm_sub_le_norm_sub_add_norm_sub ((u ∘ positiveEndChart r) (s, t))
      ((w k ∘ positiveEndChart r) (s, t)) (y r t)
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (u ∘ positiveEndChart r) (s, t))
      (fderiv ℝ (w k ∘ positiveEndChart r) (s, t))
      ((snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H r t) (y r t)))
    rw [norm_sub_rev _ ((w k ∘ positiveEndChart r) (s, t))] at h₃
    rw [norm_sub_rev _ (fderiv ℝ (w k ∘ positiveEndChart r) (s, t))] at h₄
    linarith
  exact Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub (y := y) (T₁ := ρ) hpt hκ hu
    (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu
    (fun r ↦ by simpa only [(hy r _).deriv] using huy' r)
    (fun r ↦ by simpa only [(hy r _).deriv] using hwy r (mem_univ r))

end SymplecticForm

end TauCeti
