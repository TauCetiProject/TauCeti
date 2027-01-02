/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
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
* In the namespace `TauCeti.SymplecticForm`,
  `exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants`: the same
  for members of `TauCeti.SymplecticForm.floerPairsOfPants` with fixed actions at the ends, together
  with a bound on the derivative of the limit in the cylindrical metric.
* In the same namespace,
  `exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPairsOfPants`: a Floer
  pair of pants has bounded derivative in the cylindrical metric.
* In the same namespace,
  `exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_apply_le_of_mem_floerPairsOfPants`: the
  same for the derivative in a fixed direction, with a bound on the whole plane.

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

section FloerPairsOfPants

variable {Q : Type*} {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : Q → ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **A Floer pair of pants has bounded derivative in the cylindrical metric.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, tamed by
`ω` for `x` in the compact set `B`. Suppose that the suspended Hamiltonian vector field of every end
Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.
Then `ρ^(-1/2) ‖dv‖` is bounded on `S` for every Floer pair of pants `v` in `B`, for the cylindrical
weight `ρ`. -/
theorem exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPairsOfPants
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) :
    ∃ C, ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C :=
  exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le
    (contDiffOn_one_of_mem_floerPairsOfPants hv) fun r ↦
      (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
        (hJet r) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).2

/-- **Directional derivatives of a Floer pair of pants are bounded in the cylindrical metric.** For
a Floer pair of pants `v` in `B` and data as in
`exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPairsOfPants`, the
function `ρ^(-1/2) ‖dv(e)‖` is bounded for every direction `e`. The bound holds on the whole plane:
the complement of `S` is finite, so the values there, which carry no information, do not matter. -/
theorem exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_apply_le_of_mem_floerPairsOfPants
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    (e : ℝ × ℝ) :
    ∃ C, ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z e‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPairsOfPants hKH hH hB
      hJet hJeq hL hnd hKs hKt hJ hv
  obtain ⟨C', hC'⟩ := (finite_compl_thricePuncturedSphereReal.image
    fun z ↦ ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z e‖).bddAbove
  refine ⟨max (C * ‖e‖) C', fun z ↦ ?_⟩
  by_cases hz : z ∈ thricePuncturedSphereReal
  · exact (((√(cylindricalWeight z))⁻¹ • fderiv ℝ v z).le_of_opNorm_le (hC z hz) _).trans
      (le_max_left _ _)
  · exact (hC' (mem_image_of_mem _ hz)).trans (le_max_right _ _)

/-- **Convergence of Floer pairs of pants in `W^{1,p}`.** Let `(K_c, J_c)` be data indexed by a set
of `c`, with the same ends: every `K_c` is equal to `H_q(t) dt` beyond `T₀` on each end `q`, for
`1`-periodic Hamiltonians `H_q`, and beyond `T₀` the structures `J_c(z, x)` read in the positive end
chart `φ'_r` of every end are `J_r(t, x)`, tamed by `ω` for `x` in the compact set `B`. Let every
perturbation `K_c` and every `J_c` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that the
suspended Hamiltonian vector field of every end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its evolution is defined,
and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Let `v` be a Floer pair of pants in `B` for `(K_c, J_c)`, and let `w_k` be Floer pairs of pants in
`B` for the data at `c_k`, with the same energy bound and the same actions at the ends. If the `w_k`
converge to `v` in `C¹` locally uniformly on `S`, then they converge to it in `W^{1,p}` for every
`1 ≤ p < ∞`; and `v` has bounded derivative in the cylindrical metric. No relation between the data
at `c_k` and at `c` is needed on the compact part of `S`. -/
theorem exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants
    (hKH : ∀ c q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K c w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ c r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J c p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {c₀ : Q} {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerPairsOfPants (K c₀) (J c₀) H B E a)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {c : ι → Q} {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerPairsOfPants (K (c k)) (J (c k)) H B E a)
    (hwv : TendstoLocallyUniformlyOn w v l thricePuncturedSphereReal)
    (hdwv : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l
      thricePuncturedSphereReal) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∃ C, ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) ∧
      (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - v)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (w k - v)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hws (k : ι) := contDiffOn_of_mem_floerPairsOfPants ((hKs (c k)).of_le (by simp))
    ((hKt (c k)).of_le (by simp)) (hJ (c k)) (hw k)
  -- The end Hamiltonians are smooth, as `K` is.
  have hHs (q : Puncture) := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH c₀ q) (hH q)
    ((hKs c₀).of_le (hle (n := 3))) ((hKt c₀).of_le (hle (n := 3)))
  -- Along every end `v` converges to an orbit, of action `a_r`.
  choose y hyper hy hyB hyv hA using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH c₀ r) (hH r)
      hB (hJet r) (hJeq c₀ r) (hL r) (hnd r) (hKs c₀) (hKt c₀) (hJ c₀) hv).1
  -- The end structures are smooth and periodic, as `J` is.
  have hJe (r : Puncture) :=
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (n := 2)
      ((hJ c₀).of_le (hle (n := 2))) (hJeq c₀ r)).contDiffOn (s := univ)
  have hJeper (r : Puncture) := periodic_of_forall_positiveEndChart_eq r (hJeq c₀ r)
  -- No energy is lost at the ends, so `w_k → v` in `W^{1,p}`.
  have hmem (r : Puncture) (ζ : ℝ × ℝ) (hζ : max T₀ 1 ≤ ζ.1) :
      positiveEndChart r ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal
      (zero_lt_one.trans_le ((le_max_right _ _).trans hζ))
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).differentiable (by norm_num)).comp (differentiable_const t |>.prodMk differentiable_id)
  have hv₁ := contDiffOn_one_of_mem_floerPairsOfPants hv
  refine ⟨exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPairsOfPants
      (hKH c₀) hH hB hJet (hJeq c₀) hL hnd (hKs c₀) (hKt c₀) (hJ c₀) hv,
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_tendsto
      (fun r ↦ contDiff_uncurry_positiveEndHamiltonian (hHs r))
      (fun r ↦ periodic_positiveEndHamiltonian (hH r)) isOpen_univ hJe hJeper hB (subset_univ _)
      hJet hL hnd hy hyper hyB hv₁ (fun r ↦ (hyv r).tendsto_at 0)
      (fun r ↦ (hA r).symm ▸ tendsto_hamiltonianAction_of_mem_floerPairsOfPants hv r)
      (fun k ↦ (hws k).of_le (hle (n := 3))) (R₁ := max T₀ 1)
      (fun r k ζ hζ ↦ mapsTo_of_mem_floerPairsOfPants (hw k) (hmem r ζ hζ)) (fun r k ζ hζ ↦
        isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_mem_floerPairsOfPants
          (hKH (c k) r) (hH r) (hHd r) (hJeq (c k) r) (hw k) ((le_max_left _ _).trans hζ)
          (zero_lt_one.trans_le ((le_max_right _ _).trans hζ)))
      (fun r ↦ .of_forall fun k ↦
        (hA r).symm ▸ tendsto_hamiltonianAction_of_mem_floerPairsOfPants (hw k) r) hwv hdwv p hpt⟩

end FloerPairsOfPants

end SymplecticForm

end TauCeti
