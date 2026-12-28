/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Closed

/-!
# Pairs of pants with continuation necks converge to a broken configuration

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and
the homotopy that proves it counts the pairs of pants with continuation necks on their ends: the
solutions `u` on `S = ℂ ∖ {0, 1}` of the Floer equation of the perturbations
`K_{L(p)} = TauCeti.Floer.pairOfPantsContinuationPerturbation G H (L p)`, with necks at the
positions `L(p)` from the inner Hamiltonians `G_q` to the outer ones `H_q`, for parameters `p` in
a finite-dimensional space `P`, and structures `J_p`. This file proves Gromov–Floer compactness up
to bubble trees for these solutions over a compact window of parameters, with fixed asymptotic
orbits at the three ends: a sequence `uₖ` of such solutions for parameters `pₖ` in a compact
window `C`, all asymptotic to the same orbit `x_q` of `H_q` at each end `q` and of topological
energy at most `A`, has a subsequence which converges to a broken configuration. In the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate` this is
`exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation`.

* **The limit on `S`.** The parameters converge to some `p₀ ∈ C`, and the solutions converge off a
  finite set `Z ⊆ S` of bubbling points, at each of which energy at least `δ` concentrates, to a
  `C³` solution `v` of the Floer equation of `K_{L(p₀)}` and `J_{p₀}` on all of `S`.
* **The chains of levels.** Along each end `q`, read in its positive end chart `φ'_q`, a chain of
  Floer cylinders `w i` of the end data `H'_q(t) dt` and `J_q(t)` of the outer Hamiltonian breaks
  off at heights escaping along the end and drifting apart: the window of length `ℓ_q` starting at
  each height carries energy at least `δ'_q`, and far out along the end every window of length
  `ℓ_q` away from all heights carries less. The levels run between orbits `γ 0, …, γ m` of `H'_q`.
* **The matching.** The chain along `q` starts at the end orbit of `v` at `q`, and ends at the
  orbit `t ↦ x_q(±t)` of `H'_q`, the common asymptotic orbit of the solutions read in `φ'_q`.

This is the theorem on families of data cylindrical on the ends,
`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical` in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit`, for the data `K_{L(p)}`.
Its hypotheses on the data hold for them:

* over the compact window `C` the neck positions are bounded, so beyond a fixed height `T` of every
  end each `K_{L(p)}` with `p ∈ C` is the cylindrical datum `H_q(t) dt` of the outer Hamiltonians
  (`TauCeti.Floer.exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm`);
* for `C⁴` Hamiltonians and neck positions, the components of `K_{L(p)}` are `C⁴` jointly in the
  parameter, the point of `S` and the target point, so their Hamiltonian vector fields are `C³` in
  the charts of `M` and, `M` being compact, bounded over every compact window of parameters and
  points of `S` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation` and
  `exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le`).

The bound on the energies over `S`, and their integrability, which that theorem takes, is the
energy identity of the family (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation` and
`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le`): if `|G_q|, |H_q| ≤ B_q`
and `|H_q - G_q| ≤ Δ_q`, a topological energy at most `A` bounds the energy by
`A + ∑ q, (B_q + Δ_q)`, whatever the neck positions. The convergence of the solutions along each
end to the orbit `x_q`, pointwise in the end coordinates, gives at `t = 0` the convergence in the
positive end chart which the chains of levels take.

When every frozen structure `J_p(z, ·)` is a smooth almost complex structure, a variant gives,
along one subsequence of its own, the same configuration with a bubble tree at every bubbling point
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation`, in the same
namespace): every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there, and a bubble tree of
that mass (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J_{p₀}(z, ·)` frozen at the
limit parameter, and every bubbling point of a level `w q i` carries a mass of at least `κ_q` and a
bubble tree of that mass for the end structure `J_q(t)` frozen there. The energies of `v` over `S`
and of all the levels, and the masses at all the bubbling points, are together at most
`A + ∑ q, (B_q + Δ_q)`. This is the theorem on families of data cylindrical on the ends with bubble
trees,
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric` in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit`, for the data `K_{L(p)}`.
Its rescalings at a bubbling point of `S` read the data at parameters near the limit parameter,
possibly outside `C`, so there the structures are assumed tamed on the whole open set `W` over
`S`, as in the bubble-tree theorem of the family,
`exists_pos_forall_exists_isBubbleTree_off_finset_pantsContinuation` in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Bubble.Tree`.

That no energy is lost on the necks between `v` and the levels is not treated here. The window
`C` is compact, so the neck positions stay bounded; the breaking along the necks as the neck
positions go to infinity is a different limit.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation`: pairs of pants with
  continuation necks, over a compact window of neck positions, of bounded topological energy and
  with fixed asymptotic orbits, converge to a broken configuration.
* `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation`: the same, with
  a bubble tree at every bubbling point of the limit and of the levels.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps and
  the compactness of its moduli spaces.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The inputs which the broken-limit theorems for families cylindrical on the ends take, for a
solution `u` of the Floer equation of `K_ℓ = pairOfPantsContinuationPerturbation G H ℓ` whose end
loops converge pointwise to one-periodic orbits `x_q` of the outer Hamiltonians `H_q` and whose
topological energy is at most `A`: its energy density is integrable over `S`, its energy is at
most `A + ∑ q, (B_q + Δ_q)`, and, read in the positive end chart `φ'_q`, its end loops at `t = 0`
converge to `x_q(0)` after applying `e`. -/
private theorem integrableOn_and_setIntegral_le_and_tendsto_pantsContinuation
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {ℓ : Puncture → ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {x : Puncture → ℝ → M}
    (hux : ∀ q t, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H ℓ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H ℓ (equivRealProdCLM.symm z) x
            Complex.I)
          u z).toLinearMap)
    {A : ℝ} (htop : (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
      ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A)
    (he : Continuous e) :
    IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H ℓ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H ℓ (equivRealProdCLM.symm z) x
          Complex.I) u) thricePuncturedSphereReal ∧
      ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H ℓ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H ℓ (equivRealProdCLM.symm z) x
          Complex.I) u z ≤ A + ∑ q, (B q + Δ q) ∧
      ∀ q, Tendsto (fun s ↦ e (u (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (x q (q.endSign * 0)))) := by
  refine ⟨hω.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation hG hH hGs hHs
      hHB hu hux harea hJ hfl,
    hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le hG hH hGs hHs hGB
      hHB hΔ hu hux harea hJ hfl htop subset_rfl, fun q ↦ (he.tendsto _).comp ?_⟩
  simpa only [mul_zero, positiveEndChart_mk, endChart_mk, ofReal_zero, zero_mul, add_zero]
    using hux q 0

/-- **Pairs of pants with continuation necks converge to a broken configuration.** Let `ω` be a
nondegenerate two-form on a closed smooth manifold `M`, let `G_q` and `H_q` be
period-one `C⁴` inner and outer Hamiltonians with `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`,
every one-periodic orbit of `H_q` and of the Hamiltonian `H'_q` of the positive end
(`TauCeti.Floer.positiveEndHamiltonian`) being nondegenerate, and let the neck positions `L(p)`
depend `C⁴` on a parameter `p` of a finite-dimensional space `P`. Let `J_p(z, x)` be structures on
the tangent spaces of `M`, tamed by `ω` for `p` in a compact window `C` and `z ∈ S = ℂ ∖ {0, 1}`,
which read in the chart at every point of `M` are `C³` jointly in `(p, z, y)` on
`W × (chart target)` for an open `W ⊇ C × S`, which over every compact part of `S` are uniformly
tame with respect to `e` for `p ∈ C`, and which beyond the height `T₀` are structures `J_q(t)`
independent of `p` in the positive end chart `φ'_q` of each end `q`. Let `e : M → F` be an
injective `C¹` map with injective differential into a finite-dimensional normed space, such as the
Whitney embedding. Then there are a height `T ≥ T₀` and constants `δ > 0`, and `δ'_q > 0`,
`ℓ_q > 0` and `κ_q > 0` for the ends, with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of `K_{L(pₖ)}` for `J_{pₖ}(z, u)`, with
`pₖ ∈ C`, whose end loops `uₖ(φ_q(±R + i t))` converge pointwise to a one-periodic orbit `x_q` of
`H_q` as `R → ∞`, the same for every `k`, whose symplectic area densities are integrable over `S`,
and whose topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, x_q t) dt` is at most `A`. Then along a
subsequence `φ`:

* the parameters converge to some `p₀ ∈ C`, and the solutions converge, locally uniformly after
  applying `e` and pointwise in `M`, off a finite set `Z ⊆ S` with
  `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)`, to a map `v` which is a `C³` solution of the Floer equation of
  `K_{L(p₀)}` and `J_{p₀}` on all of `S`, of integrable energy density, every disc about a point of
  `Z` eventually carrying energy at least `δ`;
* along every end `q` there are heights `σ i n`, `i < m`, above `max T 2 + 1`, escaping along the
  end and drifting apart, at which the energy of `u_(φ n) ∘ φ'_q` concentrates: every window
  `(σ i n, σ i n + ℓ_q)` carries energy at least `δ'_q` for the datum `H'_q(t) dt`, and far out
  along the end every window of length `ℓ_q` away from all heights carries less;
* there are levels `w i`, `C³` Floer cylinders of `H'_q(t) dt` and `J_q(t)` on the whole plane, of
  energy at most `A + ∑ q, (B_q + Δ_q)`, to which the ends translated by the heights converge,
  locally uniformly after applying `e`, off finite sets `Z i` with
  `#(Z i) * κ_q ≤ A + ∑ q, (B_q + Δ_q)`;
* the levels run between orbits `γ 0, …, γ m` of `H'_q`, the chain ends at the orbit
  `γ m = (t ↦ x_q(±t))` of the solutions read in `φ'_q`, and it starts at the end orbit of the
  limit: the loops `t ↦ v(φ'_q(s, t))` converge to `γ 0` as `s → ∞`, pointwise in `M` and
  uniformly after applying `e`.

The statement records of the height `T` only that `T₀ ≤ T` and that the heights `σ i n` of the
levels lie above `max T 2 + 1`. The proof chooses `T` so large, depending on the window `C`
through the neck positions, that the data are cylindrical beyond it; this cylindricity is not part
of the conclusion. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {L : P → Puncture → ℝ} (hL : ContDiff ℝ 4 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ T, T₀ ≤ T ∧ ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x Complex.I)
            (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I) v) thricePuncturedSphereReal ∧
        ∀ q, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ x q (q.endSign * t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ q ≤ A + ∑ q, (B q + Δ q) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y,
                IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i)) (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i) y ≤ A + ∑ q, (B q + Δ q) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  set S := thricePuncturedSphereReal
  -- Over the compact window the necks stay below a height `T₁`, beyond which every datum of the
  -- family is the cylindrical datum `H_q(t) dt` of the outer Hamiltonians.
  obtain ⟨T₁, hKH⟩ :=
    exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm G H hC
      hL.continuous.continuousOn
  -- The broken limit of the family of data `K_{L(p)}`, cylindrical beyond `max T₀ T₁`, whose
  -- data are smooth on the open set `W ∩ P × S ⊇ C × S`.
  obtain ⟨δ, hδ, δ', ℓ, κ, hpos, hlim⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical
      (K := fun p ↦ pairOfPantsContinuationPerturbation G H (L p)) (J := J) (T₀ := max T₀ T₁)
      (Jq := Jq) (hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)) hC
      (subset_inter hCW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 3) hG hH
        hGs hHs hL 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 3) hG hH
        hGs hHs hL Complex.I α).mono (prod_mono inter_subset_right subset_rfl)) hJt hJc
      (fun D hD hDS ↦ by
        obtain ⟨L', hL'⟩ :=
          hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le hG hH
            (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num))
            (hL.of_le (by norm_num)) (hC.prod hD) (fun r hr ↦ hDS hr.2) he
        exact ⟨L', fun p hp z hz x ↦ hL' (p, z) ⟨hp, hz⟩ x⟩)
      (fun p hp q w x hw ↦ hKH p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs ↦ hJe p hp q s t x ((le_max_left _ _).trans hs)) he he_inj hde hnd
      hnd'
  refine ⟨max T₀ T₁, le_max_left _ _, δ, hδ, δ', ℓ, κ, hpos,
    fun p u A x hpC hu hfl hx hux harea htop ↦ ?_⟩
  -- The energy identity of the family bounds the energies over `S` by the topological energy
  -- plus `∑ q, (B_q + Δ_q)`, whatever the neck positions, and gives their integrability; read in
  -- the positive end chart, the common end orbit `x_q` is the orbit `t ↦ x_q(±t)` of `H'_q`, to
  -- which the end loops converge at `t = 0`.
  have hin (k : ℕ) := integrableOn_and_setIntegral_le_and_tendsto_pantsContinuation hω hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hGB hHB hΔ
    ((hu k).of_le (by norm_num)) (hux k) (harea k) (J := fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k) (htop k) he.continuous
  -- The masses at the bubbling points are not needed here.
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, -, hZ, hcard, hconc, hv, hconv, hpt, hvfl, hint_v, -, -, -,
    hch⟩ := hlim (p := p) (u := u) (E := A + ∑ q, (B q + Δ q))
      (x := fun q t ↦ x q (q.endSign * t)) hpC hu hfl (fun k ↦ (hin k).1) (fun k ↦ (hin k).2.1)
      (fun q ↦ mem_periodicSolutions_positiveEndHamiltonian_iff.2 (by
        simpa only [endSign_mul_endSign_mul] using hx q)) fun k ↦ (hin k).2.2
  exact ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, hZ, hcard, hconc, hv, hconv, hpt, hvfl, hint_v, hch⟩

/-- **Pairs of pants with continuation necks converge to a broken configuration with bubble
trees.** Let `ω`, `G_q`, `H_q`, `B_q`, `Δ_q`, `L`, `J_p`, `W`, `C`, `T₀`, `J_q` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation`, except that the
structures `J_p(z, ·)` are tamed by `ω` at every point `(p, z)` of `W` with `z ∈ S` and uniformly
tame with respect to `e` over the compact subsets of `W` lying over `S`, and let moreover every
frozen structure `J_p(z, ·)`, `p ∈ C`, `z ∈ S`, be a smooth almost complex structure. Then there
are a height `T ≥ T₀` and constants `δ > 0`, and `δ'_q > 0`, `ℓ_q > 0` and `κ_q > 0` for the ends,
such that the solutions `uₖ` of that theorem have, along one subsequence `φ`, the limit `v` on
`S`, the chains of levels `w q i` along the ends and the matching of that theorem, and moreover:

* every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_(φ n)` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the disc, and
  `∫_S ρ(v) + ∑ m z ≤ A + ∑ q, (B_q + Δ_q)`;
* every `z ∈ Z` carries a bubble tree of mass `m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) along
  `u ∘ φ`, for the energies of the data at the parameters `p_(φ n)` and the smooth structure
  `J_{p₀}(z, ·)` frozen at the limit parameter and at `z`, with a mass gap `η > 0`;
* every bubbling point `z ∈ Zq q i` of a level `w q i` carries a mass `μ q i z ≥ κ_q`, the limit of
  the energies of the translated ends over small discs about `z` minus that of `w q i`, with
  `∫_{ℝ × [0, 1)} ρ(w q i) + ∑ μ q i z ≤ A + ∑ q, (B_q + Δ_q)`, and a bubble tree of mass `μ q i z`
  along the translated ends, for the smooth structure `J_q(t)` frozen at `z = (s, t)`, with a mass
  gap `η > 0`;
* all the pieces together carry no more energy than that:
  `∫_S ρ(v) + ∑_Z m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑_{Zq q i} μ q i z)` is at most
  `A + ∑ q, (B_q + Δ_q)`.

The rescalings at a bubbling point of `S` read the data at parameters near `p₀`, possibly outside
`C`, which is why taming is assumed on `W`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {L : P → Puncture → ℝ} (hL : ContDiff ℝ 4 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ T, T₀ ≤ T ∧ ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x Complex.I)
            (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I) v) thricePuncturedSphereReal ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x Complex.I)
            v y))) ∧
        (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I)
          v y) + ∑ z ∈ Z, m z ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        ∃ (k : Puncture → ℕ) (σ : ∀ q, Fin (k q) → ℕ → ℝ) (γ : ∀ q, Fin (k q + 1) → ℝ → M)
          (Zq : ∀ q, Fin (k q) → Finset (ℝ × ℝ)) (w : ∀ q, Fin (k q) → ℝ × ℝ → M)
          (μ : ∀ q, Fin (k q) → ℝ × ℝ → ℝ),
          (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
              Complex.I)
            v y) + ∑ z ∈ Z, m z +
            ∑ q, ∑ i, ((∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z) ≤
            A + ∑ q, (B q + Δ q) ∧
          ∀ q, (∀ i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop) ∧
          (∀ i, Tendsto (σ q i) atTop atTop) ∧ (∀ i n, max T 2 + 1 < σ q i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ q i n) (σ q i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T 2 + 1 + D ≤ s → (∀ i, D < |s - σ q i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          γ q (Fin.last (k q)) = (fun t ↦ x q (q.endSign * t)) ∧
          (∀ j, γ q j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Zq q i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
            (Zq q i).card * κ q ≤ A + ∑ q, (B q + Δ q) ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w q i) ∧
            (∀ s t, w q i (s, t + 1) = w q i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ q i n, 0)))) (e ∘ w q i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq q i} ∧
            (∀ y,
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w q i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (w q i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Zq q i, κ q ≤ μ q i z) ∧
            (∀ z ∈ Zq q i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (fun w ↦ u (φ n) (positiveEndChart q (w + (σ q i n, 0)))) y) atTop
              (𝓝 (μ q i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z ≤
                A + ∑ q, (B q + Δ q) ∧
            (∀ z ∈ Zq q i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jq q z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ positiveEndHamiltonian H q w.2)
                J₀ e η (fun n w ↦ u (φ n) (positiveEndChart q (w + (σ q i n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ q i z)) ∧
            TendstoUniformly (fun s t ↦ e (w q i (s, t))) (e ∘ γ q i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ w q i (s, t)) atBot (𝓝 (γ q i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (w q i (s, t))) (e ∘ γ q i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ w q i (s, t)) atTop (𝓝 (γ q i.succ t))) ∧
          TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ q 0) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ q 0 t)) := by
  -- Over the compact window the necks stay below a height `T₁`, beyond which every datum of the
  -- family is the cylindrical datum `H_q(t) dt` of the outer Hamiltonians.
  obtain ⟨T₁, hKH⟩ :=
    exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm G H hC
      hL.continuous.continuousOn
  -- The broken limit with bubble trees of the family of data `K_{L(p)}`, cylindrical beyond
  -- `max T₀ T₁`, whose data are smooth on the open set `W ∩ P × S ⊇ C × S`.
  obtain ⟨δ, hδ, δ', ℓ, κ, hpos, hlim⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric
      (K := fun p ↦ pairOfPantsContinuationPerturbation G H (L p)) (J := J) (T₀ := max T₀ T₁)
      (Jq := Jq) (hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)) hC
      (subset_inter hCW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 3) hG hH
        hGs hHs hL 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 3) hG hH
        hGs hHs hL Complex.I α).mono (prod_mono inter_subset_right subset_rfl))
      (fun p z hpz hz ↦ hJt (p, z) hpz.1 hz)
      (fun C' D hC' hD hCD hDS ↦ by
        obtain ⟨c, hc, hc'⟩ := hJc (C' ×ˢ D) (hC'.prod hD) (hCD.trans inter_subset_left)
          fun r hr ↦ hDS hr.2
        exact ⟨c, hc, fun p hp z hz ↦ hc' (p, z) ⟨hp, hz⟩⟩)
      (fun C' D hC' hD _ hDS ↦ by
        obtain ⟨L', hL'⟩ :=
          hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le hG hH
            (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num))
            (hL.of_le (by norm_num)) (hC'.prod hD) (fun r hr ↦ hDS hr.2) he
        exact ⟨L', fun p hp z hz x ↦ hL' (p, z) ⟨hp, hz⟩ x⟩)
      hJ₀ (fun p hp q w x hw ↦ hKH p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs ↦ hJe p hp q s t x ((le_max_left _ _).trans hs)) he he_inj hde hnd
      hnd'
  refine ⟨max T₀ T₁, le_max_left _ _, δ, hδ, δ', ℓ, κ, hpos,
    fun p u A x hpC hu hfl hx hux harea htop ↦ ?_⟩
  -- The energy identity of the family, and the end orbits read in the positive end charts.
  have hin (k : ℕ) := integrableOn_and_setIntegral_le_and_tendsto_pantsContinuation hω hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hGB hHB hΔ
    ((hu k).of_le (by norm_num)) (hux k) (harea k) (J := fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt (p k, z) (hCW ⟨hpC k, hz⟩) hz _) (hfl k) (htop k) he.continuous
  exact hlim (p := p) (u := u) (E := A + ∑ q, (B q + Δ q))
    (x := fun q t ↦ x q (q.endSign * t)) hpC hu hfl (fun k ↦ (hin k).1) (fun k ↦ (hin k).2.1)
    (fun q ↦ mem_periodicSolutions_positiveEndHamiltonian_iff.2 (by
      simpa only [endSign_mul_endSign_mul] using hx q)) fun k ↦ (hin k).2.2

end TauCeti.SmoothTwoForm.IsNondegenerate
