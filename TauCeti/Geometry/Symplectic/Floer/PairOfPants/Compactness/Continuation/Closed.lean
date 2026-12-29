/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Continuation

/-!
# Compactness of the pair-of-pants continuation family in a closed manifold

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and
the homotopy that proves it counts the pairs of pants with continuation necks on their ends: the
perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L` on
`S = ℂ ∖ {0, 1}`, with necks at the positions `L_q` from the inner Hamiltonians `G_q` to the outer
ones `H_q`, together with almost complex structures `J_L`. Moving the neck positions along a path
gives the one-parameter families whose broken ends are the two compositions of continuation maps
with pair-of-pants products. This file proves the interior part of Gromov–Floer compactness for
the solutions of such families in a closed manifold `M`, uniformly over a compact window of
parameters, with no condition on where the solutions take their values. The manifold theorem of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation` assumes instead that the
images stay in a compact subset of one symplectic chart.

The neck positions are given by a `C³` map `L : P → (Puncture → ℝ)` on a finite-dimensional real
normed space `P` of parameters, such as a path `P = ℝ` or the whole space of neck positions
`P = Puncture → ℝ`. The compactness theorem over a compact parameter window in a closed manifold,
`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset` in
the namespace `TauCeti.SmoothTwoForm` (`TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet`),
applies once its hypotheses are checked for the family.

* **The data in the charts of `M`.** The perturbations are smooth jointly in the neck positions,
  the domain point of `S` and the target point
  (`TauCeti.Floer.contMDiffAt_pairOfPantsContinuationPerturbation`), so their Hamiltonian vector
  fields read in the chart at any point of `M` are `C²` in `(p, z, y)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`; for fixed
  neck positions, `Cⁿ` for `C^(n+1)` Hamiltonians, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsContinuationPerturbation`), and
  their pushforwards through a `C¹` map `e` into a normed space are bounded over every compact
  set of pairs `(p, z)` with `z ∈ S`
  (`IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le` in
  the namespace `TauCeti.SmoothTwoForm`).
* **The energy bound.** If `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`, a solution whose
  topological energy `∫_S u^*ω + ∑ q, ±∫₀¹ H_q(t, x_q(t)) dt`, with the outer Hamiltonians at the
  asymptotic orbits, is at most `A` has Floer energy at most `A + ∑ q, (B_q + Δ_q)` over every part
  of `S`, whatever the neck positions, although the necks become arbitrarily long
  (`IsNondegenerate.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le` in the
  namespace `TauCeti.SmoothTwoForm`). The energy density of a solution with converging end loops
  and integrable area density is integrable
  (`IsNondegenerate.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation`, same
  namespace), so finite energy is a conclusion here, not a hypothesis.
* **The almost complex structures of the family.** The structures
  `TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex` of the family, built from
  a compatible base structure and period-one `C²` inner and outer end structures, are defined at
  the points of `S`. On the open set of parameters and points of `S` they are `C²` jointly with
  the target point
  (`TauCeti.SmoothTwoForm.Compatible.contMDiff_pairOfPantsContinuationAlmostComplex`, applied on
  that open set, so that any extension of the family off `S` is `C²` at the points of `S`:
  `TauCeti.SmoothTwoForm.Compatible.contMDiffAt_of_eq_pairOfPantsContinuationAlmostComplex`),
  hence `C²` read in the charts of `M`
  (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_almostComplexStructureAt`; for fixed neck
  positions, in the namespace `TauCeti.SmoothTwoForm.Compatible`,
  `contDiffOn_almostComplexInChartAt_of_eq_pairOfPantsContinuationAlmostComplex`), and they are
  tame. One extension off `S` with all of these properties, jointly in the parameters, is
  `exists_forall_eq_pairOfPantsContinuationAlmostComplex`, in the same namespace; for fixed neck
  positions it is `exists_eq_pairOfPantsContinuationAlmostComplex`.

The almost complex structures `J_p(z, x)` of the general theorem are any family tamed by `ω` on `S`
which, read in the charts of `M`, is `C²` jointly in `(p, z, y)` near the parameter and domain
windows. As in `TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet`, sizes in `M` are measured
through an injective differentiable map `e : M → F` into a normed space, such as the Whitney
embedding of a closed manifold, with the structures uniformly tame with respect to `e` and the
pushforwards through `e` of the Hamiltonian vector fields bounded.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, the theorem
`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation`
gives, for any family `J_p(z, x)` of tame structures which is `C²` read in the charts of `M` near
the parameter and domain windows, a threshold `δ > 0` such that every sequence of solutions for
parameters `pₖ` in a compact window `C ⊆ P`, with topological energy at most `A`, has a subsequence
whose parameters converge to some `p₀ ∈ C` and which converges on an open `Ω ⊆ D` off a finite set
`Z` of bubbling points, with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)`. The theorem of the same name in the
namespace `TauCeti.SmoothTwoForm.Compatible` is the same for the almost complex structures of the
family.

In the namespace `TauCeti.SmoothTwoForm.Compatible`, the theorem
`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pantsContinuation_of_integral_le`
is the version for the structures of the family which needs the solutions only on `Ω` and
assumes a bound `E₀` on their Floer energy over `Ω`, giving `#Z * δ ≤ E₀`; the parameters may then
also be fixed, as when the solutions are read in coordinates in which the data do not depend on
the neck positions. With the energy bound for the structures of the family,
`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le` in the same namespace, it
gives the theorem above.

On the whole domain, the theorem in `TauCeti.SmoothTwoForm.IsNondegenerate` named as the first
one above with the suffix `_global` added gives a subsequence converging on all of
`S` off a finite set `Z ⊆ S` with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)`, when the structures are
cylindrical on the ends, `J_p = J_q(t)` beyond some height for every `p ∈ C`. Over the compact
window `C` the neck positions are bounded, so beyond a fixed height the perturbations are the
cylindrical data `H_q(t) dt` of the outer Hamiltonians
(`TauCeti.Floer.exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm`, from
`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le`), and the theorem
for families with cylindrical ends of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global` applies.

The regularity of the limit, the bubbles at the points of `Z`, breaking along the three ends and
the broken limits as the neck positions go to infinity are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E X M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {e : M → F}

namespace IsNondegenerate

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ P] in
/-- For `C^(n+1)` inner and outer Hamiltonians and neck positions, each component
`(p, z) ↦ K_{L(p)}(z)(w)` of the perturbations of the continuation family is `C^(n+1)` jointly in
the parameter, the domain point of `S` and the target point, so its Hamiltonian vector field is
`Cⁿ` in every chart, on `P × S` times the chart target. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation {n : ℕ∞}
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry (H q)))
    {L : P → Puncture → ℝ} (hL : ContDiff ℝ (n + 1) L) (w : ℂ) (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (uncurry fun p z x ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) x w))
      ((univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (U := univ ×ˢ thricePuncturedSphereReal)
    (fun _ hp x ↦ contMDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      hL.contDiffAt hp.2 x w) α

omit [I.Boundaryless] [FiniteDimensional ℝ P] in
/-- Over a compact set `D` of pairs `(p, z)` of a parameter and a point of `S = ℂ ∖ {0, 1}`, the
pushforwards through a `C¹` map `e` into a normed space of the Hamiltonian vector fields of both
components of the perturbations `K_{L(p)}` of the continuation family are bounded by one
constant, uniformly in the point of the closed manifold `M`. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {L : P → Puncture → ℝ} (hL : ContDiff ℝ 1 L) {D : Set (P × (ℝ × ℝ))} (hD : IsCompact D)
    (hDS : ∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ L', ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L q.1) (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ L' ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L q.1) (equivRealProdCLM.symm q.2) y Complex.I)
          x)‖ ≤ L' := by
  have hb (w : ℂ) := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD he
    (f := fun (q : P × (ℝ × ℝ)) y ↦
      pairOfPantsContinuationPerturbation G H (L q.1) (equivRealProdCLM.symm q.2) y w)
    fun q hq x ↦ contMDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      hL.contDiffAt (hDS q hq) x w
  obtain ⟨b₁, hb₁⟩ := hb 1
  obtain ⟨b₂, hb₂⟩ := hb Complex.I
  exact ⟨max b₁ b₂, fun q hq x ↦ ⟨(hb₁ q hq x).trans (le_max_left _ _),
    (hb₂ q hq x).trans (le_max_right _ _)⟩⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- For fixed neck positions `L` and period-one `C^(n+1)` inner and outer Hamiltonians, the
Hamiltonian vector field of each component `z ↦ K_L(z)(w)` of the continuation perturbation, read
in the real coordinates of `S = ℂ ∖ {0, 1}` and in the chart of `M` at `α`, is `Cⁿ` on `S` times
the chart target. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsContinuationPerturbation {n : ℕ∞}
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry (H q))) (L : Puncture → ℝ)
    (w : ℂ) (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α
        fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x w)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt
    (fun _ hz x ↦ contMDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs L hz x w) α

/-- **Solutions of the pair-of-pants continuation family in a closed manifold converge off finitely
many bubbling points.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `G_q`,
`H_q` be period-one `C³` Hamiltonians with `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`, and let the
neck positions `L(p)` depend `C³` on a parameter `p` in a finite-dimensional real normed space `P`.
Let `J_p(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` for `p` in a compact window
`C ⊆ P` of parameters and `z ∈ S = ℂ ∖ {0, 1}` (in real coordinates), which read in the chart at
every point of `M` are `C²` jointly in `(p, z, y)` on `W × (chart target)`, for an open `W`
containing `C × D` with `D ⊆ S` compact. Let `e : M → F` be injective and differentiable, with the
structures uniformly tame with respect to `e` over `C × D`, `κ ‖d e v‖² ≤ ω(v, J_p(z) v)` with
`κ > 0`, and the pushforwards through `e` of the Hamiltonian vector fields of the two components of
`K_{L(p)}` at most `L'` there. There is a threshold `δ > 0` with the following property. Let `uₖ` be
`C³` maps from `S` to `M` solving the Floer equation `(du - X_{K_{L(pₖ)}})^{0,1} = 0` for the
structures `J_{pₖ}(z, u)`, with `pₖ ∈ C`, whose end loops `uₖ(φ_q(±R + i t))` converge pointwise to
loops `xₖ q` as `R → ∞`, whose symplectic area density is integrable over `S`, and whose topological
energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`, and let `Ω ⊆ D` be open; finiteness
of their energy is not assumed. Then there are a subsequence `φ`, a limit `p₀ ∈ C` of the parameters
`p_{φ n}` and a finite set `Z ⊆ Ω` with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` such that, along `φ`, every
disc about a point of `Z` eventually carries energy at least `δ`, the energy densities are uniformly
bounded on every compact subset of `Ω \ Z`, and the solutions converge on `Ω \ Z` to a continuous
map `v`, locally uniformly after applying `e` and pointwise in `M`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : P → Puncture → ℝ} (hL : ContDiff ℝ 3 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W) (hC : IsCompact C)
    (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hLs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y 1) x)‖ ≤
        L')
    (hLt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y
        Complex.I) x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄
      ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ K, IsCompact K → K ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ K, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  set S := thricePuncturedSphereReal
  have hWS : IsOpen (W ∩ univ ×ˢ S) := hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)
  have hCDWS : C ×ˢ D ⊆ W ∩ univ ×ˢ S :=
    subset_inter hCDW (prod_mono (subset_univ _) hDS)
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
      (Ks := fun p z x ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) x Complex.I)
      he he_inj hWS hC hD hCDWS
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 2) hω hG hH hGs
        hHs hL 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 2) hω hG hH hGs
        hHs hL Complex.I α).mono (prod_mono inter_subset_right subset_rfl))
      (fun p hp z hz ↦ hJt p hp z (hDS hz)) hκ hJc hLs hLt
  refine ⟨δ, hδ, fun Ω p u x A hΩ hΩD hpC hu hfl hx harea htop ↦ ?_⟩
  have hΩS : Ω ⊆ S := hΩD.trans hDS
  -- The energy densities are integrable, since the solutions have converging end loops and
  -- integrable area densities.
  have hint (k : ℕ) := hω.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hHB
    ((hu k).of_le (by norm_num)) (hx k) (harea k) (J := fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k)
  -- The Floer energy over `Ω` is at most the energy over `S`, which exceeds the topological energy
  -- by at most `∑ q, (B_q + Δ_q)`, whatever the neck positions.
  exact hconv hΩ hΩD hpC (fun k ↦ (hu k).mono hΩS) (fun k z hz ↦ hfl k z (hΩS hz))
    (fun k ↦ (hint k).mono_set hΩS) fun k ↦
      hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le hG hH
        (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hGB hHB hΔ
        ((hu k).of_le (by norm_num)) (hx k) (harea k)
        (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k) (htop k) hΩS

/-- **Solutions of the pair-of-pants continuation family in a closed manifold converge off finitely
many bubbling points on the whole domain.** Let `ω` be a nondegenerate two-form on a closed manifold
`M`, let `G_q`, `H_q` be period-one `C³` Hamiltonians with `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`, and let the neck positions `L(p)` depend `C³` on a parameter `p` in a
finite-dimensional real normed space `P`. Let `J_p(z, x)` be structures on the tangent spaces of
`M`, tamed by `ω` for `p` in a compact window `C ⊆ P` of parameters and `z ∈ S = ℂ ∖ {0, 1}` (in
real coordinates), which read in the chart at every point of `M` are `C²` jointly in `(p, z, y)` on
`W × (chart target)`, for an open `W` containing `C × S`, and which are cylindrical on the ends:
beyond `T₀` on the end `q` every `J_p`, `p ∈ C`, is `J_q(t, x)` in the end coordinates. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding, and over
every compact `D ⊆ S` let the structures be uniformly tame with respect to `e` and the pushforwards
through `e` of the Hamiltonian vector fields of the two components of `K_{L(p)}` be bounded,
uniformly in `p ∈ C`. There is a threshold `δ > 0` with the following property. Let `uₖ` be `C³`
maps from `S` to `M` solving the Floer equation `(du - X_{K_{L(pₖ)}})^{0,1} = 0` for the
structures `J_{pₖ}(z, u)`, with `pₖ ∈ C`, whose end loops `uₖ(φ_q(±R + i t))` converge pointwise to
loops `xₖ q` as `R → ∞`, whose symplectic area density is integrable over `S`, and whose
topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`; finiteness of their
energy is not assumed. Then there
are a subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}`, a finite set `Z ⊆ S` with
`#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` and a map `v`, continuous on `S \ Z`, such that along `φ` every
disc about a point of `Z` eventually carries energy at least `δ`, the energy densities are
eventually bounded near every point of `S \ Z`, and the solutions converge to `v` on `S \ Z`,
locally uniformly after applying `e` and pointwise in `M`. Over the compact window `C`
the necks stay below a fixed height, beyond which the perturbations are the cylindrical data
`H_q(t) dt` of the outer Hamiltonians, so the family is cylindrical on the ends with data
independent of `p`. -/
theorem
exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_global
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : P → Puncture → ℝ} (hL : ContDiff ℝ 3 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hLB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ L', ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y 1) x)‖ ≤ L' ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        L') :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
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
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  set S := thricePuncturedSphereReal
  have hWS : IsOpen (W ∩ univ ×ˢ S) := hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)
  -- Over `C` the necks stay below a fixed height `T`, beyond which the perturbations are
  -- `H_q(t) dt`.
  obtain ⟨T, hT⟩ := exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm G H hC
    hL.continuous.continuousOn
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical
      (K := fun p ↦ pairOfPantsContinuationPerturbation G H (L p)) hWS hC
      (subset_inter hCW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 2) hω hG hH hGs
        hHs hL 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 2) hω hG hH hGs
        hHs hL Complex.I α).mono (prod_mono inter_subset_right subset_rfl))
      hJt hJc hLB (T₀ := max T₀ T) (fun p hp q w x hw ↦ hT p hp q w x ((le_max_right _ _).trans hw))
      hH hHs (fun p hp q s t x hs ↦ hJe p hp q s t x ((le_max_left _ _).trans hs)) he he_inj
  refine ⟨δ, hδ, fun p u x A hpC hu hfl hx harea htop ↦ ?_⟩
  -- The energy densities are integrable, since the solutions have converging end loops and
  -- integrable area densities.
  have hint (k : ℕ) := hω.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hHB
    ((hu k).of_le (by norm_num)) (hx k) (harea k) (J := fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k)
  -- The Floer energy over `S` exceeds the topological energy by at most `∑ q, (B_q + Δ_q)`,
  -- whatever the neck positions.
  exact hconv hpC hu hfl hint fun k ↦
    hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le hG hH
      (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hGB hHB hΔ
      ((hu k).of_le (by norm_num)) (hx k) (harea k)
      (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k) (htop k) subset_rfl

end IsNondegenerate

namespace Compatible

variable {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ P] in
/-- Let `J_{(p, z)}` be structures on `M` indexed by parameters `p` and points `z` of the plane,
equal at every `z ∈ S` to the structure of the continuation family at the neck positions `L(p)`,
for a `C²` map `L`. Then `J` is `C²` jointly in `(p, z, x)` at every point with `z ∈ S`. -/
theorem contMDiffAt_of_eq_pairOfPantsContinuationAlmostComplex (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    {L : P → Puncture → ℝ} (hL : ContDiff ℝ 2 L)
    {Jf : P × (ℝ × ℝ) → SmoothAlmostComplexStructure I M}
    (hJf : ∀ q (hq : q.2 ∈ thricePuncturedSphereReal),
      Jf q = h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L q.1)
        ⟨equivRealProdCLM.symm q.2, hq⟩)
    {q : P × (ℝ × ℝ)} (hq : q.2 ∈ thricePuncturedSphereReal) (x : M) :
    ContMDiffAt (𝓘(ℝ, P × (ℝ × ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (2 : ℕ∞)
      (fun y : (P × (ℝ × ℝ)) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y.2
        ((Jf y.1).toEndomorphism y.2)) (q, x) := by
  -- On the open set `U` of points `((p, z), x)` with `z ∈ S`, the family is that of
  -- `contMDiff_pairOfPantsContinuationAlmostComplex`.
  let U : TopologicalSpace.Opens ((P × (ℝ × ℝ)) × M) :=
    ⟨{y | y.1.2 ∈ thricePuncturedSphereReal},
      isOpen_thricePuncturedSphereReal.preimage (continuous_snd.comp continuous_fst)⟩
  have hU : ContMDiff (𝓘(ℝ, P × (ℝ × ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y.val.2
        ((Jf y.val.1).toEndomorphism y.val.2)) :=
    (h₀.contMDiff_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s
      (L := fun y : U ↦ L y.val.1.1) (f := fun y : U ↦ equivRealProdCLM.symm y.val.1.2)
      (b := fun y : U ↦ y.val.2)
      (((hL.comp contDiff_fst).contMDiff.comp contMDiff_fst).comp contMDiff_subtypeVal)
      (((equivRealProdCLM.symm.contDiff.comp contDiff_snd).contMDiff.comp contMDiff_fst).comp
        contMDiff_subtypeVal)
      (contMDiff_snd.comp contMDiff_subtypeVal) fun y ↦ y.property).congr fun y ↦ by
        rw [hJf _ y.property]
  exact (contMDiffAt_subtype_iff (U := U) (x := ⟨(q, x), hq⟩)).1 (hU _)

omit [I.Boundaryless] [CompactSpace M] in
/-- **The structures of the continuation family at fixed neck positions are `C²` in the charts of
`M`.** Let `J_z` be structures on `M` indexed by the points `z` of the plane, equal at every
`z ∈ S` to the structure of the continuation family at the fixed neck positions `L₀`. Then `J`,
read in the chart at every point of `M`, is `C²` on `S` times the chart target. -/
theorem contDiffOn_almostComplexInChartAt_of_eq_pairOfPantsContinuationAlmostComplex
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (L₀ : Puncture → ℝ) {Jf : ℝ × ℝ → SmoothAlmostComplexStructure I M}
    (hJf : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      Jf z = h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀
        ⟨equivRealProdCLM.symm z, hz⟩)
    (α : M) :
    ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z ↦ (Jf z).almostComplexStructureAt)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
  -- `Jf` is the family over the parameter space `ℝ` with constant neck positions `L₀`, at the
  -- parameter `0`.
  contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := 2) (J := Jf)
    (fun z hz x ↦ (h₀.contMDiffAt_of_eq_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ hJ₁p
      hJ₂p hJ₁s hJ₂s (P := ℝ) (L := fun _ ↦ L₀) contDiff_const (Jf := fun q ↦ Jf q.2)
      (fun q hq ↦ hJf q.2 hq) (q := (0, z)) hz x).comp (z, x)
      ((((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd).contMDiffAt) α

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ P] in
/-- **The structures of the continuation family over a space of parameters, extended off `S`.**
For a `C²` map `L` from parameters to neck positions, there are smooth almost complex structures
`J_{(p, z)}` on `M`, indexed by the parameters `p` and the points `z` of the plane, equal at every
`z ∈ S` to the structure of the continuation family at the neck positions `L(p)`. Read in the chart
at every point of `M`, they are `C²` jointly in `(p, z)` on `P × S` times the chart target; at every
point of `S` they are tamed by `σ`, and `σ` pairs with them as with the structure of the family. -/
theorem exists_forall_eq_pairOfPantsContinuationAlmostComplex
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    {L : P → Puncture → ℝ} (hL : ContDiff ℝ 2 L) :
    ∃ Jf : P × (ℝ × ℝ) → SmoothAlmostComplexStructure I M,
      (∀ q (hq : q.2 ∈ thricePuncturedSphereReal),
        Jf q = h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L q.1)
          ⟨equivRealProdCLM.symm q.2, hq⟩) ∧
      (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun q ↦ (Jf q).almostComplexStructureAt)
        ((univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)) ∧
      (∀ q, q.2 ∈ thricePuncturedSphereReal → σ.Tames (Jf q)) ∧
      ∀ q (hq : q.2 ∈ thricePuncturedSphereReal) x v,
        h₀.isNondegenerate.symplecticFormAt x v ((Jf q).almostComplexStructureAt x v) =
          σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L q.1)
            ⟨equivRealProdCLM.symm q.2, hq⟩ x v) := by
  classical
  -- The structures of the family are defined at the points of `S`; extend them by `J₀`.
  let Jf : P × (ℝ × ℝ) → SmoothAlmostComplexStructure I M := fun q ↦
    if hq : q.2 ∈ thricePuncturedSphereReal then
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L q.1) ⟨equivRealProdCLM.symm q.2, hq⟩
    else J₀
  have hJf (q : P × (ℝ × ℝ)) (hq : q.2 ∈ thricePuncturedSphereReal) :
      Jf q = h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L q.1)
        ⟨equivRealProdCLM.symm q.2, hq⟩ :=
    dite_eq_left hq
  refine ⟨Jf, hJf, contDiffOn_almostComplexInChartAt_almostComplexStructureAt fun q hq x ↦
    h₀.contMDiffAt_of_eq_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hL
      hJf hq.2 x, fun q hq ↦ ?_, fun q hq x v ↦ ?_⟩
  · rw [hJf q hq]
    exact h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _
  · rw [hJf q hq, IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]

omit [I.Boundaryless] [CompactSpace M] in
/-- **The structures of the continuation family at fixed neck positions, extended off `S`.** There
are smooth almost complex structures `J_z` on `M`, indexed by the points `z` of the plane, equal at
every `z ∈ S` to the structure of the continuation family at the fixed neck positions `L₀`. Read in
the chart at every point of `M`, they are `C²` on `S` times the chart target; at every point of `S`
they are tamed by `σ`, and `σ` pairs with them as with the structure of the family. This is the
counterpart for the continuation family of
`TauCeti.SmoothTwoForm.Compatible.exists_eq_pairOfPantsAlmostComplex`, and the case of constant
neck positions of `exists_forall_eq_pairOfPantsContinuationAlmostComplex`. -/
theorem exists_eq_pairOfPantsContinuationAlmostComplex
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (L₀ : Puncture → ℝ) :
    ∃ Jf : ℝ × ℝ → SmoothAlmostComplexStructure I M,
      (∀ z (hz : z ∈ thricePuncturedSphereReal),
        Jf z = h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀
          ⟨equivRealProdCLM.symm z, hz⟩) ∧
      (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z ↦ (Jf z).almostComplexStructureAt)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) ∧
      (∀ z ∈ thricePuncturedSphereReal, σ.Tames (Jf z)) ∧
      ∀ z (hz : z ∈ thricePuncturedSphereReal) x v,
        h₀.isNondegenerate.symplecticFormAt x v ((Jf z).almostComplexStructureAt x v) =
          σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀
            ⟨equivRealProdCLM.symm z, hz⟩ x v) := by
  -- Restrict the family over the parameter space `ℝ` with constant neck positions `L₀` to the
  -- parameter `0`.
  obtain ⟨Jf, hJf, -, hJt, hJω⟩ := h₀.exists_forall_eq_pairOfPantsContinuationAlmostComplex J₁ J₂
    hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s (P := ℝ) (L := fun _ ↦ L₀) contDiff_const
  have hJf₀ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) := hJf (0, z) hz
  exact ⟨fun z ↦ Jf (0, z), hJf₀,
    h₀.contDiffOn_almostComplexInChartAt_of_eq_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂
      hJ₁p hJ₂p hJ₁s hJ₂s L₀ hJf₀, fun z hz ↦ hJt (0, z) hz, fun z hz ↦ hJω (0, z) hz⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **The finite energy of solutions for the structures of the family.** A solution of the
continuation family for the structures
`TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex` of the family, with
converging end loops and integrable symplectic area density, has integrable Floer energy density
over `S`, whatever the neck positions. -/
theorem integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hHB : ∀ q t x, |H q t x| ≤ B q) {L : Puncture → ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal := by
  classical
  -- The structures of the family are defined at the points of `S`; extend them by `J₀`.
  have hω := h₀.isNondegenerate
  exact hω.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation hG hH hGs hHs hHB hu
    hx harea
    (J := fun z ↦ if hz : z ∈ thricePuncturedSphereReal then
      (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z)
      else J₀.almostComplexStructureAt (u z))
    (fun z hz ↦ by
      rw [dite_eq_left hz]
      exact hω.tames_iff.1 (h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) _)
    (fun z hz ↦ by rw [dite_eq_left hz]; exact hfl z hz)

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy bound for the structures of the family.** The Floer energy of a solution of the
continuation family over a part `Ω` of `S`, for the structures
`TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex` of the family, is at most
its topological energy plus `∑ q, (B_q + Δ_q)`, whatever the neck positions; finiteness of its
energy is not assumed. -/
theorem setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : Puncture → ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {A : ℝ} (htop : (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (equivRealProdCLM.symm z) x Complex.I) u z ≤
      A + ∑ q, (B q + Δ q) := by
  classical
  -- The structures of the family are defined at the points of `S`; extend them by `J₀`.
  have hω := h₀.isNondegenerate
  exact hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le hG hH hGs hHs hGB
    hHB hΔ hu hx harea
    (J := fun z ↦ if hz : z ∈ thricePuncturedSphereReal then
      (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z)
      else J₀.almostComplexStructureAt (u z))
    (fun z hz ↦ by
      rw [dite_eq_left hz]
      exact hω.tames_iff.1 (h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) _)
    (fun z hz ↦ by rw [dite_eq_left hz]; exact hfl z hz) htop hΩ

/-- **Solutions of the pair-of-pants continuation family with bounded energy on a part of `S`
converge off finitely many bubbling points, for the structures of the family.** Let `σ` be a
two-form on a closed manifold `M` compatible with a smooth almost complex structure `J₀`, let the
inner and outer end structures `J₁ q t`, `J₂ q t` be tamed by `σ`, of period one in `t` and jointly
`C²` on `ℝ × M`, let `G_q`, `H_q` be period-one `C³` Hamiltonians, and let the neck positions
`L(p)` depend `C³` on a parameter `p` in a finite-dimensional real normed space `P`. Take a compact
window `C ⊆ P` of parameters, a compact window `D ⊆ S` and an injective differentiable
`e : M → F`, with the structures of the family uniformly tame with respect to `e` over `C × D`,
`κ ‖d e v‖² ≤ σ(v, J v)` with `κ > 0`, and the pushforwards through `e` of the Hamiltonian vector
fields of the two components of `K_{L(p)}` at most `L'` there. There is a threshold `δ > 0` with
the following property. Let `Ω ⊆ D` be open, and let `uₖ` be `C³` maps on `Ω` solving there the
Floer equation of the family for parameters `pₖ ∈ C`, with Floer energy over `Ω` at most `E₀`.
Then there are a subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}` and a finite set
`Z ⊆ Ω` with `#Z * δ ≤ E₀` such that, along `φ`, every disc about a point of `Z` eventually carries
energy at least `δ`, the energy densities are uniformly bounded on every compact subset of
`Ω \ Z`, and the solutions converge on `Ω \ Z` to a continuous map `v`, locally uniformly after
applying `e` and pointwise in `M`. -/
theorem
exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pantsContinuation_of_integral_le
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {L : P → Puncture → ℝ} (hL : ContDiff ℝ 3 L)
    {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C) (hD : IsCompact D)
    (hDS : D ⊆ thricePuncturedSphereReal)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ p ∈ C, ∀ z (hz : z ∈ D), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L p)
        ⟨equivRealProdCLM.symm z, hDS hz⟩ x v))
    (hLs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L')
    (hLt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y
        Complex.I) x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, p k ∈ C) → (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) Ω) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal), z ∈ Ω →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L (p k))
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦
              pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k))
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) Ω) →
      (∀ k, ∫ y in Ω, σ.floerEnergyDensity
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x
          Complex.I) (u k) y ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H (L (p (φ n))) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ K, IsCompact K → K ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ K, σ.floerEnergyDensity
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H (L (p (φ n))) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hω := h₀.isNondegenerate
  -- The structures of the family are defined at the points of `S`; extend them off `S`.
  obtain ⟨Jf, hJf, hJfs, hJft, hJfω⟩ := h₀.exists_forall_eq_pairOfPantsContinuationAlmostComplex
    J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s (hL.of_le (by norm_num))
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (Ks := fun p z x ↦ pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) x 1)
    (Kt := fun p z x ↦ pairOfPantsContinuationPerturbation G H (L p)
        (equivRealProdCLM.symm z) x Complex.I)
    (J := fun p z ↦ (Jf (p, z)).almostComplexStructureAt) he he_inj
    (isOpen_univ.prod isOpen_thricePuncturedSphereReal) hC hD (prod_mono (subset_univ _) hDS)
    hJfs
    (fun α ↦ hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 2) hG hH hGs hHs
      hL 1 α)
    (fun α ↦ hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 2) hG hH hGs hHs
      hL Complex.I α)
    (fun p _ z hz x ↦ hω.tames_iff.1 (hJft (p, z) (hDS hz)) x) hκ
    (fun p hp z hz x v ↦ (hJfω (p, z) (hDS hz) x v).trans_ge (hJc p hp z hz x v)) hLs hLt
  exact ⟨δ, hδ, fun Ω p u E₀ hΩ hΩD hpC hu hfl ↦ hconv hΩ hΩD hpC hu fun k z hz ↦ by
    simpa only [hJf (p k, z) (hDS (hΩD hz))] using hfl k z (hDS (hΩD hz)) hz⟩

/-- **Solutions of the pair-of-pants continuation family in a closed manifold converge off finitely
many bubbling points, for the structures of the family.** Let `σ` be a two-form on a closed
manifold `M` compatible with a smooth almost complex structure `J₀`, and let the inner and outer
end structures `J₁ q t`, `J₂ q t` be tamed by `σ`, of period one in `t` and jointly `C²` on
`ℝ × M`. Take the structures `TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex`
of the family at the neck positions `L(p)`, and otherwise the hypotheses of
`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation` in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for a compact window `C ⊆ P` of parameters
and a compact window `D ⊆ S`: the structures of the family are tame and regular in the charts of
`M`, so only the uniform tameness with respect to `e` and the bound on the Hamiltonian vector
fields remain as hypotheses. Then there is a threshold `δ > 0` such that every sequence of
solutions for parameters in `C` with topological energy at most `A` has a subsequence whose
parameters converge in `C` and which converges on an open `Ω ⊆ D` off a finite set `Z` of
bubbling points, with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : P → Puncture → ℝ} (hL : ContDiff ℝ 3 L)
    {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C) (hD : IsCompact D)
    (hDS : D ⊆ thricePuncturedSphereReal)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ p ∈ C, ∀ z (hz : z ∈ D), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L p)
        ⟨equivRealProdCLM.symm z, hDS hz⟩ x v))
    (hLs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L')
    (hLt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y
        Complex.I) x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄
      ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L (p k))
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦
              pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k))
              (equivRealProdCLM.symm z) x Complex.I)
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H (L (p (φ n))) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ L'', IsCompact L'' → L'' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L'', σ.floerEnergyDensity
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H (L (p (φ n))) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pantsContinuation_of_integral_le
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hL hC hD hDS he he_inj hκ hJc hLs hLt
  refine ⟨δ, hδ, fun Ω p u x A hΩ hΩD hpC hu hfl hx harea htop ↦ ?_⟩
  have hΩS : Ω ⊆ thricePuncturedSphereReal := hΩD.trans hDS
  -- The energy densities are integrable, since the solutions have converging end loops and
  -- integrable area densities.
  have hint (k : ℕ) := integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation h₀ J₁ J₂
    hJ₁ hJ₂ hG hH (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hHB
    ((hu k).of_le (by norm_num)) (hx k) (harea k) (hfl k)
  -- The Floer energy over `Ω` is at most the energy over `S`, which exceeds the topological energy
  -- by at most `∑ q, (B_q + Δ_q)`, whatever the neck positions.
  exact hconv hΩ hΩD hpC (fun k ↦ (hu k).mono hΩS) (fun k z hz _ ↦ hfl k z hz)
    (fun k ↦ (hint k).mono_set hΩS) fun k ↦
      setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁ hJ₂ hG hH
        (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hGB hHB hΔ
        ((hu k).of_le (by norm_num)) (hx k) (harea k) (hfl k) (htop k) hΩS

end Compatible


end TauCeti.SmoothTwoForm
