/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Closed

/-!
# The limit of the pair-of-pants continuation family in a closed manifold is a Floer solution

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and
the homotopy that proves it counts the pairs of pants with continuation necks on their ends: the
perturbations `K_{L(p)} = TauCeti.Floer.pairOfPantsContinuationPerturbation G H (L p)` on
`S = ℂ ∖ {0, 1}`, with necks at the positions `L(p)` from the inner Hamiltonians `G_q` to the outer
ones `H_q`, for parameters `p` in a finite-dimensional real normed space `P`, with structures
`J_p`. In a closed manifold `M`, a sequence of solutions `uₖ` for parameters `pₖ` in a compact
window `C ⊆ P`, of bounded topological energy, has a subsequence whose parameters converge to some
`p₀ ∈ C` and which converges on `S` off a finite set `Z` of bubbling points, with energy densities
eventually bounded near every point of `S \ Z` (the whole-domain compactness theorem of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Closed`, whose name in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate` ends in `_pantsContinuation_global`). This file
proves that for smooth solutions the limit `v` is itself a member of the family on `S \ Z`, for the
limit parameter: `v` is `C¹` on `S \ Z`, it solves `(dv - X_{K_{L(p₀)}})^{0,1} = 0` there for
`J_{p₀}`, and the solutions converge to it in `C¹`, in the sense that the derivatives of the
coordinate expressions in every chart of `M` converge locally uniformly. In the same namespace,
this is `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation`.

Over the compact window `C` the neck positions are bounded, so beyond a fixed height the
perturbations are the cylindrical data `H_q(t) dt` of the outer Hamiltonians
(`TauCeti.Floer.exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm`), and the
family is cylindrical on the ends with data independent of `p`. The data of the family are `C²` in
the charts of `M` jointly in the parameter, the domain point and the chart coordinate: the
structures by hypothesis, and the Hamiltonian vector fields of the components of `K_{L(p)}`
because these are `C³` jointly in `(p, z, x)`
(`IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation` in the namespace
`TauCeti.SmoothTwoForm`). So the `C¹` convergence theorem for families of Floer pairs of pants
cylindrical in the fixed end charts applies (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_of_cylindrical`, of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity`), with the Floer energy
bounded by `A + ∑ q, (B_q + Δ_q)` whatever the neck positions
(`IsNondegenerate.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le`).

**The energy of the limit.** No energy is lost off the bubbling points: along a further
subsequence every bubbling point `z` carries a mass `m z ≥ δ`, the limit of the energies of small
discs about `z` minus the energy of `v` on the punctured disc, with
`∫_{S \ Z} ρ(v) + ∑ m z ≤ A + ∑ q, (B_q + Δ_q)`, the bound on the energy of each solution in terms
of its topological energy `A`
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation`, in
the same namespace). So the limit `v` is a member of the family for the limit parameter, of finite
energy on `S \ Z`, as its convergence to periodic orbits along the three ends and the removal of
its punctures at `Z` require. This is the case of the continuation family of the energy theorem for
families cylindrical in the fixed end charts (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`).

The bubbles at the points of `Z`, the Floer cylinders breaking off along the three ends and the
broken limits as the neck positions go to infinity are not treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): solutions of the pair-of-pants continuation family in
  a closed manifold converge in `C¹` off finitely many bubbling points to a solution for the limit
  parameter.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): the limit has finite energy off the bubbling points,
  and the energy of the solutions splits between the limit and masses of at least `δ` at the
  bubbling points.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Solutions of the pair-of-pants continuation family in a closed manifold converge in `C¹` off
finitely many bubbling points, to a solution for the limit parameter.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, let `G_q`, `H_q` be period-one `C³` Hamiltonians with
`|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`, and let the neck positions `L(p)` depend `C³` on a
parameter `p` in a finite-dimensional real normed space `P`. Let `J_p(z, x)` be structures on the
tangent spaces of `M`, tamed by `ω` for `p` in a compact window `C ⊆ P` of parameters and
`z ∈ S = ℂ ∖ {0, 1}` (in real coordinates), which read in the chart at every point of `M` are `C²`
jointly in `(p, z, y)` on `W × (chart target)` for an open `W ⊇ C × S`, and which beyond `T₀` on
each end `q` are structures `J_q(t, x)` independent of `p` in the end coordinates. Let `e : M → F`
be an injective `C¹` map into a normed space, such as the Whitney embedding, and over every compact
`D ⊆ S` let the structures `J_p`, `p ∈ C`, be uniformly tame with respect to `e` and the
pushforwards through `e` of the Hamiltonian vector fields of the two components of `K_{L(p)}` be
bounded. There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps from `S`
to `M` solving the Floer equation `(du - X_{K_{L(pₖ)}})^{0,1} = 0` for the structures
`J_{pₖ}(z, u)`, with `pₖ ∈ C`, whose end loops `uₖ(φ_q(±R + i t))` converge pointwise to loops
`xₖ q` as `R → ∞`, whose Floer energy and symplectic area densities are integrable over `S`, and
whose topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`. Then there are a
subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}`, a finite set `Z ⊆ S` with
`#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` and a map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K_{L(p₀)}})^{0,1} = 0` on `S \ Z` for `J_{p₀}(z, v)`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation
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
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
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
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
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
        (∀ L'', IsCompact L'' → L'' ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L'',
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x Complex.I)
              v y).toLinearMap := by
  have hWS : IsOpen (W ∩ univ ×ˢ thricePuncturedSphereReal) :=
    hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)
  -- Over `C` the necks stay below a fixed height `T`, beyond which the perturbations are
  -- `H_q(t) dt`, so the family is cylindrical on the ends with data independent of `p`.
  obtain ⟨T, hT⟩ := exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm G H hC
    hL.continuous.continuousOn
  -- The Hamiltonian vector field of each component `(p, z) ↦ K_{L(p)}(z)(w)` of the perturbations
  -- is `C²` in every chart, jointly in the parameter, the domain point of `S` and the target point.
  have hX (w : ℂ) (α : M) :=
    contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation hω hG hH hGs hHs hL w α
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_of_cylindrical
      (K := fun p ↦ pairOfPantsContinuationPerturbation G H (L p)) hWS hC
      (subset_inter hCW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hX 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hX Complex.I α).mono (prod_mono inter_subset_right subset_rfl)) hJt hJc hLB
      (T₀ := max T₀ T)
      (fun p hp q w x hw ↦ hT p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs ↦ hJe p hp q s t x ((le_max_left _ _).trans hs)) he he_inj
  refine ⟨δ, hδ, fun p u x A hpC hu hfl hx hint harea htop ↦ ?_⟩
  -- The Floer energy over `S` exceeds the topological energy by at most `∑ q, (B_q + Δ_q)`,
  -- whatever the neck positions.
  exact hconv hpC hu hfl hint fun k ↦
    hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le hG hH
      (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hGB hHB hΔ
      ((hu k).of_le (by norm_num)) (hx k) (hint k) (harea k)
      (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k) (htop k) subset_rfl

/-- **The energy of the limit of the pair-of-pants continuation family, and of its bubbling
points.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation`, there is a
threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of the Floer equation
`(du - X_{K_{L(pₖ)}})^{0,1} = 0` on `S = ℂ ∖ {0, 1}` for the structures `J_{pₖ}(z, u)`, with
`pₖ` in the compact window `C`, whose end loops converge to loops `xₖ q`, with integrable Floer
energy and symplectic area densities over `S` and topological energy
`∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` at most `A`. Then there are a subsequence `φ`, a limit
`p₀ ∈ C` of the parameters `p_{φ n}`, a finite set `Z ⊆ S`, a map `v` and masses `m` such that,
along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{L(p₀)}})^{0,1} = 0` on `S \ Z` for `J_{p₀}(z, v)`;
* the energy density of `v` for `K_{L(p₀)}` is integrable over `S \ Z`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over `S \ Z` and the masses together are at most `A + ∑ q, (B_q + Δ_q)`, the
  bound on the energy of each solution.

In particular the limit `v` is a member of the family for the limit parameter `p₀`, of finite
energy, on the pair of pants punctured at the bubbling points. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation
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
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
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
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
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
            Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x Complex.I)
            v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I)
          v y) + ∑ z ∈ Z, m z ≤ A + ∑ q, (B q + Δ q) := by
  have hWS : IsOpen (W ∩ univ ×ˢ thricePuncturedSphereReal) :=
    hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)
  -- Over `C` the necks stay below a fixed height `T`, beyond which the perturbations are
  -- `H_q(t) dt`, so the family is cylindrical on the ends with data independent of `p`.
  obtain ⟨T, hT⟩ := exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm G H hC
    hL.continuous.continuousOn
  have hX (w : ℂ) (α : M) :=
    contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation hω hG hH hGs hHs hL w α
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical
      hω (K := fun p ↦ pairOfPantsContinuationPerturbation G H (L p)) hWS hC
      (subset_inter hCW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hX 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hX Complex.I α).mono (prod_mono inter_subset_right subset_rfl)) hJt hJc hLB
      (T₀ := max T₀ T)
      (fun p hp q w x hw ↦ hT p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs ↦ hJe p hp q s t x ((le_max_left _ _).trans hs)) he he_inj
  refine ⟨δ, hδ, fun p u x A hpC hu hfl hx hint harea htop ↦ ?_⟩
  -- The Floer energy over `S` exceeds the topological energy by at most `∑ q, (B_q + Δ_q)`,
  -- whatever the neck positions.
  exact hconv hpC hu hfl hint fun k ↦
    hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le hG hH
      (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hGB hHB hΔ
      ((hu k).of_le (by norm_num)) (hx k) (hint k) (harea k)
      (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k) (htop k) subset_rfl

end TauCeti.SmoothTwoForm.IsNondegenerate
