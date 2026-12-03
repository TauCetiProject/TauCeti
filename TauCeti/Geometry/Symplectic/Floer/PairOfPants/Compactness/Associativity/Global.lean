/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.Global
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity

/-!
# Compactness of the associativity family on the whole domain

The associativity of the pair-of-pants product on homology compares the two compositions
`(x₁ x₂) x₃` and `x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
input ends at the moving punctures `c τ i = associativityCenter f τ i`, with scales
`a τ i = associativityScale f τ i`, for the plumbing factor `f = e^{-2πL} / 4`, and output end at
`∞`. Gromov–Floer compactness for this family is known on one compact window of the domain at a
time (`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_associativity…`
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Closed`). This file
proves it on the whole domain, in a closed manifold `M`: for a neck length `L > 4` and a compact
window `C` of parameters, a sequence of solutions for parameters `τₖ ∈ C`, of topological energy
at most `A`, has a subsequence whose parameters converge to some `τ₀ ∈ C` and which converges on the
plane minus the input punctures of `τ₀` off a finite set `Z` of bubbling points, with
`#Z * δ ≤ A + (∑ i, B i + Bout + 2 (BG + BG'))` for a threshold `δ > 0` that depends only on the
data. This is the finiteness of the bubbling set that the sphere trees at the bubbling points and
the breaking along the ends of the associativity homotopy start from.

It is the case of the associativity family of the whole-domain theorem for spheres with moving
input ends,
`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_movingEnds` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, whose hypotheses are checked as follows.

* **The configurations.** The centres and scales are smooth in `τ`
  (`TauCeti.Floer.contDiff_associativityCenter`, `TauCeti.Floer.contDiff_associativityScale`),
  and for `L ≥ 0` the scales are nonzero and the input discs `‖w - c τ i‖ < ‖a τ i‖ / 2` pairwise
  disjoint
  (`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`).
* **The ends.** For `L > 2` the family is `H_i(t) dt` beyond the height `2` of every input end,
  read through its end lift `z ↦ c τ i + a τ i φ₀(z)`, and `Hout(t) dt` beyond the height `2` of
  the output end (`TauCeti.Floer.associativityPerturbation_cylindricalEndLift_of_pos`,
  `TauCeti.Floer.associativityPerturbation_cylindricalEndLift_inf_of_le`).
* **Smoothness.** For `L > 4` the components of the family are `C³` jointly in `τ`, the domain
  point off the input punctures and the target point
  (`TauCeti.Floer.contMDiffAt_uncurry_associativityPerturbation_apply`), so their Hamiltonian
  vector fields are `C²` in every chart and bounded over compact parts of the set of pairs `(τ, z)`
  with `z` off the punctures of `τ`.
* **The energy.** The Floer energy over the sphere minus its punctures exceeds the topological
  energy by at most `∑ i, B i + Bout + 2 (BG + BG')`
  (`IsNondegenerate.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le` in the
  namespace `TauCeti.SmoothTwoForm`).

The structures `J_τ` are taken cylindrical beyond some height `T₀` on each end, read through the
end lift of each input end and through `φ_∞` on the output end, with end structures independent
of `τ`. For smooth solutions, the limit is a `C¹` solution of the Floer equation of the limit
datum off `Z`, by
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Regularity`. The bubbles at
the points of `Z`, the Floer cylinders breaking off along the four ends and the long-neck ends
`L → ∞` are not treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_associativityPerturbation`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`: whole-domain compactness off finitely many
  bubbling points for the associativity family in a closed manifold.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}
  {L : ℝ} {e : M → F}

omit [I.Boundaryless] in
/-- For `L > 4`, the pushforwards by a `C¹` map `e` into a normed space of the Hamiltonian vector
fields of both components of the associativity family, read in the real coordinates of the domain,
are bounded by one constant over every compact set `D` of pairs `(τ, z)` with `z` off the input
punctures of the configuration at `τ`, uniformly in the point of the closed manifold `M`. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_associativityPerturbation_le_of_isCompact
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L)
    {D : Set (ℝ × (ℝ × ℝ))} (hD : IsCompact D)
    (hDS : ∀ q ∈ D, ∀ i, equivRealProdCLM.symm q.2 ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ b, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ associativityPerturbation H Hout G G' L q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤
          b ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ associativityPerturbation H Hout G G' L q.1 (equivRealProdCLM.symm q.2) y
          Complex.I) x)‖ ≤ b := by
  have hb (v : ℂ) := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD he
    (f := fun (q : ℝ × (ℝ × ℝ)) y ↦
      associativityPerturbation H Hout G G' L q.1 (equivRealProdCLM.symm q.2) y v)
    fun q hq x ↦ contMDiffAt_uncurry_associativityPerturbation_apply (n := 1) hH hHs hHout hHouts
      hG hGs hG' hG's hL v (hDS q hq) x
  obtain ⟨b₁, hb₁⟩ := hb 1
  obtain ⟨b₂, hb₂⟩ := hb Complex.I
  exact ⟨max b₁ b₂, fun q hq x ↦ ⟨(hb₁ q hq x).trans (le_max_left _ _),
    (hb₂ q hq x).trans (le_max_right _ _)⟩⟩

/-- **Solutions along the associativity family in a closed manifold converge off finitely many
bubbling points on the whole domain.** Let `ω` be a nondegenerate two-form on a closed manifold
`M`, let `H i`, `Hout`, `G` and `G'` be period-one `C³` Hamiltonians with `|H i| ≤ B i`,
`|Hout| ≤ Bout`, `|G| ≤ BG` and `|G'| ≤ BG'`, and let `L > 4`. Let `J_τ(z, x)` be structures on the
tangent spaces of `M`, for `τ` in a compact window `C` of parameters and `z` off the input punctures
`c τ i` of the configuration at `τ`, tamed by `ω` there, which read in the chart at every point of
`M` are `C²` jointly in `(τ, z, y)` on `W × (chart target)` for an open `W` containing these pairs
`(τ, z)`, and which beyond `T₀` are structures `J_i(t, x)` independent of `τ` on the input end `i`,
read through its end lift `z ↦ c τ i + a τ i φ₀(z)`, and `J_∞(t, x)` on the output end, read through
`φ_∞`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding,
and over every compact set of such pairs `(τ, z)` let the structures be uniformly tame with respect
to `e`. There is a threshold `δ > 0` with the following property. Let `uₖ` be `C³` maps from the
plane minus the punctures of the configuration at `τₖ ∈ C` into `M` solving the Floer equation for
`K_{τₖ}` and `J_{τₖ}` there, with integrable area density, whose loops along the input ends
converge pointwise to loops `xₖ i` and along the output end to a loop `xoutₖ`, and whose
topological energy `∫ uₖ^*ω + ∑ i, ∫₀¹ H_i(t, xₖ i t) dt - ∫₀¹ Hout(t, xoutₖ t) dt` is at most
`A`. Finite energy is not assumed: the energy densities are nonnegative, hence integrable
(`SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_associativityPerturbation`).
Then there are a subsequence `φ`, a limit `τ₀ ∈ C` of the parameters `τ_{φ n}`, a finite set
`Z` off the punctures of `τ₀` with `#Z * δ ≤ A + (∑ i, B i + Bout + 2 (BG + BG'))` and a map `v`,
continuous off `Z` and the punctures of `τ₀`, such that along `φ` every disc about a point of `Z`
eventually carries energy at least `δ`, the energy densities are eventually bounded near every
other point off the punctures of `τ₀`, and the solutions converge to `v` there, locally uniformly
after applying `e` and pointwise in `M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G')) {B : Fin 3 → ℝ}
    {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG : ∀ t x, |G t x| ≤ BG) (hBG' : ∀ t x, |G' t x| ≤ BG') (hL : 4 < L) {C : Set ℝ}
    (hC : IsCompact C) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∀ x, (hω.symplecticFormAt x).Tames (J τ z x))
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Fin 3 → ℝ → M⦄
      ⦃xout : ℕ → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x k i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M),
        ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        Z.card * δ ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
          ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A',
          ∀ᶠ n in atTop, ∀ w ∈ N, ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) w ≤ A') ∧
        ContinuousOn v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- The parameters and the domain points off the input punctures form an open set.
  set S := {q : ℝ × (ℝ × ℝ) | ∀ i, equivRealProdCLM.symm q.2 ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i}
  have hSo : IsOpen S := isOpen_setOf_forall_ne_associativityCenter _
  have hK (v : ℂ) (q : ℝ × (ℝ × ℝ)) (hq : q ∈ S) (x : M) :=
    contMDiffAt_uncurry_associativityPerturbation_apply hH hHs hHout hHouts hG hGs hG' hG's hL v
      hq x
  have hconf := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
    (show 0 ≤ L by linarith)
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_movingEnds
      (K := associativityPerturbation H Hout G G' L) (J := J) (hW.inter hSo) hC
      (c := fun τ ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (a := fun τ ↦ associativityScale (Real.exp (-(2 * π * L)) / 4) τ)
      (contDiff_associativityCenter (n := 0) _).continuous.continuousOn
      (contDiff_associativityScale (n := 0) _).continuous.continuousOn
      (fun τ _ ↦ (hconf τ).1) (fun τ _ ↦ (hconf τ).2.1)
      (fun τ hτ z hz ↦ ⟨hCW τ hτ z hz, hz⟩)
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK 1) α).mono
        (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK Complex.I) α).mono
        (prod_mono inter_subset_right subset_rfl))
      hJt hJc
      (fun Q hQ hQS ↦
        exists_forall_norm_mvfderiv_hamiltonianVectorField_associativityPerturbation_le_of_isCompact
          hω hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
          (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL hQ (fun q hq ↦ (hQS q hq).2)
          he)
      (T₀ := max T₀ 2) (H := H) (Hout := Hout)
      (fun τ _ i z x v hz ↦ by
        rw [associativityPerturbation_cylindricalEndLift_of_pos (by linarith) τ (hH i)
          (by linarith [le_max_right T₀ 2]), Real.smoothTransition.one_of_one_le
            (by linarith [le_max_right T₀ 2]), one_mul])
      (fun τ _ z x v hz ↦ by
        rw [associativityPerturbation_cylindricalEndLift_inf_of_le (by linarith) τ hHout
          (by linarith [le_max_right T₀ 2]), Real.smoothTransition.one_of_one_le
            (by linarith [le_max_right T₀ 2]), one_mul])
      hH hHs hHout hHouts (fun τ hτ i s t x hs ↦ hJe τ hτ i s t x ((le_max_left _ _).trans hs))
      (fun τ hτ s t x hs ↦ hJe' τ hτ s t x ((le_max_left _ _).trans hs)) he he_inj
  refine ⟨δ, hδ, fun τ u x xout A hτC hu hfl hx hxout hA hAtop ↦ ?_⟩
  -- The energy density of each solution is nonnegative, so it is integrable.
  have hE (k : ℕ) := hω.integrableOn_floerEnergyDensity_associativityPerturbation hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
    (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL (τ k) hB hBout hBG hBG'
    ((hu k).of_le (by norm_num))
    (fun y hy ↦ floerEnergyDensity_nonneg hω (hJt _ (hτC k) y hy _) (hfl k y hy)) (hA k)
  -- The energy is at most the topological energy plus the curvature bound of the family.
  exact hconv (p := τ) (E := A + (∑ i, B i + Bout + 2 * (BG + BG'))) hτC hu hfl hE fun k ↦ by
    have hbd := (abs_le.1 (hω.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL (τ k) hB hBout hBG hBG'
      ((hu k).of_le (by norm_num)) (hx k) (hxout k) (hE k) (hA k))).2
    linarith [hAtop k]

end TauCeti.SmoothTwoForm.IsNondegenerate
