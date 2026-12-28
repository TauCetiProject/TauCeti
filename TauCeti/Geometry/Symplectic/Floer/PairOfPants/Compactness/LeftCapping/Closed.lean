/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.LeftCapping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping

/-!
# Compactness of the input-exchange family capped at `0` in a closed manifold

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts compare
with continuation maps. The comparison runs along the input-exchange family capped at `0`: the
perturbations `K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for `0 ≤ c ≤ 1`, at a fixed
neck length `L > 4`, on the capped domain `ℂ ∖ {1}`, together with almost complex structures
`J_c`. This file proves the interior part of Gromov–Floer compactness for the solutions of the
whole family in a closed manifold `M`, uniformly over a compact window of parameters, with no
condition on where the solutions take their values. The theorems of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping` assume instead that the
images stay in a compact subset of one symplectic chart.

The compactness theorem over a compact parameter window in a closed manifold,
`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset` in
the namespace `TauCeti.SmoothTwoForm` (`TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet`),
applies once its hypotheses are checked for the family.

* **The data in the charts of `M`.** The perturbations are smooth jointly in the parameter `c`,
  the point of the capped domain and the target point
  (`TauCeti.Floer.contMDiffAt_cappedExchangePerturbation`), so their Hamiltonian vector fields read
  in the chart at any point of `M` are `C²` in `(c, z, y)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`).
* **The energy bound.** Uniformly in `c ∈ [0, 1]`, the Floer energy over `S` exceeds the
  topological energy `∫_S u^*ω + ∫₀¹ H_1(t, x_1(t)) dt - ∫₀¹ H_∞(t, x_∞(t)) dt` by at most
  `B_0 + (B_0 + B_1 + B_∞)` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `abs_integral_floerEnergyDensity_cappedExchangePerturbation_sub_le`). The energy density of a
  solution is nonnegative wherever the structures are tamed and the capped puncture `0` is a null
  set, so this bounds the energy over every part of the capped domain, which may contain the
  capped puncture: bubbling at the inserted plane is covered (in the same namespace,
  `setIntegral_floerEnergyDensity_cappedExchangePerturbation_le`). The solutions are not assumed
  to have finite energy: for a solution with integrable symplectic area density whose end loops
  converge pointwise, the energy density is integrable over `S` (in the same namespace,
  `integrableOn_floerEnergyDensity_cappedExchangePerturbation_of_tendsto_endLoop`).
* **The almost complex structures of the family.** For the structures
  `TauCeti.SmoothTwoForm.Compatible.cappedExchangeAlmostComplex` of the family, built from a
  compatible base structure and period-one `C²` end structures, the structures read in the charts
  are `C²` in `(c, z, y)` for `-1 < c < 2` and `z ∈ ℂ ∖ {1}`
  (`TauCeti.SmoothTwoForm.Compatible.contMDiff_cappedExchangeAlmostComplex`, read in the charts by
  `TauCeti.Floer.contDiffOn_almostComplexInChartAt_almostComplexStructureAt`), and they are tame
  everywhere (`TauCeti.SmoothTwoForm.Compatible.tames_cappedExchangeAlmostComplex`).

As in `TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet`, sizes in `M` are measured through
an injective differentiable map `e : M → F` into a normed space, such as the Whitney embedding of a
closed manifold, with the structures uniformly tame with respect to `e` and the pushforwards
through `e` of the Hamiltonian vector fields bounded.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedExchange`: for
  any family `J_c(z, x)` of tame structures which is `C²` read in the charts of `M` near the
  parameter and domain windows, there is a threshold `δ > 0` such that every sequence of solutions
  for parameters `cₖ` in a compact window `C ⊆ [0, 1]`, with topological energy at most `A`, has a
  subsequence whose parameters converge to some `c₀ ∈ C` and which converges on an open `Ω ⊆ D`
  off a finite set `Z` of bubbling points, with `#Z * δ ≤ A + (B_0 + (B_0 + B_1 + B_∞))`.

In the namespace `TauCeti.SmoothTwoForm.Compatible`:

* `exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedExchange`
  is the same for the almost complex structures
  `TauCeti.SmoothTwoForm.Compatible.cappedExchangeAlmostComplex` of the family.

The regularity of the limit, the bubbles at the points of `Z` and breaking along the two ends are
not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L : ℝ} {e : M → F}

namespace IsNondegenerate

omit [I.Boundaryless] [CompactSpace M] in
/-- For `C^(n+1)` Hamiltonians, each component `(c, z) ↦ K_c(z)(w)` of the input-exchange family
capped at `0` is `C^(n+1)` jointly in the parameter, the point of the capped domain `S₁ = ℂ ∖ {1}`
and the target point, so its Hamiltonian vector field is `C^n` in every chart, jointly in the
parameter. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation
    (hω : ω.IsNondegenerate) {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry (H q))) (hL : 4 < L) (w : ℂ)
    (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x w))
      ((univ ×ˢ {z | equivRealProdCLM.symm z ≠ 1}) ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt
    (fun (p : ℝ × (ℝ × ℝ)) (hp : p ∈ univ ×ˢ {z | equivRealProdCLM.symm z ≠ 1}) x ↦
      contMDiffAt_uncurry_cappedExchangePerturbation_apply (n := n + 1) hH hHs hL w hp.2 x) α

/-- **Solutions of the input-exchange family capped at `0` in a closed manifold converge off
finitely many bubbling points.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let
`H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`, fix a neck length `L > 4`, and let `K_c`
be the perturbations of the input-exchange family capped at `0`. Let `J_c(z, x)` be structures on
the tangent spaces of `M`, tamed by `ω` for `c` in a compact window `C ⊆ [0, 1]` of parameters and
`z` in the capped domain `ℂ ∖ {1}` (in real coordinates), which read in the chart at every point
of `M` are `C²` jointly in `(c, z, y)` on `W × (chart target)`, for an open `W` containing `C × D`
with `D` a compact subset of the capped domain. Let `e : M → F` be injective and differentiable,
with the structures uniformly tame with respect to `e` over `C × D`,
`κ ‖d e v‖² ≤ ω(v, J_c(z) v)` with `κ > 0`, and the pushforwards through `e` of the Hamiltonian
vector fields of the two components of `K_c` at most `L'` there. There is a threshold `δ > 0` with
the following property. Let `uₖ` be `C³` maps from the capped domain to `M` solving the Floer
equation `(du - X_{K_{cₖ}})^{0,1} = 0` there for the structures `J_{cₖ}(z, u)`, with `cₖ ∈ C`,
whose loops along the input end at `1` and along the output end recentred at `cₖ` converge
pointwise to loops `x₁ₖ` and `x_∞ₖ`, whose symplectic area densities are integrable over
`S = ℂ ∖ {0, 1}`, and whose topological energy
`∫_S uₖ^*ω + ∫₀¹ H_1(t, x₁ₖ(t)) dt - ∫₀¹ H_∞(t, x_∞ₖ(t)) dt` is at most `A`, and let `Ω ⊆ D` be
open. Their Floer energy densities are then integrable over `S`
(`IsNondegenerate.integrableOn_floerEnergyDensity_cappedExchangePerturbation_of_tendsto_endLoop`),
so no finite-energy hypothesis is needed. Then there are a subsequence `φ`, a limit `c₀ ∈ C` of
the parameters `c_{φ n}` and a finite set `Z ⊆ Ω` with `#Z * δ ≤ A + (B_0 + (B_0 + B_1 + B_∞))`
such that, along `φ`, every disc about a point of `Z` eventually carries energy at least `δ`, the
energy densities are uniformly bounded on every compact subset of `Ω \ Z`, and the solutions
converge on `Ω \ Z` to a continuous map `v`, locally uniformly after applying `e` and pointwise in
`M`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} {D : Set (ℝ × ℝ)} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hD : IsCompact D) (hD₁ : ∀ z ∈ D, equivRealProdCLM.symm z ≠ 1)
    (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ c ∈ C, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    (hLs : ∀ c ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) y 1) x)‖ ≤ L')
    (hLt : ∀ c ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + (B zero + ∑ q, B q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y) ∧
        (∀ L'', IsCompact L'' → L'' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L'', ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  set S₁ : Set (ℝ × ℝ) := {z | equivRealProdCLM.symm z ≠ 1}
  have hS₁ : IsOpen S₁ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hWS : IsOpen (W ∩ univ ×ˢ S₁) := hW.inter (isOpen_univ.prod hS₁)
  have hCDWS : C ×ˢ D ⊆ W ∩ univ ×ˢ S₁ :=
    subset_inter hCDW (prod_mono (subset_univ _) hD₁)
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
      (Ks := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (Kt := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
      he he_inj hWS hC hD hCDWS
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation (n := 2) hω hH
        hHs hL 1 α).mono
        (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation (n := 2) hω hH
        hHs hL Complex.I α).mono
        (prod_mono inter_subset_right subset_rfl))
      (fun c hc z hz ↦ hJt c hc z (hD₁ z hz)) hκ hJc hLs hLt
  refine ⟨δ, hδ, fun Ω c u x₁ xinf A hΩ hΩD hcC hu hfl hx₁ hxinf harea hA ↦ ?_⟩
  have hΩS₁ : Ω ⊆ S₁ := hΩD.trans hD₁
  -- The energy densities are integrable over `S`, since the end loops converge.
  have hint (k : ℕ) :=
    hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation_of_tendsto_endLoop hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB hL (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
      (((hu k).of_le (by norm_num)).mono fun _ hz ↦ hz.2) (hx₁ k) (hxinf k) (harea k)
      (fun z hz ↦ hJt _ (hcC k) z hz.2 _) (fun z hz ↦ hfl k z hz.2)
  -- The pair of pants `S` has null complement, so `Ω` lies in `S` up to a null set.
  have hΩS : Ω ≤ᵐ[volume] thricePuncturedSphereReal := by
    filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz _ using hz
  -- The Floer energy over `Ω` is at most the energy over `S`, which exceeds the topological
  -- energy by at most `B_0 + (B_0 + B_1 + B_∞)`.
  exact hconv hΩ hΩD hcC (fun k ↦ (hu k).mono hΩS₁) (fun k z hz ↦ hfl k z (hΩS₁ hz))
    (fun k ↦ (hint k).mono_set_ae hΩS) fun k ↦
      hω.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le hH
        (fun q ↦ (hHs q).of_le (by norm_num)) hB hL (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
        (((hu k).of_le (by norm_num)).mono fun _ hz ↦ hz.2) (hx₁ k) (hxinf k) (hint k) (harea k)
        (fun z hz ↦ hJt _ (hcC k) z hz.2 _) (fun z hz ↦ hfl k z hz.2) (hA k) Ω

end IsNondegenerate

namespace Compatible

variable {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- **Solutions of the input-exchange family capped at `0` in a closed manifold converge off
finitely many bubbling points, for the structures of the family.** Let `σ` be a two-form on a
closed manifold `M` compatible with a smooth almost complex structure `J₀`, and let the end
structures `J q t` be tamed by `σ`, of period one in `t` and jointly `C²` on `ℝ × M`. Take the
structures `TauCeti.SmoothTwoForm.Compatible.cappedExchangeAlmostComplex` of the family at the neck
length `L > 4`, and otherwise the hypotheses of
`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedExchange` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for a compact window `C ⊆ [0, 1]` of
parameters and a compact window `D` of the capped domain `ℂ ∖ {1}`: the structures of the family
are tame and regular in the charts of `M`, so only the uniform tameness with respect to `e` and the
bound on the Hamiltonian vector fields remain as hypotheses. Then there is a threshold `δ > 0` such
that every sequence of solutions for parameters in `C` with topological energy at most `A` has a
subsequence whose parameters converge in `C` and which converges on an open `Ω ⊆ D` off a finite
set `Z` of bubbling points, with `#Z * δ ≤ A + (B_0 + (B_0 + B_1 + B_∞))`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedExchange
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) {C : Set ℝ}
    {D : Set (ℝ × ℝ)} (hC : IsCompact C) (hC₀₁ : C ⊆ Icc 0 1) (hD : IsCompact D)
    (hD₁ : ∀ z ∈ D, equivRealProdCLM.symm z ≠ 1)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ c ∈ C, ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.cappedExchangeAlmostComplex J hJ L c (equivRealProdCLM.symm z) x v))
    (hLs : ∀ c ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) y 1) x)‖ ≤ L')
    (hLt : ∀ c ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedExchangeAlmostComplex J hJ L (c k)
            (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + (B zero + ∑ q, B q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y) ∧
        (∀ L'', IsCompact L'' → L'' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L'', σ.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hω := h₀.isNondegenerate
  set S₁ : Set (ℝ × ℝ) := {z | equivRealProdCLM.symm z ≠ 1}
  have hS₁ : IsOpen S₁ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  -- The structures of the family are `C²` jointly in `(c, z, x)` for `-1 < c < 2` and `z` in the
  -- capped domain: restrict the global smoothness of the family to this open set of parameters.
  have hJ' (p : ℝ × (ℝ × ℝ)) (hp : p ∈ Ioo (-1) 2 ×ˢ S₁) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℝ × (ℝ × ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (2 : ℕ∞)
        (fun q : (ℝ × (ℝ × ℝ)) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
          ((h₀.cappedExchangeAlmostComplex J hJ L q.1.1
            (equivRealProdCLM.symm q.1.2)).toEndomorphism q.2)) (p, x) := by
    let U : TopologicalSpace.Opens ((ℝ × (ℝ × ℝ)) × M) :=
      ⟨(Ioo (-1) 2 ×ˢ S₁) ×ˢ univ, (isOpen_Ioo.prod hS₁).prod isOpen_univ⟩
    have hU := h₀.contMDiff_cappedExchangeAlmostComplex J hJ (n := 2) hJp hJs hL
      (c := fun q : U ↦ q.val.1.1) (f := fun q : U ↦ equivRealProdCLM.symm q.val.1.2)
      (b := fun q : U ↦ q.val.2)
      ((contDiff_fst.contMDiff.comp contMDiff_fst).comp contMDiff_subtypeVal)
      (((equivRealProdCLM.symm.contDiff.comp contDiff_snd).contMDiff.comp contMDiff_fst).comp
        contMDiff_subtypeVal)
      (contMDiff_snd.comp contMDiff_subtypeVal) (fun q ↦ q.property.1.1) fun q ↦ q.property.1.2
    exact contMDiffAt_subtype_iff (U := U) (x := ⟨(p, x), hp, trivial⟩) |>.mp (hU _)
  exact hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedExchange
    (J := fun c z ↦
      (h₀.cappedExchangeAlmostComplex J hJ L c (equivRealProdCLM.symm z)).almostComplexStructureAt)
    hH hHs hB hL ((isOpen_Ioo (a := (-1 : ℝ)) (b := 2)).prod hS₁) hC hC₀₁ hD hD₁
    (prod_mono (hC₀₁.trans (Icc_subset_Ioo (by norm_num) (by norm_num))) hD₁)
    (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := 2)
      (J := fun q : ℝ × (ℝ × ℝ) ↦
        h₀.cappedExchangeAlmostComplex J hJ L q.1 (equivRealProdCLM.symm q.2)) hJ')
    (fun c _ z _ x ↦ hω.tames_iff.1 (h₀.tames_cappedExchangeAlmostComplex J hJ L c _) x) he he_inj
    hκ (fun c hc z hz x v ↦ by
      simpa only [IsNondegenerate.symplecticFormAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJc c hc z hz x v)
    hLs hLt

end Compatible

end TauCeti.SmoothTwoForm
