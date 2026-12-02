/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# A bubble at every bubbling point of the input-exchange family capped at `0`

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants gives a cylinder whose counts compare with continuation
maps. The comparison runs along the input-exchange family capped at `0`: the perturbations
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `c ∈ [0, 1]`, at a fixed neck length
`L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, with structures `J_c`. In a closed manifold `M`, a
sequence of smooth solutions `uₖ` for parameters `cₖ` in a compact window `C ⊆ [0, 1]`, of
bounded topological energy, has a subsequence whose parameters converge to some `c₀ ∈ C`,
converging in `C¹` off a finite set `Z ⊆ S₁` of bubbling points to a solution `v` for the limit
datum, and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`).

This file proves that every bubbling point carries a bubble, whose area is at most the energy lost
there (`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one`, in
the same namespace): along a further subsequence, the solutions rescaled at points `cₙ → z` by
factors `εₙ → 0` converge to a smooth plane `w : ℝ × ℝ → M`, holomorphic for the structure
`J_{c₀}(z, ·)` frozen at the limit parameter and the bubbling point, whose area
`∫ ω(∂ₛw, ∂ₜw)` lies between a quantum `κ(c₀, z) > 0`, fixed with the data before the sequence,
and the mass `m z`. The bubbling point may be the point `0` where the plane is inserted, which is
an ordinary point of `S₁`.

The rescaling at `z` reads the data on a neighbourhood of `(c₀, z)`, which contains parameters
outside `C`. So the structures are assumed tamed by `ω` on the open set `W` of data, off the
puncture `1`, and uniformly tame over its compact subsets, rather than only for parameters in `C`.
The Hamiltonian vector fields of the family are bounded over every compact set of pairs `(c, z)`
off the puncture (`exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedExchange_le`), so no
bound on them is assumed. The quanta and the bubbles come from the bubble at an energy
concentration point of a family, applied on a compact neighbourhood of `(c₀, z)` in `W`
(`exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric`), and the
upper bound by the mass is `TauCeti.le_ofReal_of_tendsto_setIntegral_ball`.

The bubbles are planes. Extending them to spheres of `M` needs the removal of their singularity at
infinity, which is not proved here, and neither is the breaking of Floer cylinders off the two
ends.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L : ℝ} {e : M → F}

/-- **Quanta and bubbles near a point of the input-exchange family capped at `0`.** At a point
`(c₀, z₀)` of the open set `W` of data, off the puncture `1`, at which the frozen structure
`J_{c₀}(z₀, ·)` is a smooth almost complex structure, there are a radius `r > 0`, with the closed
`r`-balls about `c₀` and `z₀` spanning a part of `W` off the puncture, and a quantum `κ > 0` such
that energy at least `δ > 0` concentrating at `z₀` along smooth solutions of the family on the disc
`B_r(z₀)`, for parameters converging to `c₀`, produces a bubble at `z₀`. This is
`exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric` for the data
of the family on `W ∩ (ℝ × S₁)`, where the Hamiltonian vector fields are bounded over compact sets
(`exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedExchange_le`). -/
private theorem exists_pos_closedBall_prod_subset_forall_exists_rescale_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, equivRealProdCLM.symm q.2 ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 1) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {c₀ : ℝ} {z₀ : ℝ × ℝ}
    (hcz₀ : (c₀, z₀) ∈ W) (hz₀ : equivRealProdCLM.symm z₀ ≠ 1)
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ∀ x v, J c₀ z₀ x v = J₀ x v) :
    ∃ r > 0, closedBall c₀ r ×ˢ closedBall z₀ r ⊆
        W ∩ univ ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ∧ ∃ κ > 0,
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, Tendsto c atTop (𝓝 c₀) → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ r)) →
      (∀ n, ∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (c n) y (u n y)) (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x Complex.I)
          (u n) y).toLinearMap) →
      (∀ ρ > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ ρ ∩ ball z₀ r, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x Complex.I)
        (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J c₀ z₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal κ ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∀ ρ > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ ρ, ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y)) atTop := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hX (w : ℂ) (α : M) := ((contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation
    hω hH hHs hL w α).of_le one_le_two).mono (prod_mono (inter_subset_right (s := W)) subset_rfl)
  exact hω.exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric
    (J := J) (Ks := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
    (Kt := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
    (hW.inter (isOpen_univ.prod (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)))
    (fun α ↦ ((hJ α).of_le one_le_two).mono (prod_mono inter_subset_left subset_rfl)) (hX 1)
    (hX Complex.I) (fun q hq ↦ hJt q hq.1 hq.2.2)
    (fun D hD hDW ↦ hJc D hD (hDW.trans inter_subset_left) fun q hq ↦ (hDW hq).2.2)
    (fun D hD hDW ↦ exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedExchange_le hω hH hHs
      hL hD (fun q hq ↦ (hDW hq).2.2) he) he he_inj ⟨hcz₀, mem_univ _, hz₀⟩ hJ₀

/-- **Gromov–Floer compactness for the input-exchange family capped at `0` in a closed manifold,
with a bubble at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold
`M`, let `H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`, fix a neck length `L > 4`, and
let `K_c` be the perturbations of the input-exchange family capped at `0`. Let `J_c(z, x)` be
structures on the tangent spaces of `M`, which read in the chart at every point of `M` are `C²`
jointly in `(c, z, y)` on `W × (chart target)` for an open `W ⊇ C × S₁`, where `C ⊆ [0, 1]` is a
compact window of parameters and `S₁ = ℂ ∖ {1}` the capped domain (in real coordinates), and
which beyond `T₀` are structures `J_q(t, x)` independent of `c` in the end coordinates of each
input end and of the output end recentred at `c`. Let `e : M → F` be an injective `C¹` map into a
normed space, such as the Whitney embedding. Let moreover the structures `J_c(z, ·)` be tamed by
`ω` for `(c, z) ∈ W` off the puncture `1`, uniformly tame with respect to `e` over every compact
subset of `W` off the puncture, and let every frozen structure `J_c(z, ·)`, `c ∈ C`, `z ∈ S₁`, be a
smooth almost complex structure. There are a threshold `δ > 0` and quanta `κ(c, z) > 0` for
`c ∈ C`, `z ∈ S₁` with the following property. Let `uₖ` be smooth maps from `S₁` to `M` solving
the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0` there for `J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose
loops along the input end at `1` and along the output end recentred at `cₖ` converge pointwise to
loops `x₁ₖ` and `x_∞ₖ`, with integrable energy and area densities over `S = ℂ ∖ {0, 1}` and
topological energy at most `A`. Then there are a subsequence `φ`, a limit `c₀ ∈ C` of the
parameters `c_{φ n}`, a finite set `Z ⊆ S₁`, a map `v` and masses `m` such that, along `φ`, the
conclusions of the energy theorem
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`
hold:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S₁ \ Z`, and the solutions converge to `v` on `S₁ \ Z`, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation for `K_{c₀}`, `J_{c₀}` on `S₁ \ Z`, with integrable energy
  density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and the energy of `v` over `S₁ \ Z` and the masses
  together are at most `A + (B_0 + (B_0 + B_1 + B_∞))`;

and moreover every point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres
`cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the frozen
structure `J_{c₀}(z, ·)`, such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w`
locally uniformly through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ(c₀, z)` and
the mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, equivRealProdCLM.symm q.2 ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 1) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × (ℝ × ℝ) → ℝ,
      (∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → 0 < κ (c, z)) ∧
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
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
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + (B zero + ∑ q, B q) ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J c₀ z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ (c₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  classical
  set S₁ := {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1}
  have hS₁ : IsOpen S₁ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  -- The energy theorem, whose taming and uniform taming are needed only over `C × S₁`.
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one
      hω hH hHs hB hL hW hC hC₀₁ hCW hJ (fun c hc z hz ↦ hJt (c, z) (hCW ⟨hc, hz⟩) hz)
      (fun D hD hD₁ ↦ (hJc _ (hC.prod hD) ((prod_mono subset_rfl fun z hz ↦ hD₁ z hz).trans hCW)
        fun q hq ↦ hD₁ q.2 hq.2).imp fun _ h ↦ ⟨h.1, fun c hc z hz ↦ h.2 (c, z) ⟨hc, hz⟩⟩)
      hJe hJe' he he_inj
  -- The radii and quanta at the points of `C × S₁`.
  have hloc (q : ℝ × (ℝ × ℝ)) (hq : q.1 ∈ C ∧ q.2 ∈ S₁) :=
    exists_pos_closedBall_prod_subset_forall_exists_rescale_cappedExchange hω hH hHs hL hW hJ hJt
      hJc he he_inj (hCW hq) hq.2 (hJ₀ q.1 hq.1 q.2 hq.2).choose_spec
  choose r hr hrW κ hκ hbub using hloc
  refine ⟨δ, hδ, fun q ↦ if h : q.1 ∈ C ∧ q.2 ∈ S₁ then κ q h else 1,
    fun c hc z hz ↦ by simpa [hc, show z ∈ S₁ from hz] using hκ (c, z) ⟨hc, hz⟩,
    fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := hacc hcC hu hfl hx₁ hxinf hint harea htop
  refine ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun z hz ↦ ?_⟩
  have hq : (c₀, z).1 ∈ C ∧ (c₀, z).2 ∈ S₁ := ⟨hc₀, hZ hz⟩
  have hballS : ball z (r (c₀, z) hq) ⊆ S₁ := fun y hy ↦
    (hrW _ hq (mk_mem_prod (mem_closedBall_self (hr _ hq).le) (ball_subset_closedBall hy))).2.2
  -- The capped domain `S₁` is the pair of pants `S` up to the null set `{0}`, so the energy
  -- densities, nonnegative on `S₁`, are integrable over `S₁`.
  have hint₁ (n : ℕ) := (hint n).mono_set_ae (show S₁ ≤ᵐ[volume] thricePuncturedSphereReal by
    filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz _ using hz)
  have hρ0 (n : ℕ) : ∀ y ∈ S₁, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x Complex.I)
      (u n) y := fun y hy ↦
    floerEnergyDensity_nonneg hω (hJt (c n, y) (hCW ⟨hcC n, hy⟩) hy _) (hfl n y hy)
  -- Energy at least `δ` concentrates at `z` within the disc of radius `r (c₀, z)`, so `z` carries
  -- a bubble for the structure frozen at `(c₀, z)`.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub (c₀, z) hq (c := fun n ↦ c (φ n)) (u := fun n ↦ u (φ n)) hcφ hδ
      (fun n ↦ (hu (φ n)).mono hballS) (fun n y hy ↦ hfl (φ n) y (hballS hy))
      (forall_eventually_le_setIntegral_ball_inter_of_subset isOpen_ball
        (mem_ball_self (hr _ hq)) hballS (fun n ↦ hint₁ (φ n)) (fun n ↦ hρ0 (φ n)) (hconc z hz))
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol,
    by simpa [hc₀, show z ∈ S₁ from hZ hz] using hκw, ?_⟩
  -- The area of the bubble is at most the mass lost at `z`.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hS₁ Z.finite_toSet (hZ hz)
  exact le_ofReal_of_tendsto_setIntegral_ball hS₁ (hZ hz) hr₀ (hint_v.mono_set hr₀S)
    (fun n ↦ hint₁ _) (fun n ↦ hρ0 _) ((hm z hz).mono fun ρ h ↦ h.comp hψ.tendsto_atTop) hwle

end TauCeti.SmoothTwoForm.IsNondegenerate
