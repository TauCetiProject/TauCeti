/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree.OpenSet
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubble trees on the broken limit of families of Floer pairs of pants

Let `K_p` and `J_p(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, over parameters `p`
in a compact window `C` of a finite-dimensional space, cylindrical on the ends with end data
independent of the parameter, as for the families of perturbations used to make the moduli spaces
of the pair-of-pants product transverse. Floer pairs of pants `uₖ` for parameters `pₖ ∈ C`, of
bounded energy and with fixed asymptotic orbits, converge along a subsequence to a broken
configuration
(`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`): the parameters converge to some `p₀ ∈ C`, the
solutions converge off a finite set `Z ⊆ S` of bubbling points to a solution `v` of the limit
datum, and along every end a chain of Floer cylinders breaks off, running from the end orbit of `v`
to the common asymptotic orbit of the solutions.

This file adds the sphere bubbles at the bubbling points of `S` to this configuration
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric`, in the
same namespace). When the data are tamed by `ω` on an open set `W` of pairs `(p, z)` containing
`C × S`, uniformly tame and with bounded Hamiltonian vector fields over the compact products
`C' × D ⊆ W` with `D ⊆ S`, and every frozen structure `J_p(z, ·)`, `p ∈ C`, `z ∈ S`, is a smooth
almost complex structure, then one subsequence carries the limit `v` on `S \ Z`, the masses
`m z ≥ δ` lost at the bubbling points, with `∫_{S \ Z} ρ(v) + ∑ m z ≤ E`, a bubble tree of mass
`m z` at every `z ∈ Z` for the structure `J_{p₀}(z, ·)` frozen at the limit parameter and at `z`
(`TauCeti.SmoothTwoForm.IsBubbleTree`), and the chains of levels along the three ends. For fixed
data this is `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical`.

The trees are found by rescaling the solutions at the bubbling points, which reads the data on a
neighbourhood of `(p₀, z)` that contains parameters outside `C`. The data are therefore assumed
tame on the open set `W` rather than only over `C × S`, as the parametric tree theorem on an open
set of data, `exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_isOpen`, requires.

The bubbling points of the levels are not given bubble trees here, and the energy carried by the
necks between the pair of pants and its levels is not accounted for.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 and the proof of Theorem 5.3.1, on the bubble
  tree at a point where energy concentrates.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {H : Puncture → ℝ → M → ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}

/-- **Families of Floer pairs of pants converge to a broken configuration, with a bubble tree at
every bubbling point.** Let `ω` be a nondegenerate two-form on a closed smooth manifold `M`, and let
`K_p` and `J_p(z, x)` be perturbations on `S = ℂ ∖ {0, 1}` and structures on the tangent spaces of
`M`, over parameters `p` of a finite-dimensional space, which read in the chart at every point of
`M` are `C³` jointly in `(p, z)` on an open set `W` of pairs `(p, z)`, containing `C × S` for a
compact window `C` of parameters. Let `J_p(z, ·)` be tamed by `ω` for `(p, z) ∈ W` with `z ∈ S`,
uniformly tame with respect to `e` and with the Hamiltonian vector fields of `K_p` bounded through
`e` over every compact product `C' × D ⊆ W` with `D ⊆ S`, and let every frozen structure
`J_p(z, ·)`, `p ∈ C`, `z ∈ S`, be a smooth almost complex structure. Let beyond the height `T₀` of
every end `q` the perturbation be `H_q(t) dt` in the end chart `φ_q` (that is, `H'_q(t) dt` in the
positive end chart `φ'_q`) and the structure be `J_q(t)` in `φ'_q`, for every `p ∈ C`. Let every
`H_q` be `C⁴` and of period one, with every one-periodic orbit of `H_q` and of the end Hamiltonian
`H'_q` of `φ'_q` nondegenerate, and let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space. Then there are a threshold `δ > 0` and
constants `δ_q > 0`, `ℓ_q > 0` and `κ_q > 0` for the ends with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of `K_{pₖ}` for `J_{pₖ}`, with `pₖ ∈ C`,
with integrable energy density and energy at most `E` over `S`, and let every `e(uₖ(φ'_q(s, 0)))`
converge to `e(x_q(0))` as `s → ∞`, for one-periodic orbits `x_q` of `H'_q`. Then along a
subsequence `φ`:

* the parameters converge to some `p₀ ∈ C`, and the solutions converge, locally uniformly after
  applying `e` and pointwise in `M`, to a `C¹` solution `v` of the Floer equation of `K_{p₀}` and
  `J_{p₀}` on `S \ Z`, of integrable energy density, for a finite set `Z ⊆ S` with `#Z * δ ≤ E`,
  every disc about a point of `Z` eventually carrying energy at least `δ`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{S \ Z} ρ(v) + ∑ m z ≤ E`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the energies of the
  data at the parameters `p_{φ n}` and the smooth structure `J₀ = J_{p₀}(z, ·)` frozen at the limit
  parameter and at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* along every end `q` there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the
  end and drifting apart, at which the energy of `u_(φ n) ∘ φ'_q` concentrates, with the window
  conditions of `exists_pos_forall_exists_strictMono_levels_positiveEndChart` for the constants
  `δ_q` and `ℓ_q`, and levels `w i`, Floer cylinders of `H'_q(t) dt` and `J_q(t)` of energy at most
  `E` off finite sets `Z i` with `#(Z i) * κ_q ≤ E`, to which the ends translated by the heights
  converge;
* the levels run between orbits `γ 0, …, γ m = x_q` of `H'_q`, and the chain starts at the end
  orbit of the limit: the loops `t ↦ v(φ'_q(s, t))` converge to `γ 0` as `s → ∞`, pointwise in `M`
  and uniformly after applying `e`.

The bubbling points of the levels are not given bubble trees here. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p z, (p, z) ∈ W → z ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ C' D, IsCompact C' → IsCompact D → C' ×ˢ D ⊆ W → D ⊆ thricePuncturedSphereReal →
      ∃ c > 0, ∀ p ∈ C', ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ C' D, IsCompact C' → IsCompact D → C' ×ˢ D ⊆ W → D ⊆ thricePuncturedSphereReal →
      ∃ B, ∀ p ∈ C', ∀ z ∈ D, ∀ x,
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      (∀ q, x q ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) →
      (∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z,
          ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun n z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        ∀ q, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x q ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ q ≤ E ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (w i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i)) (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i) y ≤ E ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  -- Over the window `C`, the taming, the uniform taming and the bounds hold on `C × S`.
  have hJtC p (hp : p ∈ C) z (hz : z ∈ thricePuncturedSphereReal) := hJt p z (hCW ⟨hp, hz⟩) hz
  -- The limit on `S` with its bubbling masses and its end orbits.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical
      hW hC hCW hJ hXs hXt hJtC
      (fun D hD hDS ↦ hJc C D hC hD ((prod_mono subset_rfl hDS).trans hCW) hDS)
      (fun D hD hDS ↦ hB C D hC hD ((prod_mono subset_rfl hDS).trans hCW) hDS)
      hKH hH (fun q ↦ (hHs q).of_le (by norm_num)) (Jq := fun q t ↦ Jq q (q.endSign * t))
      (fun p hp q s t x hs ↦ by rw [endChart_eq_positiveEndChart]; exact hJe p hp q s _ x hs)
      he he_inj hde hnd
  -- Without parameters there are no solutions; with a parameter `p₁`, the end structures are
  -- those of `J_{p₁}` along circles of `S`.
  rcases C.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · exact ⟨δ, hδ, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨one_pos, one_pos, one_pos⟩,
      fun p _ _ _ hpC ↦ absurd (hpC 0) (notMem_empty _)⟩
  have hJq q := contDiffOn_and_tames_and_periodic_of_comp hω hCW hJ hJtC hp₁
    ((contDiff_positiveEndChart q 3).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right one_pos))
    (positiveEndChart_add_one q _) fun t x ↦ hJe p₁ hp₁ q _ t x (le_max_left _ _)
  -- The chains of levels along the three ends.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart hH hHs
      (fun q ↦ (hJq q).1) (fun q ↦ (hJq q).2.1) (fun q ↦ (hJq q).2.2) he he_inj hde hnd'
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun p u E x hpC hu hfl hint hE hx hux ↦ ?_⟩
  -- The energy densities are nonnegative, so `E ≥ 0` bounds the energy measures of `S`.
  obtain ⟨-, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω
    isOpen_thricePuncturedSphereReal.measurableSet (fun k ↦ hJtC _ (hpC k)) hfl hint hE
  obtain ⟨φ, hφ, hch⟩ := hlev (K := fun k ↦ K (p k)) (J := fun k ↦ J (p k))
    (fun k ↦ hKH (p k) (hpC k)) (fun k ↦ hJe (p k) (hpC k)) hu hfl hE0 hEl hx hux
  -- Along `φ`, a further subsequence `ψ` converges on `S` off the bubbling points.
  obtain ⟨ψ, hψ, p₀, hp₀, hpψ, Z, v, m, hZ, hcard, hconc, -, hv, hconv, hpt, -, hvfl, hint_v, hδm,
    hm, hmE, hend⟩ := hlim (p := fun k ↦ p (φ k)) (u := fun k ↦ u (φ k)) (fun k ↦ hpC _)
      (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hint _) fun k ↦ hE _
  -- One further subsequence `χ` carries a bubble tree at every bubbling point; the limit, its
  -- masses and end orbits, and the chains of levels all pass to it.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_isOpen hω
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hW isOpen_thricePuncturedSphereReal
    (fun α ↦ (hJ α).of_le (by norm_num)) (fun α ↦ (hXs α).of_le (by norm_num))
    (fun α ↦ (hXt α).of_le (by norm_num)) hJt hJc hB hpψ (u := fun n ↦ u (φ (ψ n)))
    (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hint _) hZ (fun z hz ↦ hCW ⟨hp₀, hZ hz⟩)
    (fun z hz ↦ hJ₀ p₀ hp₀ z (hZ hz)) hint_v hm fun z hz ↦ hδ.trans_le (hδm z hz)
  have hχt := hχ.tendsto_atTop
  refine ⟨φ ∘ ψ ∘ χ, hφ.comp (hψ.comp hχ), p₀, hp₀, hpψ.comp hχt, Z, v, m, hZ, hcard,
    fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε), hv, hconv.comp_tendsto hχt,
    fun y hy ↦ (hpt y hy).comp hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE, htree, fun q ↦ ?_⟩
  obtain ⟨mq, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ :=
    hch q (hψ.comp hχ)
  obtain ⟨y, hy, hyu, hyp⟩ := hend q
  -- The chain starts at the end orbit of `v`.
  exact ⟨mq, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
    tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq he.continuous q
      (fun z hz ↦ (hpt z hz).comp hχt) hy hyu hyp
      fun g hg x hx hgx ↦ hbase strictMono_id hg hx hgx⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
