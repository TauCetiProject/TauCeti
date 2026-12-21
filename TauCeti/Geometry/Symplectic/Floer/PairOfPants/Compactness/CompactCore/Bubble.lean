/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration

/-!
# A bubble at every bubbling point of pairs of pants with core perturbations

Transversality for the pair-of-pants product perturbs the canonical datum
`K = TauCeti.Floer.pairOfPantsPerturbation H` on `S = ℂ ∖ {0, 1}` by Hamiltonian one-forms
`δ_p = δ_{s,p} ds + δ_{t,p} dt`, depending on a parameter `p` of a finite-dimensional space `P`,
supported in a compact set of the interior of the core, with structures `J_p`. The counts of the
product are counts of solutions of `(du - X_{K + δ_p})^{0,1} = 0` for a regular parameter `p`. In a
closed manifold `M`, a sequence of smooth solutions `uₖ` for parameters `pₖ` in a compact window
`A`, of bounded topological energy, has a subsequence whose parameters converge to some `p₀ ∈ A`,
converging in `C¹` off a finite set `Z ⊆ S` of bubbling points to a solution `v` for the limit
parameter, and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add`).

This file proves that every bubbling point carries a bubble, whose area is at most the energy lost
there (`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add`,
in the same namespace): along a further subsequence, the solutions rescaled at points `cₙ → z` by
factors `εₙ → 0` converge to a smooth plane `w : ℝ × ℝ → M`, holomorphic for the structure
`J_{p₀}(z, ·)` frozen at the limit parameter and the bubbling point, whose area `∫ ω(∂ₛw, ∂ₜw)`
lies between a quantum `κ(p₀, z) > 0`, fixed with the data before the sequence, and the mass `m z`.
A bubbling point may lie in the support of the core perturbations, where the equation is not the
Floer equation of `K`; the bubble is still holomorphic for the frozen structure alone, since the
rescaling makes the Hamiltonian term vanish in the limit.

The rescaling at `z` reads the data on a neighbourhood of `(p₀, z)`, which contains parameters
outside `A`. So the structures are assumed tamed by `ω` on the open set `W` of data, over `S`, and
uniformly tame over its compact subsets, rather than only for parameters in `A`. The Hamiltonian
vector fields of `K + δ_p` are bounded over every compact set of pairs `(p, z)` with `z ∈ S`
(`exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le`),
so no bound on them is assumed. The quanta, the bubbles and the upper bound by the mass come from
the bubbles at the bubbling points of a family on an open domain, applied to the data on
`W ∩ (P × S)`
(`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration_parametric`).

For an abstract family cylindrical on the ends, the same conclusion is
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_cylindrical`, which
takes a bound on the Floer energy, the integrability of the energy densities and bounds on the
Hamiltonian vector fields as hypotheses. Here these come from the family: the solutions are only
assumed to have bounded topological energy, the energy of a pair of pants read off its asymptotic
orbits, and the Floer energy is at most that bound plus `B₀ + B₁ + B_∞ + c`, with `c ≥ 0`
controlling the curvature of the core perturbations.

The bubbles are planes. When `ω` is closed, each of them extends, by the removal of its singularity
at infinity, to a smooth map of the Riemann sphere, pseudoholomorphic for the frozen structure,
whose class in `π₂(M)` has symplectic area between the quantum `κ(p₀, z)` and the mass `m z` lost at
its bubbling point
(`exists_pos_forall_exists_sphereIntegral_mem_Icc_off_finset_pairOfPantsPerturbation_add`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). The iteration to sphere trees and the breaking
of Floer cylinders off the three ends are not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {e : M → F}

/-- **Gromov–Floer compactness for pairs of pants with core perturbations in a closed manifold,
with a bubble at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold
`M`, let `K` be the pair-of-pants perturbation of period-one `C³` Hamiltonians `H_q` with
`|H_q| ≤ B_q`, and let `δ_p = δ_{s,p} ds + δ_{t,p} dt` be a jointly `C³` family of perturbations,
for parameters `p` of a finite-dimensional space `P`, supported for `p` in a compact window `A` in a
common compact set `D` of the core: `D` lies in an open set `U` on which the signed longitudinal
coordinate of every end is at most `1`. Let `J_p(z, x)` be structures on the tangent spaces of `M`,
which read in the chart at every point of `M` are `C²` jointly in `(p, z, y)` on
`W × (chart target)` for an open `W ⊇ A × S`, where `S = ℂ ∖ {0, 1}` (in real coordinates), and
which beyond `T₀` are structures `J_q(t, x)` independent of `p` in the end coordinates of each end
`q`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding.
Let moreover the structures `J_p(z, ·)` be tamed by `ω` for `(p, z) ∈ W` with `z ∈ S`, uniformly
tame with respect to `e` over every compact subset of `W` lying over `S`, and let every frozen
structure `J_p(z, ·)`, `p ∈ A`, `z ∈ S`, be a smooth almost complex structure. There are a constant
`c ≥ 0`, a threshold `δ > 0` and quanta `κ(p, z) > 0` for `p ∈ A`, `z ∈ S` with the following
property. Let `uₖ` be smooth maps from `S` to `M` solving `(du - X_{K + δ_{pₖ}})^{0,1} = 0` for the
structures `J_{pₖ}(z, u)`, with `pₖ ∈ A`, whose end loops `uₖ(φ_q(±R + i t))` converge pointwise to
loops `xₖ q` as `R → ∞`, whose symplectic area densities are integrable over `S`, and whose
topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `E`. Then there are a
subsequence `φ`, a limit `p₀ ∈ A` of the parameters `p_{φ n}`, a finite set `Z ⊆ S`, a map `v` and
masses `m` such that, along `φ`, the conclusions of the energy theorem
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add`
hold:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K + δ_{p₀}})^{0,1} = 0` on `S \ Z` for `J_{p₀}(z, v)`,
  with integrable energy density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and the energy of `v` over `S \ Z` and the masses
  together are at most `E + B₀ + B₁ + B_∞ + c`;

and moreover every point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres
`cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the frozen
structure `J_{p₀}(z, ·)`, such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w`
locally uniformly through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ(p₀, z)` and
the mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ W → (∀ q ∈ D', q.2 ∈ thricePuncturedSphereReal) →
      ∃ κ > 0, ∀ q ∈ D', ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∃ κ : P × (ℝ × ℝ) → ℝ,
      (∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, 0 < κ (p, z)) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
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
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y) + ∑ z ∈ Z, m z ≤ E + ((∑ q, B q) + c) ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J p₀ z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ (p₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- The energy theorem, whose taming and uniform taming are needed only over `A × S`.
  obtain ⟨c, hc, δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add hω
      hH hHs hB hδs hδt hA hD hU hDU hcore hs ht hW hAW hJ
      (fun p hp z hz ↦ hJt (p, z) (hAW ⟨hp, hz⟩) hz)
      (fun D' hD' hD'S ↦ (hJc _ (hA.prod hD') ((prod_mono subset_rfl hD'S).trans hAW)
        fun q hq ↦ hD'S hq.2).imp fun _ h ↦ ⟨h.1, fun p hp z hz ↦ h.2 (p, z) ⟨hp, hz⟩⟩)
      hJe he he_inj
  -- Since `M` is compact, the energy densities of the solutions are integrable over `S`, by the
  -- energy identity with core perturbations.
  obtain ⟨_, -, hbound⟩ :=
    hω.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (hδs.of_le (by norm_num))
      (hδt.of_le (by norm_num)) hA hD isCompact_univ hU hDU hcore hs ht
  -- The quanta at the points of `A × S`, and a bubble at every bubbling point, from the data on
  -- `W ∩ (P × S)`, where the Hamiltonian vector fields are `C²` and bounded over compact sets.
  have hX (δ' : P → ℝ × ℝ → M → ℝ) hδ' (w : ℂ) (α : M) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 2)
      hH hHs (δ := δ') hδ' W w α).of_le one_le_two
  have hXb (δ' : P → ℝ × ℝ → M → ℝ) hδ' {D' : Set (P × (ℝ × ℝ))} (hD' : IsCompact D')
      (hD'W : D' ⊆ W ∩ univ ×ˢ S) :=
    exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le hω hH
      (fun q ↦ (hHs q).of_le (by norm_num)) (δ := δ') hδ' he hD' fun q hq ↦ (hD'W hq).2.2
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration_parametric
      (Ks := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p z x)
      (Kt := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
        δt p z x)
      (hW.inter (isOpen_univ.prod hS)) hS
      (subset_inter hAW (prod_mono (subset_univ A) subset_rfl))
      (fun α ↦ ((hJ α).of_le one_le_two).mono (prod_mono inter_subset_left subset_rfl))
      (hX δs hδs 1) (hX δt hδt Complex.I) (fun q hq ↦ hJt q hq.1 hq.2.2)
      (fun D' hD' hD'W ↦ hJc D' hD' (hD'W.trans inter_subset_left) fun q hq ↦ (hD'W hq).2.2)
      (fun D' hD' hD'W ↦ by
        obtain ⟨Ls, hLs⟩ := hXb δs (hδs.of_le (by norm_num)) hD' hD'W 1
        obtain ⟨Lt, hLt⟩ := hXb δt (hδt.of_le (by norm_num)) hD' hD'W Complex.I
        exact ⟨max Ls Lt, fun q hq x ↦ ⟨le_max_of_le_left (hLs q hq x),
          le_max_of_le_right (hLt q hq x)⟩⟩) he he_inj hJ₀
  refine ⟨c, hc, δ, hδ, κ, hκ, fun p u x E hpA hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := hacc hpA hu hfl hx harea htop
  have hint (k : ℕ) := (hbound (p k) (hpA k) (u k) ((hu k).of_le (by norm_cast))
    (fun _ _ ↦ mem_univ _) (x k) (hx k) (harea k) (fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt (p k, z) (hAW ⟨hpA k, hz⟩) hz _) (hfl k)).1
  exact ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun z hz ↦ hbub (fun n ↦ hpA (φ n)) hp₀ hpφ (hZ hz) Z.finite_toSet hδ (fun n ↦ hu (φ n))
      (fun n ↦ hfl (φ n)) (fun n ↦ hint (φ n)) (hconc z hz) hint_v (hm z hz)⟩

/-- **Gromov–Floer compactness for the pair of pants with compactly supported core perturbations in
a closed manifold, with a pseudoholomorphic sphere at every bubbling point.** Under the hypotheses
of `exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add`, and
if moreover `ω` is closed, the conclusions of that theorem hold, and every bubbling point `z ∈ Z`
carries a smooth map `b` of the Riemann sphere, pseudoholomorphic for a smooth almost complex
structure `J₀` equal to the frozen structure `J_{p₀}(z, ·)`, to which the solutions rescaled at
points `c'ₙ → z` by factors `εₙ → 0` converge locally uniformly through `e` on the plane, read in
the real coordinates `y = (Re ζ, Im ζ)`; the symplectic area `ω(B)` of its class
`B = b_*[S²] ∈ π₂(M, b ∞)` lies between the quantum `κ(p₀, z)` and the mass `m z` lost at `z`. In
particular `B` has positive area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_off_finset_pairOfPantsPerturbation_add
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ W → (∀ q ∈ D', q.2 ∈ thricePuncturedSphereReal) →
      ∃ κ > 0, ∀ q ∈ D', ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∃ κ : P × (ℝ × ℝ) → ℝ,
      (∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, 0 < κ (p, z)) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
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
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y) + ∑ z ∈ Z, m z ≤ E + ((∑ q, B q) + c) ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
          (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          (∀ x v, J p₀ z x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈
            Icc (κ (p₀, z)) (m z) := by
  obtain ⟨c, hc, δ, hδ, κ, hκ, hacc⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add hω hH
      hHs hB hδs hδt hA hD hU hDU hcore hs ht hW hAW hJ hJt hJc hJ₀ hJe he he_inj
  refine ⟨c, hc, δ, hδ, κ, hκ, fun p u x E hpA hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, hbub⟩ := hacc hpA hu hfl hx harea htop
  -- Each bubble is holomorphic for a frozen structure, a smooth structure tamed by `ω`.
  exact ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun z hz ↦
      hω.exists_rescale_sphereIntegral_mem_Icc_of_exists_rescale_lintegral_eval₂_le hωc
        (hJt (p₀, z) (hAW ⟨hp₀, hZ hz⟩) (hZ hz)) (hJ₀ p₀ hp₀ z (hZ hz)) he he_inj
        (hκ p₀ hp₀ z (hZ hz)) (u := fun n ↦ u (φ n)) (by simp) (hbub z hz)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
