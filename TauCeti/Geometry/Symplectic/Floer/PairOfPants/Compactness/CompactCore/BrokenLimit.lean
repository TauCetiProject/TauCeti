/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Closed

/-!
# Pairs of pants with core perturbations converge to a broken configuration

The pair-of-pants product counts the rigid solutions `u` on `S = ℂ ∖ {0, 1}` of the Floer equation
`(du - X_{K + δ_p})^{0,1} = 0`, where `K = TauCeti.Floer.pairOfPantsPerturbation H` is the
pair-of-pants perturbation of the end Hamiltonians `H_q` and `δ_p = δ_{s,p} ds + δ_{t,p} dt` is a
core perturbation, depending on a parameter `p` of a finite-dimensional space `P` and supported in a
compact set `D` of the core, which the transversality argument chooses generically. This file
proves Gromov–Floer compactness up to bubble trees for these solutions, with fixed asymptotic orbits
at the three ends: a sequence `uₖ` of such solutions for parameters `pₖ` in a compact window `A`,
all asymptotic to the same orbit `x_q` of `H_q` at each end `q` and of topological energy at most
`E`, has a subsequence which converges to a broken configuration. In the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate` this is
`exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add`.

* **The limit on `S`.** The parameters converge to some `p₀ ∈ A`, and the solutions converge off a
  finite set `Z ⊆ S` of bubbling points, at each of which energy at least `δ` concentrates, to a
  `C³` solution `v` of the Floer equation of `K + δ_{p₀}` and `J_{p₀}` on all of `S`.
* **The chains of levels.** Along each end `q`, read in its positive end chart `φ'_q`, a chain of
  Floer cylinders `w i` of the end data `H'_q(t) dt` and `J_q(t)` breaks off at heights escaping
  along the end and drifting apart, each level carrying energy at least `δ'_q`; the levels run
  between orbits `γ 0, …, γ m` of `H'_q`. No level is missed: far out along the end and away from
  all the heights, every window of length `ℓ_q` eventually carries energy less than `δ'_q`.
* **The matching.** The chain along `q` starts at the end orbit of `v` at `q`, and ends at the
  orbit `t ↦ x_q(±t)` of `H'_q`, the common asymptotic orbit of the solutions read in `φ'_q`.

This is the theorem on families of data cylindrical on the ends,
`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical` in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit`, for the data `K + δ_p`.
Its hypotheses on the data hold for them:

* beyond the height `2` of every end, `K + δ_p` is the cylindrical datum `H_q(t) dt`, whatever the
  parameter (`TauCeti.Floer.pairOfPantsPerturbation_add_eq_smul_endAngularForm`);
* the components of `K + δ_p` are `C⁴` jointly in the parameter, the point of `S` and the target
  point, so their Hamiltonian vector fields are `C³` in the charts of `M` and, `M` being compact,
  bounded over every compact window of parameters and points of `S` (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add` and
  `exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le`).

The bound on the energies over `S`, and their integrability, which that theorem takes, is the
energy identity with core perturbations (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add`): a
topological energy at most `E` bounds the energy by `E + B₀ + B₁ + B_∞ + c`, for bounds
`|H_q| ≤ B_q` and a constant `c ≥ 0` controlling the curvature of the core perturbations. The
convergence of the solutions along each end to the orbit `x_q`, pointwise in the end coordinates,
gives at `t = 0` the convergence in the positive end chart which the chains of levels take.

**Bubble trees at every bubbling point.** When the structures are tamed by `ω` on the open set
`W` of data, uniformly over its compact products `C × D'` with `D' ⊆ S`, and every frozen structure
`J_p(z, ·)`, `p ∈ A`, `z ∈ S`, is a smooth almost complex structure, there is one subsequence,
which also carries the broken limit with its chains of levels, along which the bubbling points
carry the masses `m z ≥ δ` lost there, with
`∫_S ρ(v) + ∑ m z ≤ E + B₀ + B₁ + B_∞ + c`, and a bubble tree of mass `m z` at every `z ∈ Z`
for the structure `J_{p₀}(z, ·)` frozen at the limit parameter; every bubbling point of every level
along the ends carries a mass and a bubble tree of that mass for the end structure frozen there,
and the bound `E + B₀ + B₁ + B_∞ + c` holds for the energies of `v` and of all the levels and the
masses at all the bubbling points together
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pairOfPantsPerturbation_add`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). A bubbling point may lie in the support of the
core perturbations; its tree is still made of spheres holomorphic for the frozen structure alone.
This is the broken-limit theorem on families with bubble trees,
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric`, for the
data `K + δ_p`, whose Hamiltonian vector fields are bounded over every compact product of a window
of parameters and a part of `S`
(`exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le_and_le`).

That no energy is lost on the necks, between `v` and the first levels as well as between
consecutive levels, is not treated here.

## Main results

* `exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): pairs of pants with core perturbations, of bounded
  topological energy and with fixed asymptotic orbits, converge to a broken configuration.
* `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pairOfPantsPerturbation_add`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): along one subsequence, which also carries the broken
  limit with its chains of levels, every bubbling point of `S` and of the levels carries the mass
  lost there and a bubble tree of that mass.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 8.1
  (Hamiltonian perturbations of the inhomogeneous equation).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {B : Puncture → ℝ}

omit [I.Boundaryless] [FiniteDimensional ℝ F] [FiniteDimensional ℝ P] in
/-- **The core-perturbed data as one-forms on `ℂ`.** Under the hypotheses on `H_q` and `δ_p` of
`exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add`, there is a
family of one-forms `K_p` on `ℂ` whose `ds` and `dt` components are those of `K + δ_p`, which beyond
the height `2` of every end is `H_q(t) dt` for `p ∈ A`, whose Hamiltonian vector fields are `C³` in
the charts of `M` over `S` and bounded through `e` over compact products of parameters and parts of
`S`, and a constant `c ≥ 0` such that solutions `uₖ` with parameters in `A`, tamed structures and
topological energy at most `E`, as in that theorem, have energy at most `E + B₀ + B₁ + B_∞ + c` and
the end data that the cylindrical broken-limit theorems take: the end orbit `t ↦ x_q(±t)` of `H'_q`
and the convergence of the end loops at `t = 0` in the positive end chart. -/
private theorem exists_oneForm_and_energy_le_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ K : P → ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ p z x, K p (equivRealProdCLM.symm z) x 1 =
        pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p z x) ∧
      (∀ p z x, K p (equivRealProdCLM.symm z) x Complex.I =
        pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p z x) ∧
      (∀ p ∈ A, ∀ q w x, 2 ≤ q.endSign * (q.endCoord w).re →
        K p w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      (∀ W α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
        (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1))
        ((W ∩ univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)) ∧
      (∀ W α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
        (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
        ((W ∩ univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)) ∧
      (∀ C D', IsCompact C → IsCompact D' → D' ⊆ thricePuncturedSphereReal → ∃ L, ∀ p ∈ C,
        ∀ z ∈ D', ∀ x,
          ‖mvfderiv I e x (ω.hamiltonianVectorField
            (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
          ‖mvfderiv I e x (ω.hamiltonianVectorField
            (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) ∧
      ∃ c : ℝ, 0 ≤ c ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        (hω.symplecticFormAt (u k z)).Tames (J (p k) z (u k z))) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ E) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) ∧
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) ∧
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
          E + ((∑ q, B q) + c)) ∧
      (∀ q, (fun t ↦ x q (q.endSign * t)) ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
      ∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (x q (q.endSign * 0)))) := by
  -- The theorems for one-forms are stated with the one-form applied to `1` and `i`, which `hK1`
  -- and `hKI` rewrite back to the components of `K + δ_p` throughout.
  obtain ⟨K, hK1, hKI, hKH⟩ := exists_forall_eq_pairOfPantsPerturbation_add_of_forall_puncture
    (H := H) (fun z hz ↦ hcore z (hDU hz)) hs ht
  -- Since `M` is compact, the whole of `M` is a compact target window for the core, and the
  -- energy identity bounds the energies by the topological energy plus `B₀ + B₁ + B_∞ + c`.
  obtain ⟨c, hc, hbound⟩ :=
    hω.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (hδs.of_le (by norm_num))
      (hδt.of_le (by norm_num)) hA hD isCompact_univ hU hDU hcore hs ht
  refine ⟨K, hK1, hKI, hKH,
    -- The lemma gives the order `(3 : ℕ∞)`, which `exact` identifies with `(3 : ℕ∞ω)`.
    fun W α ↦ by
      simp only [hK1]
      exact hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 3) hH
        hHs hδs W 1 α,
    fun W α ↦ by
      simp only [hKI]
      exact hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 3) hH
        hHs hδt W Complex.I α,
    fun C D' hC hD' hD'S ↦ by
      simpa only [hK1, hKI] using
        exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le_and_le
          hω hH (fun q ↦ (hHs q).of_le (by norm_num)) (hδs.of_le (by norm_num))
          (hδt.of_le (by norm_num)) he hC hD' hD'S,
    c, hc, fun p u E x hpA hu hJt hfl hx hux harea htop ↦ ?_⟩
  have hE (k : ℕ) := hbound (p k) (hpA k) (u k) ((hu k).of_le (by norm_num))
    (fun _ _ ↦ mem_univ _) x (hux k) (harea k) (fun z ↦ J (p k) z (u k z)) (hJt k) (hfl k)
  refine ⟨fun k z hz ↦ by simpa only [hK1, hKI] using hfl k z hz,
    fun k ↦ by simpa only [hK1, hKI] using (hE k).1,
    fun k ↦ by simpa only [hK1, hKI] using ((hE k).2 _ subset_rfl).trans (by linarith [htop k]),
    -- Read in the positive end chart, the common end orbit `x_q` is the orbit `t ↦ x_q(±t)` of
    -- `H'_q`, and at `t = 0` the end loops converge to it.
    fun q ↦ mem_periodicSolutions_positiveEndHamiltonian_iff.2 (by
      simpa only [endSign_mul_endSign_mul] using hx q), fun k q ↦ ?_⟩
  refine (he.continuous.tendsto _).comp ?_
  simpa only [mul_zero, positiveEndChart_mk, endChart_mk, ofReal_zero, zero_mul, add_zero]
    using hux k q 0

/-- **Pairs of pants with core perturbations converge to a broken configuration.** Let `ω` be a
nondegenerate two-form on a closed smooth manifold `M`, let `K` be the
pair-of-pants perturbation of period-one `C⁴` Hamiltonians `H_q` with `|H_q| ≤ B_q`, every
one-periodic orbit of `H_q` and of the Hamiltonian `H'_q` of the positive end
(`TauCeti.Floer.positiveEndHamiltonian`) being nondegenerate, and let
`δ_p = δ_{s,p} ds + δ_{t,p} dt` be a jointly `C⁴` family of perturbations, for parameters `p` of a
finite-dimensional space `P`, supported for `p` in a compact window `A` in a common compact set `D`
of the core: `D` lies in an open set `U` on which the signed longitudinal coordinate of every end is
at most `1`. Let `J_p(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` for `p ∈ A`
and `z ∈ S = ℂ ∖ {0, 1}`, which read in the chart at every point of `M` are `C³` jointly in
`(p, z, y)` on `W × (chart target)` for an open `W ⊇ A × S`, which over every compact part of `S`
are uniformly tame with respect to `e` for `p ∈ A`, and which beyond the height `T₀` are structures
`J_q(t)` independent of `p` in the positive end chart `φ'_q` of each end `q`. Let `e : M → F` be an
injective `C¹` map with injective differential into a finite-dimensional normed space, such as the
Whitney embedding. Then there are constants `c ≥ 0` and `δ > 0`, and `δ'_q > 0`, `ℓ_q > 0` and
`κ_q > 0` for the ends, with the following property.

Let `uₖ` be smooth solutions on `S` of `(du - X_{K + δ_{pₖ}})^{0,1} = 0` for `J_{pₖ}(z, u)`, with
`pₖ ∈ A`, whose end loops `uₖ(φ_q(±R + i t))` converge pointwise to a one-periodic orbit `x_q` of
`H_q` as `R → ∞`, the same for every `k`, whose symplectic area densities are integrable over `S`,
and whose topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, x_q t) dt` is at most `E`. Then along a
subsequence `φ`:

* the parameters converge to some `p₀ ∈ A`, and the solutions converge, locally uniformly after
  applying `e` and pointwise in `M`, off a finite set `Z ⊆ S` with
  `#Z * δ ≤ E + B₀ + B₁ + B_∞ + c`, to a map `v` which is a `C³` solution of the Floer equation of
  `K + δ_{p₀}` and `J_{p₀}` on all of `S`, of integrable energy density, every disc about a point
  of `Z` eventually carrying energy at least `δ`;
* along every end `q` there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping
  along the end and drifting apart, at which the energy of `u_(φ n) ∘ φ'_q` concentrates: every
  window `(σ i n, σ i n + ℓ_q)` carries energy at least `δ'_q` for the datum `H'_q(t) dt`, and far
  out along the end every window of length `ℓ_q` away from all heights carries less;
* there are levels `w i`, `C³` Floer cylinders of `H'_q(t) dt` and `J_q(t)` on the whole plane, of
  energy at most `E + B₀ + B₁ + B_∞ + c`, to which the ends translated by the heights converge,
  locally uniformly after applying `e`, off finite sets `Z i` with
  `#(Z i) * κ_q ≤ E + B₀ + B₁ + B_∞ + c`;
* the levels run between orbits `γ 0, …, γ m` of `H'_q`, the chain ends at the orbit
  `γ m = (t ↦ x_q(±t))` of the solutions read in `φ'_q`, and it starts at the end orbit of the
  limit: the loops `t ↦ v(φ'_q(s, t))` converge to `γ 0` as `s → ∞`, pointwise in `M` and
  uniformly after applying `e`.

On the output end the orbits of `H'_∞ = -H_∞(-t)` are those of `H_∞` run backwards
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`). -/
theorem
    exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ A, ∀ z ∈ D',
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E + ((∑ q, B q) + c) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) thricePuncturedSphereReal ∧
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
            γ (Fin.last m) = (fun t ↦ x q (q.endSign * t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ q ≤ E + ((∑ q, B q) + c) ∧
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
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i) y ≤ E + ((∑ q, B q) + c) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  -- The perturbed data as one-forms on `ℂ`, whose `ds` and `dt` components are those of
  -- `K + δ_p`, and which beyond the height `2` of every end are `H_q(t) dt` for `p ∈ A`.
  obtain ⟨K, hK1, hKI, hKH, hXs, hXt, hL, c, hc, hred⟩ :=
    exists_oneForm_and_energy_le_pairOfPantsPerturbation_add hω hH hHs hB hδs hδt hA hD hU hDU
      hcore hs ht (J := J) he
  -- The broken limit of the family of data `K + δ_p`, cylindrical beyond `max T₀ 2`, whose
  -- data are smooth on the open set `W ∩ P × S ⊇ A × S`, where `K + δ_p` is `C⁴`.
  obtain ⟨δ, hδ, δ', ℓ, κ, hpos, hlim⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical
      (K := K) (J := J) (T₀ := max T₀ 2) (Jq := Jq)
      (hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)) hA
      (subset_inter hAW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl)) (hXs W) (hXt W) hJt hJc
      (fun D' hD' hD'S ↦ hL A D' hA hD' hD'S)
      (fun p hp q w x hw ↦ hKH p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs' ↦ hJe p hp q s t x ((le_max_left _ _).trans hs')) he he_inj hde hnd
      hnd'
  refine ⟨c, hc, δ, hδ, δ', ℓ, κ, hpos, fun p u E x hpA hu hfl hx hux harea htop ↦ ?_⟩
  obtain ⟨hfl', hint, hE, hx', hux'⟩ :=
    hred hpA hu (fun k z hz ↦ hJt _ (hpA k) z hz _) hfl hx hux harea htop
  have h := hlim hpA hu hfl' hint hE hx' hux'
  -- The heights lie above `max (max T₀ 2) 2 + 1`, which is `max T₀ 2 + 1`.
  simp only [hK1, hKI, max_assoc, max_self] at h
  -- The masses at the bubbling points are not needed here.
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, -, hZ, hcard, hconc, hv, hconv, hpt, hvfl, hint_v, -, -, -,
    hch⟩ := h
  exact ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, hZ, hcard, hconc, hv, hconv, hpt, hvfl, hint_v, hch⟩

/-- **Pairs of pants with core perturbations converge to a broken configuration, with a bubble tree
at every bubbling point.** Let `ω`, `H_q`, `B_q`, the core perturbations `δ_p` over the compact
window `A`, the end structures `J_q(t)` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add`, and let the
structures `J_p(z, x)`, read in the chart at every point of `M`, be `C³` jointly in `(p, z, y)` on
`W × (chart target)` for an open `W ⊇ A × S`. Let moreover `J_p(z, ·)` be tamed by `ω` for
`(p, z) ∈ W` with `z ∈ S`, uniformly tame with respect to `e` over every compact product
`C × D' ⊆ W` with `D' ⊆ S`, and let every frozen structure `J_p(z, ·)`, `p ∈ A`, `z ∈ S`, be a
smooth almost complex structure. Then there are constants `c ≥ 0` and `δ > 0`, and `δ'_q > 0`,
`ℓ_q > 0` and `κ_q > 0` for the ends, with the following property.

Let `uₖ` be smooth solutions on `S` of `(du - X_{K + δ_{pₖ}})^{0,1} = 0` for `J_{pₖ}(z, u)`, with
`pₖ ∈ A`, whose end loops `uₖ(φ_q(±R + i t))` converge pointwise to a one-periodic orbit `x_q` of
`H_q` as `R → ∞`, the same for every `k`, whose symplectic area densities are integrable over `S`,
and whose topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, x_q t) dt` is at most `E`. Then along
one subsequence `φ` the conclusions of
`exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add` hold: the
parameters converge to some `p₀ ∈ A`, the solutions converge off a finite set `Z ⊆ S` to a
solution `v` on `S` of the Floer equation of `K + δ_{p₀}` and `J_{p₀}`, and along every end `q` a
chain of levels runs from the end orbit of `v` to the orbit `t ↦ x_q(±t)` of `H'_q`. Moreover:

* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the disc, and
  `∫_S ρ(v) + ∑ m z ≤ E + B₀ + B₁ + B_∞ + c`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the energies of the
  data `K + δ_{p_{φ n}}` and the smooth structure `J₀ = J_{p₀}(z, ·)` frozen at the limit parameter
  and at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* every bubbling point `z ∈ Zq q i` of a level `w q i` along an end `q` carries a mass
  `μ q i z ≥ κ_q`, with `∫_{ℝ × [0, 1)} ρ(w q i) + ∑ μ q i z ≤ E + B₀ + B₁ + B_∞ + c`, and a bubble
  tree of mass `μ q i z` along the translated ends, for the smooth structure `J_q(t)` frozen at
  `z = (s, t)`;
* all the pieces together carry no more energy than that:
  `∫_S ρ(v) + ∑_Z m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑_{Zq q i} μ q i z)` is at most
  `E + B₀ + B₁ + B_∞ + c`. -/
theorem
    exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p z, (p, z) ∈ W → z ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ C D', IsCompact C → IsCompact D' → C ×ˢ D' ⊆ W → D' ⊆ thricePuncturedSphereReal →
      ∃ κ > 0, ∀ p ∈ C, ∀ z ∈ D', ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v (J p z x v))
    (hJ₀ : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ E + ((∑ q, B q) + c) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) thricePuncturedSphereReal ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y))) ∧
        (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y) + ∑ z ∈ Z, m z ≤ E + ((∑ q, B q) + c) ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 +
              δs (p (φ n)) z x)
            (fun n z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        ∃ (k : Puncture → ℕ) (σ : ∀ q, Fin (k q) → ℕ → ℝ) (γ : ∀ q, Fin (k q + 1) → ℝ → M)
          (Zq : ∀ q, Fin (k q) → Finset (ℝ × ℝ)) (w : ∀ q, Fin (k q) → ℝ × ℝ → M)
          (μ : ∀ q, Fin (k q) → ℝ × ℝ → ℝ),
          (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y) + ∑ z ∈ Z, m z +
            ∑ q, ∑ i, ((∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z) ≤
            E + ((∑ q, B q) + c) ∧
          ∀ q, (∀ i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop) ∧
          (∀ i, Tendsto (σ q i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ q i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ q i n) (σ q i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ q i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          γ q (Fin.last (k q)) = (fun t ↦ x q (q.endSign * t)) ∧
          (∀ j, γ q j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Zq q i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
            (Zq q i).card * κ q ≤ E + ((∑ q, B q) + c) ∧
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
              E + ((∑ q, B q) + c) ∧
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
  -- The perturbed data as one-forms on `ℂ`, as in
  -- `exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add`.
  obtain ⟨K, hK1, hKI, hKH, hXs, hXt, hL, c, hc, hred⟩ :=
    exists_oneForm_and_energy_le_pairOfPantsPerturbation_add hω hH hHs hB hδs hδt hA hD hU hDU
      hcore hs ht (J := J) he
  -- The broken limit with bubble trees of the family of data `K + δ_p`, cylindrical beyond
  -- `max T₀ 2`, whose data are smooth on the open set `W ∩ P × S ⊇ A × S`.
  obtain ⟨δ, hδ, δ', ℓ, κ, hpos, hlim⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric
      (K := K) (J := J) (T₀ := max T₀ 2) (Jq := Jq)
      (hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)) hA
      (subset_inter hAW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl)) (hXs W) (hXt W)
      (fun p z hz hzS ↦ hJt p z hz.1 hzS)
      (fun C D' hC hD' hW' hD'S ↦ hJc C D' hC hD' (hW'.trans inter_subset_left) hD'S)
      (fun C D' hC hD' _ hD'S ↦ hL C D' hC hD' hD'S) hJ₀
      (fun p hp q w x hw ↦ hKH p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs' ↦ hJe p hp q s t x ((le_max_left _ _).trans hs')) he he_inj hde hnd
      hnd'
  refine ⟨c, hc, δ, hδ, δ', ℓ, κ, hpos, fun p u E x hpA hu hfl hx hux harea htop ↦ ?_⟩
  obtain ⟨hfl', hint, hE, hx', hux'⟩ :=
    hred hpA hu (fun k z hz ↦ hJt (p k) z (hAW ⟨hpA k, hz⟩) hz _) hfl hx hux harea htop
  -- The heights lie above `max (max T₀ 2) 2 + 1`, which is `max T₀ 2 + 1`.
  simpa only [hK1, hKI, max_assoc, max_self] using hlim hpA hu hfl' hint hE hx' hux'

end TauCeti.SmoothTwoForm.IsNondegenerate
