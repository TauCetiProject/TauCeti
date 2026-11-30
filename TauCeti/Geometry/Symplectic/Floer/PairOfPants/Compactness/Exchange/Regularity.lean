/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Global

/-!
# The limit of solutions of the input-exchange family is a Floer solution

Graded commutativity of the pair-of-pants product compares the product with the product of the
exchanged inputs through the input-exchange family of Floer data on `S = ℂ ∖ {0, 1}`: the
perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`, `c ∈ [0, 1]`, whose output end is
the end at `∞` recentred at `c`, with structures `J_c`. In a closed manifold `M`, a sequence of
solutions `uₖ` for parameters `cₖ` in a compact window `C ⊆ [0, 1]`, of bounded topological energy,
has a subsequence along which the parameters converge to some `c₀ ∈ C` and the solutions converge
on `S` off a finite set `Z` of bubbling points, with energy densities eventually bounded near every
point of `S \ Z`: in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_exchange_thricePuncturedSphereReal`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Global`. This file proves
that for smooth solutions the limit `v` is a solution for the limiting member of the family: `v`
is `C¹` on `S \ Z`, it solves `(dv - X_{K_{c₀}})^{0,1} = 0` for the structures `J_{c₀}(z, v)`
there, and the solutions converge to it in `C¹`, in the sense that the derivatives of the
coordinate expressions in every chart of `M` converge locally uniformly. In the same namespace,
this is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_exchange_thricePuncturedSphereReal`.

The components of the perturbations are `C³` jointly in the parameter, the domain point and the
target point (`TauCeti.Floer.contMDiffAt_uncurry_exchangePerturbation_apply`), so their
Hamiltonian vector fields are `C²` in every chart jointly in the parameter. The energy densities
of the smooth solutions are therefore continuous, so their eventual local bounds are bounds on
compact subsets of `S \ Z` along the whole subsequence
(`TauCeti.SmoothTwoForm.forall_isCompact_exists_forall_floerEnergyDensity_le_parametric`), and the
elliptic `C¹` convergence theorem over converging parameters applies near every point of `S \ Z`,
in the same namespace
(`contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_parametric`).
No new bubbling point appears in this step.

The bubbles at the points of `Z`, the Floer cylinders breaking off along the three ends and the
energy of the limit are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Solutions of the input-exchange family in a closed manifold converge in `C¹` off finitely
many bubbling points, to a solution for the limiting parameter.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, let `H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`,
and let `K_c` be the perturbations of the input-exchange family. Let `J_c(z, x)` be structures on
the tangent spaces of `M` as in
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_exchange_thricePuncturedSphereReal`:
tamed by `ω` for `c` in a compact window `C ⊆ [0, 1]` and `z ∈ S = ℂ ∖ {0, 1}` (in real
coordinates), `C²` in every chart jointly in `(c, z, y)` on `W × (chart target)` for an open
`W ⊇ C × S`, uniformly tame with respect to an injective `C¹` map `e : M → F` over every compact
`D ⊆ S`, and cylindrical beyond `T₀` on the input ends and on the output end recentred at `c`.
There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of the
Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0` on `S` for `J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose input
loops and recentred output loops converge pointwise to loops `xₖ q`, with integrable energy and
area densities and topological energy at most `A`. Then there are a subsequence `φ`, a limit
`c₀ ∈ C` of the parameters `c_{φ n}`, a finite set `Z ⊆ S` with `#Z * δ ≤ A + B₀ + B₁ + B_∞` and a
map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K_{c₀}})^{0,1} = 0` on `S \ Z` for `J_{c₀}(z, v)`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_exchange_thricePuncturedSphereReal
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ c ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ q ≠ Puncture.inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop
          (𝓝 (x k Puncture.inf t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- Each component `(c, z) ↦ K_c(z)(w)` of the perturbations is `C³` jointly in the parameter,
  -- the domain point of `S` and the target point, so its Hamiltonian vector field is `C²` in
  -- every chart, jointly in the parameter.
  have hK (w : ℂ) (p : ℝ × (ℝ × ℝ)) (hp : p ∈ univ ×ˢ S) (x : M) :=
    contMDiffAt_uncurry_exchangePerturbation_apply (n := (2 : ℕ∞) + 1) hH hHs w hp.2 x
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (hK w) α
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_exchange_thricePuncturedSphereReal hω
      hH hHs hB hW hC hC₀₁ hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun c u x A hcC hu hfl hx hxinf hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, hZ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hcC (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx hxinf hint harea htop
  have hSZ : IsOpen (S \ ↑Z) := hS.sdiff Z.finite_toSet.isClosed
  -- The energy densities are continuous, so their eventual local bounds are bounds on compact
  -- subsets of `S \ Z` along the whole subsequence.
  have hbd' := forall_isCompact_exists_forall_floerEnergyDensity_le_parametric hSZ
    (Ks := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
    (Kt := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x Complex.I)
    (prod_mono (subset_univ C) sdiff_subset) (fun α ↦ (hX 1 α).continuousOn)
    (fun α ↦ (hX Complex.I α).continuousOn) (fun n ↦ hcC (φ n))
    (fun n ↦ ((hu (φ n)).mono sdiff_subset).of_le (by norm_cast)) hbd
  -- Off the bubbling points, the limit is a `C¹` solution for the limiting parameter.
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_parametric (J := J)
      (Ks := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
      (Kt := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x Complex.I)
      (hW.inter (isOpen_univ.prod hS)) hC hSZ
      (subset_inter ((prod_mono subset_rfl sdiff_subset).trans hCW)
        (prod_mono (subset_univ _) sdiff_subset)) isCompact_univ
      (fun α _ ↦ ((hJ α).mono (prod_mono inter_subset_left subset_rfl)).of_le one_le_two)
      (fun α _ ↦ ((hX 1 α).mono (prod_mono inter_subset_right subset_rfl)).of_le one_le_two)
      (fun α _ ↦ ((hX Complex.I α).mono (prod_mono inter_subset_right subset_rfl)).of_le
        one_le_two)
      he.continuous.continuousOn he_inj.injOn (fun c' hc' z hz ↦ hJt c' hc' z hz.1) hcφ
      (fun n ↦ hcC (φ n)) (u := fun n ↦ u (φ n)) (fun n ↦ (hu (φ n)).mono sdiff_subset)
      (fun _ ↦ mapsTo_univ _ _) (fun n z hz ↦ hfl (φ n) z hz.1) hbd' hv (mapsTo_univ _ _) hconv
      hpt
  exact ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, hZ, hcard, hconc, hbd', hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
