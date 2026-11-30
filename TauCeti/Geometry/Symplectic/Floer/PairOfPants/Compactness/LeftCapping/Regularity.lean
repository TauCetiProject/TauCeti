/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Global

/-!
# The limit of solutions of the input-exchange family capped at `0` is a Floer solution

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants gives a cylinder whose counts compare with continuation
maps. The comparison runs along the input-exchange family capped at `0`: the perturbations
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `c ∈ [0, 1]`, at a fixed neck length
`L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, with structures `J_c`. In a closed manifold `M`, a
sequence of solutions `uₖ` for parameters `cₖ` in a compact window `C ⊆ [0, 1]`, of bounded
topological energy, has a subsequence along which the parameters converge to some `c₀ ∈ C` and the
solutions converge on `S₁` off a finite set `Z` of bubbling points, with energy densities
eventually bounded near every point of `S₁ \ Z`: in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedExchange_ne_one`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Global`. This file proves
that for smooth solutions the limit `v` is a solution for the limiting member of the family: `v`
is `C¹` on `S₁ \ Z`, it solves `(dv - X_{K_{c₀}})^{0,1} = 0` for the structures `J_{c₀}(z, v)`
there, and the solutions converge to it in `C¹`, in the sense that the derivatives of the
coordinate expressions in every chart of `M` converge locally uniformly. In the same namespace,
this is `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedExchange_ne_one`.

The proof is that of the input-exchange family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Regularity`). The
components of the perturbations are `C³` jointly in the parameter, the point of `S₁` and the
target point (`TauCeti.Floer.contMDiffAt_uncurry_cappedExchangePerturbation_apply`), so their
Hamiltonian vector fields are `C²` in every chart jointly in the parameter. The energy densities
of the smooth solutions are therefore continuous, so their eventual local bounds are bounds on
compact subsets of `S₁ \ Z` along the whole subsequence
(`TauCeti.SmoothTwoForm.forall_isCompact_exists_forall_floerEnergyDensity_le_parametric`), and the
elliptic `C¹` convergence theorem over
converging parameters applies near every point of `S₁ \ Z`, in the same namespace
(`contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_parametric`). The point `0`,
where the plane is inserted, is treated like any other point of `S₁`.

The bubbles at the points of `Z`, the Floer cylinders breaking off along the two ends and the
energy of the limit are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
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

/-- **Solutions of the input-exchange family capped at `0` in a closed manifold converge in `C¹`
off finitely many bubbling points, to a solution for the limiting parameter.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `H_q` be period-one `C³` Hamiltonians with
`|H_q| ≤ B_q`, fix a neck length `L > 4`, and let `K_c` be the perturbations of the input-exchange
family capped at `0`. Let `J_c(z, x)` be structures on the tangent spaces of `M` as in
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedExchange_ne_one`: tamed by `ω` for
`c` in a compact window `C ⊆ [0, 1]` and `z` in the capped domain `S₁ = ℂ ∖ {1}` (in real
coordinates), `C²` in every chart jointly in `(c, z, y)` on `W × (chart target)` for an open
`W ⊇ C × S₁`, uniformly tame with respect to an injective `C¹` map `e : M → F` over every compact
`D ⊆ S₁`, and cylindrical beyond `T₀` on the input ends and on the output end recentred at `c`.
There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps from `S₁` to `M`
solving the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0` there for `J_{cₖ}(z, u)`, with
`cₖ ∈ C`, whose loops along the input end at `1` and along the output end recentred at `cₖ`
converge pointwise to loops `x₁ₖ` and `x_∞ₖ`, with integrable energy and area densities over
`S = ℂ ∖ {0, 1}` and topological energy at most `A`. Then there are a subsequence `φ`, a limit
`c₀ ∈ C` of the parameters `c_{φ n}`, a finite set `Z ⊆ S₁` with
`#Z * δ ≤ A + (B_0 + (B_0 + B_1 + B_∞))` and a map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S₁ \ Z`;
* `v` is `C¹` on `S₁ \ Z`, and the solutions converge to `v` on `S₁ \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S₁ \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K_{c₀}})^{0,1} = 0` on `S₁ \ Z` for `J_{c₀}(z, v)`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedExchange_ne_one
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ c ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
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
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        Z.card * δ ≤ A + (B zero + ∑ q, B q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        (∀ K, IsCompact K → K ⊆ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z → ∃ A', ∀ n, ∀ y ∈ K,
          ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap := by
  set S₁ := {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1}
  have hS₁ : IsOpen S₁ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  -- Each component `(c, z) ↦ K_c(z)(w)` of the perturbations is `C³` jointly in the parameter,
  -- the point of `S₁` and the target point, so its Hamiltonian vector field is `C²` in every
  -- chart, jointly in the parameter.
  have hK (w : ℂ) (p : ℝ × (ℝ × ℝ)) (hp : p ∈ univ ×ˢ S₁) (x : M) :=
    contMDiffAt_uncurry_cappedExchangePerturbation_apply (n := (2 : ℕ∞) + 1) hH hHs hL w hp.2 x
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (hK w) α
  obtain ⟨δ, hδ, h0⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedExchange_ne_one
    hω hH hHs hB hL hW hC hC₀₁ hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, hZ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hcC (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx₁ hxinf hint harea htop
  have hSZ : IsOpen (S₁ \ ↑Z) := hS₁.sdiff Z.finite_toSet.isClosed
  -- The energy densities are continuous, so their eventual local bounds are bounds on compact
  -- subsets of `S₁ \ Z` along the whole subsequence.
  have hbd' := forall_isCompact_exists_forall_floerEnergyDensity_le_parametric hSZ
    (Ks := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
    (Kt := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
    (prod_mono (subset_univ C) sdiff_subset) (fun α ↦ (hX 1 α).continuousOn)
    (fun α ↦ (hX Complex.I α).continuousOn) (fun n ↦ hcC (φ n))
    (fun n ↦ ((hu (φ n)).mono sdiff_subset).of_le (by norm_cast)) hbd
  -- Off the bubbling points, the limit is a `C¹` solution for the limiting parameter.
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_parametric (J := J)
      (Ks := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (Kt := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
      (hW.inter (isOpen_univ.prod hS₁)) hC hSZ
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
