/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Closed

/-!
# The limit of pairs of pants with core perturbations is a Floer solution

Transversality for the pair-of-pants product perturbs the canonical datum
`K = TauCeti.Floer.pairOfPantsPerturbation H` on `S = ℂ ∖ {0, 1}` by Hamiltonian one-forms
`δ_p = δ_{s,p} ds + δ_{t,p} dt`, depending on a parameter `p` of a finite-dimensional space `P`,
supported in a compact set of the core; the universal moduli space consists of the pairs `(p, u)`
with `u` a solution of `(du - X_{K + δ_p})^{0,1} = 0` for structures `J_p`. In a closed manifold
`M`, a sequence of such pairs `(pₖ, uₖ)` with `pₖ` in a compact window `A`, of bounded topological
energy, has a subsequence along which the parameters converge to some `p₀ ∈ A` and the solutions
converge on `S` off a finite set `Z` of bubbling points, with energy densities eventually bounded
near every point of `S \ Z`: in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_pairOfPantsPerturbation_add_global`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Closed`. This file proves
that for smooth solutions the limit `v` is a solution for the limiting parameter: `v` is `C¹` on
`S \ Z`, it solves `(dv - X_{K + δ_{p₀}})^{0,1} = 0` for the structures `J_{p₀}(z, v)` there, and
the solutions converge to it in `C¹`, in the sense that the derivatives of the coordinate
expressions in every chart of `M` converge locally uniformly. In the same namespace, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pairOfPantsPerturbation_add_global`.
So the limit of a sequence in the universal moduli space, off its bubbling points, lies again in
the universal moduli space.

The components of `K + δ_p` are `C³` jointly in the parameter, the domain point of `S` and the
target point, so their Hamiltonian vector fields are `C²` in every chart jointly in the parameter
(`contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add`, in the same namespace).
The energy densities of the smooth solutions are therefore continuous, so their eventual local
bounds are bounds on compact subsets of `S \ Z` along the whole subsequence
(`TauCeti.SmoothTwoForm.forall_isCompact_exists_forall_floerEnergyDensity_le_parametric`), and the
elliptic `C¹` convergence theorem over
converging parameters applies near every point of `S \ Z`, in the same namespace
(`contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_parametric`).

The bubbles at the points of `Z`, the Floer cylinders breaking off along the three ends and the
energy of the limit are not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points), Section 8.1 (Hamiltonian perturbations of the
  inhomogeneous equation) and Appendix B (elliptic regularity).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F} {B : Puncture → ℝ}

/-- **Floer pairs of pants with core perturbations in a closed manifold converge in `C¹` off
finitely many bubbling points, to a solution for the limiting parameter.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `K` be the pair-of-pants perturbation of
period-one `C³` Hamiltonians `H_q` with `|H_q| ≤ B_q`, and let `δ_p = δ_{s,p} ds + δ_{t,p} dt` be a
jointly `C³` family of perturbations, for parameters `p` of a finite-dimensional space `P`,
supported for `p` in a compact window `A` in a common compact set `D` of the core, as in
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_pairOfPantsPerturbation_add_global`. Let
`J_p(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` for `p ∈ A` and
`z ∈ S = ℂ ∖ {0, 1}` (in real coordinates), `C²` in every chart jointly in `(p, z, y)` on
`W × (chart target)` for an open `W ⊇ A × S`, uniformly tame with respect to an injective `C¹` map
`e : M → F` over every compact `D' ⊆ S`, and cylindrical beyond `T₀` on each end. There are a
constant `c ≥ 0` and a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions
of `(du - X_{K + δ_{pₖ}})^{0,1} = 0` on `S` for `J_{pₖ}(z, u)`, with `pₖ ∈ A`, whose end loops
converge pointwise to loops `xₖ q`, with integrable area densities and topological energy at most
`E`. Then there are a subsequence `φ`, a limit `p₀ ∈ A` of the parameters `p_{φ n}`, a finite set
`Z ⊆ S` with `#Z * δ ≤ E + B₀ + B₁ + B_∞ + c` and a map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K + δ_{p₀}})^{0,1} = 0` on `S \ Z` for `J_{p₀}(z, v)`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pairOfPantsPerturbation_add_global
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
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ A, ∀ z ∈ D',
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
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
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E + ((∑ q, B q) + c) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y ≤ A') ∧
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
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- The Hamiltonian vector fields of the components of `K + δ_p` are `C²` in every chart, jointly
  -- in the parameter.
  have hX (δ : P → ℝ × ℝ → M → ℝ)
      (hδ : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
        (fun q : (P × (ℝ × ℝ)) × M ↦ δ q.1.1 q.1.2 q.2)) (W' : Set (P × (ℝ × ℝ))) (w : ℂ)
      (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add hH hHs hδ W' w α
  obtain ⟨c, hc, δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_pairOfPantsPerturbation_add_global hω
      hH hHs hB hδs hδt hA hD hU hDU hcore hs ht hW hAW hJ hJt hJc hJe he he_inj
  refine ⟨c, hc, δ, hδ, fun p u x E hpA hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, hZ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hpA (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx harea htop
  have hSZ : IsOpen (S \ ↑Z) := hS.sdiff Z.finite_toSet.isClosed
  -- The energy densities are continuous, so their eventual local bounds are bounds on compact
  -- subsets of `S \ Z` along the whole subsequence.
  have hbd' := forall_isCompact_exists_forall_floerEnergyDensity_le_parametric hSZ
    (Ks := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p z x)
    (Kt := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p z x)
    (subset_inter (subset_univ _) (prod_mono (subset_univ A) sdiff_subset))
    (fun α ↦ (hX δs hδs univ 1 α).continuousOn) (fun α ↦ (hX δt hδt univ Complex.I α).continuousOn)
    (fun n ↦ hpA (φ n)) (fun n ↦ ((hu (φ n)).mono sdiff_subset).of_le (by norm_cast)) hbd
  -- Off the bubbling points, the limit is a `C¹` solution for the limiting parameter.
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_parametric (J := J)
      (Ks := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p z x)
      (Kt := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
        δt p z x)
      (hW.inter (isOpen_univ.prod hS)) hA hSZ
      (subset_inter ((prod_mono subset_rfl sdiff_subset).trans hAW)
        (prod_mono (subset_univ _) sdiff_subset)) isCompact_univ
      (fun α _ ↦ ((hJ α).mono (prod_mono inter_subset_left subset_rfl)).of_le one_le_two)
      (fun α _ ↦ (hX δs hδs W 1 α).of_le one_le_two)
      (fun α _ ↦ (hX δt hδt W Complex.I α).of_le one_le_two)
      he.continuous.continuousOn he_inj.injOn (fun p' hp' z hz ↦ hJt p' hp' z hz.1) hpφ
      (fun n ↦ hpA (φ n)) (u := fun n ↦ u (φ n)) (fun n ↦ (hu (φ n)).mono sdiff_subset)
      (fun _ ↦ mapsTo_univ _ _) (fun n z hz ↦ hfl (φ n) z hz.1) hbd' hv (mapsTo_univ _ _) hconv
      hpt
  exact ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, hZ, hcard, hconc, hbd', hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
