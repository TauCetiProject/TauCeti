/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed

/-!
# The limit of Floer pairs of pants breaks off a periodic orbit at each end

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K_p`, `J_p` be a family of Floer data on the pair of pants `S = ℂ ∖ {0, 1}` over a compact
window `C` of parameters, equal to `H_q(t) dt` and `J_q(t, ·)` beyond a height `T₀` on each end
`q`, for period-one Hamiltonians `H_q` and structures `J_q` independent of the parameter: the
families of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity` that are
cylindrical in the fixed end charts, such as the pair-of-pants perturbation itself, the
continuation family with bounded neck positions and the core perturbations of the transversality
argument. A sequence of smooth solutions for parameters `pₖ ∈ C` of bounded energy has a
subsequence whose parameters converge to some `p₀ ∈ C` and which converges in `C¹` off a finite set
`Z` of bubbling points to a solution `v` of the Floer equation for `K_{p₀}`, `J_{p₀}` on `S \ Z`, of
finite energy
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_recentered`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).

This file proves that the limit `v` breaks off a `1`-periodic orbit of `H_q` at each end `q`: there
are an orbit `y_q` and heights `s_n → ∞` such that the end loops `t ↦ v(φ_q(±s_n, t))` converge to
`y_q`, pointwise in `M` and uniformly after an injective immersion `e : M → F` into a
finite-dimensional normed space, such as the Whitney embedding. In the same namespace this is
`exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_subseq_off_finset_of_cylindrical`,
whose conclusion is that of the energy theorem together with the orbits at the three ends.

When the families are `C³` in the charts of `M` and every `1`-periodic orbit of every end
Hamiltonian is nondegenerate, the limit converges along each whole end: the end loops
`t ↦ v(φ_q(±s, t))` converge to a single orbit `y_q` as `s → ∞`
(`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical`).
So these orbits are the asymptotic orbits of the limit configuration, independent of the sequence
of heights. Here the `C¹` limit is `C³` off `Z` by elliptic regularity, and a `C³` finite-energy
Floer solution with cylindrical structures on a closed manifold converges along each end
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed`).

The limit `v` has finite energy on `S \ Z`, and the families are uniformly tame on compact
subsets of `S`, so their end structures are uniformly tame
(`exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart`). A finite-energy Floer solution on `S`
minus a finite set breaks off an orbit at each end
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`), both in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* The limit of a family of Floer pairs of pants cylindrical in the fixed end charts is a solution
  of the limit datum of finite energy off the bubbling points, which breaks off an orbit at each
  end:
  `exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_subseq_off_finset_of_cylindrical`
* For data `C³` in the charts of `M` and nondegenerate end Hamiltonians, the limit converges to an
  orbit along each whole end:
  `exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical`

The Floer cylinders breaking off between the solutions and their limit along the ends, and the
bubbles at the points of `Z`, are not treated here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {T₀ : ℝ} [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M] {ω : SmoothTwoForm I M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The limit of a family of Floer pairs of pants breaks off an orbit at each end.** Under the
hypotheses of
`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_of_cylindrical`, in
which the families are cylindrical in the fixed end charts with data independent of the
parameter, and for an injective immersion `e : M → F` into a finite-dimensional normed space,
there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of
`(du - X_{K_{pₖ}})^{0,1} = 0` on `S = ℂ ∖ {0, 1}` for `J_{pₖ}(z, u)`, with `pₖ ∈ C`, with
integrable energy density and Floer energy at most `E` over `S`. Then there are a subsequence `φ`,
a limit `p₀ ∈ C` of the parameters `p_{φ n}`, a finite set `Z ⊆ S` with `#Z * δ ≤ E`, a map `v` and
masses `m` with the properties of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`:
along `φ` the energy densities are uniformly bounded on every compact subset of `S \ Z`, the
solutions converge in `C¹` on `S \ Z` to `v`, a solution of the Floer equation for
`K_{p₀}`, `J_{p₀}` of integrable energy, every point of `Z` carries a mass `m z ≥ δ`, and the energy
of `v` and the masses together are at most `E`. Moreover `v` breaks off a periodic orbit at each
end: for every end `q` there are a `1`-periodic orbit `y` of the Hamiltonian vector field of `H_q`
and `s_n → ∞` such that the loops `t ↦ v(φ_q(±s_n, t))` converge to `y`, pointwise in `M` and
uniformly after applying `e`. -/
theorem
    exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_subseq_off_finset_of_cylindrical
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ C) →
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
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
        ∀ q, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical
      hω hW hC hCW hJ hXs hXt hJt hJc hB hKH hH hHs hJe he he_inj
  refine ⟨δ, hδ, fun p u E hpC hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v,
    hδm, hm, hmE⟩ := h0 hpC hu hfl hint hE
  refine ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v,
    hδm, hm, hmE, fun q ↦ ?_⟩
  -- The end structures are uniformly tame, and the limit has finite energy on `S \ Z`.
  obtain ⟨c, hc, hJq⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart (J := J p₀)
    (fun D hD hDS ↦ by
      obtain ⟨c, hc, h⟩ := hJc D hD hDS
      exact ⟨c, hc, h p₀ hp₀⟩) (hJe p₀ hp₀ q)
  have hE_v := hint_v.lintegral_lt_top.ne
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset q
      (hKH p₀ hp₀ q) (hH q) ((hHs q).of_le (by norm_num)) he isCompact_univ he_inj.injOn
      (fun x _ ↦ hde x) hv (fun _ _ ↦ mem_univ _) (hJe p₀ hp₀ q) hc
      (fun t x _ v ↦ hJq t x v) hvfl hE_v
  exact ⟨y, hy, h⟩

/-- **The limit of a family of Floer pairs of pants converges to an orbit along each whole end.**
Under the hypotheses of
`exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_subseq_off_finset_of_cylindrical`,
with the families `C³` in the charts of `M` jointly in `(p, z)` and every `1`-periodic orbit of
every end Hamiltonian `H_q` nondegenerate, there is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth solutions of `(du - X_{K_{pₖ}})^{0,1} = 0` on `S = ℂ ∖ {0, 1}` for
`J_{pₖ}(z, u)`, with `pₖ ∈ C`, with integrable energy density and Floer energy at most `E` over `S`.
Then there are a subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}`, a finite set
`Z ⊆ S` with `#Z * δ ≤ E`, a map `v` and masses `m` with the properties of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`,
and `v` converges along each whole end to a single orbit: for every end `q` there is a
`1`-periodic orbit `y` of the Hamiltonian vector field of `H_q` such that the loops
`t ↦ v(φ_q(±s, t))` converge to `y` as `s → ∞`, pointwise in `M` and uniformly after applying `e`.

So the limit configuration has well-defined asymptotic orbits at its three ends, as the broken
configurations of Gromov–Floer compactness require. The `C¹` limit `v` is `C³` off `Z` by
elliptic regularity, and the convergence along the whole end is
`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`. -/
theorem
    exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical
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
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0)) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ C) →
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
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
        ∀ q, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical
      hω hW hC hCW (fun α ↦ (hJ α).of_le (by norm_num)) (fun α ↦ (hXs α).of_le (by norm_num))
      (fun α ↦ (hXt α).of_le (by norm_num)) hJt hJc hB hKH hH hHs hJe he he_inj
  refine ⟨δ, hδ, fun p u E₀ hpC hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v,
    hδm, hm, hmE⟩ := h0 hpC hu hfl hint hE
  refine ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v,
    hδm, hm, hmE, fun q ↦ ?_⟩
  -- The slice `p = p₀` of the data is `C³` in the charts of `M` over `S`.
  have hslice : ContDiff ℝ 3 fun w : (ℝ × ℝ) × E ↦ ((p₀, w.1), w.2) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have hmaps (α : M) : MapsTo (fun w : (ℝ × ℝ) × E ↦ ((p₀, w.1), w.2))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) (W ×ˢ (extChartAt I α).target) :=
    fun w hw ↦ ⟨hCW ⟨hp₀, hw.1⟩, hw.2⟩
  have hJ₀ (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α (J p₀))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    ((hJ α).comp hslice.contDiffOn (hmaps α)).congr fun w _ ↦
      almostComplexInChartAt_comp (J := uncurry J) (fun z ↦ (p₀, z)) w
  have hXs₀ (α : M) : ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    ((hXs α).comp hslice.contDiffOn (hmaps α)).congr fun w _ ↦
      (ω.hamiltonianVectorFieldInChartAt_uncurry α
        (fun p z x ↦ K p (equivRealProdCLM.symm z) x 1) p₀ w.1 w.2).symm
  have hXt₀ (α : M) : ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    ((hXt α).comp hslice.contDiffOn (hmaps α)).congr fun w _ ↦
      (ω.hamiltonianVectorFieldInChartAt_uncurry α
        (fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) p₀ w.1 w.2).symm
  have hSZ (α : M) : (thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target := prod_mono sdiff_subset subset_rfl
  -- The end structures are `C²` in the charts and uniformly tame.
  obtain ⟨c, hc, hJq⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart (J := J p₀)
    (fun D hD hDS ↦ by
      obtain ⟨c, hc, h⟩ := hJc D hD hDS
      exact ⟨c, hc, h p₀ hp₀⟩) (hJe p₀ hp₀ q)
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset q
    (hKH p₀ hp₀ q) (hH q) (hHs q) (hJe p₀ hp₀ q)
    (contDiffOn_almostComplexInChartAt_of_endChart (fun α ↦ (hJ₀ α).of_le (by norm_num))
      (hJe p₀ hp₀ q)) he he_inj hde hc hJq (hnd q) (fun α ↦ (hJ₀ α).mono (hSZ α))
    (fun α ↦ (hXs₀ α).mono (hSZ α)) (fun α ↦ (hXt₀ α).mono (hSZ α)) hv hvfl
    hint_v.lintegral_lt_top.ne

end TauCeti.SmoothTwoForm.IsNondegenerate
