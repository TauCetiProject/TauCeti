/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset

/-!
# The limit of the pair-of-pants continuation family breaks off a periodic orbit at each end

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and
the homotopy that proves it counts the pairs of pants with continuation necks on their ends: the
perturbations `K_{L(p)} = TauCeti.Floer.pairOfPantsContinuationPerturbation G H (L p)` on
`S = ℂ ∖ {0, 1}`, with necks at the positions `L(p)` from the inner Hamiltonians `G_q` to the outer
ones `H_q`, for parameters `p` in a finite-dimensional real normed space `P`, with structures
`J_p`. In a closed manifold `M`, a sequence of smooth solutions for parameters in a compact window
`C ⊆ P`, of bounded topological energy, has a subsequence whose parameters converge to some
`p₀ ∈ C` and which converges in `C¹` off a finite set `Z` of bubbling points to a solution `v` of
the limit datum `K_{L(p₀)}`, `J_{p₀}` of finite energy on `S \ Z`
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves that `v` breaks off a
`1`-periodic orbit of the outer Hamiltonian `H_q` at each end `q`: there are an orbit `y_q` and
heights `s_n → ∞` such that the end loops `t ↦ v(φ_q(±s_n, t))` converge to `y_q`, pointwise in
`M` and uniformly after an injective immersion `e : M → F` into a finite-dimensional normed space,
such as the Whitney embedding. These are the orbits at which the broken configurations at the ends
of the limit start.

For fixed neck positions `L`, the perturbation is `H_q(t) dt` beyond the height `2 + ∑ q, |L_q|`
on each end, past every neck
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le`). So a
finite-energy Floer solution of `K_L` on `S` minus a finite set is a finite-energy Floer solution
of a datum cylindrical on the ends, and it breaks off an orbit at each end
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), the end structures being uniformly tame as soon as the
structures are uniformly tame over the compact subsets of `S`
(`exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart`). No condition on the inner Hamiltonians
`G_q` enters: the necks lie below that height.

The orbits are reached along a sequence of heights; their uniqueness needs the convergence along
the whole end, which is not treated here. The bubbles at the points of `Z`, the Floer cylinders
breaking off between the solutions and their limit along the ends, and the broken limits as the
neck positions go to infinity are not treated here either.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pantsContinuation`:
  a finite-energy Floer solution of the pair-of-pants perturbation with continuation necks, off
  finitely many points, breaks off a periodic orbit of the outer Hamiltonian at each end.
* `exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_off_finset_pantsContinuation`:
  the conclusions of the energy theorem for limits of the pair-of-pants continuation family,
  together with the periodic orbits that the limit breaks off at its ends.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {e : M → F}
  {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **A Floer solution of the pair-of-pants continuation datum breaks off an orbit at each end.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be period-one `C¹`
Hamiltonians, `G_q` any Hamiltonians and `L` neck positions, and let `J(z, x)` be structures on
the tangent spaces of `M` which are uniformly tame with respect to `e` over every compact subset of
`S = ℂ ∖ {0, 1}` and are end structures `J_q(t, x)` beyond `T₀` on each end `q`. Let `e : M → F` be
an injective `C¹` map into a finite-dimensional normed space with injective differential, `Z` a
finite set, and `v` a `C¹` map on `S \ Z` solving the Floer equation for
`K_L = pairOfPantsContinuationPerturbation G H L` and `J(z, v)` there, with integrable energy
density. Then for every end `q` there are a `1`-periodic orbit `y` of the Hamiltonian vector field
of `H_q` and heights `s_n → ∞` such that the loops `t ↦ v(φ_q(±s_n, t))` converge to `y`, pointwise
in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pantsContinuation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (L : Puncture → ℝ)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ q s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hfloer : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
            Complex.I) v y).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
          Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) (q : Puncture) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  -- The end structures are uniformly tame, and beyond the height `2 + ∑ q, |L_q|`, past every
  -- neck, the datum is `H_q(t) dt` on the end `q`.
  obtain ⟨c, hc, hJq⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc (hJe q)
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset q
      (T₀ := max T₀ (2 + ∑ r, |L r|)) (fun w x hw ↦
        pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le
          ((le_max_right _ _).trans hw) x) (hH q) (hHs q) he isCompact_univ he_inj.injOn
      (fun x _ ↦ hde x) hv (fun _ _ ↦ mem_univ _)
      (fun s t x hs ↦ hJe q s t x ((le_max_left _ _).trans hs)) hc (fun t x _ w ↦ hJq t x w)
      hfloer hE.lintegral_lt_top.ne
  exact ⟨y, hy, h⟩

/-- **The limit of the pair-of-pants continuation family breaks off a periodic orbit at each
end.** Under the hypotheses of the energy theorem for the pair-of-pants continuation family in a
closed manifold
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation`),
and for `e` with injective differential into a finite-dimensional normed space, there is a
threshold `δ > 0` such that every sequence of solutions as there has a subsequence with all the
conclusions of that theorem, whose limit `v` at the limit parameter `p₀` also breaks off a
`1`-periodic orbit of the outer Hamiltonian `H_q` at each end `q`: there are heights `s_n → ∞`
such that the loops `t ↦ v(φ_q(±s_n, t))` converge to the orbit, pointwise in `M` and uniformly
after applying `e`. -/
theorem exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_off_finset_pantsContinuation
    [I.Boundaryless] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : P → Puncture → ℝ} (hL : ContDiff ℝ 3 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hLB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ L', ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y 1) x)‖ ≤ L' ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        L') :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ L'', IsCompact L'' → L'' ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L'',
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y ≤ A') ∧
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
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x Complex.I)
            v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I)
          v y) + ∑ z ∈ Z, m z ≤ A + ∑ q, (B q + Δ q) ∧
        ∀ q, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation hω hG
      hH hGs hHs hGB hHB hΔ hL hW hC hCW hJ hJt hJe he he_inj hJc hLB
  refine ⟨δ, hδ, fun p u x A hpC hu hfl hx hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v,
    hδm, hm, hmE⟩ := h hpC hu hfl hx hint harea htop
  refine ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v,
    hδm, hm, hmE, ?_⟩
  -- The limit is a finite-energy solution of the datum at the limit parameter off `Z`.
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pantsContinuation hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (L p₀) (hJe p₀ hp₀)
    (fun D hD hDS ↦ by
      obtain ⟨κ, hκ, hJD⟩ := hJc D hD hDS
      exact ⟨κ, hκ, hJD p₀ hp₀⟩) he he_inj hde hv hvfl hint_v

end TauCeti.SmoothTwoForm.IsNondegenerate
