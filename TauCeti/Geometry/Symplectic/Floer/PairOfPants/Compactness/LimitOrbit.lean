/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold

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
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`,
whose conclusion is that of the energy theorem together with the orbits at the three ends. These
orbits are the asymptotic orbits of the limit configuration: the configuration from which the
cylinders breaking off along the ends and the bubbles at the points of `Z` are analysed.

The argument has two steps.

* **A map defined off finitely many points.** The finite set `Z` lies below some height on the end
  `q`, so beyond it the end lies in `S \ Z`. A finite-energy Floer solution on `S \ Z` therefore
  breaks off an orbit at the end `q` by the theorem for maps defined on an open set containing the
  part `±s > a` of an end
  (`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen`), applied to the
  part of `S \ Z` beyond the heights of the points of `Z`. This is
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`.
* **Tameness along the end.** That theorem asks for structures that are uniformly tame along the
  whole end, while the families are uniformly tame on compact subsets of `S`. Beyond `T₀` on the
  end `q` the structures are the end structures `J_q(t, ·)`, which are already the structures at
  the points of one circle `s = max T₀ 0` of the end, a compact subset of `S`; so the end
  structures are uniformly tame
  (`exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart`: structures uniformly tame on compact
  subsets of `S` and cylindrical on an end have uniformly tame end structures.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`: a finite-energy Floer
  solution on `S` minus a finite set breaks off an orbit at each end.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`:
  the limit of a family of Floer pairs of pants cylindrical in the fixed end charts is a solution
  of the limit datum of finite energy off the bubbling points, which breaks off an orbit at each
  end.

The convergence of the end loops along the whole end, the Floer cylinders breaking off between
the solutions and their limit along the ends, and the bubbles at the points of `Z` are not treated
here.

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
  {e : M → F} {T₀ : ℝ}

section EndOrbit

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Structures cylindrical on an end are uniformly tame there.** Let `J(z, x)` be structures on
the tangent spaces of `M`, uniformly tame with respect to `e : M → F` on every compact subset `D`
of `S = ℂ ∖ {0, 1}` (read in real coordinates): `c ‖d e v‖² ≤ ω(v, J(z, x) v)` for `z ∈ D`, with
`c > 0` depending on `D`. If beyond `T₀` on the end `q` they are end structures `J_q(t, x)`, then
the end structures are uniformly tame for all `t`. -/
theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {q : Puncture} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) :
    ∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v) := by
  -- The end structures are the structures on the circle `s = max T₀ 0` of the end, a compact
  -- subset of `S`, since the end chart has period one in `t`.
  set f : ℝ → ℝ × ℝ := fun t ↦ endChart q (q.endSign * max T₀ 0, t)
  have hf : Periodic f 1 := fun t ↦ endChart_add_one q _ t
  have hD : IsCompact (range f) := by
    rw [← hf.image_Icc one_pos 0]
    exact isCompact_Icc.image ((contDiff_endChart q 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hDS : range f ⊆ thricePuncturedSphereReal := by
    rintro _ ⟨t, rfl⟩
    exact endChart_mem_thricePuncturedSphereReal (by simp [← mul_assoc])
  obtain ⟨c, hc, h⟩ := hJc _ hD hDS
  refine ⟨c, hc, fun t x v ↦ ?_⟩
  rw [← hJe _ t x (le_max_left T₀ 0)]
  exact h _ ⟨t, rfl⟩ x v

/-- **A finite-energy Floer solution off finitely many points breaks off an orbit at each end.** Let
`ω` be a nondegenerate two-form on a manifold `M`, let `K` be equal to `H_q(t) dt` beyond `T₀` on
an end `q` of `S = ℂ ∖ {0, 1}`, for a `1`-periodic `C¹` Hamiltonian `H_q`, let `Z` be a finite set,
and let `u` be `C¹` on `S \ Z`, with image in a compact set `B`, solving the Floer equation
`(du - X_K)^{0,1} = 0` on `S \ Z` for structures `J(z, u)`. Let `e : M → F` be a `C¹` map into a
finite-dimensional normed space, injective on `B` and with injective differential at the points of
`B`. Suppose that beyond `T₀` on the end `q` the structures are end structures `J_q(t, x)`, which
are uniformly tame with respect to `e` on `B`: `c ‖d e v‖² ≤ ω(v, J_q(t, x) v)` with `c > 0`. If
the energy of `u` over `S \ Z` is finite, then there are a `1`-periodic orbit `y` of the
Hamiltonian vector field of `H_q` in `B` and `s_n → ∞` such that the loops `t ↦ u(φ_q(±s_n, t))`,
with the sign of the end, converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B) (he_inj : InjOn e B)
    (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {Z : Finset (ℝ × ℝ)} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (thricePuncturedSphereReal \ ↑Z))
    (huB : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, u z ∈ B)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t, ∀ x ∈ B, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1, (∀ t, y t ∈ B) ∧
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  -- Beyond the heights `a` of the points of `Z` and of `max T₀ 0`, the end `q` lies in `S \ Z`.
  obtain ⟨b, hb⟩ := (Z.finite_toSet.image fun z ↦ (positiveEndCoord q z).1).bddAbove
  set a := max (max T₀ 0) b
  set U := (thricePuncturedSphereReal \ ↑Z) ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Ioi a
  have hU : IsOpen U :=
    ContinuousOn.isOpen_inter_preimage (fun z hz ↦ (continuousAt_fst_positiveEndCoord q
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz.1) q)).continuousWithinAt)
      (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed) isOpen_Ioi
  have haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U := fun ζ hζ ↦ by
    have hζ' := fst_positiveEndCoord_positiveEndChart q ζ
    refine ⟨⟨positiveEndChart_mem_thricePuncturedSphereReal
      (((le_max_right T₀ 0).trans (le_max_left _ b)).trans_lt hζ), fun hZ ↦ ?_⟩, ?_⟩
    · have := hb ⟨_, hZ, rfl⟩
      simp only [hζ'] at this
      linarith [le_max_right (max T₀ 0) b]
    · simpa only [mem_preimage, mem_Ioi, hζ'] using hζ
  -- On that part of the end the structures are the end structures, so they are uniformly tame.
  have hJU : ∀ z ∈ U, ∀ v, c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤
      hω.symplecticFormAt (u z) v (J z (u z) v) := fun z hz v ↦ by
    have ha : max T₀ 0 < (positiveEndCoord q z).1 := (le_max_left _ b).trans_lt hz.2
    have h := hJe _ (q.endSign * (positiveEndCoord q z).2) (u z)
      ((le_max_left T₀ 0).trans ha.le)
    rw [← positiveEndChart_mk, Prod.mk.eta,
      positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
        ((le_max_right T₀ 0).trans_lt ha)] at h
    rw [h]
    exact hJc _ _ (huB z hz.1) v
  obtain ⟨y, hy, hyB, σ, hσ, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen q hKH hH hHs he hB
      he_inj hde hU (hu.mono inter_subset_left) (fun z hz ↦ huB z hz.1) (fun z ↦ J z (u z)) hc
      hJU (fun z hz ↦ hfloer z hz.1) (ne_top_of_le_ne_top hE (lintegral_mono_set inter_subset_left))
      haU
  exact ⟨y, hy, hyB, σ, hσ, hconv, hpt⟩

end EndOrbit

variable [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M] {ω : SmoothTwoForm I M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The limit of a family of Floer pairs of pants breaks off an orbit at each end.** Under the
hypotheses of
`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_of_cylindrical`, in
which the families are cylindrical in the fixed end charts with data independent of the
parameter, and for an injective immersion `e : M → F` into a finite-dimensional normed space,
there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of
`(du - X_{K_{pₖ}})^{0,1} = 0` on `S = ℂ ∖ {0, 1}` for `J_{pₖ}(z, u)`, with `pₖ ∈ C`, with
integrable energy density and Floer energy at most `E` over `S`. Then there are a subsequence `φ`,
a limit `p₀ ∈ C` of the parameters `p_{φ n}`, a finite set `Z ⊆ S`, a map `v` and masses `m` with
the properties of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_recentered`:
along `φ` the solutions converge in `C¹` on `S \ Z` to `v`, a solution of the Floer equation for
`K_{p₀}`, `J_{p₀}` of integrable energy, every point of `Z` carries a mass `m z ≥ δ`, and the energy
of `v` and the masses together are at most `E`. Moreover `v` breaks off a periodic orbit at each
end: for every end `q` there are a `1`-periodic orbit `y` of the Hamiltonian vector field of `H_q`
and `s_n → ∞` such that the loops `t ↦ v(φ_q(±s_n, t))` converge to `y`, pointwise in `M` and
uniformly after applying `e`. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical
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
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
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
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_recentered
      hW hC hCW hJ hXs hXt hJt hJc hB (a := fun _ ↦ 0) continuousOn_const
      (fun p hp q _ ↦ hKH p hp q)
      (fun p hp w x hw ↦ by simpa using hKH p hp .inf w x (by simpa using hw)) hH hHs
      (fun p hp q _ ↦ hJe p hp q) (fun p hp s t x hs ↦ by
        rw [Prod.mk_zero_zero, add_zero]; simpa using hJe p hp .inf s t x hs) he he_inj
  refine ⟨δ, hδ, fun p u E hpC hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := h0 hpC hu hfl hint hE
  refine ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun q ↦ ?_⟩
  -- The end structures are uniformly tame, and the limit has finite energy on `S \ Z`.
  obtain ⟨c, hc, hJq⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart (J := J p₀)
    (fun D hD hDS ↦ by
      obtain ⟨c, hc, h⟩ := hJc D hD hDS
      exact ⟨c, hc, h p₀ hp₀⟩) (hJe p₀ hp₀ q)
  have hE_v := ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt
    (hasFiniteIntegral_iff_eNorm.1 hint_v.2)).ne
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset q
      (hKH p₀ hp₀ q) (hH q) ((hHs q).of_le (by norm_num)) he isCompact_univ he_inj.injOn
      (fun x _ ↦ hde x) hv (fun _ _ ↦ mem_univ _) (hJe p₀ hp₀ q) hc
      (fun t x _ v ↦ hJq t x v) hvfl hE_v
  exact ⟨y, hy, h⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
