/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching

/-!
# Matching the levels along the ends of pairs of pants with core perturbations

The pair-of-pants product counts solutions `u` on `S = ℂ ∖ {0, 1}` of the Floer equation
`(du - X_{K + δ})^{0,1} = 0`, where `K = TauCeti.Floer.pairOfPantsPerturbation H` is the
pair-of-pants perturbation of the end Hamiltonians `H_q`, and `δ = δ_s ds + δ_t dt` is a core
perturbation, used for transversality, supported in a set `D` on which the signed longitudinal
coordinate of the end `q` is at most `1`. Along a subsequence, a bounded-energy sequence `uₖ` of
such solutions converges off finitely many bubbling points to a limit `v` on `S`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Regularity`), and at
heights `Rₖ → ∞` of an end `q`, read in the positive end chart `φ'_q`
(`TauCeti.Floer.positiveEndChart`), the translated ends converge to a level `g`, a Floer cylinder
of the end datum `H'_q(t) dt` (`TauCeti.Floer.positiveEndHamiltonian`) between two orbits
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Breaking`). For the limit
configuration to be a broken solution, the levels must be joined at orbits. This file proves the
matching conditions at the end `q`, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
assuming that every one-periodic orbit of `H'_q` is nondegenerate.

* **The first level starts at the end orbit of the limit.** If no energy is lost along the neck
  between the pair of pants and the level, over `φ'_q((ρ, Rₖ - ρ) × [0, 1])` for large `ρ`, and the
  loops `t ↦ v(φ'_q(s, t))` converge to an orbit `x` as `s → ∞`, then the loops of `g` converge to
  `x` as `s → -∞`
  (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add`);
  conversely, if the loops of `g` converge to `x` as `s → -∞`, then so do the loops of `v` along
  the end as `s → ∞`
  (`tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_tendstoUniformlyOn_atBot`).
* **The last level ends at the end orbit of the solutions.** If every `uₖ` converges along the end
  to the same orbit `x`, and no energy is lost beyond the level, over `φ'_q((Rₖ + ρ, ∞) × [0, 1])`
  for large `ρ`, then the loops of `g` converge to `x` as `s → ∞`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_pairOfPantsPerturbation_add`).
* **Without breaking the limit keeps the end orbit.** If every `uₖ` converges along the end to the
  same orbit `x`, and no energy is lost along the whole end, over `φ'_q((ρ, ∞) × [0, 1])` for large
  `ρ`, then the loops of `v` converge to `x` along the end
  (`tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_forall_tendstoUniformlyOn`).

The core perturbations may differ from one solution to the next, as long as they all vanish off
the same set `D`. Beyond the height `2` of the end the datum `K + δₖ` is the cylindrical datum
`H_q(t) dt` (`TauCeti.Floer.exists_eq_pairOfPantsPerturbation_add`), so beyond `max T₀ 2`, where
the structures are also cylindrical, the solutions are Floer half-cylinders of the end data, and the
matching conditions for pairs of pants with cylindrical ends,
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`, apply. Convergence is
uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to `v` and to `g` is only assumed pointwise at heights far enough out.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The core-perturbed data `K + δₖ` as one-forms on `ℂ` that are the cylindrical datum
`H_q(t) dt` beyond the height `max T₀ 2` of the end `q`, together with the Floer equation of the
solutions written with these one-forms. -/
private theorem exists_floer_of_pairOfPantsPerturbation_add {T₀ : ℝ} {D : Set (ℝ × ℝ)}
    {δs δt : ℕ → ℝ × ℝ → M → ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ k, ∀ z ∉ D, δs k z = 0) (ht : ∀ k, ∀ z ∉ D, δt k z = 0)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt k z x) (u k) z).toLinearMap) :
    ∃ K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ k w x, max T₀ 2 ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      ∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap := by
  choose K hK1 hKI hKH using fun k ↦ exists_eq_pairOfPantsPerturbation_add hcore (hs k) (ht k)
  exact ⟨K, fun k w x hw ↦ hKH k w x ((le_max_right T₀ 2).trans hw),
    fun k ↦ by rw [hK1 k, hKI k]; exact hfl k⟩

/-! ### The first level of the end -/

/-- **The first level along an end of pairs of pants with core perturbations starts at the end
orbit of the limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be
`C³` and of period one for the end `q` of `S = ℂ ∖ {0, 1}`, with every one-periodic orbit of the
end Hamiltonian `H'_q` of the positive end chart `φ'_q` nondegenerate, and let `J_q(t)` be
structures on the tangent spaces of `M`, of period one, tamed by `ω` and `C²` in the charts of `M`.
Let `e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional
normed space.

Let `δₖ = δ_{s,k} ds + δ_{t,k} dt` be core perturbations vanishing off a set `D` on which the
signed longitudinal coordinate of the end `q` is at most `1`, and let `uₖ` be `C³` solutions on `S`
of the Floer equation of `K + δₖ`, for the pair-of-pants perturbation `K` of the Hamiltonians `H`,
and structures `Jₖ`, which beyond the height `T₀` are `J_q(t)` in `φ'_q`. Let `Rₖ → ∞`, and suppose
that no energy is lost along the necks between the heights `ρ` and `Rₖ - ρ` of the end: for every
`δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_q` for the datum `H'_q(t) dt` over
`(ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `e(uₖ(φ'_q(s, t))) → e(v(φ'_q(s, t)))`
for all large `s`, and `e(uₖ(φ'_q(s + Rₖ, t))) → e(g(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. If the loops of `v` along the end converge uniformly to `e ∘ x` as `s → ∞`, then the
loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {D : Set (ℝ × ℝ)} {δs δt : ℕ → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ k, ∀ z ∉ D, δs k z = 0) (ht : ∀ k, ∀ z ∉ D, δt k z = 0)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt k z x) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M} (hvx : TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨K, hKH, hfl'⟩ := exists_floer_of_pairOfPantsPerturbation_add (T₀ := T₀) hcore hs ht hfl
  exact tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt hJqp he
    he_inj hde hnd hKH (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs')) hu hfl' hR hE
    hv hg hvx

/-- **The limit along an end of pairs of pants with core perturbations ends at the start of the
first level.** Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add`, if
the loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops
`t ↦ v(φ'_q(s, t))` of the limit along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {D : Set (ℝ × ℝ)} {δs δt : ℕ → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ k, ∀ z ∉ D, δs k z = 0) (ht : ∀ k, ∀ z ∉ D, δt k z = 0)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt k z x) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨K, hKH, hfl'⟩ := exists_floer_of_pairOfPantsPerturbation_add (T₀ := T₀) hcore hs ht hfl
  exact tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot hω hH hHs hJq hJqt hJqp he
    he_inj hde hnd hKH (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs')) hu hfl' hR hE
    hv hg hgx

/-! ### The end orbit of the solutions -/

/-- **The last level along an end of pairs of pants with core perturbations ends at the end orbit
of the solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add`, let
`uₖ` be `C³` solutions on `S` of the Floer equation of `K + δₖ`, with core perturbations `δₖ`
vanishing off `D`, whose structures are `J_q(t)` beyond the height `T₀` of the end `q`, and whose
loops `t ↦ uₖ(φ'_q(s, t))` along the end all converge uniformly to `e ∘ x` as `s → ∞`. Let
`Rₖ → ∞`, and suppose that no energy is lost beyond the heights `Rₖ`: for every `δ > 0` there is
`ρ` such that the energy of `uₖ ∘ φ'_q` over `(Rₖ + ρ, ∞) × [0, 1]` is eventually less than `δ`.
If `e(uₖ(φ'_q(s + Rₖ, t))) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of the
level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {D : Set (ℝ × ℝ)} {δs δt : ℕ → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ k, ∀ z ∉ D, δs k z = 0) (ht : ∀ k, ∀ z ∉ D, δt k z = 0)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt k z x) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨K, hKH, hfl'⟩ := exists_floer_of_pairOfPantsPerturbation_add (T₀ := T₀) hcore hs ht hfl
  exact tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt
    hJqp he he_inj hde hnd hKH (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs')) hu
    hfl' hux hR hE hg

/-- **Without breaking along an end, the limit of pairs of pants with core perturbations keeps the
end orbit.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add`, let
`uₖ` be `C³` solutions on `S` of the Floer equation of `K + δₖ`, with core perturbations `δₖ`
vanishing off `D`, whose structures are `J_q(t)` beyond the height `T₀` of the end `q`, and whose
loops `t ↦ uₖ(φ'_q(s, t))` along the end all converge uniformly to `e ∘ x` as `s → ∞`. Suppose
that no energy is lost along the end: for every `δ > 0` there is `ρ` such that the energy of
`uₖ ∘ φ'_q` over `(ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(φ'_q(s, t))) → e(v(φ'_q(s, t)))` for all large `s` and `t ∈ [0, 1]`, then the loops
`t ↦ v(φ'_q(s, t))` of the limit along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {D : Set (ℝ × ℝ)} {δs δt : ℕ → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ k, ∀ z ∉ D, δs k z = 0) (ht : ∀ k, ∀ z ∉ D, δt k z = 0)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt k z x) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t)))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨K, hKH, hfl'⟩ := exists_floer_of_pairOfPantsPerturbation_add (T₀ := T₀) hcore hs ht hfl
  exact tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart hω hH hHs
    hJq hJqt hJqp he he_inj hde hnd hKH
    (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs')) hu hfl' hux hE hv

end TauCeti.SmoothTwoForm.IsNondegenerate
