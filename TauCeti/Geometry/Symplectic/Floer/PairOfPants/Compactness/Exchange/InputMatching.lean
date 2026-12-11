/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange

/-!
# Matching the levels along the input ends of the input-exchange family with its end orbits

Graded commutativity of the pair-of-pants product runs through the input-exchange family of Floer
data on `S = ℂ ∖ {0, 1}`: the perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`. Beyond the height `2` of an input end `q ∈ {0, 1}`, every member of the family is the
cylindrical datum `H_q(t) dt` in the end coordinate of `q`, whatever `c`
(`TauCeti.Floer.exchangePerturbation_eq_smul_endAngularForm`).

Let `uₖ` be solutions of the family with parameters `0 ≤ cₖ ≤ 1`, for structures that are end
structures `J_q(t)` beyond a common height `T₀` of the input end `q`, read in the end chart `φ_q`
(`TauCeti.Floer.endChart`), in which `s → ∞` along the end. Along a subsequence, Gromov–Floer
compactness gives a limit `v` of the `uₖ` on `S`, and at heights `Rₖ → ∞` of the end a level `g`,
the limit of the translated readings `uₖ(φ_q(s + Rₖ, t))`
(`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_exchangePerturbation`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves, in the same namespace,
the matching conditions that join these levels at orbits, assuming that every one-periodic orbit of
`H_q` is nondegenerate:

* **The first level starts at the end orbit of the limit.** If no energy is lost along the neck
  between the limit and the level, over `φ_q((ρ, Rₖ - ρ) × [0, 1])` for large `ρ`, the level `g`
  starts at the end orbit of `v` as `s → -∞`
  (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation`), and conversely
  the limit `v` ends at the start of `g`
  (`tendstoUniformlyOn_endChart_of_tendstoUniformlyOn_atBot_exchangePerturbation`).
* **The last level ends at the end orbit of the solutions.** If every `uₖ` converges along the end
  to the same orbit `x`, and no energy is lost beyond the level, then `g` ends at `x`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation`).
* **Without breaking the limit keeps the end orbit.** If every `uₖ` converges along the end to the
  same orbit `x`, and no energy is lost along the whole end, then `v` converges to `x` along the
  end (`tendstoUniformlyOn_endChart_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation`).

On an input end the positive end chart and the end Hamiltonian are `φ_q` and `H_q`
(`TauCeti.Floer.positiveEndChart_of_endSign_eq_one`,
`TauCeti.Floer.positiveEndHamiltonian_of_endSign_eq_one`), and beyond the height `max T₀ 2` the
data of every member of the family are the cylindrical end data. So these are the matching
conditions at an end of the pair of pants of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`, with the height and the
end structures uniform in the parameters `cₖ`. Convergence is uniform in `t ∈ [0, 1]` after applying
an injective immersion `e : M → F` into a finite-dimensional normed space, and the convergence of
the solutions to `v` and to `g` is only assumed pointwise at heights far enough out, as for the
limits of Gromov–Floer compactness off their bubbling points.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [FiniteDimensional ℝ F] in
/-- Solutions of the input-exchange family satisfy the hypotheses on the data of the matching
conditions at an input end `q` of the pair of pants: beyond the height `max T₀ 2` the datum is
`H_q(t) dt` and the structures read in the positive end chart `φ'_q = φ_q` are the end structures
`J_q(t)`. -/
private theorem exchangeInputData (hq : q ≠ inf) {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k)
    (hc₁ : ∀ k, c k ≤ 1) {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x) :
    (∀ k w x, max T₀ 2 ≤ q.endSign * (q.endCoord w).re →
      exchangePerturbation H (c k) w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      ∀ k s t x, max T₀ 2 ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x :=
  ⟨fun k w x hw ↦ exchangePerturbation_eq_smul_endAngularForm (hc₀ k) (hc₁ k) hq
      ((le_max_right T₀ 2).trans hw) x,
    fun k s t x hs ↦ by
      rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq)]
      exact hJe k s t x ((le_max_left T₀ 2).trans hs)⟩

/-! ### The first level of an input end -/

/-- **The first level along an input end of the input-exchange family starts at the end orbit of
the limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be `C³` and of
period one for an input end `q ≠ ∞` of `S = ℂ ∖ {0, 1}`, with every one-periodic orbit of `H_q`
nondegenerate, and let `J_q(t)` be structures on the tangent spaces of `M`, of period one, tamed by
`ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space.

Let `uₖ` be `C³` solutions on `S` of the Floer equation of the input-exchange data `K_{cₖ}`,
`0 ≤ cₖ ≤ 1`, for structures `Jₖ` which are `J_q(t)` beyond the height `T₀` of the end `q` in the
end chart `φ_q`. Let `Rₖ → ∞`, and suppose that no energy is lost along the necks between the
heights `ρ` and `Rₖ - ρ` of the end: for every `δ > 0` there is `ρ` such that the energy of
`uₖ ∘ φ_q` for the datum `H_q(t) dt` over `(ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let
`e(uₖ(φ_q(s, t))) → e(v(φ_q(s, t)))` for all large `s`, and `e(uₖ(φ_q(s + Rₖ, t))) → e(g(s, t))`
for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. If the loops of `v` along the end converge
uniformly to `e ∘ x` as `s → ∞`, then the loops of the level `g` converge uniformly to `e ∘ x` as
`s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
        (u k ∘ endChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s, t)))) atTop (𝓝 (e (v (endChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M} (hvx : TendstoUniformlyOn (fun s t ↦ e (v (endChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hKH, hJe'⟩ := exchangeInputData (H := H) hq hc₀ hc₁ hJe
  -- On the input end `q`, the positive end chart and Hamiltonian are `φ_q` and `H_q`.
  have h1 := endSign_eq_one hq
  rw [← positiveEndHamiltonian_of_endSign_eq_one H h1] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one h1] at hE hv hg hvx
  exact tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt hJqp
    he he_inj hde hnd hKH hJe' hu hfl hR hE hv hg hvx

/-- **The limit along an input end of the input-exchange family ends at the start of the first
level.** Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation`, if the loops of the
level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops `t ↦ v(φ_q(s, t))` of the limit
along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_endChart_of_tendstoUniformlyOn_atBot_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
        (u k ∘ endChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s, t)))) atTop (𝓝 (e (v (endChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (endChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨hKH, hJe'⟩ := exchangeInputData (H := H) hq hc₀ hc₁ hJe
  have h1 := endSign_eq_one hq
  rw [← positiveEndHamiltonian_of_endSign_eq_one H h1] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one h1] at hE hv hg ⊢
  exact tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot hω hH hHs hJq hJqt hJqp
    he he_inj hde hnd hKH hJe' hu hfl hR hE hv hg hgx

/-! ### The end orbit of the solutions -/

/-- **The last level along an input end of the input-exchange family ends at the end orbit of the
solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation`, let `uₖ` be `C³`
solutions on `S` of the input-exchange data `K_{cₖ}`, `0 ≤ cₖ ≤ 1`, with structures `J_q(t)` beyond
the height `T₀` of the input end `q`, whose loops `t ↦ uₖ(φ_q(s, t))` along the end all converge
uniformly to `e ∘ x` as `s → ∞`. Let `Rₖ → ∞`, and suppose that no energy is lost beyond the heights
`Rₖ`: for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ_q` over `(Rₖ + ρ, ∞) × [0, 1]`
is eventually less than `δ`. If `e(uₖ(φ_q(s + Rₖ, t))) → e(g(s, t))` for all large `s` and
`t ∈ [0, 1]`, then the loops of the level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (endChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
        (u k ∘ endChart q) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hKH, hJe'⟩ := exchangeInputData (H := H) hq hc₀ hc₁ hJe
  have h1 := endSign_eq_one hq
  rw [← positiveEndHamiltonian_of_endSign_eq_one H h1] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one h1] at hux hE hg
  exact tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt
    hJqp he he_inj hde hnd hKH hJe' hu hfl hux hR hE hg

/-- **Without breaking along an input end, the limit of the input-exchange family keeps the end
orbit.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation`, let `uₖ` be `C³`
solutions on `S` of the input-exchange data `K_{cₖ}`, `0 ≤ cₖ ≤ 1`, with structures `J_q(t)` beyond
the height `T₀` of the input end `q`, whose loops `t ↦ uₖ(φ_q(s, t))` along the end all converge
uniformly to `e ∘ x` as `s → ∞`. Suppose that no energy is lost along the end: for every `δ > 0`
there is `ρ` such that the energy of `uₖ ∘ φ_q` over `(ρ, ∞) × [0, 1]` is eventually less than `δ`.
If `e(uₖ(φ_q(s, t))) → e(v(φ_q(s, t)))` for all large `s` and `t ∈ [0, 1]`, then the loops
`t ↦ v(φ_q(s, t))` of the limit along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_endChart_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (endChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
        (u k ∘ endChart q) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s, t)))) atTop (𝓝 (e (v (endChart q (s, t)))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (endChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨hKH, hJe'⟩ := exchangeInputData (H := H) hq hc₀ hc₁ hJe
  have h1 := endSign_eq_one hq
  rw [← positiveEndHamiltonian_of_endSign_eq_one H h1] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one h1] at hux hE hv ⊢
  exact tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart hω hH
    hHs hJq hJqt hJqp he he_inj hde hnd hKH hJe' hu hfl hux hE hv

end TauCeti.SmoothTwoForm.IsNondegenerate
