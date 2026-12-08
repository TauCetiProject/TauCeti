/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping

/-!
# Matching the levels along the input end of the left capping family with its end orbits

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input end at `0` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts
compare with continuation maps. The comparison runs along the input-exchange family capped at `0`:
the data `K_{L,c} = TauCeti.Floer.cappedExchangePerturbation H L c`, `0 ≤ c ≤ 1`, with neck length
`L > 2`, on the capped domain `S₁ = ℂ ∖ {1}`, whose remaining input end is the end at `1`. Beyond
the height `L` of the input end at `1`, every member of the family is the cylindrical datum
`H_1(t) dt` (`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm`).

Let `uₖ` be solutions of the family with neck lengths `2 < Lₖ ≤ Λ` and parameters `0 ≤ cₖ ≤ 1`, for
structures that are end structures `J_1(t)` beyond a common height `T₀` of the input end at `1`,
read in the end chart `φ_1` (`TauCeti.Floer.endChart`), in which `s → ∞` along the end. Along a
subsequence, Gromov–Floer compactness gives a limit `v` of the `uₖ`, and at heights `Rₖ → ∞` of the
end a level `g`, the limit of the translated readings `uₖ(φ_1(s + Rₖ, t))`
(`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_one_cappedExchange`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves, in the same namespace,
the matching conditions that join these levels at orbits, assuming that every one-periodic orbit of
`H_1` is nondegenerate:

* **The first level starts at the end orbit of the limit.** If no energy is lost along the neck
  between the limit and the level, over `φ_1((ρ, Rₖ - ρ) × [0, 1])` for large `ρ`, the level `g`
  starts at the end orbit of `v` as `s → -∞`
  (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_one_cappedExchange`), and conversely
  the limit `v` ends at the start of `g`
  (`tendstoUniformlyOn_endChart_one_of_tendstoUniformlyOn_atBot_cappedExchange`).
* **The last level ends at the end orbit of the solutions.** If every `uₖ` converges along the end
  to the same orbit `x`, and no energy is lost beyond the level, then `g` ends at `x`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_one_cappedExchange`).
* **Without breaking the limit keeps the end orbit.** If every `uₖ` converges along the end to the
  same orbit `x`, and no energy is lost along the whole end, then `v` converges to `x` along the
  end (`tendstoUniformlyOn_endChart_one_of_forall_tendstoUniformlyOn_endChart_one_cappedExchange`).

The solutions are maps on `S₁`. Restricted to `S ⊆ S₁`, they are Floer solutions on the pair of
pants whose data are cylindrical beyond the height `max T₀ Λ` of the end at `1`, uniformly in the
neck lengths `Lₖ ≤ Λ` and the parameters `cₖ`; on this end of sign `+1` the positive end chart and
the end Hamiltonian are `φ_1` and `H_1` (`TauCeti.Floer.positiveEndChart_of_endSign_eq_one`,
`TauCeti.Floer.positiveEndHamiltonian_of_endSign_eq_one`). So these are the matching conditions at
an end of the pair of pants of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`. Convergence is uniform in
`t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a finite-dimensional normed
space, and the convergence of the solutions to `v` and to `g` is only assumed pointwise at heights
far enough out, as for the limits of Gromov–Floer compactness off their bubbling points.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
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
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- Solutions of the left capping family, restricted to the pair of pants `S ⊆ S₁`, satisfy the
hypotheses on the data of the matching conditions at the input end at `1` of the pair of pants:
beyond the height `max T₀ Λ` the datum is `H_1(t) dt` and the structures read in the positive end
chart `φ'_1 = φ_1` are the end structures `J_1(t)`. -/
private theorem cappedExchangeData {Λ T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 < L k)
    (hLΛ : ∀ k, L k ≤ Λ) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap) :
    (∀ k w x, max T₀ Λ ≤ one.endSign * (one.endCoord w).re →
      cappedExchangePerturbation H (L k) (c k) w x =
        H one (one.endCoord w).im x • one.endAngularForm w) ∧
      (∀ k s t x, max T₀ Λ ≤ s → J k (positiveEndChart one (s, t)) x = Jq t x) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) ∧
      ∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap :=
  ⟨fun k w x hw ↦ by
      rw [cappedExchangePerturbation_eq_smul_endAngularForm (hL k) (hc₀ k) (hc₁ k) (by decide)
        (((hLΛ k).trans (le_max_right T₀ Λ)).trans hw) x, update_of_ne (by decide)],
    fun k s t x hs ↦ by
      rw [positiveEndChart_of_endSign_eq_one endSign_one]
      exact hJe k s t x ((le_max_left T₀ Λ).trans hs),
    fun k ↦ (hu k).mono fun _ hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).2,
    fun k z hz ↦ hfl k z (mem_thricePuncturedSphereReal_iff.1 hz).2⟩

/-! ### The first level of the input end -/

/-- **The first level along the input end of the left capping family starts at the end orbit of
the limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_1` be `C³` and of
period one, with every one-periodic orbit of `H_1` nondegenerate, and let `J_1(t)` be structures on
the tangent spaces of `M`, of period one, tamed by `ω` and `C²` in the charts of `M`. Let
`e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional normed
space.

Let `uₖ` be `C³` solutions on the capped domain `S₁ = ℂ ∖ {1}` of the Floer equation of the left
capping data `K_{Lₖ,cₖ}`, `2 < Lₖ ≤ Λ`, `0 ≤ cₖ ≤ 1`, for structures `Jₖ` which are `J_1(t)` beyond
the height `T₀` of the input end at `1` in the end chart `φ_1`. Let `Rₖ → ∞`, and suppose that no
energy is lost along the necks between the heights `ρ` and `Rₖ - ρ` of the end: for every `δ > 0`
there is `ρ` such that the energy of `uₖ ∘ φ_1` for the datum `H_1(t) dt` over
`(ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `e(uₖ(φ_1(s, t))) → e(v(φ_1(s, t)))` for
all large `s`, and `e(uₖ(φ_1(s + Rₖ, t))) → e(g(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. If the loops of `v` along the end converge uniformly to `e ∘ x` as `s → ∞`, then the
loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (x 0))
    {Λ T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 < L k) (hLΛ : ∀ k, L k ≤ Λ) (hc₀ : ∀ k, 0 ≤ c k)
    (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
        (u k ∘ endChart one) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart one (s, t)))) atTop
        (𝓝 (e (v (endChart one (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart one (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M} (hvx : TendstoUniformlyOn (fun s t ↦ e (v (endChart one (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hKH, hJe', hu', hfl'⟩ := cappedExchangeData hL hLΛ hc₀ hc₁ hJe hu hfl
  -- On the end at `1`, the positive end chart and Hamiltonian are `φ_1` and `H_1`.
  rw [← positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one endSign_one] at hE hv hg hvx
  exact tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt hJqp
    he he_inj hde hnd hKH hJe' hu' hfl' hR hE hv hg hvx

/-- **The limit along the input end of the left capping family ends at the start of the first
level.** Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_one_cappedExchange`, if the loops of the
level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops `t ↦ v(φ_1(s, t))` of the limit
along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_endChart_one_of_tendstoUniformlyOn_atBot_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (x 0))
    {Λ T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 < L k) (hLΛ : ∀ k, L k ≤ Λ) (hc₀ : ∀ k, 0 ≤ c k)
    (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
        (u k ∘ endChart one) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart one (s, t)))) atTop
        (𝓝 (e (v (endChart one (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart one (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (endChart one (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨hKH, hJe', hu', hfl'⟩ := cappedExchangeData hL hLΛ hc₀ hc₁ hJe hu hfl
  rw [← positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one endSign_one] at hE hv hg ⊢
  exact tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot hω hH hHs hJq hJqt hJqp
    he he_inj hde hnd hKH hJe' hu' hfl' hR hE hv hg hgx

/-! ### The end orbit of the solutions -/

/-- **The last level along the input end of the left capping family ends at the end orbit of the
solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_one_cappedExchange`, let `uₖ` be `C³`
solutions on `S₁ = ℂ ∖ {1}` of the left capping data `K_{Lₖ,cₖ}`, `2 < Lₖ ≤ Λ`, `0 ≤ cₖ ≤ 1`, with
structures `J_1(t)` beyond the height `T₀` of the input end at `1`, whose loops `t ↦ uₖ(φ_1(s, t))`
along the end all converge uniformly to `e ∘ x` as `s → ∞`. Let `Rₖ → ∞`, and suppose that no
energy is lost beyond the heights `Rₖ`: for every `δ > 0` there is `ρ` such that the energy of
`uₖ ∘ φ_1` over `(Rₖ + ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(φ_1(s + Rₖ, t))) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of the
level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (x 0))
    {Λ T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 < L k) (hLΛ : ∀ k, L k ≤ Λ) (hc₀ : ∀ k, 0 ≤ c k)
    (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (endChart one (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
        (u k ∘ endChart one) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart one (s + R k, t)))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hKH, hJe', hu', hfl'⟩ := cappedExchangeData hL hLΛ hc₀ hc₁ hJe hu hfl
  rw [← positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one endSign_one] at hux hE hg
  exact tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt
    hJqp he he_inj hde hnd hKH hJe' hu' hfl' hux hR hE hg

/-- **Without breaking along the input end, the limit of the left capping family keeps the end
orbit.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_one_cappedExchange`, let `uₖ` be `C³`
solutions on `S₁ = ℂ ∖ {1}` of the left capping data `K_{Lₖ,cₖ}`, `2 < Lₖ ≤ Λ`, `0 ≤ cₖ ≤ 1`, with
structures `J_1(t)` beyond the height `T₀` of the input end at `1`, whose loops `t ↦ uₖ(φ_1(s, t))`
along the end all converge uniformly to `e ∘ x` as `s → ∞`. Suppose that no energy is lost along
the end: for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ_1` over `(ρ, ∞) × [0, 1]` is
eventually less than `δ`. If `e(uₖ(φ_1(s, t))) → e(v(φ_1(s, t)))` for all large `s` and
`t ∈ [0, 1]`, then the loops `t ↦ v(φ_1(s, t))` of the limit along the end converge uniformly to
`e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_endChart_one_of_forall_tendstoUniformlyOn_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (x 0))
    {Λ T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 < L k) (hLΛ : ∀ k, L k ≤ Λ) (hc₀ : ∀ k, 0 ≤ c k)
    (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (endChart one (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
        (u k ∘ endChart one) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart one (s, t)))) atTop
        (𝓝 (e (v (endChart one (s, t)))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (endChart one (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨hKH, hJe', hu', hfl'⟩ := cappedExchangeData hL hLΛ hc₀ hc₁ hJe hu hfl
  rw [← positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one endSign_one] at hux hE hv ⊢
  exact tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart hω hH
    hHs hJq hJqt hJqp he he_inj hde hnd hKH hJe' hu' hfl' hux hE hv

end TauCeti.SmoothTwoForm.IsNondegenerate
