/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Breaking
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# Matching the levels along the recentred output end of the left capping family

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input end at `0` of the pair of pants gives a cylinder whose counts compare with
continuation maps. The comparison runs along the input-exchange family capped at `0`, the data
`K_{L,c} = TauCeti.Floer.cappedExchangePerturbation H L c`, `0 ≤ c ≤ 1`, on the capped domain
`S₁ = ℂ ∖ {1}`, whose output end is recentred at `c`. Let `uₖ` be solutions of this family in a
closed manifold `M`, for neck lengths `Lₖ ≥ 2` and parameters `0 ≤ cₖ ≤ 1`, with structures that
are the end structures `J_∞(t)` beyond a common height `T₀` of the output end. Read the output end
in the positive end chart `ζ ↦ φ_∞(-ζ)` of `∞` moved by `cₖ`, through the readings
`wₖ(z) = uₖ(φ_∞(-z) + (cₖ, 0))`. For energies bounded by a common `E₀`, along a subsequence,
Gromov–Floer compactness gives a limit of the `wₖ` far out on the end and, at heights `Rₖ → ∞`, a
level `g`, the limit of the translated readings `wₖ(z + (Rₖ, 0))`
(`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_cappedExchange`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). For the limit configuration to be a broken
solution, these levels must be joined at orbits. This file proves the matching conditions along the
recentred output end, in the same namespace, assuming that every one-periodic orbit of `-H_∞(-t)`
is nondegenerate. The limit along the end is any map `v` of the half-strip to which the readings
converge, such as `z ↦ u(φ_∞(-z) + (c, 0))` for a limit `u` of the solutions on `S₁` and the limit
`c` of the parameters.

* **The first level starts at the end orbit of the limit.** If no energy is lost along the neck
  between the limit and the level, that is, over `(ρ, Rₖ - ρ) × [0, 1]` for large `ρ`, and the loops
  of `v` converge to an orbit `x` as `s → ∞`, then the loops of `g` converge to `x` as `s → -∞`
  (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange`); conversely, if
  the loops of `g` converge to `x` as `s → -∞`, then so do the loops of `v` as `s → ∞`
  (`tendstoUniformlyOn_endChart_inf_cappedExchange_of_tendstoUniformlyOn_atBot`).
* **The last level ends at the end orbit of the solutions.** If every `wₖ` converges to the same
  orbit `x` as `s → ∞`, and no energy is lost beyond the level, over `(Rₖ + ρ, ∞) × [0, 1]` for
  large `ρ`, then the loops of `g` converge to `x` as `s → ∞`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_inf_cappedExchange`).
* **Without breaking the limit keeps the end orbit.** If every `wₖ` converges to the same orbit `x`
  as `s → ∞`, and no energy is lost along the whole end, over `(ρ, ∞) × [0, 1]` for large `ρ`, then
  the loops of `v` converge to `x` as `s → ∞`
  (`tendstoUniformlyOn_endChart_inf_cappedExchange_of_forall_tendstoUniformlyOn`).

Convergence is uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the readings
to `v` and to `g` is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. No bound on the energy of the
solutions is assumed. These are the matching conditions along an end read through affine maps
(`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart` and its
companions in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`), applied
to the translations `w ↦ cₖ + 1 w` of the positive end chart of `∞`: beyond the height `max T₀ 2`
these carry the end data `H_∞(t) dt` and `J_∞(-t)`, the time reversed by the positive end chart.
They are stated in the reversed frame of the positive end chart; run backwards, the orbits of
`-H_∞(-t)` are those of `H_∞`
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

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
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The recentred output end as an end read through an affine map -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M] in
/-- For the member `K_{L,c}`, `L ≥ 2`, `0 ≤ c ≤ 1`, of the left capping family, read through the
translation `w ↦ c + 1 w` in the positive end chart of the output end: beyond the height `max T₀ 2`
the datum is `H_∞(t) dt`, structures equal to `J_∞(t)` beyond `T₀` in the chart
`(s, t) ↦ φ_∞(-s, t) + (c, 0)` are the end structures `J_∞(-t)`, and the end lies in `S₁ = ℂ ∖ {1}`.
These are the hypotheses on the data of the matching conditions along ends read through affine
maps. -/
private theorem cappedExchange_add_one_mul_positiveEndChart_inf {T₀ L c : ℝ} (hL : 2 ≤ L)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c, 0)) x = Jq t x) :
    (∀ w x, max T₀ 2 ≤ inf.endSign * (inf.endCoord w).re →
      (cappedExchangePerturbation H L c (c + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H inf (inf.endCoord w).im x • inf.endAngularForm w) ∧
      (∀ s t x, max T₀ 2 ≤ s →
        J (TauCeti.Complex.realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart inf (s, t))) x =
          Jq (-t) x) ∧
      ∀ ζ : ℝ × ℝ, max T₀ 2 < ζ.1 →
        TauCeti.Complex.realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart inf ζ) ∈
          {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} := by
  refine ⟨fun w x hw ↦ cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hL hc₀
    hc₁ w x ((le_max_right T₀ 2).trans hw), fun s t x hs ↦ ?_, fun ζ hζ ↦ ?_⟩
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf, Prod.neg_mk] using
      hJe s (-t) x ((le_max_left T₀ 2).trans hs)
  · rw [TauCeti.Complex.realChart_ofReal_add_one_mul]
    exact equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁
      (two_pos.trans_le ((le_max_right T₀ 2).trans hζ.le))

/-! ### The first level of the output end -/

/-- **The first level along the recentred output end of the left capping family starts at the end
orbit of the limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_∞` be
`C³` and of period one, with every one-periodic orbit of the reversed Hamiltonian `-H_∞(-t)`
nondegenerate, and let `J_∞(t)` be structures on the tangent spaces of `M`, of period one, tamed
by `ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space.

Let `uₖ` be `C³` solutions on the capped domain `S₁ = ℂ ∖ {1}` of the Floer equation of the left
capping data `K_{Lₖ,cₖ}`, `Lₖ ≥ 2`, `0 ≤ cₖ ≤ 1`, for structures `Jₖ` which are `J_∞(t)` beyond the
height `T₀` of the output end read through `(s, t) ↦ φ_∞(-s, t) + (cₖ, 0)`, and write
`wₖ(z) = uₖ(φ_∞(-z) + (cₖ, 0))`. No bound on the energy of the `uₖ` is assumed. Let `Rₖ → ∞`,
and suppose that no energy is lost along the necks between the heights `ρ` and `Rₖ - ρ` of the
end: for every `δ > 0` there is `ρ` such that the energy of `wₖ` for the datum `-H_∞(-t) dt` over
`(ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `e(wₖ(s, t)) → e(v(s, t))` for all large
`s`, and `e(wₖ(s + Rₖ, t)) → e(g(s, t))` for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. If
the loops of `v` converge uniformly to `e ∘ x` as `s → ∞`, then the loops of the level `g`
converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 ≤ L k) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s + R k, t)) + (c k, 0)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  have hk (k : ℕ) := cappedExchange_add_one_mul_positiveEndChart_inf (H := H) (hL k) (hc₀ k)
    (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun k ↦ (hk k).2.2) hu hfl hR
    ?_ ?_ ?_ hvx
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf,
      positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hv
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hg

/-- **The limit along the recentred output end of the left capping family ends at the start of
the first level.** Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange`, if the loops of the
level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops of the limit `v` along the end
converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_endChart_inf_cappedExchange_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 ≤ L k) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s + R k, t)) + (c k, 0)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  have hk (k : ℕ) := cappedExchange_add_one_mul_positiveEndChart_inf (H := H) (hL k) (hc₀ k)
    (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_tendstoUniformlyOn_atBot
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun k ↦ (hk k).2.2) hu hfl hR
    ?_ ?_ ?_ hgx
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf,
      positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hv
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hg

/-! ### The end orbit of the solutions -/

/-- **The last level along the recentred output end of the left capping family ends at the end
orbit of the solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange`, let `uₖ` be `C³`
solutions of the left capping family, with readings `wₖ(z) = uₖ(φ_∞(-z) + (cₖ, 0))` of the output
end whose loops all converge uniformly to `e ∘ x` as `s → ∞`. Let `Rₖ → ∞`, and suppose that no
energy is lost beyond the heights `Rₖ`: for every `δ > 0` there is `ρ` such that the energy of
`wₖ` over `(Rₖ + ρ, ∞) × [0, 1]` is eventually less than `δ`. If `e(wₖ(s + Rₖ, t)) → e(g(s, t))`
for all large `s` and `t ∈ [0, 1]`, then the loops of the level `g` converge uniformly to `e ∘ x`
as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_inf_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 ≤ L k) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s + R k, t)) + (c k, 0)))) atTop
        (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  have hk (k : ℕ) := cappedExchange_add_one_mul_positiveEndChart_inf (H := H) (hL k) (hc₀ k)
    (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun k ↦ (hk k).2.2) hu hfl
    ?_ hR ?_ ?_
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hux
  · simpa only [comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf,
      positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hg

/-- **Without breaking along the recentred output end of the left capping family, the limit keeps
the end orbit.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange`, let `uₖ` be `C³`
solutions of the left capping family, with readings `wₖ(z) = uₖ(φ_∞(-z) + (cₖ, 0))` of the output
end whose loops all converge uniformly to `e ∘ x` as `s → ∞`. Suppose that no energy is lost along
the end: for every `δ > 0` there is `ρ` such that the energy of `wₖ` over `(ρ, ∞) × [0, 1]` is
eventually less than `δ`. If `e(wₖ(s, t)) → e(v(s, t))` for all large `s` and `t ∈ [0, 1]`, then
the loops of the limit `v` along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_endChart_inf_cappedExchange_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 ≤ L k) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) atTop
        (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  have hk (k : ℕ) := cappedExchange_add_one_mul_positiveEndChart_inf (H := H) (hL k) (hc₀ k)
    (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_forall_tendstoUniformlyOn
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun k ↦ (hk k).2.2) hu hfl
    ?_ ?_ ?_
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hux
  · simpa only [comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf,
      positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hv

end TauCeti.SmoothTwoForm.IsNondegenerate
