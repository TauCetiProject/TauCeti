/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Matching the levels along the recentred output end of the left capping family

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input end at `0` of the pair of pants gives a cylinder whose counts compare with
continuation maps. The comparison runs along the input-exchange family capped at `0`, the data
`K_{L,c} = TauCeti.Floer.cappedExchangePerturbation H L c`, `0 ≤ c ≤ 1`, on the capped domain
`S₁ = ℂ ∖ {1}`, whose output end is recentred at `c`. Let `uₖ` be solutions of this family in a
closed manifold `M`, for neck lengths `Lₖ ≥ 2` and parameters `0 ≤ cₖ ≤ 1`, with structures that
are the end structures `J_∞(t)` beyond a common height `T₀` of the output end, and with energy at
most `E₀`. Read the output end in the positive end chart `ζ ↦ φ_∞(-ζ)` of `∞` moved by `cₖ`: the
readings `wₖ(z) = uₖ(φ_∞(-z) + (cₖ, 0))` are Floer half-cylinders of the reversed Hamiltonian
`-H_∞(-t)` and the structures `J_∞(-t)` beyond the height `max T₀ 2 + 1`
(`contMDiffOn_and_floer_and_setIntegral_le_endChart_inf_cappedExchange`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). Along a subsequence, Gromov–Floer compactness gives a
limit of the `wₖ` far out on the end and, at heights `Rₖ → ∞`, a level `g`, the limit of the
translated readings `wₖ(z + (Rₖ, 0))`
(`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_cappedExchange`). For
the limit configuration to be a broken solution, these levels must be joined at orbits. This file
proves the matching conditions along the recentred output end, in the same namespace, assuming that
every one-periodic orbit of `-H_∞(-t)` is nondegenerate. The limit along the end is any map `v` of
the half-strip to which the readings converge, such as `z ↦ u(φ_∞(-z) + (c, 0))` for a limit `u` of
the solutions on `S₁` and the limit `c` of the parameters.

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
Gromov–Floer compactness off their finitely many bubbling points. These are the matching conditions
for Floer cylinders of `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, applied
to the readings `wₖ` beyond the height `max T₀ 2 + 1`. They are stated in the reversed frame of the
positive end chart; run backwards, the orbits of `-H_∞(-t)` are those of `H_∞`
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

/-! ### The reversed end data -/

omit [FiniteDimensional ℝ F] in
/-- The reversed data `-H_∞(-t) dt` and `J_∞(-t)` of the output end satisfy the hypotheses of the
matching conditions for Floer cylinders: the reversed Hamiltonian is `C²` and of period one, the
data read on the cylinder are `C²` in the charts of `M`, the structures are uniformly tame through
`e`, and the one-periodic orbits of the reversed Hamiltonian are isolated. -/
private theorem reversedEndData (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry fun t x ↦ -H inf (-t) x) ∧
      Periodic (fun t x ↦ -H inf (-t) x) 1 ∧
      (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq (-z.2))
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 2
        (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ fun x ↦ -H inf (-z.2) x)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq (-t) x v)) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1, x' 0 = y → x' = x := by
  have hH' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry fun t x ↦ -H inf (-t) x) :=
    (hHs.comp ((contDiff_neg.contMDiff (n := 3)).prodMap contMDiff_id)).neg
  have hJq' (α : M) : ContDiffOn ℝ 2 (almostComplexInChartAt I α fun t ↦ Jq (-t))
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH' hJq' α
  -- The structures `J_∞(-t)` are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos
    hJqp.comp_neg isCompact_univ
    (fun α _ ↦ (hJq' α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJqt (-t) x) he
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨hH'.of_le (by norm_num), hH.comp_neg.comp Neg.neg, fun α ↦ (hcyl α).1,
    fun α ↦ (hcyl α).2, ⟨c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩, fun x hx ↦
      hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
        (hH'.of_le (by norm_num)) hx (hnd x hx)⟩

/-! ### The first level of the output end -/

/-- **The first level along the recentred output end of the left capping family starts at the end
orbit of the limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_∞` be
`C³` and of period one, with every one-periodic orbit of the reversed Hamiltonian `-H_∞(-t)`
nondegenerate, and let `J_∞(t)` be structures on the tangent spaces of `M`, of period one, tamed
by `ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space.

Let `uₖ` be `C³` solutions on the capped domain `S₁ = ℂ ∖ {1}` of the Floer equation of the left
capping data `K_{Lₖ,cₖ}`, `Lₖ ≥ 2`, `0 ≤ cₖ ≤ 1`, for structures `Jₖ` which are `J_∞(t)` beyond the
height `T₀` of the output end read through `(s, t) ↦ φ_∞(-s, t) + (cₖ, 0)`, with energy over `S₁`
at most `E₀ ≥ 0`, and write `wₖ(z) = uₖ(φ_∞(-z) + (cₖ, 0))`. Let `Rₖ → ∞`, and suppose that no
energy is lost along the necks between the heights `ρ` and `Rₖ - ρ` of the end: for every `δ > 0`
there is `ρ` such that the energy of `wₖ` for the datum `-H_∞(-t) dt` over `(ρ, Rₖ - ρ) × [0, 1]`
is eventually less than `δ`. Let `e(wₖ(s, t)) → e(v(s, t))` for all large `s`, and
`e(wₖ(s + Rₖ, t)) → e(g(s, t))` for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. If the loops
of `v` converge uniformly to `e ∘ x` as `s → ∞`, then the loops of the level `g` converge uniformly
to `e ∘ x` as `s → -∞`. -/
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
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE₀ : ∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
        Complex.I) (u k) z) ≤ ENNReal.ofReal E₀)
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
  obtain ⟨hH₂, hHper, hJ, hX, ⟨κ, hκ, hJκ⟩, hiso⟩ :=
    reversedEndData hω hH hHs hJq hJqt hJqp he he_inj hnd
  -- Beyond the height `T₁ = max T₀ 2 + 1` the readings are Floer cylinders of the reversed end
  -- data, and the limit along the end is the level at the constant shift `T₁`.
  have hr (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_endChart_inf_cappedExchange hω hH
    (hHs.of_le (by norm_num)) (hL k) (hc₀ k) (hc₁ k) (hJe k) hJqt (n := 3) (by norm_num) (hu k)
    (fun z hz ↦ hfl k z hz) hE0 (hE₀ k)
  set T₁ := max T₀ 2 + 1
  have hT₁0 : 0 ≤ T₁ := by positivity
  refine tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde
    hκ hJκ hiso (H := fun t x ↦ -H inf (-t) x) (J := fun t ↦ Jq (-t))
    (u := fun k z ↦ u k (endChart inf (-z) + (c k, 0))) (σ := fun _ ↦ T₁) (σ' := R)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ (lt_add_one _).trans hs.1) subset_rfl))
    (fun k s _ t ↦ (hr k).2.1 s t) (fun k z hz ↦ (hr k).2.2.1 z hz.1.1.le)
    (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
    (g := fun z ↦ v (z.1 + T₁, z.2))
    ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg
    (hvx.comp_tendsto (tendsto_atTop_add_const_right atTop T₁ tendsto_id))
  -- No energy is lost on the neck past the height `T₁`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩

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
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE₀ : ∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
        Complex.I) (u k) z) ≤ ENNReal.ofReal E₀)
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
  obtain ⟨hH₂, hHper, hJ, hX, ⟨κ, hκ, hJκ⟩, hiso⟩ :=
    reversedEndData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hr (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_endChart_inf_cappedExchange hω hH
    (hHs.of_le (by norm_num)) (hL k) (hc₀ k) (hc₁ k) (hJe k) hJqt (n := 3) (by norm_num) (hu k)
    (fun z hz ↦ hfl k z hz) hE0 (hE₀ k)
  set T₁ := max T₀ 2 + 1
  have hT₁0 : 0 ≤ T₁ := by positivity
  -- The limit along the end is the lower level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T₁, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde
      hκ hJκ hiso (H := fun t x ↦ -H inf (-t) x) (J := fun t ↦ Jq (-t))
      (u := fun k z ↦ u k (endChart inf (-z) + (c k, 0))) (σ := fun _ ↦ T₁) (σ' := R)
      (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ (lt_add_one _).trans hs.1) subset_rfl))
      (fun k s _ t ↦ (hr k).2.1 s t) (fun k z hz ↦ (hr k).2.2.1 z hz.1.1.le)
      (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
      (g := fun z ↦ v (z.1 + T₁, z.2))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg hgx
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
      (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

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
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE₀ : ∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
        Complex.I) (u k) z) ≤ ENNReal.ofReal E₀)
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
  obtain ⟨hH₂, hHper, hJ, hX, ⟨κ, hκ, hJκ⟩, hiso⟩ :=
    reversedEndData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hr (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_endChart_inf_cappedExchange hω hH
    (hHs.of_le (by norm_num)) (hL k) (hc₀ k) (hc₁ k) (hJe k) hJqt (n := 3) (by norm_num) (hu k)
    (fun z hz ↦ hfl k z hz) hE0 (hE₀ k)
  set T₁ := max T₀ 2 + 1
  -- The shifts `max Rₖ T₁` lie beyond the height `T₁`, and are eventually the heights `Rₖ`.
  have hRT : ∀ᶠ k in atTop, max (R k) T₁ = R k := (hR.eventually_ge_atTop T₁).mono fun _ hk ↦
    max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
    he he_inj hde hκ hJκ hiso (H := fun t x ↦ -H inf (-t) x) (J := fun t ↦ Jq (-t))
    (u := fun k z ↦ u k (endChart inf (-z) + (c k, 0))) (σ' := fun k ↦ max (R k) T₁)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ (lt_add_one _).trans
      ((le_max_right _ _).trans_lt hs)) subset_rfl))
    (fun k s _ t ↦ (hr k).2.1 s t)
    (fun k z hz ↦ (hr k).2.2.1 z ((le_max_right _ _).trans (le_of_lt hz.1))) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hRT.mono fun k hk ↦ by simp only [hk]))
  -- No energy is lost beyond the shifts, which are eventually the heights `Rₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hRT).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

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
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE₀ : ∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
        Complex.I) (u k) z) ≤ ENNReal.ofReal E₀)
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
  obtain ⟨hH₂, hHper, hJ, hX, ⟨κ, hκ, hJκ⟩, hiso⟩ :=
    reversedEndData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hr (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_endChart_inf_cappedExchange hω hH
    (hHs.of_le (by norm_num)) (hL k) (hc₀ k) (hc₁ k) (hJe k) hJqt (n := 3) (by norm_num) (hu k)
    (fun z hz ↦ hfl k z hz) hE0 (hE₀ k)
  set T₁ := max T₀ 2 + 1
  -- The limit along the end is the level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T₁, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
      he he_inj hde hκ hJκ hiso (H := fun t x ↦ -H inf (-t) x) (J := fun t ↦ Jq (-t))
      (u := fun k z ↦ u k (endChart inf (-z) + (c k, 0))) (σ' := fun _ ↦ T₁)
      (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ (lt_add_one _).trans hs) subset_rfl))
      (fun k s _ t ↦ (hr k).2.1 s t) (fun k z hz ↦ (hr k).2.2.1 z (le_of_lt hz.1))
      (fun δ hδ ↦ ?_) hux (g' := fun z ↦ v (z.1 + T₁, z.2))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv)
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ - T₁, by simpa only [add_sub_cancel] using hρ⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

end TauCeti.SmoothTwoForm.IsNondegenerate
