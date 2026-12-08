/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Matching the levels along a Floer half-cylinder with its end orbits

Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H'` be a Hamiltonian of period
one in time, every one-periodic orbit of which is nondegenerate, and let `J'(t)` be almost complex
structures of period one in `t`, tamed by `ω`. Let `uₖ` be `C³` maps on the half-cylinder `s > T`,
of period one in `t`, which solve there the Floer equation of the cylindrical data `H'(t) dt` and
`J'(t)`. These are the ends of the Floer domains of Hamiltonian Floer theory, read in coordinates
in which their data are cylindrical beyond a height `T`: the ends of pairs of pants, and the moving
ends of the family of four-punctured spheres of the associativity of the pair-of-pants product.
Along a subsequence, Gromov–Floer compactness gives a limit `v` of the `uₖ`, and at heights
`Rₖ → ∞` a level `g`, the limit of the translates `uₖ(s + Rₖ, t)`. This file proves, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, the matching conditions that join these levels
at orbits.

* **The first level starts at the end orbit of the limit.** If no energy is lost along the necks
  between the heights `ρ` and `Rₖ - ρ` and the loops of `v` converge to an orbit `x` as `s → ∞`,
  then the loops of `g` converge to `x` as `s → -∞`
  (`tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop`); conversely, if the loops
  of `g` converge to `x` as `s → -∞`, then so do the loops of `v` as `s → ∞`
  (`tendstoUniformlyOn_atTop_of_floer_Ioi_of_tendstoUniformlyOn_atBot`).
* **The last level ends at the end orbit of the maps.** If every `uₖ` converges to the same orbit
  `x` as `s → ∞`, and no energy is lost beyond the heights `Rₖ`, then the loops of `g` converge to
  `x` as `s → ∞`
  (`tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop_of_eventually_le`).
* **Without breaking the limit keeps the end orbit.** If every `uₖ` converges to the same orbit
  `x`, and no energy is lost along the whole half-cylinder, then the loops of `v` converge to `x`
  (`tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop`).

Convergence is uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the maps to
`v` and to `g` is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. These are the matching conditions
for Floer cylinders of `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, with
the constant shift `max T 0`, under hypotheses on the data rather than on their charts.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [FiniteDimensional ℝ F] in
/-- The cylindrical data `H'(t) dt` and `J'(t)` satisfy the hypotheses of the matching conditions
for Floer cylinders: `H'` is `C²`, the data read on the cylinder are `C²` in the charts of `M`, the
structures are uniformly tame through `e`, and the one-periodic orbits of `H'` are isolated. -/
private theorem cylinderData (hω : ω.IsNondegenerate) {H' : ℝ → M → ℝ}
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H') ∧
      (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H' z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v)) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
          x' 0 = y → x' = x := by
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hHs hJq α
  -- The structures `J'(t)` are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJqp
    isCompact_univ (fun α _ ↦ (hJq α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJqt t x) he
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨hHs.of_le (by norm_num), fun α ↦ (hcyl α).1, fun α ↦ (hcyl α).2,
    ⟨c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩, fun x hx ↦
      hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
        (hHs.of_le (by norm_num)) hx (hnd x hx)⟩

/-- **The first level along a half-cylinder starts at the end orbit of the limit.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `H'` be `C³` and of period one, with every
one-periodic orbit nondegenerate, and let `J'(t)` be structures on the tangent spaces of `M`, of
period one, tamed by `ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective `C¹` map
with injective differential into a finite-dimensional normed space.

Let `uₖ` be `C³` maps on the half-cylinder `s > T`, of period one in `t`, which solve there the
Floer equation of `H'(t) dt` and `J'(t)`, such as the readings of an end of Floer solutions whose
data are cylindrical beyond the height `T`. Let `Rₖ → ∞`, and suppose that no energy is lost along
the necks between the heights `ρ` and `Rₖ - ρ`: for every `δ > 0` there is `ρ` such that the
energy of `uₖ` over `(ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let
`e(uₖ(s, t)) → e(v(s, t))` for all large `s`, and `e(uₖ(s + Rₖ, t)) → e(g(s, t))` for all `s`
close enough to `-∞`, for `t ∈ [0, 1]`. If the loops of `v` converge uniformly to `e ∘ x` as
`s → ∞`, then the loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop
    (hω : ω.IsNondegenerate) {H' : ℝ → M → ℝ} (hH : Periodic H' 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0))
    {T : ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi T ×ˢ univ))
    (hper : ∀ k s, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z : ℝ × ℝ, T < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ := cylinderData hω hHs hJq hJqt hJqp he he_inj hnd
  -- Beyond the height `T₁ = max T 0` the maps are Floer cylinders, and the limit `v` is the level
  -- at the constant shift `T₁`.
  set T₁ := max T 0
  refine tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hH hJ hX he he_inj hde hc
    hJc hiso (σ := fun _ ↦ T₁) (σ' := R)
    (fun k ↦ (hu k).mono (prod_mono (fun s hs ↦ (le_max_left T 0).trans_lt hs.1) subset_rfl))
    (fun k s _ ↦ hper k s) (fun k z hz ↦ hfl k z ((le_max_left T 0).trans_lt hz.1.1))
    (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
    (g := fun z ↦ v (z.1 + T₁, z.2))
    ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg
    (hvx.comp_tendsto (tendsto_atTop_add_const_right atTop T₁ tendsto_id))
  -- No energy is lost on the neck past the height `T₁`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith [le_max_right T 0]) le_rfl) subset_rfl)).trans_lt hk⟩

/-- **The limit along a half-cylinder ends at the start of the first level.** Under the hypotheses
of `tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop`, if the loops of the level
`g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops of the limit `v` converge uniformly to
`e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_floer_Ioi_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) {H' : ℝ → M → ℝ} (hH : Periodic H' 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0))
    {T : ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi T ×ˢ univ))
    (hper : ∀ k s, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z : ℝ × ℝ, T < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ := cylinderData hω hHs hJq hJqt hJqp he he_inj hnd
  set T₁ := max T 0
  -- The limit `v` is the lower level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T₁, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hH hJ hX he he_inj hde
      hc hJc hiso (σ := fun _ ↦ T₁) (σ' := R)
      (fun k ↦ (hu k).mono (prod_mono (fun s hs ↦ (le_max_left T 0).trans_lt hs.1) subset_rfl))
      (fun k s _ ↦ hper k s) (fun k z hz ↦ hfl k z ((le_max_left T 0).trans_lt hz.1.1))
      (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
      (g := fun z ↦ v (z.1 + T₁, z.2))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg hgx
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
      (Ioo_subset_Ioo (by linarith [le_max_right T 0]) le_rfl) subset_rfl)).trans_lt hk⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

/-- **The last level along a half-cylinder ends at the end orbit of the maps.** Under the hypotheses
on the data of `tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop`, let `uₖ` be
`C³` maps on the half-cylinder `s > T`, of period one in `t`, which solve there the Floer equation
of `H'(t) dt` and `J'(t)`, and whose loops `t ↦ uₖ(s, t)` all converge uniformly to `e ∘ x` as
`s → ∞`. Let `Rₖ ≥ T` eventually, and suppose that no energy is lost beyond the heights `Rₖ`: for
every `δ > 0` there is `ρ` such that the energy of `uₖ` over `(Rₖ + ρ, ∞) × [0, 1]` is eventually
less than `δ`. If `e(uₖ(s + Rₖ, t)) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`, then the
loops of the level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop_of_eventually_le
    (hω : ω.IsNondegenerate) {H' : ℝ → M → ℝ} (hH : Periodic H' 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0))
    {T : ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi T ×ˢ univ))
    (hper : ∀ k s, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z : ℝ × ℝ, T < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z).toLinearMap)
    {x : ℝ → M}
    (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : ∀ᶠ k in atTop, T ≤ R k)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ := cylinderData hω hHs hJq hJqt hJqp he he_inj hnd
  -- The shifts `max Rₖ T` lie beyond the height `T`, and are eventually the heights `Rₖ`.
  have hRT : ∀ᶠ k in atTop, max (R k) T = R k := hR.mono fun _ hk ↦ max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hH hJ hX
    he he_inj hde hc hJc hiso (σ' := fun k ↦ max (R k) T)
    (fun k ↦ (hu k).mono (prod_mono (fun s hs ↦ (le_max_right _ _).trans_lt hs) subset_rfl))
    (fun k s _ ↦ hper k s)
    (fun k z hz ↦ hfl k z ((le_max_right _ _).trans_lt hz.1)) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hRT.mono fun k hk ↦ by simp only [hk]))
  -- No energy is lost beyond the shifts, which are eventually the heights `Rₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hRT).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

/-- **Without breaking along a half-cylinder, the limit keeps the end orbit.** Under the
hypotheses on the data of `tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop`, let
`uₖ` be `C³` maps on the half-cylinder `s > T`, of period one in `t`, which solve there the Floer
equation of `H'(t) dt` and `J'(t)`, and whose loops `t ↦ uₖ(s, t)` all converge uniformly to
`e ∘ x` as `s → ∞`. Suppose that no energy is lost along the half-cylinder: for every `δ > 0`
there is `ρ` such that the energy of `uₖ` over `(ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(s, t)) → e(v(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of `v` converge
uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop
    (hω : ω.IsNondegenerate) {H' : ℝ → M → ℝ} (hH : Periodic H' 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0))
    {T : ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi T ×ˢ univ))
    (hper : ∀ k s, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z : ℝ × ℝ, T < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z).toLinearMap)
    {x : ℝ → M}
    (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- No energy is lost beyond the constant heights `T`.
  have hET (δ : ℝ) (hδ : 0 < δ) : ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (T + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ := by
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ - T, by simpa only [add_sub_cancel] using hρ⟩
  -- The limit `v` is the level at the constant heights `T`, shifted back.
  have hlev :=
    tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop_of_eventually_le
      hω hH hHs hJq hJqt hJqp he he_inj hde hnd hu hper hfl hux (R := fun _ ↦ T)
      (.of_forall fun _ ↦ le_rfl) hET (g := fun z ↦ v (z.1 + T, z.2))
      ((tendsto_atTop_add_const_right atTop T tendsto_id).eventually hv)
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T) tendsto_id)

end TauCeti.SmoothTwoForm.IsNondegenerate
