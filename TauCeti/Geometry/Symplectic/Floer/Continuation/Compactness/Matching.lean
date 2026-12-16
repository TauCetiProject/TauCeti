/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Continuation.Manifold
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Matching the levels along the ends of continuation cylinders with their end orbits

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `uₖ` be continuation
cylinders from `H₀` to `H₁`: maps `ℝ × ℝ → M` of period one in `t` solving the Floer equation
`∂ₛu + J_z(u) (∂ₜu - X_{H_z}(u)) = 0` for the continuation homotopy
`H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` (`TauCeti.Floer.continuationHomotopy`), with almost
complex structures `J_z` equal to `J(0, t)` for `s ≤ 0` and to `J(1, t)` for `s ≥ 1`. Along a
subsequence, Gromov–Floer compactness gives a limit `v` of the `uₖ` on the whole cylinder
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`), and, read at
heights `Rₖ → ∞` or `Rₖ → -∞`, levels `g`, the limits of the translates `uₖ(s + Rₖ, t)`: Floer
cylinders of `H₁` and `J(1, t)` along the positive end, and of `H₀` and `J(0, t)` along the
negative end (`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Breaking`). For the
limit configuration to be a broken continuation cylinder, these pieces must be joined at orbits.
This file proves the matching conditions, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
assuming that every one-periodic orbit of the end Hamiltonian is nondegenerate.

* **Consecutive levels meet.** Along the positive end, for two levels read at heights `σₖ`,
  eventually at least `1`, and `σ'ₖ` with `σ'ₖ - σₖ → ∞`, and no energy lost between them, the
  lower level ends at a loop `x` exactly when the upper level starts at `x`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le`). The
  same holds along the negative end, for heights `σ'ₖ` eventually at most `0`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos`).
* **The limit meets the levels next to it.** If no energy is lost between the heights `ρ` and
  `Rₖ - ρ`, with `Rₖ → ∞`, the limit `v` ends at a loop `x` exactly when the level at the heights
  `Rₖ` starts at `x`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atTop`).
  If no energy is lost between the heights `Rₖ + ρ` and `-ρ`, with `Rₖ → -∞`, the level at the
  heights `Rₖ` ends at a loop `x` exactly when `v` starts at `x`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atBot`).
* **The extreme levels reach the end orbits of the solutions.** If every `uₖ` converges as
  `s → ∞` to the same orbit `x₁`, and no energy is lost beyond the heights `σ'ₖ`, eventually at
  least `1`, then the level at these heights ends at `x₁`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_atTop_continuationHomotopy`). Likewise
  at the negative end, for the common orbit `x₀` at `s → -∞` and heights eventually at most `0`
  (`tendstoUniformlyOn_atBot_of_forall_tendstoUniformlyOn_atBot_continuationHomotopy`). With the
  constant heights `0` this says that without breaking along the negative end the limit `v`
  keeps the end orbit `x₀`; at the positive end, the constant heights `1` give the same for the
  limit `v` read from the height `1`.

Convergence is uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to `v` and to the levels is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. These are the matching conditions
for Floer cylinders of `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, applied
to the parts `s ≥ 1` and `s ≤ 0` of the continuation cylinders, where they solve the Floer
equations of `H₁` and of `H₀`. Only the end Hamiltonian and the end structures enter: nothing is
assumed of `J` between the ends, and the results at one end assume nothing of the other.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and on compactness up to
  breaking.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {H₀ H₁ : ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The end data -/

omit [FiniteDimensional ℝ F] in
/-- The cylindrical data `H(t) dt` and `J_e(t)` of an end of a continuation cylinder satisfy the
hypotheses of the matching conditions for Floer cylinders: the Hamiltonian is `C²`, its vector
field read in the charts of `M` is `C²`, the structures are uniformly tame through `e`, and the
one-periodic orbits of the Hamiltonian are isolated. -/
private theorem endData (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ}
    {Je : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJs : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Je z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Je t x)) (hJper : Periodic Je 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H) ∧
      (∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Je t x v)) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          x' 0 = y → x' = x := by
  -- The structures `J_e(t)` are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJper
    isCompact_univ (fun α _ ↦ (contDiffOn_almostComplexInChartAt_comp
      (J := fun z : ℝ × ℝ ↦ Je z.2) (f := fun t ↦ ((0 : ℝ), t)) (hJs α)
      (contDiff_const.prodMk contDiff_id) (S := univ ×ˢ (extChartAt I α).target)
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJt t x) he
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨hH.of_le (by norm_num), fun α ↦ hω.contDiffOn_hamiltonianVectorFieldInChartAt_snd
      (n := 2) hH α, ⟨c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩, fun x hx ↦
    hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq (hH.of_le (by norm_num))
      hx (hnd x hx)⟩

/-! ### The positive end -/

/-- **Consecutive levels along the positive end of continuation cylinders meet.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `H₁` be `C³` and of period one, with every
one-periodic orbit nondegenerate, and let the structures `J(s, t)` be equal to `J(1, t)` for
`s ≥ 1`, with `J(1, t)` of period one, tamed by `ω` and `C²` in the charts of `M`. Let `e : M → F`
be an injective `C¹` map with injective differential into a finite-dimensional normed space.

Let `uₖ` be `C³` continuation cylinders from `H₀` to `H₁`, of period one in `t`, and read them at
heights `σₖ`, eventually at least `1`, and `σ'ₖ` with `σ'ₖ - σₖ → ∞`, with no energy lost between
them: for every `δ > 0` there is `ρ` such that the energy of `uₖ` for `H₁(t) dt` over
`(σₖ + ρ, σ'ₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `e(uₖ(s + σₖ, t)) → e(g(s, t))` for
all large `s`, and `e(uₖ(s + σ'ₖ, t)) → e(g'(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. Then the loops of the lower level `g` converge uniformly to `e ∘ x` as `s → ∞` exactly
when the loops of the upper level `g'` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le
    (hω : ω.IsNondegenerate) (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁))
    (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁t : ∀ t x, (hω.symplecticFormAt x).Tames (J (1, t) x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {σ σ' : ℕ → ℝ} (hσ₁ : ∀ᶠ k in atTop, 1 ≤ σ k) (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + ρ) (σ' k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH₁ hJ₁s hJ₁t hJ₁per he he_inj hnd
  -- The heights `max σₖ 1` lie in the part `s ≥ 1`, and are eventually the heights `σₖ`.
  have hσσ : ∀ᶠ k in atTop, max (σ k) 1 = σ k := hσ₁.mono fun _ hk ↦ max_eq_left hk
  -- Between the heights `max σₖ 1` and `σ'ₖ` the cylinders are Floer cylinders of `H₁`.
  have hfl₁ (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ioo (max (σ k) 1) (σ' k) ×ˢ (univ : Set ℝ)) :=
    ω.isComplexLinearMap_continuationHomotopy_of_one_le hJ₁
      ((le_max_right _ _).trans hz.1.1.le) (hfl k z)
  have hσ₂ : Tendsto (fun k ↦ σ' k - max (σ k) 1) atTop atTop :=
    hσ.congr' (hσσ.mono fun k hk ↦ by simp only [hk])
  have hE₂ (δ : ℝ) (hδ : 0 < δ) : ∃ ρ, ∀ᶠ k in atTop,
      ∫⁻ z in Ioo (max (σ k) 1 + ρ) (σ' k - ρ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u k) z) <
          ENNReal.ofReal δ :=
    (hE δ hδ).imp fun _ hρ ↦ (hρ.and hσσ).mono fun k hk ↦ by simpa only [hk.2] using hk.1
  have hg₂ : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + max (σ k) 1, t))) atTop (𝓝 (e (g (s, t)))) :=
    hg.mono fun s hs t ht ↦ (hs t ht).congr' (hσσ.mono fun k hk ↦ by simp only [hk])
  exact ⟨tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hH₁per
      (J := fun t ↦ J (1, t)) hJ₁s hX he he_inj hde hc hJc hiso (fun k ↦ (hu k).contMDiffOn)
      (fun k s _ t ↦ hper k s t) hfl₁ hσ₂ hE₂ hg₂ hg',
    tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hH₁per
      (J := fun t ↦ J (1, t)) hJ₁s hX he he_inj hde hc hJc hiso (fun k ↦ (hu k).contMDiffOn)
      (fun k s _ t ↦ hper k s t) hfl₁ hσ₂ hE₂ hg₂ hg'⟩

/-- **The limit of continuation cylinders ends where the first level along the positive end
starts.** Under the hypotheses on the data of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le`, let `uₖ`
be `C³` continuation cylinders from `H₀` to `H₁`, of period one in `t`, let `Rₖ → ∞`, and suppose
that no energy is lost between the heights `ρ` and `Rₖ - ρ`: for every `δ > 0` there is `ρ` such
that the energy of `uₖ` for `H₁(t) dt` over `(ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let
`e(uₖ(s, t)) → e(v(s, t))` for all large `s`, and `e(uₖ(s + Rₖ, t)) → e(g(s, t))` for all `s` close
enough to `-∞`, for `t ∈ [0, 1]`. Then the loops of the limit `v` converge uniformly to `e ∘ x` as
`s → ∞` exactly when the loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atTop
    (hω : ω.IsNondegenerate) (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁))
    (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁t : ∀ t x, (hω.symplecticFormAt x).Tames (J (1, t) x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- The limit read from the height `1` is the level at the constant heights `1`.
  refine Iff.trans ⟨fun h ↦ h.comp_tendsto (tendsto_atTop_add_const_right atTop 1 tendsto_id),
    fun h ↦ ?_⟩
    (tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le
      hω hH₁ hH₁per hJ₁s hJ₁t hJ₁per hJ₁ he he_inj hde hnd hu hper hfl (σ := fun _ ↦ 1) (σ' := R)
      (Eventually.of_forall fun _ ↦ le_rfl)
      (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hR)
      (fun δ hδ ↦ ?_)
      (g := fun z ↦ v (z.1 + 1, z.2))
      ((tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually hv) hg)
  · simpa only [comp_def, id_eq, neg_add_cancel_right] using
      h.comp_tendsto (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  -- No energy is lost past the height `1`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩

/-- **The last level along the positive end of continuation cylinders ends at their end orbit.**
Under the hypotheses on the data of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le`, let `uₖ` be
`C³` continuation cylinders from `H₀` to `H₁`, of period one in `t`, whose loops `t ↦ uₖ(s, t)` all
converge uniformly to `e ∘ x₁` as `s → ∞`. Let `σ'ₖ` be heights, eventually at least `1`, and
suppose that no energy is lost beyond them: for every `δ > 0` there is `ρ` such that the energy of
`uₖ` for `H₁(t) dt` over `(σ'ₖ + ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(s + σ'ₖ, t)) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of the level `g`
converge uniformly to `e ∘ x₁` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_atTop_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁))
    (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁t : ∀ t x, (hω.symplecticFormAt x).Tames (J (1, t) x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {x₁ : ℝ → M}
    (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1))
    {σ' : ℕ → ℝ} (hσ' : ∀ᶠ k in atTop, 1 ≤ σ' k)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (σ' k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH₁ hJ₁s hJ₁t hJ₁per he he_inj hnd
  -- The heights `max σ'ₖ 1` lie in the part `s ≥ 1`, and are eventually the heights `σ'ₖ`.
  have hσσ : ∀ᶠ k in atTop, max (σ' k) 1 = σ' k := hσ'.mono fun _ hk ↦ max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hH₁per
    (J := fun t ↦ J (1, t)) hJ₁s hX he he_inj hde hc hJc hiso (σ' := fun k ↦ max (σ' k) 1)
    (fun k ↦ (hu k).contMDiffOn) (fun k s _ t ↦ hper k s t)
    (fun k z hz ↦ ω.isComplexLinearMap_continuationHomotopy_of_one_le hJ₁
      ((le_max_right _ _).trans hz.1.le) (hfl k z)) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hσσ.mono fun k hk ↦ by simp only [hk]))
  -- No energy is lost beyond the heights, which are eventually `σ'ₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hσσ).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

/-! ### The negative end -/

/-- **Consecutive levels along the negative end of continuation cylinders meet.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `H₀` be `C³` and of period one, with every
one-periodic orbit nondegenerate, and let the structures `J(s, t)` be equal to `J(0, t)` for
`s ≤ 0`, with `J(0, t)` of period one, tamed by `ω` and `C²` in the charts of `M`. Let `e : M → F`
be an injective `C¹` map with injective differential into a finite-dimensional normed space.

Let `uₖ` be `C³` continuation cylinders from `H₀` to `H₁`, of period one in `t`, and read them at
heights `σₖ` and `σ'ₖ`, eventually at most `0`, with `σ'ₖ - σₖ → ∞`, with no energy lost between
them: for every `δ > 0` there is `ρ` such that the energy of `uₖ` for `H₀(t) dt` over
`(σₖ + ρ, σ'ₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `e(uₖ(s + σₖ, t)) → e(g(s, t))` for
all large `s`, and `e(uₖ(s + σ'ₖ, t)) → e(g'(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. Then the loops of the lower level `g` converge uniformly to `e ∘ x` as `s → ∞` exactly
when the loops of the upper level `g'` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₀per : Periodic H₀ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J (0, t) x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {σ σ' : ℕ → ℝ} (hσ'₀ : ∀ᶠ k in atTop, σ' k ≤ 0) (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + ρ) (σ' k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH₀ hJ₀s hJ₀t hJ₀per he he_inj hnd
  -- The heights `min σ'ₖ 0` lie in the part `s ≤ 0`, and are eventually the heights `σ'ₖ`.
  have hσσ : ∀ᶠ k in atTop, min (σ' k) 0 = σ' k := hσ'₀.mono fun _ hk ↦ min_eq_left hk
  -- Between the heights `σₖ` and `min σ'ₖ 0` the cylinders are Floer cylinders of `H₀`.
  have hfl₀ (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ioo (σ k) (min (σ' k) 0) ×ˢ (univ : Set ℝ)) :=
    ω.isComplexLinearMap_continuationHomotopy_of_nonpos hJ₀
      (hz.1.2.le.trans (min_le_right _ _)) (hfl k z)
  have hσ₂ : Tendsto (fun k ↦ min (σ' k) 0 - σ k) atTop atTop :=
    hσ.congr' (hσσ.mono fun k hk ↦ by simp only [hk])
  have hE₂ (δ : ℝ) (hδ : 0 < δ) : ∃ ρ, ∀ᶠ k in atTop,
      ∫⁻ z in Ioo (σ k + ρ) (min (σ' k) 0 - ρ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (u k) z) <
          ENNReal.ofReal δ :=
    (hE δ hδ).imp fun _ hρ ↦ (hρ.and hσσ).mono fun k hk ↦ by simpa only [hk.2] using hk.1
  have hg'₂ : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + min (σ' k) 0, t))) atTop (𝓝 (e (g' (s, t)))) :=
    hg'.mono fun s hs t ht ↦ (hs t ht).congr' (hσσ.mono fun k hk ↦ by simp only [hk])
  exact ⟨tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hH₀per
      (J := fun t ↦ J (0, t)) hJ₀s hX he he_inj hde hc hJc hiso (fun k ↦ (hu k).contMDiffOn)
      (fun k s _ t ↦ hper k s t) hfl₀ hσ₂ hE₂ hg hg'₂,
    tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hH₀per
      (J := fun t ↦ J (0, t)) hJ₀s hX he he_inj hde hc hJc hiso (fun k ↦ (hu k).contMDiffOn)
      (fun k s _ t ↦ hper k s t) hfl₀ hσ₂ hE₂ hg hg'₂⟩

/-- **The last level along the negative end of continuation cylinders ends where their limit
starts.** Under the hypotheses on the data of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos`, let `uₖ`
be `C³` continuation cylinders from `H₀` to `H₁`, of period one in `t`, let `Rₖ → -∞`, and suppose
that no energy is lost between the heights `Rₖ + ρ` and `-ρ`: for every `δ > 0` there is `ρ` such
that the energy of `uₖ` for `H₀(t) dt` over `(Rₖ + ρ, -ρ) × [0, 1]` is eventually less than `δ`. Let
`e(uₖ(s + Rₖ, t)) → e(g(s, t))` for all large `s`, and `e(uₖ(s, t)) → e(v(s, t))` for all `s` close
enough to `-∞`, for `t ∈ [0, 1]`. Then the loops of the level `g` converge uniformly to `e ∘ x` as
`s → ∞` exactly when the loops of the limit `v` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atBot
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₀per : Periodic H₀ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J (0, t) x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atBot)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (R k + ρ) (-ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t)))))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) :=
  -- The limit is the level at the constant heights `0`.
  tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos hω hH₀
    hH₀per hJ₀s hJ₀t hJ₀per hJ₀ he he_inj hde hnd hu hper hfl (σ := R) (σ' := fun _ ↦ 0)
    (Eventually.of_forall fun _ ↦ le_rfl)
    (by simpa only [zero_sub, comp_def] using tendsto_neg_atBot_atTop.comp hR)
    (by simpa only [zero_sub] using hE) hg (by simpa only [add_zero] using hv)

/-- **The first level along the negative end of continuation cylinders starts at their end orbit.**
Under the hypotheses on the data of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos`, let `uₖ`
be `C³` continuation cylinders from `H₀` to `H₁`, of period one in `t`, whose loops `t ↦ uₖ(s, t)`
all converge uniformly to `e ∘ x₀` as `s → -∞`. Let `σₖ` be heights, eventually at most `0`, and
suppose that no energy is lost below them: for every `δ > 0` there is `ρ` such that the energy of
`uₖ` for `H₀(t) dt` over `(-∞, σₖ - ρ) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(s + σₖ, t)) → e(g(s, t))` for all `s` close enough to `-∞` and `t ∈ [0, 1]`, then the loops of
the level `g` converge uniformly to `e ∘ x₀` as `s → -∞`. With the constant heights `0` and `g` the
limit of the `uₖ`, this says that without breaking along the negative end the limit keeps the end
orbit `x₀`. -/
theorem tendstoUniformlyOn_atBot_of_forall_tendstoUniformlyOn_atBot_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₀per : Periodic H₀ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J (0, t) x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {x₀ : ℝ → M}
    (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1))
    {σ : ℕ → ℝ} (hσ : ∀ᶠ k in atTop, σ k ≤ 0)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Iio (σ k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH₀ hJ₀s hJ₀t hJ₀per he he_inj hnd
  -- The heights `min σₖ 0` lie in the part `s ≤ 0`, and are eventually the heights `σₖ`.
  have hσσ : ∀ᶠ k in atTop, min (σ k) 0 = σ k := hσ.mono fun _ hk ↦ min_eq_left hk
  refine tendstoUniformlyOn_atBot_of_floer_of_forall_tendstoUniformlyOn_atBot hω hH₂ hH₀per
    (J := fun t ↦ J (0, t)) hJ₀s hX he he_inj hde hc hJc hiso (σ := fun k ↦ min (σ k) 0)
    (fun k ↦ (hu k).contMDiffOn) (fun k s _ t ↦ hper k s t)
    (fun k z hz ↦ ω.isComplexLinearMap_continuationHomotopy_of_nonpos hJ₀
      (hz.1.le.trans (min_le_right _ _)) (hfl k z)) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hσσ.mono fun k hk ↦ by simp only [hk]))
  -- No energy is lost below the heights, which are eventually `σₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hσσ).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
