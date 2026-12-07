/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Matching the levels along an end of the pair of pants with its end orbits

Let `uₖ` be Floer solutions on the pair of pants `S = ℂ ∖ {0, 1}` in a closed manifold `M`, whose
perturbations and almost complex structures are the cylindrical data `H_q(t) dt` and `J_q(t)`
beyond a common height `T₀` of an end `q`. Read in the positive end chart `φ'_q`
(`TauCeti.Floer.positiveEndChart`), in which `s → ∞` along the end, the ends `uₖ ∘ φ'_q` are Floer
half-cylinders of the end Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`). Along a
subsequence, Gromov–Floer compactness gives a limit `v` of the `uₖ` on `S`, and at heights
`Rₖ → ∞` of the end a level `g`, the limit of the translated readings `uₖ(φ'_q(s + Rₖ, t))`
(`exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). For the limit configuration to be a broken solution, the
levels must be joined at orbits. This file proves the matching conditions at the end `q`, in the
same namespace, assuming that every one-periodic orbit of `H'_q` is nondegenerate.

* **The first level starts at the end orbit of the limit.** If no energy is lost along the neck
  between the pair of pants and the level, that is, over `φ'_q((ρ, Rₖ - ρ) × [0, 1])` for large `ρ`,
  and the loops `t ↦ v(φ'_q(s, t))` converge to an orbit `x` as `s → ∞`, then the loops of `g`
  converge to `x` as `s → -∞`
  (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart`); conversely, if the loops of
  `g` converge to `x` as `s → -∞`, then so do the loops of the limit `v` along the end as `s → ∞`
  (`tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot`).
* **The last level ends at the end orbit of the solutions.** If every `uₖ` converges along the end
  to the same orbit `x`, and no energy is lost beyond the level, over `φ'_q((Rₖ + ρ, ∞) × [0, 1])`
  for large `ρ`, then the loops of `g` converge to `x` as `s → ∞`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart`).
* **Without breaking the limit keeps the end orbit.** If every `uₖ` converges along the end to the
  same orbit `x`, and no energy is lost along the whole end, over `φ'_q((ρ, ∞) × [0, 1])` for large
  `ρ`, then the loops of `v` converge to `x` along the end
  (`tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart`).

The same conditions hold along ends read through affine maps `Aₖ(w) = cₖ + aₖ w`, such as the
output end of the input-exchange family, recentred at its parameter. There the limit along the end
is a map `v` of the half-cylinder, the limit of the readings `uₖ ∘ Aₖ ∘ φ'_q`
(`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart`,
`tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_tendstoUniformlyOn_atBot`,
`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_add_mul_positiveEndChart` and
`tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_forall_tendstoUniformlyOn`). These
readings solve the Floer equation of the end beyond the height where the data are cylindrical
(`contMDiffOn_and_floer_and_setLIntegral_le_realChart_add_mul_positiveEndChart`).

Convergence is uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to `v` and to `g` is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. These are the matching conditions
for Floer cylinders of `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, applied
to the readings `uₖ ∘ φ'_q` beyond the height `max T₀ 2`, where they solve the Floer equation of the
end (`TauCeti.SmoothTwoForm.contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart`).

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

/-! ### The end data -/

omit [FiniteDimensional ℝ F] in
/-- The cylindrical data `H'_q(t) dt` and `J_q(t)` of the end `q` satisfy the hypotheses of the
matching conditions for Floer cylinders: the end Hamiltonian is `C²` and of period one, the data
read on the cylinder are `C²` in the charts of `M`, the structures are uniformly tame through `e`,
and the one-periodic orbits of the end Hamiltonian are isolated. -/
private theorem endData (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry (positiveEndHamiltonian H q)) ∧
      Periodic (positiveEndHamiltonian H q) 1 ∧
      (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 2
        (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ positiveEndHamiltonian H q z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v)) ∧
      ∀ x ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          x' 0 = y → x' = x := by
  have hH' := contMDiff_uncurry_positiveEndHamiltonian hHs
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH' hJq α
  -- The structures `J_q(t)` are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJqp
    isCompact_univ (fun α _ ↦ (hJq α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJqt t x) he
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨hH'.of_le (by norm_num), periodic_positiveEndHamiltonian hH, fun α ↦ (hcyl α).1,
    fun α ↦ (hcyl α).2, ⟨c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩, fun x hx ↦
      hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq (hH'.of_le (by norm_num))
        hx (hnd x hx)⟩

/-! ### The first level of the end -/

/-- **The first level along an end of the pair of pants starts at the end orbit of the limit.** Let
`ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be `C³` and of period one for
the end `q` of `S = ℂ ∖ {0, 1}`, with every one-periodic orbit of the end Hamiltonian `H'_q` of the
positive end chart `φ'_q` nondegenerate, and let `J_q(t)` be structures on the tangent spaces of
`M`, of period one, tamed by `ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective
`C¹` map with injective differential into a finite-dimensional normed space.

Let `uₖ` be `C³` solutions on `S` of the Floer equation of perturbations `Kₖ` for structures `Jₖ`,
which beyond the height `T₀` of the end `q` are `H_q(t) dt` and `J_q(t)` in `φ'_q`. Let `Rₖ → ∞`,
and suppose that no energy is lost along the necks between the heights `ρ` and `Rₖ - ρ` of the end:
for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_q` for the datum `H'_q(t) dt` over
`(ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `e(uₖ(φ'_q(s, t))) → e(v(φ'_q(s, t)))`
for all large `s`, and `e(uₖ(φ'_q(s + Rₖ, t))) → e(g(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. If the loops of `v` along the end converge uniformly to `e ∘ x` as `s → ∞`, then the
loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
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
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hr (k : ℕ) := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart (hKH k)
    hH (hHs.of_le (by norm_num)) (hJe k) (by norm_num) (hu k) (hfl k)
  -- Beyond the height `T₁ = max T₀ 2` the readings are Floer cylinders of the end data, and the
  -- limit of the pair of pants is the level at the constant shift `T₁`.
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := (zero_le_two).trans (le_max_right _ _)
  refine tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde
    hc hJc hiso (u := fun k ↦ u k ∘ positiveEndChart q) (σ := fun _ ↦ T₁) (σ' := R)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ hT₁0.trans_lt hs.1) subset_rfl))
    (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z hz.1.1.le)
    (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
    (g := fun z ↦ v (positiveEndChart q (z.1 + T₁, z.2)))
    ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg
    (hvx.comp_tendsto (tendsto_atTop_add_const_right atTop T₁ tendsto_id))
  -- No energy is lost on the neck past the height `T₁`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩

/-- **The limit along an end of the pair of pants ends at the start of the first level.** Under the
hypotheses of `tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart`, if the loops of
the level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops `t ↦ v(φ'_q(s, t))` of the
limit along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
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
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hr (k : ℕ) := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart (hKH k)
    hH (hHs.of_le (by norm_num)) (hJe k) (by norm_num) (hu k) (hfl k)
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := (zero_le_two).trans (le_max_right _ _)
  -- The limit along the end is the lower level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s + T₁, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde
      hc hJc hiso (u := fun k ↦ u k ∘ positiveEndChart q) (σ := fun _ ↦ T₁) (σ' := R)
      (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ hT₁0.trans_lt hs.1) subset_rfl))
      (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z hz.1.1.le)
      (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
      (g := fun z ↦ v (positiveEndChart q (z.1 + T₁, z.2)))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg hgx
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
      (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

/-! ### The end orbit of the solutions -/

/-- **The last level along an end of the pair of pants ends at the end orbit of the solutions.**
Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart`, let `uₖ` be `C³` solutions on
`S` whose data are `H_q(t) dt` and `J_q(t)` beyond the height `T₀` of the end `q`, and whose loops
`t ↦ uₖ(φ'_q(s, t))` along the end all converge uniformly to `e ∘ x` as `s → ∞`. Let `Rₖ → ∞`, and
suppose that no energy is lost beyond the heights `Rₖ`: for every `δ > 0` there is `ρ` such that
the energy of `uₖ ∘ φ'_q` over `(Rₖ + ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(φ'_q(s + Rₖ, t))) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of the
level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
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
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hr (k : ℕ) := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart (hKH k)
    hH (hHs.of_le (by norm_num)) (hJe k) (by norm_num) (hu k) (hfl k)
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := (zero_le_two).trans (le_max_right _ _)
  -- The shifts `max Rₖ T₁` lie beyond the height `T₁`, and are eventually the heights `Rₖ`.
  have hRT : ∀ᶠ k in atTop, max (R k) T₁ = R k := (hR.eventually_ge_atTop T₁).mono fun _ hk ↦
    max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
    he he_inj hde hc hJc hiso (u := fun k ↦ u k ∘ positiveEndChart q) (σ' := fun k ↦ max (R k) T₁)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ hT₁0.trans_lt
      ((le_max_right _ _).trans_lt hs)) subset_rfl))
    (fun k s _ ↦ (hr k).2.1 s)
    (fun k z hz ↦ (hr k).2.2 z ((le_max_right _ _).trans (le_of_lt hz.1))) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hRT.mono fun k hk ↦ by simp only [comp_apply, hk]))
  -- No energy is lost beyond the shifts, which are eventually the heights `Rₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hRT).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

/-- **Without breaking along an end, the limit of pairs of pants keeps the end orbit.** Under the
hypotheses on the data of `tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart`, let
`uₖ` be `C³` solutions on `S` whose data are `H_q(t) dt` and `J_q(t)` beyond the height `T₀` of the
end `q`, and whose loops `t ↦ uₖ(φ'_q(s, t))` along the end all converge uniformly to `e ∘ x` as
`s → ∞`. Suppose that no energy is lost along the end: for every `δ > 0` there is `ρ` such that the
energy of `uₖ ∘ φ'_q` over `(ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(φ'_q(s, t))) → e(v(φ'_q(s, t)))` for all large `s` and `t ∈ [0, 1]`, then the loops
`t ↦ v(φ'_q(s, t))` of the limit along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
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
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hr (k : ℕ) := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart (hKH k)
    hH (hHs.of_le (by norm_num)) (hJe k) (by norm_num) (hu k) (hfl k)
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := (zero_le_two).trans (le_max_right _ _)
  -- The limit along the end is the level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s + T₁, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
      he he_inj hde hc hJc hiso (u := fun k ↦ u k ∘ positiveEndChart q) (σ' := fun _ ↦ T₁)
      (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ hT₁0.trans_lt hs) subset_rfl))
      (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z (le_of_lt hz.1)) (fun δ hδ ↦ ?_) hux
      (g' := fun z ↦ v (positiveEndChart q (z.1 + T₁, z.2)))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv)
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ - T₁, by simpa only [add_sub_cancel] using hρ⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### Ends read through affine maps

An end of a family of domains may move with the parameters, as the output end of the input-exchange
family moves with its parameter `c`. Such an end is read through affine maps `Aₖ(w) = cₖ + aₖ w`
followed by the positive end chart `φ'_q`, as in
`exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart`. The readings
`uₖ ∘ Aₖ ∘ φ'_q` are again Floer half-cylinders of the end data beyond the height `T`
(`contMDiffOn_and_floer_and_setLIntegral_le_realChart_add_mul_positiveEndChart`), so the matching
conditions hold for them as well. Since the end moves, the limit along the end is taken to be a map
`v` of the half-cylinder, the limit of the readings, rather than a map on the domain. -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

/-- No energy lost along the necks between the heights `ρ` and `Rₖ - ρ` means none lost along the
necks between `T + ρ'` and `Rₖ - ρ'`, past a fixed height `T`: take `ρ' = ρ + |T|`. -/
private theorem exists_eventually_setLIntegral_Ioo_add_lt {ι : Type*} {l : Filter ι}
    {f : ι → ℝ × ℝ → ℝ≥0∞} {R : ι → ℝ} {ε : ℝ≥0∞} (T : ℝ)
    (h : ∃ ρ, ∀ᶠ k in l, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1, f k z < ε) :
    ∃ ρ, ∀ᶠ k in l, ∫⁻ z in Ioo (T + ρ) (R k - ρ) ×ˢ Icc 0 1, f k z < ε := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ + |T|, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith [le_abs_self T, neg_abs_le T]) (by linarith [abs_nonneg T]))
    subset_rfl)).trans_lt hk⟩

/-- **The first level along an end read through affine maps starts at the end orbit of the
limit.** Let `ω`, `H_q`, `J_q(t)` and `e` be as in
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart`. Let `Aₖ(w) = cₖ + aₖ w`,
`aₖ ≠ 0`, be affine maps of `ℂ` and `Kₖ` data such that `w ↦ Kₖ(Aₖ w) ∘ (aₖ ·)` is `H_q(t) dt`
beyond the height `T` of the end `q`. Let `Uₖ` be open sets containing the image under `Aₖ` of the
part `s > T` of the positive end chart `φ'_q`, and let `uₖ` be `C³` solutions on `Uₖ` of the Floer
equation of `Kₖ` for structures `Jₖ`, which beyond `T` are `J_q(t)` in the chart `Aₖ ∘ φ'_q`. Let
`Rₖ → ∞`, and suppose that no energy is lost along the necks between the heights `ρ` and `Rₖ - ρ`
of the readings `uₖ ∘ Aₖ ∘ φ'_q` for the datum `H'_q(t) dt`. Let
`e(uₖ(Aₖ(φ'_q(s, t)))) → e(v(s, t))` for all large `s`, and
`e(uₖ(Aₖ(φ'_q(s + Rₖ, t)))) → e(g(s, t))` for all `s` close enough to `-∞`, for `t ∈ [0, 1]`.
If the loops of `v` converge uniformly to `e ∘ x` as `s → ∞`, then the loops of the level `g`
converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T : ℝ} {c a : ℕ → ℂ} {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {U : ℕ → Set (ℝ × ℝ)}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (ha : ∀ k, a k ≠ 0)
    (hKH : ∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
      (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T ≤ s →
      J k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t))) x = Jq t x)
    (hU : ∀ k, IsOpen (U k))
    (hUq : ∀ k ζ, T < ζ.1 → realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (U k))
    (hfl : ∀ k, ∀ z ∈ U k,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        ((u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t)))))
        atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun w ↦ c k + a k * w)
        (positiveEndChart q (s + R k, t))))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c', hc', hJc⟩, hiso⟩ :=
    endData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have hr (k : ℕ) := contMDiffOn_and_floer_and_setLIntegral_le_realChart_add_mul_positiveEndChart
    (ha k) (hKH k) hH hHd (hU k) (hUq k) (n := 3) (by norm_num) (hu k) (hJe k) (hfl k)
  -- Beyond the height `T` the readings are Floer cylinders of the end data, and the limit `v` along
  -- the end is the level at the constant shift `T`.
  refine tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde
    hc' hJc hiso (u := fun k ↦ (u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q)
    (σ := fun _ ↦ T) (σ' := R) (fun k ↦ (hr k).1.mono (prod_mono Ioo_subset_Ioi_self subset_rfl))
    (fun k s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun k z hz ↦ (hr k).2.1 z hz.1.1) (tendsto_atTop_add_const_right atTop (-T) hR)
    -- No energy is lost on the neck past the height `T`.
    (fun δ hδ ↦ exists_eventually_setLIntegral_Ioo_add_lt T (hE δ hδ))
    (g := fun z ↦ v (z.1 + T, z.2))
    ((tendsto_atTop_add_const_right atTop T tendsto_id).eventually hv) hg
    (hvx.comp_tendsto (tendsto_atTop_add_const_right atTop T tendsto_id))

/-- **The limit along an end read through affine maps ends at the start of the first level.**
Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart`, if the loops
of the level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops of the limit `v` of the
readings `uₖ ∘ Aₖ ∘ φ'_q` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T : ℝ} {c a : ℕ → ℂ} {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {U : ℕ → Set (ℝ × ℝ)}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (ha : ∀ k, a k ≠ 0)
    (hKH : ∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
      (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T ≤ s →
      J k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t))) x = Jq t x)
    (hU : ∀ k, IsOpen (U k))
    (hUq : ∀ k ζ, T < ζ.1 → realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (U k))
    (hfl : ∀ k, ∀ z ∈ U k,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        ((u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t)))))
        atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun w ↦ c k + a k * w)
        (positiveEndChart q (s + R k, t))))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c', hc', hJc⟩, hiso⟩ :=
    endData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have hr (k : ℕ) := contMDiffOn_and_floer_and_setLIntegral_le_realChart_add_mul_positiveEndChart
    (ha k) (hKH k) hH hHd (hU k) (hUq k) (n := 3) (by norm_num) (hu k) (hJe k) (hfl k)
  -- The limit `v` along the end is the lower level at the constant shift `T`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde
      hc' hJc hiso (u := fun k ↦ (u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q)
      (σ := fun _ ↦ T) (σ' := R) (fun k ↦ (hr k).1.mono (prod_mono Ioo_subset_Ioi_self subset_rfl))
      (fun k s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
      (fun k z hz ↦ (hr k).2.1 z hz.1.1) (tendsto_atTop_add_const_right atTop (-T) hR)
      (fun δ hδ ↦ exists_eventually_setLIntegral_Ioo_add_lt T (hE δ hδ))
      (g := fun z ↦ v (z.1 + T, z.2))
      ((tendsto_atTop_add_const_right atTop T tendsto_id).eventually hv) hg hgx
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T) tendsto_id)

/-- **The last level along an end read through affine maps ends at the end orbit of the
solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart`, let the loops
`t ↦ uₖ(Aₖ(φ'_q(s, t)))` of every reading converge uniformly to `e ∘ x` as `s → ∞`. Let `Rₖ → ∞`,
and suppose that no energy is lost beyond the heights `Rₖ`: for every `δ > 0` there is `ρ` such
that the energy of `uₖ ∘ Aₖ ∘ φ'_q` over `(Rₖ + ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(Aₖ(φ'_q(s + Rₖ, t)))) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of the
level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T : ℝ} {c a : ℕ → ℂ} {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {U : ℕ → Set (ℝ × ℝ)}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (ha : ∀ k, a k ≠ 0)
    (hKH : ∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
      (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T ≤ s →
      J k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t))) x = Jq t x)
    (hU : ∀ k, IsOpen (U k))
    (hUq : ∀ k ζ, T < ζ.1 → realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (U k))
    (hfl : ∀ k, ∀ z ∈ U k,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t)))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        ((u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun w ↦ c k + a k * w)
        (positiveEndChart q (s + R k, t))))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c', hc', hJc⟩, hiso⟩ :=
    endData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have hr (k : ℕ) := contMDiffOn_and_floer_and_setLIntegral_le_realChart_add_mul_positiveEndChart
    (ha k) (hKH k) hH hHd (hU k) (hUq k) (n := 3) (by norm_num) (hu k) (hJe k) (hfl k)
  -- The shifts `max Rₖ T` lie beyond the height `T`, and are eventually the heights `Rₖ`.
  have hRT : ∀ᶠ k in atTop, max (R k) T = R k := (hR.eventually_ge_atTop T).mono fun _ hk ↦
    max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
    he he_inj hde hc' hJc hiso
    (u := fun k ↦ (u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q)
    (σ' := fun k ↦ max (R k) T)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ (le_max_right _ _).trans_lt hs) subset_rfl))
    (fun k s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun k z hz ↦ (hr k).2.1 z ((le_max_right _ _).trans_lt hz.1)) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hRT.mono fun k hk ↦ by simp only [comp_apply, hk]))
  -- No energy is lost beyond the shifts, which are eventually the heights `Rₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hRT).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

/-- **Without breaking along an end read through affine maps, the limit keeps the end orbit.**
Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart`, let the loops
`t ↦ uₖ(Aₖ(φ'_q(s, t)))` of every reading converge uniformly to `e ∘ x` as `s → ∞`. Suppose that
no energy is lost along the end: for every `δ > 0` there is `ρ` such that the energy of
`uₖ ∘ Aₖ ∘ φ'_q` over `(ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(Aₖ(φ'_q(s, t)))) → e(v(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of `v`
converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T : ℝ} {c a : ℕ → ℂ} {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {U : ℕ → Set (ℝ × ℝ)}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (ha : ∀ k, a k ≠ 0)
    (hKH : ∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
      (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T ≤ s →
      J k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t))) x = Jq t x)
    (hU : ∀ k, IsOpen (U k))
    (hUq : ∀ k ζ, T < ζ.1 → realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (U k))
    (hfl : ∀ k, ∀ z ∈ U k,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t)))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        ((u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t)))))
        atTop (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c', hc', hJc⟩, hiso⟩ :=
    endData hω hH hHs hJq hJqt hJqp he he_inj hnd
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have hr (k : ℕ) := contMDiffOn_and_floer_and_setLIntegral_le_realChart_add_mul_positiveEndChart
    (ha k) (hKH k) hH hHd (hU k) (hUq k) (n := 3) (by norm_num) (hu k) (hJe k) (hfl k)
  -- The limit `v` along the end is the level at the constant shift `T`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
      he he_inj hde hc' hJc hiso
      (u := fun k ↦ (u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q)
      (σ' := fun _ ↦ T) (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ hs) subset_rfl))
      (fun k s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
      (fun k z hz ↦ (hr k).2.1 z hz.1) (fun δ hδ ↦ ?_) hux (g' := fun z ↦ v (z.1 + T, z.2))
      ((tendsto_atTop_add_const_right atTop T tendsto_id).eventually hv)
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ - T, by simpa only [add_sub_cancel] using hρ⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T) tendsto_id)

end TauCeti.SmoothTwoForm.IsNondegenerate
