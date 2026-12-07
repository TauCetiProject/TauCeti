/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Matching the levels along the end of PSS planes with its end orbits

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K` be the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a PSS plane `p` with end
sign `ε`, given by a period-one Hamiltonian `H`. Let `uₖ : ℂ → M` be solutions of
`(du - X_K)^{0,1} = 0` for almost complex structures `Jₖ` which are cylindrical far out on the end,
`Jₖ(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `ℓ(s, t) = exp (2π (s + i t))` is the end lift of
the positive plane in real coordinates. Both planes are read in these coordinates: beyond the
height `max T₀ 2` the readings `uₖ ∘ ℓ` are Floer half-cylinders of the end datum `ε H(ε t) dt`
and the structures `J_∞(t)`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_positive`, with
`TauCeti.Floer.PSSPlane.perturbation_eq_positive`).

Along a subsequence, Gromov–Floer compactness gives a limit `v` of the `uₖ` on the plane
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation`) and, at
heights `Rₖ → ∞` of the end, a level `g`, the limit of the translated ends `uₖ(ℓ(s + Rₖ, t))`, a
Floer cylinder between two orbits
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_comp_realChart_positive`).
Both are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, as are the results here. For the
limit configuration to be a broken solution, the levels must be joined at orbits. This file proves
the matching conditions at the end of the plane, assuming that every one-periodic orbit of
`ε H(ε t)` is nondegenerate.

* **The first level starts at the end orbit of the limit.** If no energy is lost along the neck
  between the plane and the level, that is, over `ℓ((ρ, Rₖ - ρ) × [0, 1])` for large `ρ`, and the
  loops `t ↦ v(ℓ(s, t))` converge to a loop `x` as `s → ∞`, then the loops of `g` converge to `x`
  as `s → -∞` (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_comp_realChart_positive`);
  conversely, if the loops of `g` converge to `x` as `s → -∞`, then so do the loops of the limit
  `v` along the end as `s → ∞`
  (`tendstoUniformlyOn_comp_realChart_positive_of_tendstoUniformlyOn_atBot`).
* **The last level ends at the end orbit of the solutions.** If every `uₖ` converges along the end
  to the same loop `x`, and no energy is lost beyond the level, over `ℓ((Rₖ + ρ, ∞) × [0, 1])` for
  large `ρ`, then the loops of `g` converge to `x` as `s → ∞`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_comp_realChart_positive`).
* **Without breaking the limit keeps the end orbit.** If every `uₖ` converges along the end to the
  same loop `x`, and no energy is lost along the whole end, over `ℓ((ρ, ∞) × [0, 1])` for large
  `ρ`, then the loops of `v` converge to `x` along the end
  (`tendstoUniformlyOn_comp_realChart_positive_of_forall_tendstoUniformlyOn_comp_realChart_positive`
  ).

Convergence is uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to `v` and to `g` is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. The energies in the hypotheses
are those of the readings `uₖ ∘ ℓ` for the end datum, and the loop `x` need not be an orbit. These
are the matching conditions for Floer cylinders of
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, applied to the readings
`uₖ ∘ ℓ` beyond the height `max T₀ 2`, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching` does at the ends of the
pair of pants. The structures `J_∞(t)` have period one in `t` because `ℓ` does, so, unlike there,
no periodicity hypothesis on them is needed.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Chapter 12
  (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {e : M → F} {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}

/-! ### The end data and the readings of the solutions -/

omit [FiniteDimensional ℝ F] in
/-- The end datum `ε H(ε t) dt` and the end structures `J_∞(t)` of a PSS plane satisfy the
hypotheses of the matching conditions for Floer cylinders: the end Hamiltonian is `C²` and of
period one, the data read on the cylinder are `C²` in the charts of `M`, the structures are
uniformly tame through `e`, and the one-periodic orbits of the end Hamiltonian are isolated. -/
private theorem endData (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry fun t x ↦ p.endSign * H (p.endSign * t) x) ∧
      Periodic (fun t x ↦ p.endSign * H (p.endSign * t) x) 1 ∧
      (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
          fun (z : ℝ × ℝ) x ↦ p.endSign * H (p.endSign * z.2) x)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v)) ∧
      ∀ x ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
          x' 0 = y → x' = x := by
  have hH' := contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH' hJend α
  -- The end structures have period one, since the end lift does, so they are uniformly tame.
  have hJper : Periodic Jend 1 := fun t ↦ funext fun x ↦ by
    rw [← hJe T₀ (t + 1) x le_rfl, ← hJe T₀ t x le_rfl, realChart_cylindricalEndLift_add_one]
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJper
    isCompact_univ (fun α _ ↦ (hJend α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJt t x) he
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨hH'.of_le (by norm_num), p.periodic_endSign_mul hH, fun α ↦ (hcyl α).1,
    fun α ↦ (hcyl α).2, ⟨c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩, fun x hx ↦
      hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq (hH'.of_le (by norm_num))
        hx (hnd x hx)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The reading of a PSS plane along its end.** Let `u` be a `C³` solution on the plane of the
Floer equation for the perturbation of `p` given by `H`, for structures `J` with
`J(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`. Then its reading `u ∘ ℓ` along the end is `C³`, has period
one in `t`, and beyond the height `max T₀ 2` solves the Floer equation for the end datum
`ε H(ε t) dt` and the structures `J_∞(t)`. -/
private theorem reading (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u ∘ realChart positive.cylindricalEndLift) ∧
      (∀ s, Periodic (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) 1) ∧
      ∀ z : ℝ × ℝ, max T₀ 2 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jend z.2 ((u ∘ realChart positive.cylindricalEndLift) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
          (u ∘ realChart positive.cylindricalEndLift) z).toLinearMap := by
  refine ⟨hu.comp (contDiff_realChart positive.contDiff_cylindricalEndLift).contMDiff,
    fun s t ↦ by simp only [comp_apply, realChart_cylindricalEndLift_add_one], ?_⟩
  rintro ⟨s, t⟩ hz
  -- At `ℓ(s, t)` the structure is `J_∞(t)` and the datum of `p` is that of the positive plane for
  -- `ε H(ε t)`, whose pullback along `ℓ` is the end datum.
  have h := hfl (realChart positive.cylindricalEndLift (s, t))
  rw [perturbation_eq_positive p H, hJe s t _ ((le_max_left _ _).trans hz)] at h
  exact ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_positive (p.periodic_endSign_mul hH)
    ((contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs).of_le (by norm_num))
    ((le_max_right _ _).trans hz) ((hu.mdifferentiable (by norm_num)) _) h

/-! ### The first level of the end -/

/-- **The first level along the end of PSS planes starts at the end orbit of the limit.** Let `ω`
be a nondegenerate two-form on a closed manifold `M`, let `p` be a PSS plane with end sign `ε`, let
`H` be `C³` and of period one, with every one-periodic orbit of the end Hamiltonian `ε H(ε t)`
nondegenerate, and let `J_∞(t)` be structures on the tangent spaces of `M`, tamed by `ω` and `C²`
in the charts of `M`. Let `e : M → F` be an injective `C¹` map with injective differential into a
finite-dimensional normed space.

Let `uₖ` be `C³` solutions on the plane of the Floer equation for the perturbation of `p` given by
`H` and structures `Jₖ` with `Jₖ(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `ℓ` is the end lift
of the positive plane in real coordinates. Let `Rₖ → ∞`, and suppose that no energy is lost along
the necks between the heights `ρ` and `Rₖ - ρ` of the end: for every `δ > 0` there is `ρ` such that
the energy of `uₖ ∘ ℓ` for the datum `ε H(ε t) dt` over `(ρ, Rₖ - ρ) × [0, 1]` is eventually less
than `δ`. Let `e(uₖ(ℓ(s, t))) → e(v(ℓ(s, t)))` for all large `s`, and
`e(uₖ(ℓ(s + Rₖ, t))) → e(g(s, t))` for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. If the loops
of `v` along the end converge uniformly to `e ∘ x` as `s → ∞`, then the loops of the level `g`
converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_comp_realChart_positive
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (u k ∘ realChart positive.cylindricalEndLift)
        z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart positive.cylindricalEndLift (s, t)))) atTop
        (𝓝 (e (v (realChart positive.cylindricalEndLift (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart positive.cylindricalEndLift (s + R k, t)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M} (hvx : TendstoUniformlyOn
      (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω p hH hHs (hJe 0) hJend hJt he he_inj hnd
  have hr (k : ℕ) := reading p hH hHs (hJe k) (hu k) (hfl k)
  -- Beyond the height `T₁ = max T₀ 2` the readings are Floer cylinders of the end data.
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := zero_le_two.trans (le_max_right _ _)
  -- The limit on the plane is the level at the constant shift `T₁`.
  refine tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde
    hc hJc hiso (u := fun k ↦ u k ∘ realChart positive.cylindricalEndLift) (σ := fun _ ↦ T₁)
    (σ' := R) (fun k ↦ (hr k).1.contMDiffOn) (fun k s _ ↦ (hr k).2.1 s)
    (fun k z hz ↦ (hr k).2.2 z hz.1.1.le) (tendsto_atTop_add_const_right atTop (-T₁) hR)
    (fun δ hδ ↦ ?_) (g := fun z ↦ v (realChart positive.cylindricalEndLift (z.1 + T₁, z.2)))
    ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg
    (hvx.comp_tendsto (tendsto_atTop_add_const_right atTop T₁ tendsto_id))
  -- No energy is lost on the neck past the height `T₁`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩

/-- **The limit along the end of PSS planes ends at the start of the first level.** Under the
hypotheses of `tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_comp_realChart_positive`, if the
loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops
`t ↦ v(ℓ(s, t))` of the limit along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_comp_realChart_positive_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (u k ∘ realChart positive.cylindricalEndLift)
        z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart positive.cylindricalEndLift (s, t)))) atTop
        (𝓝 (e (v (realChart positive.cylindricalEndLift (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart positive.cylindricalEndLift (s + R k, t)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω p hH hHs (hJe 0) hJend hJt he he_inj hnd
  have hr (k : ℕ) := reading p hH hHs (hJe k) (hu k) (hfl k)
  -- Beyond the height `T₁ = max T₀ 2` the readings are Floer cylinders of the end data.
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := zero_le_two.trans (le_max_right _ _)
  -- The limit along the end is the lower level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn
      (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s + T₁, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde
      hc hJc hiso (u := fun k ↦ u k ∘ realChart positive.cylindricalEndLift) (σ := fun _ ↦ T₁)
      (σ' := R) (fun k ↦ (hr k).1.contMDiffOn) (fun k s _ ↦ (hr k).2.1 s)
      (fun k z hz ↦ (hr k).2.2 z hz.1.1.le) (tendsto_atTop_add_const_right atTop (-T₁) hR)
      (fun δ hδ ↦ ?_) (g := fun z ↦ v (realChart positive.cylindricalEndLift (z.1 + T₁, z.2)))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg hgx
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
      (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

/-! ### The end orbit of the solutions -/

/-- **The last level along the end of PSS planes ends at the end orbit of the solutions.** Under
the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_comp_realChart_positive`, let `uₖ` be `C³`
solutions on the plane whose loops `t ↦ uₖ(ℓ(s, t))` along the end all converge uniformly to
`e ∘ x` as `s → ∞`. Let `Rₖ → ∞`, and suppose that no energy is lost beyond the heights `Rₖ`: for
every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ ℓ` over `(Rₖ + ρ, ∞) × [0, 1]` is
eventually less than `δ`. If `e(uₖ(ℓ(s + Rₖ, t))) → e(g(s, t))` for all large `s` and
`t ∈ [0, 1]`, then the loops of the level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_comp_realChart_positive
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (realChart positive.cylindricalEndLift (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (u k ∘ realChart positive.cylindricalEndLift)
        z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart positive.cylindricalEndLift (s + R k, t)))) atTop
        (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω p hH hHs (hJe 0) hJend hJt he he_inj hnd
  have hr (k : ℕ) := reading p hH hHs (hJe k) (hu k) (hfl k)
  -- Beyond the height `T₁ = max T₀ 2` the readings are Floer cylinders of the end data.
  set T₁ := max T₀ 2
  -- The shifts `max Rₖ T₁` lie beyond the height `T₁`, and are eventually the heights `Rₖ`.
  have hRT : ∀ᶠ k in atTop, max (R k) T₁ = R k := (hR.eventually_ge_atTop T₁).mono fun _ hk ↦
    max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
    he he_inj hde hc hJc hiso (u := fun k ↦ u k ∘ realChart positive.cylindricalEndLift)
    (σ' := fun k ↦ max (R k) T₁) (fun k ↦ (hr k).1.contMDiffOn) (fun k s _ ↦ (hr k).2.1 s)
    (fun k z hz ↦ (hr k).2.2 z ((le_max_right _ _).trans (le_of_lt hz.1))) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hRT.mono fun k hk ↦ by simp only [comp_apply, hk]))
  -- No energy is lost beyond the shifts, which are eventually the heights `Rₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hRT).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

/-- **Without breaking along the end, the limit of PSS planes keeps the end orbit.** Under the
hypotheses on the data of `tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_comp_realChart_positive`,
let `uₖ` be `C³` solutions on the plane whose loops `t ↦ uₖ(ℓ(s, t))` along the end all converge
uniformly to `e ∘ x` as `s → ∞`. Suppose that no energy is lost along the end: for every `δ > 0`
there is `ρ` such that the energy of `uₖ ∘ ℓ` over `(ρ, ∞) × [0, 1]` is eventually less than `δ`.
If `e(uₖ(ℓ(s, t))) → e(v(ℓ(s, t)))` for all large `s` and `t ∈ [0, 1]`, then the loops
`t ↦ v(ℓ(s, t))` of the limit along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem
    tendstoUniformlyOn_comp_realChart_positive_of_forall_tendstoUniformlyOn_comp_realChart_positive
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (realChart positive.cylindricalEndLift (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (u k ∘ realChart positive.cylindricalEndLift)
        z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart positive.cylindricalEndLift (s, t)))) atTop
        (𝓝 (e (v (realChart positive.cylindricalEndLift (s, t)))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω p hH hHs (hJe 0) hJend hJt he he_inj hnd
  have hr (k : ℕ) := reading p hH hHs (hJe k) (hu k) (hfl k)
  -- Beyond the height `T₁ = max T₀ 2` the readings are Floer cylinders of the end data.
  set T₁ := max T₀ 2
  -- The limit along the end is the level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn
      (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s + T₁, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
      he he_inj hde hc hJc hiso (u := fun k ↦ u k ∘ realChart positive.cylindricalEndLift)
      (σ' := fun _ ↦ T₁) (fun k ↦ (hr k).1.contMDiffOn) (fun k s _ ↦ (hr k).2.1 s)
      (fun k z hz ↦ (hr k).2.2 z (le_of_lt hz.1)) (fun δ hδ ↦ ?_) hux
      (g' := fun z ↦ v (realChart positive.cylindricalEndLift (z.1 + T₁, z.2)))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv)
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ - T₁, by simpa only [add_sub_cancel] using hρ⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

end TauCeti.SmoothTwoForm.IsNondegenerate
