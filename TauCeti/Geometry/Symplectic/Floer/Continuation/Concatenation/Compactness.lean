/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Concatenation.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cylinder.Neck.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.Continuation.Reflection
import TauCeti.Geometry.Symplectic.Floer.Cylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift
import TauCeti.Topology.MetricSpace.DiagonalHeights
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of continuation cylinders for long concatenations

Let `(V, ω)` be a finite-dimensional symplectic vector space and `B` a compact subset. Let
`(J₁, H₁)` be a homotopy of Floer data from `(J₋, H₋)` to `(J, H)` and `(J₂, H₂)` one from `(J, H)`
to `(J₊, H₊)`, smooth, of period one in `t`, tamed by `ω` on `B` and constant in `s` for `|s| ≥ S`.
This file describes the limits, as `R → ∞`, of continuation cylinders in `B` for the concatenated
data `(H₁ #_R H₂, J₁ #_R J₂)` (`TauCeti.Floer.concatHomotopy`), which on the neck `|s| ≤ R - S` are
those of `(J, H)`.

* **Energy.** The cylinders from an orbit `x` of `H₋` to an orbit `z` of `H₊` have energy at most a
  constant that does not depend on `R`
  (`TauCeti.SymplecticForm.`
  `exists_forall_connectingCylinderSet_concatHomotopy_subset_floerCylinderSet`): the energy is the
  difference of the actions of `z` and `x` minus the integral of `∂_s (H₁ #_R H₂)`, which vanishes
  outside translates of two fixed compact sets.
* **Limits.** Floer cylinders for data that become equal to fixed data on every compact set
  subconverge to a Floer cylinder for these (`TauCeti.SymplecticForm.`
  `exists_subseq_tendstoLocallyUniformly_of_eventually_eq_of_mem_floerCylinderSet`).
  So the translates by `R` and by `-R` of the cylinders subconverge to a continuation cylinder `u`
  of `(J₁, H₁)` and a continuation cylinder `v` of `(J₂, H₂)`.
* **Breaking.** On the neck the cylinders are Floer necks of `(J, H)`
  (`TauCeti.SymplecticForm.isFloerNeck_of_mem_floerCylinderSet_concatHomotopy`). When the orbits of
  the three Hamiltonians in `B` are nondegenerate, the positive end of `u` is joined to the negative
  end of `v` by a finite chain of connecting trajectories of `(J, H)`. In the same way `x` is joined
  to the negative end of `u`, and the positive end of `v` to `z`
  (`TauCeti.SymplecticForm.`
  `exists_subseq_tendstoLocallyUniformly_of_mem_connectingCylinderSet_concatHomotopy`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 3.4, on the composition of continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the composition of continuation maps.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {B : Set V}

section Limit

/-- **Floer cylinders for data that become constant on compact sets.** Let `(J, H)` be smooth and
let `J` be tamed by `ω` on the compact set `B`. Let `w_n` be Floer cylinders in `B` of energy at
most `E` for data `(J_n, H_n)`, with `H_n` of period one in `t`, that agree with `(J, H)` on
`(-r, r) × ℝ` for large `n`, for every `r`. Then a subsequence of the `w_n` converges in `C¹`,
locally uniformly, to a Floer cylinder in `B` of energy at most `E` for `(J, H)`. -/
theorem exists_subseq_tendstoLocallyUniformly_of_eventually_eq_of_mem_floerCylinderSet
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
    {J' : ℕ → ℝ × ℝ → V → AlmostComplexStructure V} {H' : ℕ → ℝ × ℝ → V → ℝ} {E : ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
    (hH'per : ∀ n s t, H' n (s, t + 1) = H' n (s, t))
    (heq : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ z : ℝ × ℝ, |z.1| < r → J' n z = J z ∧ H' n z = H z)
    {w : ℕ → ℝ × ℝ → V}
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J' n) (fun _ _ ↦ 0) (H' n) B E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E,
      TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop := by
  set U : ℕ → Set (ℝ × ℝ) := fun j ↦ Ioo (-(j : ℝ)) j ×ˢ Ioo (-(j : ℝ)) j
  have hU : ⋃ j, U j = univ := iUnion_eq_univ_iff.2 fun z ↦ by
    obtain ⟨j, hj⟩ := exists_nat_gt ‖z‖
    exact ⟨j, abs_lt.1 ((norm_fst_le z).trans_lt hj), abs_lt.1 ((norm_snd_le z).trans_lt hj)⟩
  have hmono : Monotone U := fun i j hij ↦ by
    have h : (i : ℝ) ≤ j := mod_cast hij
    exact prod_mono (Ioo_subset_Ioo (by linarith) h) (Ioo_subset_Ioo (by linarith) h)
  have hdata (j : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ U j, J' n z = J z ∧ H' n z = H z :=
    (heq j).mono fun n hn z hz ↦ hn z (abs_lt.2 hz.1)
  -- For large `n` the energy density over `U_j` is that for the data `(J_n, H_n)`.
  have hE (j : ℕ) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) (hTU : T ⊆ U j) : ∀ᶠ n in atTop,
      ∫⁻ z in T, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H (w n) z) =
        ∫⁻ z in T, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (H' n) (w n) z) :=
    (hdata j).mono fun n hn ↦ setLIntegral_congr_fun hT fun z hz ↦ by
      rw [ω.floerEnergyDensity_congr_perturbation (w n) rfl (hn z (hTU hz)).2]
  have hUm (j : ℕ) : MeasurableSet (U j) := measurableSet_Ioo.prod measurableSet_Ioo
  obtain ⟨φ, v, hφ, hv, hvB, hvF, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_iUnion (U := U) (Ks := fun _ _ ↦ 0) (Kt := H)
      (J := J) (fun j ↦ isOpen_Ioo.prod isOpen_Ioo) hmono hB contDiffOn_const hH.contDiffOn
      hJ.contDiffOn (fun z _ ↦ hJt z) (u := w)
      (fun j ↦ .of_forall fun n ↦ (contDiff_of_mem_floerCylinderSet (n := 1) (hw n)).contDiffOn)
      (fun j ↦ .of_forall fun n z _ ↦ mem_of_mem_floerCylinderSet (hw n) z)
      (fun j ↦ (hdata j).mono fun n hn z hz ↦ by
        rw [← (hn z hz).1, ω.perturbedFDeriv_congr (w n) rfl (hn z hz).2.symm]
        exact isComplexLinearMap_of_mem_floerCylinderSet (hw n) z)
      (E := fun j ↦ (2 * j : ℕ) * E) fun j ↦ (hE j (hUm j) subset_rfl).mono fun n hn ↦ by
        rw [hn]
        refine setLIntegral_floerEnergyDensity_le_natCast_mul_of_mem_floerCylinderSet
          (fun _ _ ↦ rfl) (hH'per n) (hw n) measurableSet_Ioo (n := -j) fun t ht ↦ ?_
        push_cast
        exact ⟨ht.1.le, by linarith [ht.2]⟩
  rw [hU] at hv hvB hvF hvE hconv hdconv
  rw [tendstoLocallyUniformlyOn_univ] at hconv hdconv
  refine ⟨φ, hφ, v, mem_floerCylinderSet.2 ⟨contDiffOn_univ.1 hv, fun s t ↦ ?_,
    fun z ↦ hvB (mem_univ z), fun z ↦ hvF z (mem_univ z), ?_⟩, hconv, hdconv⟩
  · exact tendsto_nhds_unique (hconv.tendsto_at (s, t + 1)) ((hconv.tendsto_at (s, t)).congr
      fun n ↦ (periodic_of_mem_floerCylinderSet (hw _) s t).symm)
  · have hS : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
      MeasurableSet.univ.prod measurableSet_Icc
    refine hvE _ (subset_univ _) hS _ fun j ↦
      (hE j (hS.inter (hUm j)) inter_subset_right).mono fun n hn ↦ ?_
    rw [hn]
    exact (lintegral_mono_set inter_subset_left).trans
      (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet (hw n))

end Limit

section Chains

variable {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {S E : ℝ} {R : ℕ → ℝ} {L : ℝ≥0}
  {w : ℕ → ℝ × ℝ → V} {u v : ℝ × ℝ → V}
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hB : IsCompact B) (hJt : ∀ t, ∀ x ∈ B, ω.Tames (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))

include hH hHper hJ hJper hB hJt hL hnd

/-- Floer necks over `(S - R_n, R_n - S)` with `R_n → ∞`, whose translates to the lower end converge
to a cylinder with positive end `y`, and whose translates to the upper end converge to a cylinder
with negative end `y'`, break into a chain from `y` to `y'`. -/
private theorem reflTransGen_of_isFloerNeck
    (hw : ∀ n, ω.IsFloerNeck H J B E (Ioo (S - R n) (R n - S)) (w n)) (hR : Tendsto R atTop atTop)
    (y y' : ω.periodicOrbitsIn H B)
    (hwu : ∀ s, Tendsto (fun n ↦ w n (s - R n, 0)) atTop (𝓝 (u (s, 0))))
    (hAwu : ∀ s, Tendsto (fun n ↦ ω.hamiltonianAction H fun t ↦ w n (s - R n, t)) atTop
      (𝓝 (ω.hamiltonianAction H fun t ↦ u (s, t))))
    (hwv : ∀ s, Tendsto (fun n ↦ w n (s + R n, 0)) atTop (𝓝 (v (s, 0))))
    (hAwv : ∀ s, Tendsto (fun n ↦ ω.hamiltonianAction H fun t ↦ w n (s + R n, t)) atTop
      (𝓝 (ω.hamiltonianAction H fun t ↦ v (s, t))))
    (huy : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (y.val 0)))
    (hAuy : Tendsto (fun s ↦ ω.hamiltonianAction H fun t ↦ u (s, t)) atTop
      (𝓝 (ω.hamiltonianAction H y.val)))
    (hvy : Tendsto (fun s ↦ v (s, 0)) atBot (𝓝 (y'.val 0)))
    (hAvy : Tendsto (fun s ↦ ω.hamiltonianAction H fun t ↦ v (s, t)) atBot
      (𝓝 (ω.hamiltonianAction H y'.val))) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) y.val y'.val := by
  have hmono (n : ℕ) := (hw n).monotoneOn_hamiltonianAction isOpen_Ioo (hH.of_le (by simp)) hJt
  -- Heights `ρ_n - R_n` at which the necks are close to `y`, and `R_n - ρ'_n` close to `y'`.
  obtain ⟨ρ, hρ, hRρ, hρy, hAρ⟩ := exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add
    (b := S) hR (fun s _ ↦ hwu s) (fun s _ ↦ hAwu s)
    (by
      filter_upwards [hR.eventually_ge_atTop S] with n hn s hs s' hs' hss'
      exact hmono n ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (by linarith)) huy hAuy
  obtain ⟨ρ', hρ', hRρ', hρy', hAρ'⟩ := exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add
    (b := S) hR (fun s _ ↦ hwv (-s)) (fun s _ ↦ (hAwv (-s)).neg)
    (by
      filter_upwards [hR.eventually_ge_atTop S] with n hn s hs s' hs' hss'
      exact neg_le_neg (hmono n ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)))
    (hvy.comp tendsto_neg_atTop_atBot) (hAvy.comp tendsto_neg_atTop_atBot).neg
  have hAy (r : ℝ) : Tendsto (fun n ↦ ω.hamiltonianAction H fun t ↦ w n (ρ n - R n + r, t)) atTop
      (𝓝 (ω.hamiltonianAction H y.val)) :=
    (hAρ r).congr fun n ↦ by simp only [add_sub_right_comm]
  have hAy' (r : ℝ) : Tendsto (fun n ↦ ω.hamiltonianAction H fun t ↦ w n (-ρ' n + R n + r, t))
      atTop (𝓝 (ω.hamiltonianAction H y'.val)) := by
    simpa only [neg_neg, neg_add_rev, add_right_comm, add_comm, add_left_comm] using (hAρ' (-r)).neg
  have hτ (r : ℝ) : ∀ᶠ n in atTop, ρ n - R n + r ∈ Ioo (S - R n) (R n - S) := by
    filter_upwards [hρ.eventually_gt_atTop (S - r), hRρ.eventually_gt_atTop (r + S),
      hR.eventually_ge_atTop 0] with n h₁ h₂ h₃
    exact ⟨by linarith, by linarith⟩
  have hσ (r : ℝ) : ∀ᶠ n in atTop, -ρ' n + R n + r ∈ Ioo (S - R n) (R n - S) := by
    filter_upwards [hρ'.eventually_gt_atTop (S + r), hRρ'.eventually_gt_atTop (S - r),
      hR.eventually_ge_atTop 0] with n h₁ h₂ h₃
    exact ⟨by linarith, by linarith⟩
  refine IsFloerNeck.reflTransGen_isActionIncreasingConnection hH hHper hJ hJper hB hJt hL hnd
    (fun _ ↦ isOpen_Ioo) hw (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
    (periodicOrbitsIn.apply_mem y) hτ hρy hAy (periodicOrbitsIn.periodic y')
    (periodicOrbitsIn.hasDerivAt y') (periodicOrbitsIn.apply_mem y') hσ hρy' hAy'
    (le_of_tendsto_of_tendsto (hAy 0) (hAy' 0) ?_)
  filter_upwards [hτ 0, hσ 0, hRρ.eventually_ge_atTop 0, hRρ'.eventually_ge_atTop 0]
    with n h₁ h₂ h₃ h₄
  exact hmono n h₁ h₂ (by linarith)

/-- Floer cylinders whose data have the positive end data `(J, H)` beyond `R_n + S`, all with the
end `x` at `+∞`, whose translates by `R_n` converge to a cylinder `v` with the end `y`: they break
into a chain from `y` to `x`. -/
private theorem reflTransGen_of_mem_floerCylinderSet_end {J₂ : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks₂ Kt₂ : ℝ × ℝ → V → ℝ} {J' : ℕ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks' Kt' : ℕ → ℝ × ℝ → V → ℝ} {Jm Jm' : ℝ → V → AlmostComplexStructure V} {Hm Hm' : ℝ → V → ℝ}
    {u₀ u₀' : ℝ × ℝ → V} (hcyl₂ : IsCylindricalNearEnds J₂ Ks₂ Kt₂ Jm J Hm H S u₀)
    (hcyl' : ∀ n, IsCylindricalNearEnds (J' n) (Ks' n) (Kt' n) Jm' J Hm' H (R n + S) u₀')
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J' n) (Ks' n) (Kt' n) B E) {x y : ℝ → V}
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atTop)
    (hv : v ∈ ω.floerCylinderSet J₂ Ks₂ Kt₂ B E)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop)
    (hlim : TendstoLocallyUniformly (fun n z ↦ w n (z + (R n, 0))) v atTop)
    (hdlim : TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w n) (z + (R n, 0))) (fderiv ℝ v)
      atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) y x := by
  have hvc := isFloerHalfCylinder_of_mem_floerCylinderSet hcyl₂ hv hvy
  have hw' (n : ℕ) : ω.IsFloerHalfCylinder H J B E S x fun z ↦ w n (z + (R n, 0)) := by
    simpa only [add_sub_cancel_left] using (isFloerHalfCylinder_of_mem_floerCylinderSet (hcyl' n)
      (hw n) (hwx n)).comp_add_right (R n)
  have hH1 : ContDiff ℝ 1 (uncurry H) := hH.of_le (by simp)
  refine reflTransGen_isActionIncreasingConnection_of_tendsto hH hHper hJ hJper hB hJt hL hnd hw'
    (v := v) hvc.end_periodic (hvc.end_hasDerivAt hH1 hHper hJ.continuous hB hJt hJper)
    (hvc.end_mem hB.isClosed) (fun s _ ↦ hlim.tendsto_at (s, 0)) (fun s _ ↦ ?_) (hvy.tendsto_at 0)
    (hvc.tendsto_hamiltonianAction hH1 hHper hJ.continuous hB hJt hJper)
  refine ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
    (.of_forall fun n ↦ ?_) (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim ?_ s
  · exact (contDiff_of_mem_floerCylinderSet (n := 1) (hw n)).comp (by fun_prop)
  · exact hdlim.congr fun n z ↦ (fderiv_comp_add_right _).symm

/-- The counterpart at the negative end: Floer cylinders whose data have the negative end data
`(J, H)` below `-(R_n + S)`, all with the end `x` at `-∞`, whose translates by `-R_n` converge to a
cylinder `v` with the end `y`, break into a chain from `x` to `y`. -/
private theorem reflTransGen_of_mem_floerCylinderSet_start
    {J₂ : ℝ × ℝ → V → AlmostComplexStructure V} {Ks₂ Kt₂ : ℝ × ℝ → V → ℝ}
    {J' : ℕ → ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℕ → ℝ × ℝ → V → ℝ}
    {Jp Jp' : ℝ → V → AlmostComplexStructure V} {Hp Hp' : ℝ → V → ℝ} {u₀ u₀' : ℝ × ℝ → V}
    (hcyl₂ : IsCylindricalNearEnds J₂ Ks₂ Kt₂ J Jp H Hp S u₀)
    (hKs₂ : ∀ s t, Ks₂ (s, t + 1) = Ks₂ (s, t)) (hKt₂ : ∀ s t, Kt₂ (s, t + 1) = Kt₂ (s, t))
    (hcyl' : ∀ n, IsCylindricalNearEnds (J' n) (Ks' n) (Kt' n) J Jp' H Hp' (R n + S) u₀')
    (hKs' : ∀ n s t, Ks' n (s, t + 1) = Ks' n (s, t))
    (hKt' : ∀ n s t, Kt' n (s, t + 1) = Kt' n (s, t))
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J' n) (Ks' n) (Kt' n) B E) {x y : ℝ → V}
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hv : v ∈ ω.floerCylinderSet J₂ Ks₂ Kt₂ B E)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot)
    (hlim : TendstoLocallyUniformly (fun n z ↦ w n (z - (R n, 0))) v atTop)
    (hdlim : TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w n) (z - (R n, 0))) (fderiv ℝ v)
      atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) x y := by
  have hneg (n : ℕ) (ζ : ℝ × ℝ) : -(ζ + (R n, 0)) = -ζ - (R n, 0) := by abel
  have hd (f : ℝ × ℝ → V) (ζ : ℝ × ℝ) : fderiv ℝ (fun ζ ↦ f (-ζ)) ζ = -fderiv ℝ f (-ζ) :=
    fderiv_comp_neg f ζ
  -- The reflected cylinders have the reversed negative end as their positive end.
  refine (reflTransGen_isActionIncreasingConnection_comp_neg_iff hHper).1
    (reflTransGen_of_mem_floerCylinderSet_end (J := fun t ↦ J (-t)) (w := fun n ζ ↦ w n (-ζ))
      (v := fun ζ ↦ v (-ζ)) (R := R) hH.uncurry_neg_comp_neg
      ((Periodic.comp_neg hHper).comp Neg.neg) (hJ.comp (contDiff_fst.neg.prodMk contDiff_snd))
      (Periodic.comp_neg hJper) hB (fun t ↦ hJt (-t))
      (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL)
      (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL _
        (hH.of_le (by simp)) hHper hnd)
      hcyl₂.comp_neg (fun n ↦ (hcyl' n).comp_neg)
      (fun n ↦ comp_neg_mem_floerCylinderSet (hKs' n) (hKt' n) (hw n))
      (fun n ↦ tendstoUniformly_atBot_iff_atTop_comp_neg.1 (hwx n))
      (comp_neg_mem_floerCylinderSet hKs₂ hKt₂ hv)
      (tendstoUniformly_atBot_iff_atTop_comp_neg.1 hvy)
      ((hlim.comp _ continuous_neg).congr fun n ζ ↦ by simp only [comp_apply, hneg]) ?_)
  simp only [funext (hd _), hneg]
  exact (hdlim.comp _ continuous_neg).neg

end Chains

section Concat

variable {J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V} {H₁ H₂ : ℝ × ℝ → V → ℝ}
  {Jm J Jp : ℝ → V → AlmostComplexStructure V} {Hm H Hp : ℝ → V → ℝ} {S : ℝ} {w₁ w₂ : ℝ × ℝ → V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- If a homotopy of Hamiltonians is constant outside `[-S, S]`, the function `-∂_s H` is bounded on
`ℝ × [0, 1]` and over a compact set by a nonnegative integrable function. -/
private theorem exists_integrable_neg_fderiv_le [NormedSpace ℝ V] {K : ℝ × ℝ → V → ℝ}
    {Km Kp : ℝ → V → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) (uncurry K))
    (hKm : ∀ z : ℝ × ℝ, z.1 ≤ -S → K z = Km z.2) (hKp : ∀ z : ℝ × ℝ, S ≤ z.1 → K z = Kp z.2)
    (hB : IsCompact B) :
    ∃ b : ℝ × ℝ → ℝ, Integrable b ∧ (∀ z, 0 ≤ b z) ∧ ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      ∀ x ∈ B, -fderiv ℝ (fun w ↦ K w x) z stdComplexLineReal ≤ b z := by
  have hcont := (((hK.of_le (m := 0 + 1) (by simp)).contDiffOn (s := univ)).fderiv_partial_of_isOpen
    isOpen_univ).continuousOn.clm_apply (continuousOn_const (c := stdComplexLineReal))
  have hQ : IsCompact (Icc (-S) S ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨c, hc⟩ := (hQ.prod hB).exists_bound_of_continuousOn (hcont.mono (subset_univ _))
  refine ⟨(Icc (-S) S ×ˢ Icc (0 : ℝ) 1).indicator fun _ ↦ |c|,
    (integrable_indicator_iff hQ.measurableSet).2 (continuousOn_const.integrableOn_compact hQ),
    indicator_nonneg fun _ _ ↦ abs_nonneg c, fun z hz x hx ↦ ?_⟩
  by_cases h : z.1 ∈ Icc (-S) S
  · rw [indicator_of_mem (show z ∈ Icc (-S) S ×ˢ Icc (0 : ℝ) 1 from ⟨h, hz⟩)]
    exact ((neg_le_abs _).trans (hc (z, x) ⟨⟨h, hz⟩, hx⟩)).trans (le_abs_self c)
  · rw [indicator_of_notMem (fun h' : z ∈ Icc (-S) S ×ˢ Icc (0 : ℝ) 1 ↦ h h'.1),
      fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc (fun s hs t ↦ hKm (s, t) hs)
      (fun s hs t ↦ hKp (s, t) hs) x h, neg_zero]

variable (hcyl₁ : IsCylindricalNearEnds J₁ (fun _ _ ↦ 0) H₁ Jm J Hm H S w₁)
  (hcyl₂ : IsCylindricalNearEnds J₂ (fun _ _ ↦ 0) H₂ J Jp H Hp S w₂)
  (hH₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₁)) (hH₂ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₂))
  (hJ₁ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJ₂ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hH₁per : ∀ s t, H₁ (s, t + 1) = H₁ (s, t)) (hH₂per : ∀ s t, H₂ (s, t + 1) = H₂ (s, t))
  (hB : IsCompact B) (hJ₁t : ∀ z, ∀ y ∈ B, ω.Tames (J₁ z y)) (hJ₂t : ∀ z, ∀ y ∈ B, ω.Tames (J₂ z y))

include hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hB hJ₁t hJ₂t

/-- **The energy of the continuation cylinders of a concatenation is bounded uniformly in `R`.** Let
`(J₁, H₁)` and `(J₂, H₂)` be homotopies of Floer data from `(J₋, H₋)` to `(J, H)` and from `(J, H)`
to `(J₊, H₊)`, smooth, tamed by `ω` on the compact set `B`, with Hamiltonians of period one in `t`,
and constant in `s` for `|s| ≥ S`. For solutions `x` and `z` of the Hamiltonian equations of `H₋`
and `H₊` there is a number `E` such that, for all `R > |S|`, the continuation cylinders in `B` from
`x` to `z` for the data `(H₁ #_R H₂, J₁ #_R J₂)` have energy at most `E`. -/
theorem exists_forall_connectingCylinderSet_concatHomotopy_subset_floerCylinderSet {x z : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hz : ∀ t, HasDerivAt z (ω.hamiltonianVectorField (Hp t) (z t)) t) :
    ∃ E, ∀ R, |S| < R → ω.connectingCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0)
        (concatHomotopy H₁ H₂ R) B x z ⊆
      ω.floerCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0) (concatHomotopy H₁ H₂ R) B E := by
  obtain ⟨b₁, hb₁, hb₁0, hHb₁⟩ := exists_integrable_neg_fderiv_le hH₁
    hcyl₁.hamiltonianT_eq_of_le_neg hcyl₁.hamiltonianT_eq_of_le hB
  obtain ⟨b₂, hb₂, hb₂0, hHb₂⟩ := exists_integrable_neg_fderiv_le hH₂
    hcyl₂.hamiltonianT_eq_of_le_neg hcyl₂.hamiltonianT_eq_of_le hB
  refine ⟨ω.hamiltonianAction Hp z - ω.hamiltonianAction Hm x + ((∫ ζ, b₁ ζ) + ∫ ζ, b₂ ζ),
    fun R hR ↦ ?_⟩
  have hSR := (abs_lt.1 hR).2
  have hcyl := hcyl₁.concat hcyl₂ (hJ₁.of_le (by simp)) contDiff_const (hH₁.of_le (by simp))
    (hJ₂.of_le (by simp)) contDiff_const (hH₂.of_le (by simp)) hR w₁
  rw [concatHomotopy_const] at hcyl
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
  have hb₁' : Integrable fun ζ ↦ b₁ (ζ + (R, 0)) := hb₁.comp_add_right _
  have hb₂' : Integrable fun ζ ↦ b₂ (ζ - (R, 0)) := hb₂.comp_sub_right _
  refine (connectingCylinderSet_subset_floerCylinderSet hcyl
    (hcyl₁.contDiff_concatHomotopy_hamiltonianT hcyl₂ hH₁ hH₂ hSR)
    (hcyl₁.contDiff_concatHomotopy_almostComplex hcyl₂ hJ₁ hJ₂ hSR)
    (concatHomotopy_add_one hH₁per hH₂per) hB
    (concatHomotopy_induction (P := fun j : V → AlmostComplexStructure V ↦ ∀ y ∈ B, ω.Tames (j y))
      hJ₁t hJ₂t R) hx hz (b := fun ζ ↦ b₁ (ζ + (R, 0)) + b₂ (ζ - (R, 0)))
    (hb₁'.add hb₂').integrableOn fun ζ hζ y hy ↦ ?_).trans
    (floerCylinderSet_mono subset_rfl ?_)
  · -- Near `ζ` the concatenation is a translate of one of the two homotopies.
    rcases lt_or_ge ζ.1 (R - S) with h | h
    · have hev : (fun w ↦ concatHomotopy H₁ H₂ R w y) =ᶠ[𝓝 ζ] fun w ↦ H₁ (w + (R, 0)) y :=
        ((continuous_fst.tendsto ζ).eventually_lt_const h).mono fun w hw ↦ congrFun
          (concatHomotopy_of_le_sub hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg
            hw.le) y
      rw [hev.fderiv_eq, fderiv_comp_add_right (f := fun w ↦ H₁ w y)]
      linarith [hHb₁ (ζ + (R, 0)) (by simpa using hζ.2) y hy, hb₂0 (ζ - (R, 0))]
    · have h' : -(R - S) < ζ.1 := by linarith
      have hev : (fun w ↦ concatHomotopy H₁ H₂ R w y) =ᶠ[𝓝 ζ] fun w ↦ H₂ (w - (R, 0)) y :=
        ((continuous_fst.tendsto ζ).eventually_const_lt h').mono fun w hw ↦ congrFun
          (concatHomotopy_of_neg_sub_le hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg
            hw.le) y
      rw [hev.fderiv_eq, fderiv_comp_sub (f := fun w ↦ H₂ w y)]
      linarith [hHb₂ (ζ - (R, 0)) (by simpa using hζ.2) y hy, hb₁0 (ζ + (R, 0))]
  · gcongr
    refine (setIntegral_le_integral (hb₁'.add hb₂')
      (.of_forall fun ζ ↦ add_nonneg (hb₁0 _) (hb₂0 _))).trans_eq ?_
    rw [integral_add' hb₁' hb₂', integral_add_right_eq_self b₁, integral_sub_right_eq_self b₂]

/-- Cylinders of bounded energy for longer and longer concatenations converge, near the two
homotopies and along a subsequence, to a cylinder for each. -/
private theorem exists_subseq_tendstoLocallyUniformly_of_mem_floerCylinderSet_concatHomotopy
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {w : ℕ → ℝ × ℝ → V} {E : ℝ}
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (concatHomotopy J₁ J₂ (R n)) (fun _ _ ↦ 0)
      (concatHomotopy H₁ H₂ (R n)) B E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ ω.floerCylinderSet J₁ (fun _ _ ↦ 0) H₁ B E,
      ∃ v ∈ ω.floerCylinderSet J₂ (fun _ _ ↦ 0) H₂ B E,
        TendstoLocallyUniformly (fun n z ↦ w (φ n) (z - (R (φ n), 0))) u atTop ∧
        TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z - (R (φ n), 0))) (fderiv ℝ u)
          atTop ∧
        TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (R (φ n), 0))) v atTop ∧
        TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (R (φ n), 0))) (fderiv ℝ v)
          atTop := by
  have hneg (a : ℝ) (z : ℝ × ℝ) : z + (-a, 0) = z - (a, 0) := by ext <;> simp [sub_eq_add_neg]
  have hper (r a : ℝ) (s t : ℝ) : concatHomotopy H₁ H₂ r ((s, t + 1) + (a, 0)) =
      concatHomotopy H₁ H₂ r ((s, t) + (a, 0)) := by
    simpa using concatHomotopy_add_one hH₁per hH₂per (R := r) (s + a) t
  obtain ⟨φ, hφ, u, hu, hwu, hdwu⟩ :=
    exists_subseq_tendstoLocallyUniformly_of_eventually_eq_of_mem_floerCylinderSet hH₁ hJ₁ hB hJ₁t
      (fun n ↦ hper (R n) (-R n)) (fun r ↦
        (hR.eventually_ge_atTop (r + |S|)).mono fun n hn z hz ↦ by
        have h : (z + (-R n, 0)).1 ≤ R n - S := by
          simp only [Prod.fst_add]
          linarith [(abs_lt.1 hz).2, le_abs_self S, (abs_nonneg _).trans_lt hz, abs_nonneg S]
        rw [concatHomotopy_of_le_sub hcyl₁.almostComplex_eq_of_le hcyl₂.almostComplex_eq_of_le_neg
          h, concatHomotopy_of_le_sub hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg h,
          hneg, sub_add_cancel]
        exact ⟨rfl, rfl⟩) fun n ↦ comp_add_mem_floerCylinderSet (hw n) (-R n)
  obtain ⟨ψ, hψ, v, hv, hwv, hdwv⟩ :=
    exists_subseq_tendstoLocallyUniformly_of_eventually_eq_of_mem_floerCylinderSet hH₂ hJ₂ hB hJ₂t
      (fun n ↦ hper (R (φ n)) (R (φ n))) (fun r ↦
        ((hR.comp hφ.tendsto_atTop).eventually_ge_atTop (r + |S|)).mono fun n hn z hz ↦ by
        have h : -(R (φ n) - S) ≤ (z + (R (φ n), 0)).1 := by
          simp only [Prod.fst_add]
          linarith [(abs_lt.1 hz).1, le_abs_self S, (abs_nonneg _).trans_lt hz, abs_nonneg S,
            show r + |S| ≤ R (φ n) from hn]
        rw [concatHomotopy_of_neg_sub_le hcyl₁.almostComplex_eq_of_le
          hcyl₂.almostComplex_eq_of_le_neg h, concatHomotopy_of_neg_sub_le
          hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg h]
        simp) fun n ↦ comp_add_mem_floerCylinderSet (hw (φ n)) (R (φ n))
  simp only [hneg] at hwu hdwu
  replace hdwu := hdwu.congr fun n z ↦ fderiv_comp_sub (f := w (φ n)) (x := z) (R (φ n), 0)
  exact ⟨φ ∘ ψ, hφ.comp hψ, u, hu, v, hv, hwu.comp_tendsto hψ.tendsto_atTop,
    hdwu.comp_tendsto hψ.tendsto_atTop, hwv, hdwv.congr fun n z ↦ fderiv_comp_add_right _⟩

omit hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hB hJ₁t hJ₂t in
/-- A Floer cylinder for the concatenated data `(H₁ #_R H₂, J₁ #_R J₂)`, with values in `B` and
energy at most `E`, is a Floer neck over `(S - R, R - S)` for the data `(J, H)` between the two
homotopies. -/
theorem isFloerNeck_of_mem_floerCylinderSet_concatHomotopy {R E : ℝ} {w : ℝ × ℝ → V}
    (hw : w ∈ ω.floerCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0) (concatHomotopy H₁ H₂ R)
      B E) :
    ω.IsFloerNeck H J B E (Ioo (S - R) (R - S)) w := by
  have hdata (ζ : ℝ × ℝ) (hζ : ζ.1 ∈ Ioo (S - R) (R - S)) :
      concatHomotopy J₁ J₂ R ζ = J ζ.2 ∧ concatHomotopy H₁ H₂ R ζ = H ζ.2 := by
    have h : S ≤ (ζ + (R, 0)).1 := by simp only [Prod.fst_add]; linarith [hζ.1]
    rw [concatHomotopy_of_le_sub hcyl₁.almostComplex_eq_of_le hcyl₂.almostComplex_eq_of_le_neg
      hζ.2.le, concatHomotopy_of_le_sub hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg
      hζ.2.le, hcyl₁.almostComplex_eq_of_le _ h, hcyl₁.hamiltonianT_eq_of_le _ h]
    simp
  refine ⟨(contDiff_of_mem_floerCylinderSet hw).contDiffOn,
    fun s _ ↦ periodic_of_mem_floerCylinderSet hw s, fun s _ t ↦ mem_of_mem_floerCylinderSet hw _,
    fun ζ hζ ↦ ?_, ?_⟩
  · rw [← (hdata ζ hζ.1).1, ω.perturbedFDeriv_congr w rfl (hdata ζ hζ.1).2.symm]
    exact isComplexLinearMap_of_mem_floerCylinderSet hw ζ
  · rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Icc) fun ζ hζ ↦ by
      rw [ω.floerEnergyDensity_congr_perturbation w rfl (hdata ζ hζ.1).2.symm]]
    exact (lintegral_mono_set (prod_mono (subset_univ _) le_rfl)).trans
      (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hw)

variable (hJ₁per : ∀ s t, J₁ (s, t + 1) = J₁ (s, t)) (hJ₂per : ∀ s t, J₂ (s, t + 1) = J₂ (s, t))
  {Lm L Lp : ℝ≥0} (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
include hJ₁per hJ₂per hndm hnd hndp

/-- The chains of trajectories that break off cylinders of bounded energy for longer and longer
concatenations. -/
private theorem reflTransGen_of_mem_floerCylinderSet_concatHomotopy
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRS : ∀ n, |S| < R n) {w : ℕ → ℝ × ℝ → V} {E : ℝ}
    {x x' : ω.periodicOrbitsIn Hm B} {y y' : ω.periodicOrbitsIn H B}
    {z z' : ω.periodicOrbitsIn Hp B}
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (concatHomotopy J₁ J₂ (R n)) (fun _ _ ↦ 0)
      (concatHomotopy H₁ H₂ (R n)) B E)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hwz : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) z atTop)
    {u v : ℝ × ℝ → V} (hu : u ∈ ω.floerCylinderSet J₁ (fun _ _ ↦ 0) H₁ B E)
    (hux' : TendstoUniformly (fun s t ↦ u (s, t)) x' atBot)
    (huy : TendstoUniformly (fun s t ↦ u (s, t)) y atTop)
    (hv : v ∈ ω.floerCylinderSet J₂ (fun _ _ ↦ 0) H₂ B E)
    (hvy' : TendstoUniformly (fun s t ↦ v (s, t)) y' atBot)
    (hvz' : TendstoUniformly (fun s t ↦ v (s, t)) z' atTop)
    (hwu : TendstoLocallyUniformly (fun n z ↦ w n (z - (R n, 0))) u atTop)
    (hdwu : TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w n) (z - (R n, 0))) (fderiv ℝ u) atTop)
    (hwv : TendstoLocallyUniformly (fun n z ↦ w n (z + (R n, 0))) v atTop)
    (hdwv : TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w n) (z + (R n, 0))) (fderiv ℝ v)
      atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) x.val x'.val ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) y.val y'.val ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) z'.val z.val := by
  have hcyl (n : ℕ) := hcyl₁.concat hcyl₂ (hJ₁.of_le (by simp)) contDiff_const
    (hH₁.of_le (by simp)) (hJ₂.of_le (by simp)) contDiff_const (hH₂.of_le (by simp)) (hRS n) w₁
  simp only [concatHomotopy_const] at hcyl
  obtain ⟨hJm, hHm⟩ := hcyl₁.contDiff_endData_neg hJ₁ hH₁
  obtain ⟨hJ, hH⟩ := hcyl₁.contDiff_endData_pos hJ₁ hH₁
  obtain ⟨hJp, hHp⟩ := hcyl₂.contDiff_endData_pos hJ₂ hH₂
  refine ⟨?_, ?_, ?_⟩
  · exact reflTransGen_of_mem_floerCylinderSet_start hHm (hcyl₁.periodic_hamiltonian_neg hH₁per) hJm
      (hcyl₁.periodic_almostComplex_neg hJ₁per) hB (hcyl₁.tames_almostComplex_neg hJ₁t) hLm hndm
      hcyl₁ (fun _ _ ↦ rfl) hH₁per hcyl (fun _ _ _ ↦ rfl)
      (fun _ ↦ concatHomotopy_add_one hH₁per hH₂per) hw hwx hu hux' hwu hdwu
  · have hw1 (n : ℕ) : ContDiff ℝ 1 (w n) := contDiff_of_mem_floerCylinderSet (hw n)
    have hu1 : ContDiff ℝ 1 u := contDiff_of_mem_floerCylinderSet hu
    have hv1 : ContDiff ℝ 1 v := contDiff_of_mem_floerCylinderSet hv
    simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero] at hwu hdwu
    refine reflTransGen_of_isFloerNeck hH (hcyl₁.periodic_hamiltonian_pos hH₁per) hJ
      (hcyl₁.periodic_almostComplex_pos hJ₁per) hB (hcyl₁.tames_almostComplex_pos hJ₁t) hL hnd
      (fun n ↦ isFloerNeck_of_mem_floerCylinderSet_concatHomotopy hcyl₁ hcyl₂ (hw n)) hR y y'
      (u := u) (v := v) (fun s ↦ by simpa [sub_eq_add_neg] using hwu.tendsto_at (s, 0))
      (fun s ↦ ω.tendsto_hamiltonianAction_comp_add hH.continuous (c := fun n ↦ -R n)
        (.of_forall fun n ↦ (hw1 n).contDiffOn) hu1 hwu hdwu)
      (fun s ↦ by simpa using hwv.tendsto_at (s, 0))
      (fun s ↦ ω.tendsto_hamiltonianAction_comp_add hH.continuous
        (.of_forall fun n ↦ (hw1 n).contDiffOn) hv1 hwv hdwv)
      (huy.tendsto_at 0) ?_ (hvy'.tendsto_at 0) ?_
    · exact tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl₁ contDiff_const hH₁ hJ₁
        (fun _ _ ↦ rfl) hH₁per hB hJ₁t hH hu (periodicOrbitsIn.hasDerivAt y) huy
    · exact tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl₂ contDiff_const hH₂ hJ₂
        (fun _ _ ↦ rfl) hH₂per hB hJ₂t hH hv (periodicOrbitsIn.hasDerivAt y') hvy'
  · exact reflTransGen_of_mem_floerCylinderSet_end hHp (hcyl₂.periodic_hamiltonian_pos hH₂per) hJp
      (hcyl₂.periodic_almostComplex_pos hJ₂per) hB (hcyl₂.tames_almostComplex_pos hJ₂t) hLp hndp
      hcyl₂ hcyl hw hwz hv hvz' hwv hdwv

/-- **Breaking of continuation cylinders for long concatenations.** Let `(J₁, H₁)` and `(J₂, H₂)` be
homotopies of Floer data from `(J₋, H₋)` to `(J, H)` and from `(J, H)` to `(J₊, H₊)`, smooth, of
period one in `t`, tamed by `ω` on the compact set `B`, and constant in `s` for `|s| ≥ S`. Let the
suspended vector fields of `H₋`, `H` and `H₊` be globally Lipschitz, and let their one-periodic
orbits in `B` be nondegenerate. Let `w_n` be continuation cylinders in `B` from `x` to `z` for the
concatenated data `(H₁ #_{R_n} H₂, J₁ #_{R_n} J₂)`, with `R_n → ∞`.

Then there are a subsequence, a continuation cylinder `u` of `(J₁, H₁)` from `x'` to `y` and a
continuation cylinder `v` of `(J₂, H₂)` from `y'` to `z'`, with values in `B`, such that along the
subsequence `w_n(s - R_n, t)` converges to `u` and `w_n(s + R_n, t)` to `v`, in `C¹` and locally
uniformly. Moreover `x` and `x'`, `y` and `y'`, and `z'` and `z` are joined by finite chains of
connecting trajectories in `B` for `(J₋, H₋)`, `(J, H)` and `(J₊, H₊)`, along each of which the
action increases strictly. -/
theorem exists_subseq_tendstoLocallyUniformly_of_mem_connectingCylinderSet_concatHomotopy
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B} {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {w : ℕ → ℝ × ℝ → V}
    (hw : ∀ n, w n ∈ ω.connectingCylinderSet (concatHomotopy J₁ J₂ (R n)) (fun _ _ ↦ 0)
      (concatHomotopy H₁ H₂ (R n)) B x z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (x' : ω.periodicOrbitsIn Hm B) (y y' : ω.periodicOrbitsIn H B)
      (z' : ω.periodicOrbitsIn Hp B),
      ∃ u ∈ ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ B x' y,
      ∃ v ∈ ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ B y' z',
        (TendstoLocallyUniformly (fun n ζ ↦ w (φ n) (ζ - (R (φ n), 0))) u atTop ∧
          TendstoLocallyUniformly (fun n ζ ↦ fderiv ℝ (w (φ n)) (ζ - (R (φ n), 0))) (fderiv ℝ u)
            atTop ∧
          TendstoLocallyUniformly (fun n ζ ↦ w (φ n) (ζ + (R (φ n), 0))) v atTop ∧
          TendstoLocallyUniformly (fun n ζ ↦ fderiv ℝ (w (φ n)) (ζ + (R (φ n), 0))) (fderiv ℝ v)
            atTop) ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) x.val x'.val ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) y.val y'.val ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) z'.val z.val := by
  obtain ⟨E, hE⟩ := exists_forall_connectingCylinderSet_concatHomotopy_subset_floerCylinderSet hcyl₁
    hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hB hJ₁t hJ₂t (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt z)
  -- Only the cylinders with `|S| < R_n` matter.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.eventually_gt_atTop |S|)
  have hRN (n : ℕ) : |S| < R (n + N) := hN _ (Nat.le_add_left N n)
  have hR' : Tendsto (fun n ↦ R (n + N)) atTop atTop := hR.comp (tendsto_add_atTop_nat N)
  obtain ⟨φ, hφ, u, hu, v, hv, hwu, hdwu, hwv, hdwv⟩ :=
    exists_subseq_tendstoLocallyUniformly_of_mem_floerCylinderSet_concatHomotopy hcyl₁ hcyl₂ hH₁ hH₂
      hJ₁ hJ₂ hH₁per hH₂per hB hJ₁t hJ₂t hR' fun n ↦ hE _ (hRN n) (hw (n + N))
  obtain ⟨x', hx'p, hx', hx'B, hux'⟩ :=
    exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet
      hcyl₁ contDiff_const hH₁ hJ₁ (fun _ _ ↦ rfl) hH₁per hJ₁per hB hJ₁t hLm hndm hu
  obtain ⟨y, hyp, hy, hyB, huy⟩ := exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet
    hcyl₁ contDiff_const hH₁ hJ₁ (fun _ _ ↦ rfl) hH₁per hJ₁per hB hJ₁t hL hnd hu
  obtain ⟨y', hy'p, hy', hy'B, hvy'⟩ :=
    exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet
      hcyl₂ contDiff_const hH₂ hJ₂ (fun _ _ ↦ rfl) hH₂per hJ₂per hB hJ₂t hL hnd hv
  obtain ⟨z', hz'p, hz', hz'B, hvz'⟩ :=
    exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet
      hcyl₂ contDiff_const hH₂ hJ₂ (fun _ _ ↦ rfl) hH₂per hJ₂per hB hJ₂t hLp hndp hv
  exact ⟨fun n ↦ φ n + N, fun _ _ h ↦ Nat.add_lt_add_right (hφ h) N,
    ⟨x', mem_periodicOrbitsIn.2 ⟨hx'p, hx', hx'B⟩⟩, ⟨y, mem_periodicOrbitsIn.2 ⟨hyp, hy, hyB⟩⟩,
    ⟨y', mem_periodicOrbitsIn.2 ⟨hy'p, hy', hy'B⟩⟩, ⟨z', mem_periodicOrbitsIn.2 ⟨hz'p, hz', hz'B⟩⟩,
    u, mem_connectingCylinderSet.2 ⟨⟨E, hu⟩, hux', huy⟩,
    v, mem_connectingCylinderSet.2 ⟨⟨E, hv⟩, hvy', hvz'⟩, ⟨hwu, hdwu, hwv, hdwv⟩,
    reflTransGen_of_mem_floerCylinderSet_concatHomotopy hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hB
      hJ₁t hJ₂t hJ₁per hJ₂per hLm hL hLp hndm hnd hndp (hR'.comp hφ.tendsto_atTop) (fun n ↦ hRN _)
      (fun n ↦ hE _ (hRN _) (hw _)) (fun n ↦ (mem_connectingCylinderSet.1 (hw _)).2.1)
      (fun n ↦ (mem_connectingCylinderSet.1 (hw _)).2.2) hu hux' huy hv hvy'
      hvz' hwu hdwu hwv hdwv⟩

end Concat

end TauCeti.SymplecticForm
