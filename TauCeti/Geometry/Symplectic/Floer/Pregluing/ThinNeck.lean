/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Thin necks of Floer cylinders converging to a broken trajectory

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H` a `C³` Hamiltonian of period one
in time, and `J_t(y)` a family of almost complex structures of period one tamed by `ω` on a compact
set `K`, all of whose one-periodic orbits are nondegenerate. Let `w_k` be Floer cylinders with
loops in `K`, and `R_k → ∞` gluing parameters, such that the translates `w_k(s - R_k, t)` and
`w_k(s + R_k, t)` converge in `C¹`, locally uniformly, to Floer cylinders `u` and `v`: the
sequence converges to the trajectory broken once, at an orbit `x`, into `u` from `x₋` to `x` and
`v` from `x` to `x₊`. This file shows that the sequence then has *thin necks and ends*: for every
`δ > 0` there is a `T` such that, for all large `k`,

* on the neck `[-(R_k - T), R_k - T] × [0, 1]`, `w_k` is `δ`-close to `x` and has energy at most
  `δ`
  (`SymplecticForm.exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`);
* on every window `[a, -(R_k + T)] × [0, 1]` of the negative end, `w_k` is `δ`-close to `x₋` and
  has energy at most `δ`
  (`SymplecticForm.exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd`);
* on every window `[R_k + T, b] × [0, 1]` of the positive end, `w_k` is `δ`-close to `x₊` and has
  energy at most `δ`
  (`SymplecticForm.exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd`).

These are the neck and end hypotheses of the a priori estimate for Floer cylinders near a broken
trajectory, `TauCeti.SymplecticForm.eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck`.
With them that estimate holds for every sequence converging to the broken trajectory in this
sense: for `1 ≤ p < ∞` and `r > 0`, the differences `w_k - w_{R_k}` from the pre-glued maps
eventually have `W^{1,p}` norm at most `r`
(`SymplecticForm.eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction`).
There the convergence of `u` and `v` to their asymptotic orbits is exponential in `C¹`, as the
estimate requires, and supplies the convergence of their loops and actions used here.

The convergence to the broken trajectory is assumed in the form that involves no energy loss: the
actions `A_H` of the loops of `w_k` tend to `A_H(x₋)` and `A_H(x₊)` at the two ends, those of `u`
to `A_H(x₋)` and `A_H(x)`, and those of `v` to `A_H(x)` and `A_H(x₊)`. Only the convergence
`u(s, 0) → x(0)`, `u(s, 0) → x₋(0)` and `v(s, 0) → x₊(0)` at the time `t = 0` is used.

The proof is energy accounting followed by the isolation of nondegenerate orbits.

* **Energy accounting.** The energy of a Floer cylinder over a window `[a, b] × [0, 1]` is the
  increase `A_H(w(b, ·)) - A_H(w(a, ·))` of the action
  (`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub`), which is
  monotone in `s` (`TauCeti.SymplecticForm.monotone_hamiltonianAction_of_floer`). The actions of
  the loops of `w_k` at `∓R_k + s` tend to those of `u` and `v` at `s`
  (`TauCeti.SymplecticForm.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly`). So the
  energy of the neck tends to `A_H(v(-T, ·)) - A_H(u(T, ·))`, which is small for large `T`, and
  the energy of the negative end beyond `-(R_k + T)` is at most `A_H(w_k(-(R_k + T), ·)) - A_H(x₋)`,
  which tends to `A_H(u(-T, ·)) - A_H(x₋)`.
* **Isolation.** A window of small energy runs near a single orbit, and that orbit is the one near
  which the window passes at one point
  (`TauCeti.SymplecticForm.exists_pos_forall_dist_lt_of_floer_of_dist_lt`). At the edge of the
  neck next to `u`, the loop of `w_k` is close to that of `u` at a large `s`, hence to `x`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind gluing.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

/-- The actions of the loops of the translates `w_k(· ∓ R_k, ·)` converge to those of their
`C¹` limit, slice by slice. -/
private theorem tendsto_hamiltonianAction_comp_add {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (hH : Continuous (uncurry H)) {w : ι → ℝ × ℝ → V} {c : ι → ℝ}
    {u : ℝ × ℝ → V} (hw : ∀ k, ContDiff ℝ 1 (w k)) (hu : ContDiff ℝ 1 u)
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z + (c k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (c k, 0))) (fderiv ℝ u) l)
    (s : ℝ) :
    Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ w k (s + c k, t))) l
      (𝓝 (ω.hamiltonianAction H (fun t ↦ u (s, t)))) := by
  have hd : (fun k ↦ fderiv ℝ (fun z ↦ w k (z + (c k, 0)))) =
      fun k z ↦ fderiv ℝ (w k) (z + (c k, 0)) :=
    funext fun k ↦ funext fun z ↦ fderiv_comp_add_right _
  have h := ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH
    (v := fun k z ↦ w k (z + (c k, 0)))
    (.of_forall fun k ↦ (hw k).comp (contDiff_id.add contDiff_const)) hu hwu (hd ▸ hdwu) s
  simpa only [Prod.mk_add_mk, add_zero] using h

/-- The energy of a Floer cylinder over a window `[a, b] × [0, 1]` is at most the increase of the
action over any larger window `[a', b'] ⊇ [a, b]`. -/
private theorem integral_floerEnergyDensity_le_hamiltonianAction_sub
    (hH : ContDiff ℝ 1 (uncurry H)) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ 2 w) (hwper : ∀ s, Periodic (fun t ↦ w (s, t)) 1)
    (hwK : ∀ s t, w (s, t) ∈ K)
    (hwF : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (w z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) w z : ℝ × ℝ →ₗ[ℝ] V))
    {a b a' b' : ℝ} (hab : a ≤ b) (ha : a' ≤ a) (hb : b ≤ b') :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) w z ≤
      ω.hamiltonianAction H (fun t ↦ w (b', t)) - ω.hamiltonianAction H (fun t ↦ w (a', t)) := by
  have hmono := ω.monotone_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (w z)) hH hw hwper
    (fun z _ ↦ hJt _ _ (hwK _ _)) hwF
  rw [ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub hH isOpen_univ hw.contDiffOn hab
    (subset_univ _) fun s _ ↦ by simpa using hwper s 0]
  linarith [hmono ha, hmono hb]

/-- **A window of small action increase near an orbit at one point.** Let `y` be a one-periodic
orbit in `K`, under the hypotheses of `exists_pos_forall_dist_lt_of_floer_of_dist_lt`. For every
`ε > 0` there are `δ`, `ρ` and `η > 0` such that, for a Floer cylinder `w` on `ℝ × ℝ` with loops of
period one in `K`, if the action increases by less than `δ` from the loop at `a` to the loop at `b`,
with `a + ρ ≤ b - ρ`, and `w(s₀, 0)` is within `η` of `y(0)` for some `s₀ ∈ [a + ρ, b - ρ]`, then
on every window `[c, d] ⊆ [a + ρ, b - ρ]` the cylinder `w` is `ε`-close to `y` and has energy at
most `ε`. -/
private theorem exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {y : ℝ → V} (hyper : Periodic y 1)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hyK : ∀ t, y t ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ ρ > 0, ∃ η > 0, ∀ ⦃w : ℝ × ℝ → V⦄, ContDiff ℝ 3 w →
      (∀ s, Periodic (fun t ↦ w (s, t)) 1) → (∀ s t, w (s, t) ∈ K) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (w z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) w z : ℝ × ℝ →ₗ[ℝ] V)) →
      ∀ ⦃a b : ℝ⦄, a + ρ ≤ b - ρ →
        ω.hamiltonianAction H (fun t ↦ w (b, t)) - ω.hamiltonianAction H (fun t ↦ w (a, t)) < δ →
        ∀ s₀ ∈ Icc (a + ρ) (b - ρ), dist (w (s₀, 0)) (y 0) < η →
        ∀ ⦃c d : ℝ⦄, a + ρ ≤ c → d ≤ b - ρ →
          (∀ z ∈ Icc c d ×ˢ Icc 0 1, ‖w z - y z.2‖ ≤ ε) ∧
          ∫ z in Icc c d ×ˢ Icc 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) w z ≤ ε := by
  obtain ⟨δ, hδ, ρ, hρ, η, hη, hclose⟩ := exists_pos_forall_dist_lt_of_floer_of_dist_lt hH hHper
    hW hJ hJper hK hKW hJt hL hnd hyper hy hyK hε
  refine ⟨min δ ε, lt_min hδ hε, ρ, hρ, η, hη,
    fun w hw hwper hwK hwF a b hab hA s₀ hs₀ h₀ c d hc hd ↦ ⟨fun z hz ↦ ?_, ?_⟩⟩
  · -- The energy of the open window is at most the increase of the action over the closed one.
    have hE : ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) w z) <
          ENNReal.ofReal δ := by
      refine (lintegral_mono_set (Set.prod_mono Ioo_subset_Icc_self le_rfl)).trans_lt ?_
      rw [ω.setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub
        (J := fun z ↦ J z.2 (w z)) (fun z _ ↦ hJt _ _ (hwK _ _)) (hH.of_le (by norm_num))
        isOpen_univ (hw.of_le (by norm_num)).contDiffOn (by linarith [hρ]) (subset_univ _)
        (fun s _ ↦ by simpa using hwper s 0) fun z hz ↦ hwF z ⟨mem_univ _, hz.2⟩]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (hA.trans_le (min_le_left _ _))
    rw [← dist_eq_norm]
    exact (hclose hab hw.contDiffOn (fun s _ ↦ hwper s) (fun s _ t ↦ hwK s t)
      (fun z hz ↦ hwF z ⟨mem_univ _, hz.2⟩) hE s₀ hs₀ h₀ z.1 ⟨hc.trans hz.1.1, hz.1.2.trans hd⟩
      z.2).le
  · rcases le_or_gt c d with hcd | hcd
    · exact (integral_floerEnergyDensity_le_hamiltonianAction_sub (hH.of_le (by norm_num)) hJt
        (hw.of_le (by norm_num)) hwper hwK hwF (a' := a) (b' := b) hcd (by linarith)
        (by linarith)).trans (hA.le.trans (min_le_right _ _))
    · rw [Icc_eq_empty (not_le.2 hcd), empty_prod, Measure.restrict_empty, integral_zero_measure]
      exact hε.le

/-- **The neck of Floer cylinders converging to a broken trajectory is thin.** Let `H` be a `C³`
Hamiltonian of period one in time and `J_t(y)` a family of almost complex structures of period
one, `C²` on an open set `W ⊇ ℝ × K` and tamed by `ω` on a compact set `K`, such that the
suspension of the Hamiltonian vector field is globally Lipschitz and every one-periodic orbit in
`K` is nondegenerate. Let `x` be a one-periodic orbit in `K`, and `u`, `v` `C¹` maps whose loops
have actions tending to `A_H(x)` as `s → ∞`, respectively `s → -∞`, with `u(s, 0) → x(0)` as
`s → ∞`. Let `w_k` be `C³` solutions of the Floer equation
`∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` with loops of period one in `K`, and `R_k → ∞`, such
that the translates `w_k(s - R_k, t)` and `w_k(s + R_k, t)` converge to `u` and `v` in `C¹`,
locally uniformly.

Then for every `δ > 0` there is `T` such that, for all large `k`, `w_k` is `δ`-close to `x` and
has energy at most `δ` on the neck `[-(R_k - T), R_k - T] × [0, 1]`. -/
theorem exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {x : ℝ → V} (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxK : ∀ t, x t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (x 0)))
    (hAu : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (hAv : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H x)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∀ δ > 0, ∃ T, ∀ᶠ k in l,
      (∀ z ∈ Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  obtain ⟨δ₁, hδ₁, ρ, -, η, hη, hwin⟩ :=
    exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le hH hHper hW hJ hJper hK hKW
      hJt hL hnd hxper hx hxK hδ
  set A := ω.hamiltonianAction H x
  -- Choose `T` with the actions of `u(T, ·)` and `v(-T, ·)` within `δ₁ / 2` of `A_H(x)` and
  -- `u(T + ρ, 0)` within `η / 2` of `x(0)`.
  obtain ⟨T, hTu, hTv, hTx⟩ : ∃ T, A - δ₁ / 2 < ω.hamiltonianAction H (fun t ↦ u (T, t)) ∧
      ω.hamiltonianAction H (fun t ↦ v (-T, t)) < A + δ₁ / 2 ∧
      dist (u (T + ρ, 0)) (x 0) < η / 2 :=
    ((hAu.eventually (Ioi_mem_nhds (by linarith))).and
      (((hAv.comp tendsto_neg_atTop_atBot).eventually (Iio_mem_nhds (by linarith))).and
        ((hux.comp (tendsto_atTop_add_const_right _ ρ tendsto_id)).eventually
          (Metric.ball_mem_nhds _ (half_pos hη))))).exists
  have hw1 (k : ι) : ContDiff ℝ 1 (w k) := (hw k).of_le (by norm_num)
  -- The actions of the loops of `w_k` at the two edges of the neck converge.
  have hsub (k : ι) (z : ℝ × ℝ) : z - (R k, 0) = z + (-R k, 0) := by
    rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  have hAwu := tendsto_hamiltonianAction_comp_add (ω := ω) hH.continuous hw1 hu
    (c := fun k ↦ -R k) (by simpa only [hsub] using hwu) (by simpa only [hsub] using hdwu) T
  have hAwv := tendsto_hamiltonianAction_comp_add (ω := ω) hH.continuous hw1 hv hwv hdwv (-T)
  have hwx : Tendsto (fun k ↦ w k ((T + ρ, 0) - (R k, 0))) l (𝓝 (u (T + ρ, 0))) :=
    (hwu.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _)
  refine ⟨T + ρ, ?_⟩
  filter_upwards [(hAwv.sub hAwu).eventually (Iio_mem_nhds (show
      ω.hamiltonianAction H (fun t ↦ v (-T, t)) - ω.hamiltonianAction H (fun t ↦ u (T, t)) < δ₁ by
        linarith)), hwx.eventually (Metric.ball_mem_nhds _ (half_pos hη)),
      hR.eventually_ge_atTop (T + ρ)] with k hAk hxk hRk
  simp only [Prod.mk_sub_mk, sub_zero] at hxk
  rw [show -T + R k = R k - T by ring, show T + -R k = -(R k - T) by ring] at hAk
  -- The window `(-(R_k - T), R_k - T)`, at whose left edge `w_k` is within `η` of `x(0)`.
  refine hwin (hw k) (hwper k) (hwK k) (hwF k) (by linarith) hAk _ ⟨le_rfl, by linarith⟩ ?_
    (by linarith) (by linarith)
  rw [show -(R k - T) + ρ = T + ρ - R k by ring]
  exact (dist_triangle _ (u (T + ρ, 0)) _).trans_lt (by linarith)

/-- **The negative end of Floer cylinders converging to a broken trajectory is thin.** Let `H`, `J`
and `K` be as in `exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`. Let `x₋`
be a one-periodic orbit in `K`, and `u` a `C¹` map whose loops have actions tending to `A_H(x₋)`
as `s → -∞`, with `u(s, 0) → x₋(0)`. Let `w_k` be `C³` solutions of the Floer equation with loops
of period one in `K`, whose loops have actions tending to `A_H(x₋)` as `s → -∞` for all large
`k`, and such that the translates `w_k(s - R_k, t)` converge to `u` in `C¹`, locally uniformly.

Then for every `δ > 0` there is `T` such that, for all large `k` and every `a`, `w_k` is
`δ`-close to `x₋` and has energy at most `δ` on the window `[a, -(R_k + T)] × [0, 1]`. -/
theorem exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {xm : ℝ → V} (hxmper : Periodic xm 1)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxmK : ∀ t, xm t ∈ K)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hum : Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)))
    (hAum : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H xm)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwm : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H xm)))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l) :
    ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ a,
      (∀ z ∈ Icc a (-(R k + T)) ×ˢ Icc 0 1, ‖w k z - xm z.2‖ ≤ δ) ∧
      ∫ z in Icc a (-(R k + T)) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  obtain ⟨δ₁, hδ₁, ρ, -, η, hη, hwin⟩ :=
    exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le hH hHper hW hJ hJper hK hKW
      hJt hL hnd hxmper hxm hxmK hδ
  set A := ω.hamiltonianAction H xm
  -- Choose `T` with the action of `u(-T, ·)` below `A_H(x₋) + δ₁ / 2` and `u(-(T + ρ), 0)` within
  -- `η / 2` of `x₋(0)`.
  obtain ⟨T, hTu, hTx⟩ : ∃ T, ω.hamiltonianAction H (fun t ↦ u (-T, t)) < A + δ₁ / 2 ∧
      dist (u (-(T + ρ), 0)) (xm 0) < η / 2 :=
    (((hAum.comp tendsto_neg_atTop_atBot).eventually (Iio_mem_nhds (by linarith))).and
      ((hum.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_const_right _ ρ tendsto_id))).eventually
          (Metric.ball_mem_nhds _ (half_pos hη)))).exists
  have hw1 (k : ι) : ContDiff ℝ 1 (w k) := (hw k).of_le (by norm_num)
  have hsub (k : ι) (z : ℝ × ℝ) : z - (R k, 0) = z + (-R k, 0) := by
    rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  -- The action of the loop of `w_k` at `-(R_k + T)` converges to that of `u(-T, ·)`.
  have hAwu := tendsto_hamiltonianAction_comp_add (ω := ω) hH.continuous hw1 hu
    (c := fun k ↦ -R k) (by simpa only [hsub] using hwu) (by simpa only [hsub] using hdwu) (-T)
  have hwx : Tendsto (fun k ↦ w k ((-(T + ρ), 0) - (R k, 0))) l (𝓝 (u (-(T + ρ), 0))) :=
    (hwu.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _)
  refine ⟨T + ρ, ?_⟩
  filter_upwards [hAwu.eventually (Iio_mem_nhds (show
      ω.hamiltonianAction H (fun t ↦ u (-T, t)) < A + δ₁ by linarith)),
      hwx.eventually (Metric.ball_mem_nhds _ (half_pos hη)), hAwm] with k hAk hxk hAwk a
  simp only [Prod.mk_sub_mk, sub_zero] at hxk
  rw [show -T + -R k = -(R k + T) by ring] at hAk
  -- The actions of the loops of `w_k` are at least `A_H(x₋)`.
  have hlow : A ≤ ω.hamiltonianAction H (fun t ↦ w k (min a (-(R k + T) - ρ) - ρ, t)) :=
    (ω.monotone_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (w k z))
      (hH.of_le (by norm_num)) ((hw k).of_le (by norm_num)) (hwper k)
      (fun z _ ↦ hJt _ _ (hwK _ _ _)) (hwF k)).le_of_tendsto hAwk _
  -- The window `(a', -(R_k + T))`, with `a' + ρ = min a (-(R_k + T) - ρ)`, at whose right edge
  -- `w_k` is within `η` of `x₋(0)`.
  refine hwin (hw k) (hwper k) (hwK k) (hwF k) (a := min a (-(R k + T) - ρ) - ρ)
    (by linarith [min_le_right a (-(R k + T) - ρ)]) (by linarith) (-(R k + T) - ρ)
    ⟨by linarith [min_le_right a (-(R k + T) - ρ)], le_rfl⟩ ?_
    (by linarith [min_le_left a (-(R k + T) - ρ)]) (by linarith)
  rw [show -(R k + T) - ρ = -(T + ρ) - R k by ring]
  exact (dist_triangle _ (u (-(T + ρ), 0)) _).trans_lt (by linarith)

/-- **The positive end of Floer cylinders converging to a broken trajectory is thin.** Let `H`,
`J` and `K` be as in `exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`. Let
`x₊` be a one-periodic orbit in `K`, and `v` a `C¹` map whose loops have actions tending to
`A_H(x₊)` as `s → ∞`, with `v(s, 0) → x₊(0)`. Let `w_k` be `C³` solutions of the Floer equation
with loops of period one in `K`, whose loops have actions tending to `A_H(x₊)` as `s → ∞` for all
large `k`, and such that the translates `w_k(s + R_k, t)` converge to `v` in `C¹`, locally
uniformly.

Then for every `δ > 0` there is `T` such that, for all large `k` and every `b`, `w_k` is
`δ`-close to `x₊` and has energy at most `δ` on the window `[R_k + T, b] × [0, 1]`. -/
theorem exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {xp : ℝ → V} (hxpper : Periodic xp 1)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxpK : ∀ t, xp t ∈ K)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    (hvp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvp : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  obtain ⟨δ₁, hδ₁, ρ, -, η, hη, hwin⟩ :=
    exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le hH hHper hW hJ hJper hK hKW
      hJt hL hnd hxpper hxp hxpK hδ
  set A := ω.hamiltonianAction H xp
  -- Choose `T` with the action of `v(T, ·)` above `A_H(x₊) - δ₁ / 2` and `v(T + ρ, 0)` within
  -- `η / 2` of `x₊(0)`.
  obtain ⟨T, hTv, hTx⟩ : ∃ T, A - δ₁ / 2 < ω.hamiltonianAction H (fun t ↦ v (T, t)) ∧
      dist (v (T + ρ, 0)) (xp 0) < η / 2 :=
    ((hAvp.eventually (Ioi_mem_nhds (by linarith))).and
      ((hvp.comp (tendsto_atTop_add_const_right _ ρ tendsto_id)).eventually
        (Metric.ball_mem_nhds _ (half_pos hη)))).exists
  have hw1 (k : ι) : ContDiff ℝ 1 (w k) := (hw k).of_le (by norm_num)
  -- The action of the loop of `w_k` at `R_k + T` converges to that of `v(T, ·)`.
  have hAwv := tendsto_hamiltonianAction_comp_add (ω := ω) hH.continuous hw1 hv hwv hdwv T
  have hwx : Tendsto (fun k ↦ w k ((T + ρ, 0) + (R k, 0))) l (𝓝 (v (T + ρ, 0))) :=
    (hwv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _)
  refine ⟨T + ρ, ?_⟩
  filter_upwards [hAwv.eventually (Ioi_mem_nhds (show
      A - δ₁ < ω.hamiltonianAction H (fun t ↦ v (T, t)) by linarith)),
      hwx.eventually (Metric.ball_mem_nhds _ (half_pos hη)), hAwp] with k hAk hxk hAwk b
  simp only [Prod.mk_add_mk, add_zero] at hxk
  rw [show T + R k = R k + T by ring] at hAk
  -- The actions of the loops of `w_k` are at most `A_H(x₊)`.
  have hup : ω.hamiltonianAction H (fun t ↦ w k (max b (R k + T + ρ) + ρ, t)) ≤ A :=
    (ω.monotone_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (w k z))
      (hH.of_le (by norm_num)) ((hw k).of_le (by norm_num)) (hwper k)
      (fun z _ ↦ hJt _ _ (hwK _ _ _)) (hwF k)).ge_of_tendsto hAwk _
  -- The window `(R_k + T, b')`, with `b' - ρ = max b (R_k + T + ρ)`, at whose left edge `w_k` is
  -- within `η` of `x₊(0)`.
  refine hwin (hw k) (hwper k) (hwK k) (hwF k) (b := max b (R k + T + ρ) + ρ)
    (by linarith [le_max_right b (R k + T + ρ)]) (by linarith) (R k + T + ρ)
    ⟨le_rfl, by linarith [le_max_right b (R k + T + ρ)]⟩ ?_ (by linarith)
    (by linarith [le_max_left b (R k + T + ρ)])
  rw [show R k + T + ρ = T + ρ + R k by ring]
  exact (dist_triangle _ (v (T + ρ, 0)) _).trans_lt (by linarith)

/-- The loops of a `C¹` map converging in `C¹` to the stationary cylinder over an orbit `y`, at a
rate `f → 0`, converge at the time `0` to `y(0)`, and their actions converge to `A_H(y)`. -/
private theorem tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    {l : Filter ℝ} [l.IsCountablyGenerated] (hH : Continuous (uncurry H)) {u : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) {f : ℝ → ℝ}
    (hf : Tendsto f l (𝓝 0))
    (hb : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - y t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
          f s) :
    Tendsto (fun s ↦ u (s, 0)) l (𝓝 (y 0)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) l
        (𝓝 (ω.hamiltonianAction H y)) := by
  have hderiv (s t : ℝ) : deriv (fun t ↦ u (s, t)) t = fderiv ℝ u (s, t) (0, 1) :=
    (hasDerivAt_slice_right ((hu.differentiable one_ne_zero) (s, t))).deriv
  -- Both terms of the bound are at most `f s`, which is eventually below every `ε > 0`.
  have hsmall {g : ℝ → ℝ → V} {g₀ : ℝ → V}
      (hg : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖g s t - g₀ t‖ ≤ f s) :
      TendstoUniformlyOn g g₀ l (Icc 0 1) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ by
      filter_upwards [hg, hf.eventually (Iio_mem_nhds hε)] with s hs hfs t ht
      rw [dist_comm, dist_eq_norm]
      exact (hs t ht).trans_lt hfs
  have hloop : TendstoUniformlyOn (fun s t ↦ u (s, t)) y l (Icc 0 1) :=
    hsmall (hb.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
  refine ⟨hloop.tendsto_at (left_mem_Icc.2 zero_le_one), ω.tendsto_hamiltonianAction hH
    (.of_forall fun s ↦ (hu.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (.of_forall fun s ↦ hu.contDiffOn.continuousOn_deriv_slice_right isOpen_univ
      fun _ _ ↦ mem_univ _) hloop (hsmall (hb.mono fun s hs t ht ↦ ?_))⟩
  -- The derivative of the loop is `du(s, t)(0, 1)`, and that of `y` is `X_{H_t}(y(t))`.
  rw [hderiv, (hy t).deriv]
  refine le_trans ?_ ((le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
  have h := (fderiv ℝ u (s, t) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))).le_opNorm
      ((0 : ℝ), (1 : ℝ))
  simpa using h

/-- **The a priori estimate for Floer cylinders converging to a broken trajectory.** Let `H` and
`J` be as in `exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`, with every
one-periodic orbit in the compact set `K` nondegenerate, and let `x`, `x₋`, `x₊` be one-periodic
orbits in `K`. Let `u` and `v` be `C²` maps of period one in `t` forming a trajectory broken once
at `x`, converging exponentially in `C¹` to the stationary cylinders over their asymptotic orbits
as in `eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck`. Let `w_k` be `C³` solutions
of the Floer equation with loops of period one in `K`, whose loops have actions tending to
`A_H(x₋)` as `s → -∞` and to `A_H(x₊)` as `s → ∞` for all large `k`, and `R_k → ∞`, such that the
translates `w_k(s - R_k, t)` and `w_k(s + R_k, t)` converge to `u` and `v` in `C¹`, locally
uniformly.

Then for `1 ≤ p < ∞` and every `r > 0`, for all large `k` there is an element `ξ` of
`W^{1,p}(ℝ × S¹, V)` of norm at most `r` whose jet is, almost everywhere on the strip, the jet of
`w_k - w_{R_k}`, where `w_{R_k} = TauCeti.Floer.preglue x u v R_k` is the pre-glued map. Unlike
`eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck`, no smallness of the energy or of
the distance to the orbits along the necks and ends of `w_k` is assumed: it follows from the
convergence and the actions at the ends. -/
theorem eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hxmper : Periodic xm 1) (hxmK : ∀ t, xm t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C₀ * Real.exp (-(κ₀ * s)))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xm t))‖ ≤
          C₀ * Real.exp (κ₀ * s))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C₀ * Real.exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
          C₀ * Real.exp (-(κ₀ * s)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwm : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H xm)))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in l, ∃ ξ : CylinderSobolev.W1p V p,
      (ξ : Lp (V × V × V) p StripSobolev.stripMeasure) =ᵐ[StripSobolev.stripMeasure]
        StripSobolev.jet (w k - Floer.preglue x u v (R k)) ∧ ‖ξ‖ ≤ r := by
  have hHc : Continuous (uncurry H) := hH.continuous
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  -- The exponential convergence of `u` and `v` gives the convergence of their loops at `t = 0`
  -- and of their actions.
  obtain ⟨hux₀, hAux⟩ := tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHc hu1 hx (Real.tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hux
  obtain ⟨hum₀, hAum⟩ := tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHc hu1 hxm (Real.tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hum
  obtain ⟨-, hAvx⟩ := tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHc hv1 hx (Real.tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hvx
  obtain ⟨hvxp₀, hAvxp⟩ := tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHc hv1 hxp (Real.tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hvxp
  -- The return maps at the three orbits fix no nonzero vector.
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  refine eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck hH hHper hW hJ hJper hK hKW
    hJt hx hxper (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hx (hnd x hxper hx hxK))
    hxm (by simpa using hxmper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hxm (hnd xm hxmper hxm hxmK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hxp (hnd xp hxpper hxp hxpK))
    hu hv hup hvp hκ₀ hux hum hvx hvxp hR hw hwper hwK hwF hwu hdwu hwv hdwv ?_ ?_ ?_ p hpt hr
  -- The necks and ends are thin.
  · exact exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck hH hHper hW hJ
      hJper hK hKW hJt hL hnd hxper hx hxK hu1 hv1 hux₀ hAux hAvx hR hw hwper hwK hwF hwu hdwu
      hwv hdwv
  · exact exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd hH hHper hW hJ
      hJper hK hKW hJt hL hnd hxmper hxm hxmK hu1 hum₀ hAum hw hwper hwK hwF hAwm hwu hdwu
  · exact exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd hH hHper hW hJ
      hJper hK hKW hJt hL hnd hxpper hxp hxpK hv1 hvxp₀ hAvxp hw hwper hwK hwF hAwp hwv hdwv

end TauCeti.SymplecticForm
