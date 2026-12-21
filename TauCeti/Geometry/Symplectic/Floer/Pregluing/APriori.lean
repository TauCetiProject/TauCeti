/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The a priori estimate for Floer cylinders near a broken trajectory

Let `u` and `v` be Floer cylinders forming a trajectory broken once at a nondegenerate orbit `x`,
from an orbit `x₋` to an orbit `x₊`, and let `w_R = TauCeti.Floer.preglue x u v R` be their
pre-glued maps. The gluing theorem for Floer cylinders describes the Floer cylinders whose
difference from `w_R` has small `W^{1,p}` norm, uniformly in `R`
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue`).
To apply it to a sequence of Floer cylinders `w_k` converging to the broken trajectory, one needs
an a priori estimate: for suitable gluing parameters `R_k`, the differences `w_k - w_{R_k}` are
eventually as small as required in `W^{1,p}(ℝ × S¹, V)`. This file proves that estimate for Floer
cylinders of the datum `H_t dt` with structures `J_t`, in a symplectic inner product space
`(V, ω)`, whose necks and ends have small energy and stay near the orbits of the broken trajectory.

* **Uniform neck and end bounds** (in the namespace `TauCeti.SymplecticForm`,
  `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`). Suppose that for
  every `δ > 0` there is `T` such that, for all large `k`, on the neck `|s| ≤ R_k - T` the
  cylinder `w_k` is `δ`-close to `x` with energy at most `δ`, and likewise on every window of the
  ends `s ≤ -R_k - T` and `s ≥ R_k + T`, near `x₋` and `x₊`. Then, with constants `C`, `κ > 0`
  and `ρ ≥ 0` independent of `k`, the cylinder `w_k` is within `C e^{-κ (R_k - |s|)}` of the
  stationary cylinder over `x` in `C¹` on the neck `|s| ≤ R_k - ρ`, within `C e^{κ (s + R_k)}` of
  that over `x₋` for `s ≤ -R_k - ρ`, and within `C e^{-κ (s - R_k)}` of that over `x₊` for
  `s ≥ R_k + ρ`. Only the Floer equation on the windows is used, so the same bounds hold for
  cylinders that solve the Floer equation of one datum on open sets of heights containing the
  neck and the negative end and that of another datum on open sets containing the positive end
  (`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen`), such as
  cylinders with domain-dependent data that are cylindrical near their ends. Likewise for a neck
  `[T, 2 R_k - T]` along a cylindrical end and the end beyond `2 R_k + T`, each in the region of
  its own datum, with no negative end
  (`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck_of_isOpen`),
  such as the end of a PSS plane with a continuation neck.
* **The a priori estimate** (in the namespace `TauCeti.SymplecticForm`,
  `eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck`). If moreover the translates
  `w_k(s - R_k, t)` and `w_k(s + R_k, t)` converge to `u` and `v` in `C¹`, locally uniformly, and
  `u`, `v` converge exponentially in `C¹` to their asymptotic orbits, then for every `r > 0` and
  `1 ≤ p < ∞`, for all large `k` the jet of `w_k - w_{R_k}` is (almost everywhere) an element of
  `W^{1,p}(ℝ × S¹, V)` of norm at most `r`. This is the form of the hypotheses
  `‖ξ_i‖ ≤ r` of the gluing theorem above.

The neck and end bounds are the exponential decay of Floer necks of small energy
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`)
on the windows `[-(R_k - T), R_k - T]`, `[2s + R_k + T, -(R_k + T)]` and `[R_k + T, 2s - R_k - T]`,
the last two centred at the point `s` where the bound is read. The a priori estimate combines them
with the convergence of the jets in `Lᵖ` of the strip
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue`) and the membership in
`W^{1,p}` of `C²` sections of period one with `Lᵖ` jets
(`TauCeti.CylinderSobolev.toLp_jet_mem_W1p`).

That the necks and ends of a sequence converging to a broken trajectory have small energy and
stay near the orbits is proved in `TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck`, by the
energy accounting and the isolation of the orbits along the sequence.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function MeasureTheory Real
open scoped ENNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

/-- The decay of Floer necks of small energy near an orbit `y`
(`exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`) for a family of
cylinders `w_k` which are `C³` with loops of period one and solve the Floer equation on `U_k × ℝ`
for open sets `U_k` of heights, on every window `[a, b] ⊆ U_k` and read at any `d` at most the
distance `min (s - a) (b - s)` to its ends. -/
private theorem exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_of_le_min
    {ι : Type*} (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    {w : ι → ℝ × ℝ → V} {U : ι → Set ℝ} (hU : ∀ k, IsOpen (U k))
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (U k ×ˢ univ))
    (hwper : ∀ k, ∀ s ∈ U k, Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ s ∈ U k, ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ U k ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V)) :
    ∃ δ > 0, ∃ ρ, ∃ κ > 0, ∃ C, ∀ k a b, Icc a b ⊆ U k →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖w k z - y z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ d ≤ min (s - a) (b - s), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (s, t) - y t‖ + ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
            C * exp (-(κ * d)) := by
  obtain ⟨δ, hδ, ρ, -, κ, hκ, C, hdec⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hH hHper hW hJ hJper
      hK hKW hJt hy hy1 hnd
  refine ⟨δ, hδ, ρ, κ, hκ, max C 0, fun k a b hab hclose hE s hs d hd t ht ↦ ?_⟩
  exact (hdec ((hU k).prod isOpen_univ) (hw k) (prod_mono hab le_rfl)
    (fun s hs ↦ hwper k s (hab hs)) (fun s hs t ↦ hwK k s (hab hs) t)
    (fun z hz ↦ hwF k z ⟨hab hz.1, hz.2⟩) hclose hE s hs t ht).trans
    (mul_exp_neg_mul_le_max_mul_exp_neg_mul hκ.le hd)

/-- **Cylinders with thin necks and ends solving Floer equations near them decay uniformly.** Let
`H₋`, `H₊` be `C³` Hamiltonians of period one in time and `J₋`, `J₊` families of almost complex
structures of period one, `C²` on open sets `W₋, W₊ ⊇ ℝ × K` and tamed by `ω` on a compact set
`K`. Let `x` and `x₋` be orbits of `H₋` and `x₊` one of `H₊`, with `y(1) = y(0)` and linearized
return maps without fixed vector, as in
`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let `w_k` be `C³` cylinders with loops of period one, and `U₋_k`, `U₊_k` open sets of heights,
such that `w_k` solves the Floer equation of `(J₋, H₋)` on `U₋_k × ℝ` and that of `(J₊, H₊)` on
`U₊_k × ℝ`, with loops in `K` there, and `R_k` gluing parameters, such that for every `δ > 0`
there is `T` for which, for all large `k`:

* the neck `[-(R_k - T), R_k - T]` lies in `U₋_k`, and there `w_k` is `δ`-close to `x` and has
  energy at most `δ` for `H₋`;
* every window `[a, -(R_k + T)]` of the negative end lies in `U₋_k`, and there `w_k` is
  `δ`-close to `x₋` and has energy at most `δ` for `H₋`;
* every window `[R_k + T, b]` of the positive end lies in `U₊_k`, and there `w_k` is
  `δ`-close to `x₊` and has energy at most `δ` for `H₊`.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the distance
`‖w_k(s, t) - y(t)‖ + ‖dw_k(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over the orbit
`y` of `H` is at most `C e^{-κ (R_k - |s|)}` for `y = x`, `H = H₋` and `|s| ≤ R_k - ρ`, at most
`C e^{κ (s + R_k)}` for `y = x₋`, `H = H₋` and `s ≤ -R_k - ρ`, and at most `C e^{-κ (s - R_k)}`
for `y = x₊`, `H = H₊` and `s ≥ R_k + ρ`. Floer cylinders are the case `H₋ = H₊`, `J₋ = J₊`,
`U₋_k = U₊_k = ℝ` (`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`);
cylinders with domain-dependent data translated by `-R_k` which are cylindrical outside
`[-S₀, S₀] × ℝ` are the case `U₋_k = (-∞, R_k - S₀)`, `U₊_k = (R_k + S₀, ∞)`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen
    {ι : Type*} {l : Filter ι}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Wm Wp : Set (ℝ × V)}
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) (hWm : IsOpen Wm)
    (hJm : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) Wm)
    (hJmper : Periodic Jm 1) (hKWm : univ ×ˢ K ⊆ Wm) (hJmt : ∀ t, ∀ y ∈ K, ω.Tames (Jm t y))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) (hWp : IsOpen Wp)
    (hJp : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) Wp)
    (hJpper : Periodic Jp 1) (hKWp : univ ×ˢ K ⊆ Wp) (hJpt : ∀ t, ∀ y ∈ K, ω.Tames (Jp t y))
    (hK : IsCompact K) {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (x t)) 1 v = v → v = 0)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxm1 : xm 1 = xm 0)
    (hndm : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t)) 1 v = v → v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t)) 1 v = v → v = 0)
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {Um Up : ι → Set ℝ} (hUm : ∀ k, IsOpen (Um k))
    (hUp : ∀ k, IsOpen (Up k)) (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwKm : ∀ k, ∀ s ∈ Um k, ∀ t, w k (s, t) ∈ K) (hwKp : ∀ k, ∀ s ∈ Up k, ∀ t, w k (s, t) ∈ K)
    (hwFm : ∀ k, ∀ z ∈ Um k ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jm z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwFp : ∀ k, ∀ z ∈ Up k ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jp z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∃ T, ∀ᶠ k in l, Icc (-(R k - T)) (R k - T) ⊆ Um k ∧
      (∀ z ∈ Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z ≤ δ)
    (hendm : ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ a, Icc a (-(R k + T)) ⊆ Um k ∧
      (∀ z ∈ Icc a (-(R k + T)) ×ˢ Icc 0 1, ‖w k z - xm z.2‖ ≤ δ) ∧
      ∫ z in Icc a (-(R k + T)) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z ≤ δ)
    (hendp : ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ b, Icc (R k + T) b ⊆ Up k ∧
      (∀ z ∈ Icc (R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (w k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
            C * exp (-(κ * (R k - |s|)))) ∧
      (∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
            C * exp (κ * (s + R k))) ∧
      (∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
            C * exp (-(κ * (s - R k)))) := by
  -- The decay of necks of small energy near each orbit, on windows `δ`-close to it.
  obtain ⟨δx, hδx, ρx, κx, hκx, Cx, hdx⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_of_le_min hHm hHmper hWm
      hJm hJmper hK hKWm hJmt hx hx1 hnd hUm (fun k ↦ (hw k).contDiffOn)
      (fun k s _ ↦ hwper k s) hwKm hwFm
  obtain ⟨δm, hδm, ρm, κm, hκm, Cm, hdm⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_of_le_min hHm hHmper hWm
      hJm hJmper hK hKWm hJmt hxm hxm1 hndm hUm (fun k ↦ (hw k).contDiffOn)
      (fun k s _ ↦ hwper k s) hwKm hwFm
  obtain ⟨δp, hδp, ρp, κp, hκp, Cp, hdp⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_of_le_min hHp hHpper hWp
      hJp hJpper hK hKWp hJpt hxp hxp1 hndp hUp (fun k ↦ (hw k).contDiffOn)
      (fun k s _ ↦ hwper k s) hwKp hwFp
  obtain ⟨⟨Tx, hTx⟩, ⟨Tm, hTm⟩, ⟨Tp, hTp⟩⟩ := And.intro (hneck δx hδx) (And.intro (hendm δm hδm)
    (hendp δp hδp))
  obtain ⟨ρ, hρx, hρm, hρp, hρ⟩ : ∃ ρ, Tx + ρx ≤ ρ ∧ Tm + ρm ≤ ρ ∧ Tp + ρp ≤ ρ ∧ 0 ≤ ρ :=
    ⟨max (max (Tx + ρx) (max (Tm + ρm) (Tp + ρp))) 0, by simp⟩
  refine ⟨max (max Cx 0 * exp (κx * Tx)) (max (max Cm 0 * exp (κm * Tm))
    (max Cp 0 * exp (κp * Tp))), min κx (min κm κp), lt_min hκx (lt_min hκm hκp), ρ, hρ,
    ?_, ?_, ?_⟩
  · -- On the neck, the window `[-(R_k - T), R_k - T]`, at distance `R_k - T - |s|` from `s`.
    filter_upwards [hTx] with k ⟨hU, hclose, hE⟩ s hs t ht
    obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
    exact (hdx k _ _ hU hclose hE s ⟨by linarith, by linarith⟩ (R k - |s| - Tx)
      (le_min (by linarith [neg_abs_le s]) (by linarith [le_abs_self s])) t ht).trans
      (mul_exp_neg_mul_sub_le (le_max_left _ _) (min_le_left _ _) (by linarith))
  · -- On the negative end, the window `[2 s + R_k + T, -(R_k + T)]` centred at `s`.
    filter_upwards [hTm] with k hk s hs t ht
    obtain ⟨hU, hclose, hE⟩ := hk (2 * s + (R k + Tm))
    simpa only [mul_neg, neg_neg] using (hdm k _ _ hU hclose hE s
      ⟨by linarith, by linarith⟩ (-(s + R k) - Tm) (le_min (by linarith) (by linarith)) t ht).trans
      (mul_exp_neg_mul_sub_le ((le_max_left _ _).trans (le_max_right _ _))
        ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  · -- On the positive end, the window `[R_k + T, 2 s - R_k - T]` centred at `s`.
    filter_upwards [hTp] with k hk s hs t ht
    obtain ⟨hU, hclose, hE⟩ := hk (2 * s - (R k + Tp))
    exact (hdp k _ _ hU hclose hE s ⟨by linarith, by linarith⟩
      (s - R k - Tp) (le_min (by linarith) (by linarith)) t ht).trans
      (mul_exp_neg_mul_sub_le ((le_max_right _ _).trans (le_max_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))

/-- **Half-cylinders with a thin neck and end solving Floer equations near them decay
uniformly.** Let `H₋`, `H₊`, `J₋`, `J₊`, `K` be as in
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen`, and let `x`
be an orbit of `H₋` and `x₊` one of `H₊`, with `y(1) = y(0)` and linearized return maps without
fixed vector. Let `U₋_k`, `U₊_k` be open sets of heights and `w_k` cylinders, `C³` with loops of
period one on `(U₋_k ∪ U₊_k) × ℝ`, such that `w_k` solves the Floer equation of `(J₋, H₋)` on
`U₋_k × ℝ` and that of `(J₊, H₊)` on `U₊_k × ℝ`, with loops in `K` there, and `R_k` gluing
parameters, such that for every `δ > 0` there is `T` for which, for all large `k`:

* the neck `[T, 2 R_k - T]` lies in `U₋_k`, and there `w_k` is `δ`-close to `x` and has energy at
  most `δ` for `H₋`;
* every window `[2 R_k + T, b]` beyond the neck lies in `U₊_k`, and there `w_k` is `δ`-close to
  `x₊` and has energy at most `δ` for `H₊`.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the distance
`‖w_k(s, t) - y(t)‖ + ‖dw_k(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over the orbit
`y` of `H` is at most `C e^{-κ (R_k - |s - R_k|)}` for `y = x`, `H = H₋` and
`|s - R_k| ≤ R_k - ρ`, and at most `C e^{-κ (s - 2 R_k)}` for `y = x₊`, `H = H₊` and
`s ≥ 2 R_k + ρ`. These are the readings along a cylindrical end of maps on a punctured surface
whose neck and end beyond it carry different cylindrical data, such as the end of a PSS plane with
a continuation neck. -/
theorem
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck_of_isOpen
    {ι : Type*} {l : Filter ι}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Wm Wp : Set (ℝ × V)}
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) (hWm : IsOpen Wm)
    (hJm : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) Wm)
    (hJmper : Periodic Jm 1) (hKWm : univ ×ˢ K ⊆ Wm) (hJmt : ∀ t, ∀ y ∈ K, ω.Tames (Jm t y))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) (hWp : IsOpen Wp)
    (hJp : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) Wp)
    (hJpper : Periodic Jp 1) (hKWp : univ ×ˢ K ⊆ Wp) (hJpt : ∀ t, ∀ y ∈ K, ω.Tames (Jp t y))
    (hK : IsCompact K) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (x t)) 1 v = v → v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t)) 1 v = v → v = 0)
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {Um Up : ι → Set ℝ} (hUm : ∀ k, IsOpen (Um k))
    (hUp : ∀ k, IsOpen (Up k)) (hw : ∀ k, ContDiffOn ℝ 3 (w k) ((Um k ∪ Up k) ×ˢ univ))
    (hwper : ∀ k, ∀ s ∈ Um k ∪ Up k, Periodic (fun t ↦ w k (s, t)) 1)
    (hwKm : ∀ k, ∀ s ∈ Um k, ∀ t, w k (s, t) ∈ K) (hwKp : ∀ k, ∀ s ∈ Up k, ∀ t, w k (s, t) ∈ K)
    (hwFm : ∀ k, ∀ z ∈ Um k ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jm z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwFp : ∀ k, ∀ z ∈ Up k ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jp z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∃ T, ∀ᶠ k in l, Icc T (2 * R k - T) ⊆ Um k ∧
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z ≤ δ)
    (hendp : ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ b, Icc (2 * R k + T) b ⊆ Up k ∧
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (w k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
            C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
            C * exp (-(κ * (s - 2 * R k)))) := by
  -- The decay of necks of small energy near each orbit, on windows `δ`-close to it.
  obtain ⟨δx, hδx, ρx, κx, hκx, Cx, hdx⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_of_le_min hHm hHmper hWm
      hJm hJmper hK hKWm hJmt hx hx1 hnd hUm
      (fun k ↦ (hw k).mono (prod_mono subset_union_left le_rfl)) (fun k s hs ↦ hwper k s (.inl hs))
      hwKm hwFm
  obtain ⟨δp, hδp, ρp, κp, hκp, Cp, hdp⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_of_le_min hHp hHpper hWp
      hJp hJpper hK hKWp hJpt hxp hxp1 hndp hUp
      (fun k ↦ (hw k).mono (prod_mono subset_union_right le_rfl)) (fun k s hs ↦ hwper k s (.inr hs))
      hwKp hwFp
  obtain ⟨⟨Tx, hTx⟩, ⟨Tp, hTp⟩⟩ := And.intro (hneck δx hδx) (hendp δp hδp)
  obtain ⟨ρ, hρx, hρp, hρ⟩ : ∃ ρ, Tx + ρx ≤ ρ ∧ Tp + ρp ≤ ρ ∧ 0 ≤ ρ :=
    ⟨max (max (Tx + ρx) (Tp + ρp)) 0, by simp⟩
  refine ⟨max (max Cx 0 * exp (κx * Tx)) (max Cp 0 * exp (κp * Tp)), min κx κp,
    lt_min hκx hκp, ρ, hρ, ?_, ?_⟩
  · -- On the neck, the window `[T, 2 R_k - T]`, at distance `R_k - |s - R_k| - T` from `s`.
    filter_upwards [hTx] with k ⟨hU, hclose, hE⟩ s hs t ht
    obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
    exact (hdx k _ _ hU hclose hE s ⟨by linarith, by linarith⟩ (R k - |s - R k| - Tx)
      (le_min (by linarith [neg_abs_le (s - R k)]) (by linarith [le_abs_self (s - R k)])) t
      ht).trans
      (mul_exp_neg_mul_sub_le (le_max_left _ _) (min_le_left _ _) (by linarith))
  · -- Beyond the neck, the window `[2 R_k + T, 2 s - 2 R_k - T]` centred at `s`.
    filter_upwards [hTp] with k hk s hs t ht
    obtain ⟨hU, hclose, hE⟩ := hk (2 * s - (2 * R k + Tp))
    exact (hdp k _ _ hU hclose hE s ⟨by linarith, by linarith⟩
      (s - 2 * R k - Tp) (le_min (by linarith) (by linarith)) t ht).trans
      (mul_exp_neg_mul_sub_le (le_max_right _ _) (min_le_right _ _) (by linarith))

/-- **Floer cylinders with thin necks and ends near a broken trajectory decay uniformly.** Let `H`
be a `C³` Hamiltonian of period one in time and `J_t(y)` a family of almost complex structures of
period one, `C²` on an open set `W ⊇ ℝ × K` and tamed by `ω` on a compact set `K`, and let `x`,
`x₋` and `x₊` be orbits of `H` with `y(1) = y(0)` whose linearized return maps have no fixed
vector, as in
`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let `w_k` be `C³` solutions of the Floer equation `∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0`, with
loops of period one in `K`, and `R_k` gluing parameters, such that for every `δ > 0` there is `T`
for which, for all large `k`:

* on the neck `[-(R_k - T), R_k - T] × [0, 1]`, `w_k` is `δ`-close to `x` and has energy at most
  `δ`;
* on every window `[a, -(R_k + T)] × [0, 1]` of the negative end, `w_k` is `δ`-close to `x₋` and
  has energy at most `δ`;
* on every window `[R_k + T, b] × [0, 1]` of the positive end, `w_k` is `δ`-close to `x₊` and has
  energy at most `δ`.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the distance
`‖w_k(s, t) - y(t)‖ + ‖dw_k(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over the orbit
`y` is at most `C e^{-κ (R_k - |s|)}` for `y = x` and `|s| ≤ R_k - ρ`, at most
`C e^{κ (s + R_k)}` for `y = x₋` and `s ≤ -R_k - ρ`, and at most `C e^{-κ (s - R_k)}` for
`y = x₊` and `s ≥ R_k + ρ`. These are the neck and end hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck {ι : Type*}
    {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxm1 : xm 1 = xm 0)
    (hndm : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xm t)) 1 v = v → v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t)) 1 v = v → v = 0)
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∃ T, ∀ᶠ k in l,
      (∀ z ∈ Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (hendm : ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ a,
      (∀ z ∈ Icc a (-(R k + T)) ×ˢ Icc 0 1, ‖w k z - xm z.2‖ ≤ δ) ∧
      ∫ z in Icc a (-(R k + T)) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (hendp : ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
            C * exp (-(κ * (R k - |s|)))) ∧
      (∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xm t))‖ ≤
            C * exp (κ * (s + R k))) ∧
      (∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
            C * exp (-(κ * (s - R k)))) := by
  exact exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen hH hHper
    hW hJ hJper hKW hJt hH hHper hW hJ hJper hKW hJt hK hx hx1 hnd hxm hxm1 hndm hxp hxp1 hndp
    (Um := fun _ ↦ univ) (Up := fun _ ↦ univ) (fun _ ↦ isOpen_univ) (fun _ ↦ isOpen_univ) hw hwper
    (fun k s _ t ↦ hwK k s t) (fun k s _ t ↦ hwK k s t) hwF hwF
    (fun δ hδ ↦ (hneck δ hδ).imp fun _ hT ↦ hT.mono fun _ hk ↦ ⟨subset_univ _, hk⟩)
    (fun δ hδ ↦ (hendm δ hδ).imp fun _ hT ↦ hT.mono fun _ hk a ↦ ⟨subset_univ _, hk a⟩)
    (fun δ hδ ↦ (hendp δ hδ).imp fun _ hT ↦ hT.mono fun _ hk b ↦ ⟨subset_univ _, hk b⟩)

/-- **The jets of Floer cylinders with thin necks minus the pre-glued maps tend to zero in `Lᵖ`.**
Let `H`, `J`, `K`, the orbits `x`, `x₋`, `x₊` and the Floer cylinders `w_k` with thin necks and
ends be as in `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`, with
`R_k → ∞`. Let `u` and `v` be `C¹` maps forming a trajectory broken once at `x`: for some
`κ₀ > 0` and `C₀`, in `C¹` and for `t ∈ [0, 1]`, `u` is within `C₀ e^{-κ₀ s}` of the stationary
cylinder over `x` as `s → +∞` and within `C₀ e^{κ₀ s}` of that over `x₋` as `s → -∞`, and `v` is
within `C₀ e^{κ₀ s}` of the stationary cylinder over `x` as `s → -∞` and within `C₀ e^{-κ₀ s}` of
that over `x₊` as `s → +∞`. Suppose the translates `w_k(s - R_k, t)` and `w_k(s + R_k, t)`
converge to `u` and `v` in `C¹`, locally uniformly. Then the jets of `w_k - w_{R_k}`, for the
pre-glued maps `w_{R_k} = TauCeti.Floer.preglue x u v R_k`, eventually lie in `Lᵖ(ℝ × [0, 1])`,
and their `Lᵖ` norms tend to zero, for every exponent `p`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue_of_neck {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxm1 : xm 1 = xm 0)
    (hndm : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xm t)) 1 v = v → v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t)) 1 v = v → v = 0)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xm t))‖ ≤
          C₀ * exp (κ₀ * s))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l)
    (hneck : ∀ δ > 0, ∃ T, ∀ᶠ k in l,
      (∀ z ∈ Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (hendm : ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ a,
      (∀ z ∈ Icc a (-(R k + T)) ×ˢ Icc 0 1, ‖w k z - xm z.2‖ ≤ δ) ∧
      ∫ z in Icc a (-(R k + T)) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (hendp : ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (p : ℝ≥0∞) (hp : p ≠ 0) :
    (∀ᶠ k in l, MemLp (jet (w k - preglue x u v (R k))) p stripMeasure) ∧
      Tendsto (fun k ↦ eLpNorm (jet (w k - preglue x u v (R k))) p stripMeasure) l (𝓝 0) := by
  obtain ⟨C, κ, hκ, ρ, hρ, hwx, hwm, hwp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck hH hHper hW hJ hJper
      hK hKW hJt hx hx1 hnd hxm hxm1 hndm hxp hxp1 hndp hw hwper hwK hwF hneck hendm hendp
  -- One constant `C'` and one rate `κ' = min κ κ₀` for the neck, the ends and the levels.
  set C' := max (max C 0) (max C₀ 0)
  have hC : C ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hC₀ : C₀ ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hC' : 0 ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  exact Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue (xm := xm) (xp := xp) p hp
    (lt_min hκ hκ₀) hR
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le (by norm_num)) hx) hu hv
    (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu hwv hdwv
    (by filter_upwards [hux, eventually_ge_atTop 0] with s hs hs0 t ht
        simpa only [(hx t).deriv] using
          (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hum, eventually_le_atBot 0] with s hs hs0 t ht
        simpa only [(hxm t).deriv] using
          (hs t ht).trans (mul_exp_mul_le_mul_exp_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hvx, eventually_le_atBot 0] with s hs hs0 t ht
        simpa only [(hx t).deriv] using
          (hs t ht).trans (mul_exp_mul_le_mul_exp_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hvxp, eventually_ge_atTop 0] with s hs hs0 t ht
        simpa only [(hxp t).deriv] using
          (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hwx] with k hk s hs t ht
        simpa only [(hx t).deriv] using
          (hk s hs t ht).trans
            (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))
    (by filter_upwards [hwm] with k hk s hs t ht
        simpa only [(hxm t).deriv] using
          (hk s hs t ht).trans
            (mul_exp_mul_le_mul_exp_mul hC hC' (min_le_left _ _) (by linarith)))
    (by filter_upwards [hwp] with k hk s hs t ht
        simpa only [(hxp t).deriv] using
          (hk s hs t ht).trans
            (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))

/-- **The a priori estimate for Floer cylinders near a broken trajectory.** Under the hypotheses
of `eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue_of_neck`, let moreover `x` have period
one and `u`, `v` be `C²` and of period one in `t`. Then for `1 ≤ p < ∞` and every `r > 0`, for all
large `k` there is an element `ξ` of `W^{1,p}(ℝ × S¹, V)` of norm at most `r` whose jet is, almost
everywhere on the strip, the jet of `w_k - w_{R_k}`, where the pre-glued map is
`w_{R_k} = TauCeti.Floer.preglue x u v R_k`. -/
theorem eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxper : Periodic x 1)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxm1 : xm 1 = xm 0)
    (hndm : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xm t)) 1 v = v → v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t)) 1 v = v → v = 0)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xm t))‖ ≤
          C₀ * exp (κ₀ * s))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l)
    (hneck : ∀ δ > 0, ∃ T, ∀ᶠ k in l,
      (∀ z ∈ Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (hendm : ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ a,
      (∀ z ∈ Icc a (-(R k + T)) ×ˢ Icc 0 1, ‖w k z - xm z.2‖ ≤ δ) ∧
      ∫ z in Icc a (-(R k + T)) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (hendp : ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in l, ∃ ξ : W1p V p,
      (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (w k - preglue x u v (R k)) ∧
        ‖ξ‖ ≤ r := by
  obtain ⟨hmem, htend⟩ := eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue_of_neck hH hHper
    hW hJ hJper hK hKW hJt hx (by simpa using hxper 0) hnd hxm hxm1 hndm hxp hxp1 hndp
    (hu.of_le one_le_two) (hv.of_le one_le_two) hκ₀ hux hum hvx hvxp hR hw hwper hwK hwF hwu hdwu
    hwv hdwv hneck hendm hendp p (zero_lt_one.trans_le Fact.out).ne'
  -- `w_k - w_{R_k}` is `C²` and of period one in `t`.
  have hx2 : ContDiff ℝ 2 x :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hH.of_le (by norm_num)) hx
  refine eventually_exists_ae_eq_jet_and_norm_le hpt
    (fun k ↦ ((hw k).of_le (by norm_num)).sub (contDiff_preglue hx2 hu hv)) (fun k s t ↦ ?_) hmem
    htend hr
  exact congrArg₂ (· - ·) (hwper k s t) (periodic_preglue hxper hup hvp s t)

end TauCeti.SymplecticForm
