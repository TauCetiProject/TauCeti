/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.ThinNeck
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Surjectivity
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# Cylinders with domain-dependent data converging to a broken configuration are glued solutions

Let `D = (J_v, K_s^v, K_t^v)` be Floer data on the cylinder that are the cylindrical data
`(J₋(t), 0, H₋(t))` for `s ≤ -S₀` and `(J₊(t), 0, H₊(t))` for `s ≥ S₀`, such as a continuation
cylinder or the pair of pants capped at one input by a PSS plane, read on the cylinder. At the
boundary of a one-dimensional moduli space of solutions of `D`, a Floer cylinder `u` of the datum
`H₋(t) dt` breaks off the negative end of a solution `v` of `D`, at an orbit `x` of `H₋`. The
surjectivity of gluing for this configuration
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub`) says that
solutions `w_k` of the translated data `D(s - R_k, t)` converging to `(u, v)` are eventually the
solutions that the gluing construction attaches to small kernel elements, provided
the necks and the ends of `w_k` are uniformly exponentially thin. This file removes that proviso:
the thinness follows from the convergence of `w_k` and of the actions of its loops at the ends
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`),
since `w_k` solves the Floer equation of `H₋(t) dt` on `s < R_k - S₀` and that of `H₊(t) dt` on
`s > R_k + S₀`. So the solutions converging to the broken configuration are glued solutions
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub_of_tendsto`),
under hypotheses on the limit configuration, the data and the convergence alone.

The two theorems use different constants: the surjectivity theorem takes one rate `κ` and one
constant `C` for the convergence of `u` and `v` and for the thinness of `w_k`, while the thinness
comes with its own. The smaller rate and the larger constant serve both. The target is a symplectic
vector space.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub_of_tendsto`:
  solutions of domain-dependent data converging to a Floer cylinder broken off their negative end,
  with converging end actions, are glued solutions.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
-/

public section

open Set Filter Topology MeasureTheory Function ContinuousLinearMap
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Where the data `D` are the cylindrical data of `H(t) dt` and `J(t)`, the Floer equation of the
data translated by `-R` is the Floer equation of `H(t) dt`, as complex linearity of `du - X_K`. -/
private theorem isComplexLinearMap_of_floerOperator_comp_sub_eq_zero (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {Jv : ℝ × ℝ → V → V →L[ℝ] V}
    {Ksv Ktv : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {R : ℝ} {z : ℝ × ℝ}
    (hd : Jv (z - (R, 0)) = (fun y ↦ (J (z - (R, 0)).2 y).toLinearMap.toContinuousLinearMap) ∧
      Ksv (z - (R, 0)) = 0 ∧ Ktv (z - (R, 0)) = H (z - (R, 0)).2)
    (hF : ω.floerOperator (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
      (fun z ↦ Ktv (z - (R, 0))) w z = 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (w z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) w z : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨hJ, hKs, hKt⟩ := hd
  simp only [Prod.snd_sub, sub_zero] at hJ hKt
  exact (ω.floerOperator_eq_zero_iff (fun z y ↦ J z.2 y) _ _ w z).1
    ((ω.floerOperator_congr_data w hJ hKs hKt).symm.trans hF)

/-- **Solutions of domain-dependent data converging to a Floer cylinder broken off their negative
end are glued solutions.** Let `2 < p < ∞`. Let `H₋`, `H₊` be `C³` Hamiltonians and `J₋`, `J₊`
families of almost complex structures, all of period one in time, the structures `C²` on open sets
`W₋, W₊ ⊇ ℝ × K` and tamed by `ω` on a compact set `K`, such that the suspensions of the Hamiltonian
vector fields are globally Lipschitz and every one-periodic orbit of `H₋` or of `H₊` in `K` is
nondegenerate. Let `D = (J_v, K_s^v, K_t^v)` be data that are the cylindrical data
`(J₋(t), 0, H₋(t))` for `s ≤ -S₀` and `(J₊(t), 0, H₊(t))` for `s ≥ S₀`, with `J_v` bounded and the
derivatives in the target point of `J_v` and of the zeroth-order term of `D` bounded and Lipschitz.

Let `u` be a `C²` Floer cylinder of `H₋(t) dt` and `J₋(t)`, and `v` a `C²` solution of `D`, both of
period one in `t`, with linearized operators `D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` that
have bounded right inverses `Q_u`, `Q_v`, and bounded `t`-derivatives. Let `x`, `x₋` be one-periodic
orbits of `H₋` and `x₊` one of `H₊`, all in `K`, such that in `C¹` at the rate `e^{-κ |s|}`, `u`
converges to `x` as `s → +∞` and to `x₋` as `s → -∞`, and `v` to `x` as `s → -∞` and to `x₊` as
`s → +∞`.

Let `R_k → ∞` and `w_k` be `C³` cylinders of period one in `t` solving the Floer equation of the
translated data `D(s - R_k, t)`, with loops in `K` for `s < R_k - S₀` and for `s > R_k + S₀`, such
that the translates `w_k(s ∓ R_k, t)` converge to `u` and to `v` in `C¹`, locally uniformly, and for
all large `k` the actions of the loops of `w_k` tend to `A_{H₋}(x₋)` as `s → -∞` and to
`A_{H₊}(x₊)` as `s → ∞`.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of the linearized operator `D_{w_{R_k}}` of the
translated data along the pre-glued map `w_{R_k} = TauCeti.Floer.preglue x u v R_k`, of norm at
most `8 (‖Q_u‖ + ‖Q_v‖)`. The class `ξ ∈ W^{1,p}(ℝ × S¹, V)` of the jet of `w_k - w_{R_k}` has norm
at most `ε`, its kernel component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` is a
weak solution of the Floer equation, and `ξ` is the only weak solution of norm at most `r` with that
kernel component.

This is `exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub`, whose
neck and end bounds on `w_k` are given by
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`. -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub_of_tendsto
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {K : Set V}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Wm Wp : Set (ℝ × V)}
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) (hWm : IsOpen Wm)
    (hJm : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) Wm)
    (hJmper : Periodic Jm 1) (hKWm : univ ×ˢ K ⊆ Wm) (hJmt : ∀ t, ∀ y ∈ K, ω.Tames (Jm t y))
    {Λm : ℝ≥0} (hLm : LipschitzWith Λm (ω.timeDependentHamiltonianSuspension Hm))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) (hWp : IsOpen Wp)
    (hJp : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) Wp)
    (hJpper : Periodic Jp 1) (hKWp : univ ×ˢ K ⊆ Wp) (hJpt : ∀ t, ∀ y ∈ K, ω.Tames (Jp t y))
    {Λp : ℝ≥0} (hLp : LipschitzWith Λp (ω.timeDependentHamiltonianSuspension Hp))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hK : IsCompact K) {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxmper : Periodic xm 1) (hxmK : ∀ t, xm t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
        C * Real.exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
        C * Real.exp (-(κ * s)))
    {Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksv Ktv : ℝ × ℝ → V → ℝ} {S₀ : ℝ}
    (hJv : ContDiff ℝ 1 (uncurry Jv)) (hKsv : ContDiff ℝ 2 (uncurry Ksv))
    (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdm : ∀ z : ℝ × ℝ, z.1 ≤ -S₀ →
      Jv z = (fun y ↦ (Jm z.2 y).toLinearMap.toContinuousLinearMap) ∧ Ksv z = 0 ∧ Ktv z = Hm z.2)
    (hdp : ∀ z : ℝ × ℝ, S₀ ≤ z.1 →
      Jv z = (fun y ↦ (Jp z.2 y).toLinearMap.toContinuousLinearMap) ∧ Ksv z = 0 ∧ Ktv z = Hp z.2)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator
      (fun z y ↦ (Jm z.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u
        z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun z y ↦ (Jm z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {M₁ M₂ N₁ N₂ : ℝ≥0} {J'v : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'v : ℝ × ℝ → V → V →L[ℝ] V} (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJv' : ∀ z y, HasFDerivAt (Jv z) (J'v z y) y) (hJ'vK : ∀ z y, ‖J'v z y‖ ≤ M₁)
    (hJ'vL : ∀ z, LipschitzWith M₂ (J'v z))
    (hGv' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Jv Ksv Ktv z) (G'v z y) y)
    (hG'vK : ∀ z y, ‖G'v z y‖ ≤ N₁) (hG'vL : ∀ z, LipschitzWith N₂ (G'v z))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwKm : ∀ k, ∀ s ∈ Iio (R k - S₀), ∀ t, w k (s, t) ∈ K)
    (hwKp : ∀ k, ∀ s ∈ Ioi (R k + S₀), ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ Jv (z - (R k, 0)))
      (fun z ↦ Ksv (z - (R k, 0))) (fun z ↦ Ktv (z - (R k, 0))) (w k) z = 0)
    (hAwm : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction Hm (fun t ↦ w k (s, t))) atBot
      (𝓝 (ω.hamiltonianAction Hm xm)))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction Hp (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction Hp xp)))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l, ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
      (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R k, 0))) (fun z ↦ Ksv (z - (R k, 0)))
          (fun z ↦ Ktv (z - (R k, 0))) (preglue x u v (R k))).comp Q =
        ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∃ ξ : W1p V p,
        (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (w k - preglue x u v (R k)) ∧
        ‖ξ‖ ≤ ε ∧
        ‖ξ - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R k, 0))) (fun z ↦ Ksv (z - (R k, 0)))
            (fun z ↦ Ktv (z - (R k, 0))) (preglue x u v (R k)) ξ)‖ ≤ ε ∧
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksv (z - (R k, 0)))
                (preglue x u v (R k) z + continuousValue p ξ z) +
            Jv (z - (R k, 0)) (preglue x u v (R k) z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktv (z - (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p ξ z)) = 0) ∧
        ∀ η : W1p V p, ‖η‖ ≤ r →
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
                ω.hamiltonianVectorField (Ksv (z - (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p η z) +
              Jv (z - (R k, 0)) (preglue x u v (R k) z + continuousValue p η z)
                (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (Ktv (z - (R k, 0)))
                    (preglue x u v (R k) z + continuousValue p η z)) = 0) →
          η - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R k, 0)))
              (fun z ↦ Ksv (z - (R k, 0))) (fun z ↦ Ktv (z - (R k, 0)))
              (preglue x u v (R k)) η) =
            ξ - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R k, 0)))
              (fun z ↦ Ksv (z - (R k, 0))) (fun z ↦ Ktv (z - (R k, 0)))
              (preglue x u v (R k)) ξ) →
          η = ξ := by
  -- On `s < R_k - S₀` and on `s > R_k + S₀` the cylinders `w_k` solve the Floer equations of
  -- `H₋(t) dt` and `H₊(t) dt`, so their necks and ends are uniformly exponentially thin.
  obtain ⟨C', κ', hκ', ρ, hρ, hwx, hwm, hwp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto hHm hHmper hWm hJm
      hJmper hKWm hJmt hLm hndm hHp hHpper hWp hJp hJpper hKWp hJpt hLp hndp hK hx hxper hxK hxm
      hxmper hxmK hxp hxpper hxpK (hu.of_le one_le_two) (hv.of_le one_le_two) hκ
      (hux.mono fun _ hs t _ ↦ hs t) hum (hvx.mono fun _ hs t _ ↦ hs t) hvxp hR hw hwper hwKm hwKp
      (fun k z hz ↦ ω.isComplexLinearMap_of_floerOperator_comp_sub_eq_zero
        (hdm _ (by simp only [Prod.fst_sub]; linarith [mem_Iio.1 hz.1])) (hwF k z ⟨trivial, hz.2⟩))
      (fun k z hz ↦ ω.isComplexLinearMap_of_floerOperator_comp_sub_eq_zero
        (hdp _ (by simp only [Prod.fst_sub]; linarith [mem_Ioi.1 hz.1])) (hwF k z ⟨trivial, hz.2⟩))
      hAwm hAwp hwu hdwu hwv hdwv
  -- The smaller rate and the larger constant serve the convergence of `u` and `v` and the
  -- thinness of `w_k` at once.
  have hC : C ≤ max (max C C') 0 := le_max_of_le_left (le_max_left _ _)
  have hC' : C' ≤ max (max C C') 0 := le_max_of_le_left (le_max_right _ _)
  have hC₁ : 0 ≤ max (max C C') 0 := le_max_right _ 0
  have hκ₁ : min κ κ' ≤ κ := min_le_left κ κ'
  have hκ₁' : min κ κ' ≤ κ' := min_le_right κ κ'
  refine ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub hp hpt
    (J := fun t y ↦ (Jm t y).toLinearMap.toContinuousLinearMap) (H := Hm) (C := max (max C C') 0)
    (κ := min κ κ') (xm := xm) (xp := xp) (ρ := ρ) (fun t ↦ by simp only [hJmper t]) hHmper hx
    hxper hu hv hup hvp (lt_min hκ hκ') ?_ ?_ ?_ ?_ ?_ ?_ hJv hKsv hKtv
    ((eventually_le_atBot (-S₀)).mono fun s hs t ↦ hdm (s, t) hs) huF hvF hQu hQv huB hvB hJvC
    hJv' hJ'vK hJ'vL hGv' hG'vK hG'vL hR (fun k ↦ (hw k).of_le (by norm_num))
    (fun k s t ↦ hwper k s t) hwF hwu hdwu hwv hdwv ?_ ?_ ?_
  · exact (hux.and (eventually_ge_atTop 0)).mono fun s hs t ↦ (le_add_of_nonneg_right
      (norm_nonneg _)).trans ((hs.1 t).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC₁ hκ₁ hs.2))
  · exact (hux.and (eventually_ge_atTop 0)).mono fun s hs t ↦ (le_add_of_nonneg_left
      (norm_nonneg _)).trans ((hs.1 t).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC₁ hκ₁ hs.2))
  · exact (hvx.and (eventually_le_atBot 0)).mono fun s hs t ↦ (le_add_of_nonneg_right
      (norm_nonneg _)).trans ((hs.1 t).trans (mul_exp_mul_le_mul_exp_mul hC hC₁ hκ₁ hs.2))
  · exact (hvx.and (eventually_le_atBot 0)).mono fun s hs t ↦ (le_add_of_nonneg_left
      (norm_nonneg _)).trans ((hs.1 t).trans (mul_exp_mul_le_mul_exp_mul hC hC₁ hκ₁ hs.2))
  · exact (hum.and (eventually_le_atBot 0)).mono fun s hs t ht ↦ (hxm t).deriv ▸
      (hs.1 t ht).trans (mul_exp_mul_le_mul_exp_mul hC hC₁ hκ₁ hs.2)
  · exact (hvxp.and (eventually_ge_atTop 0)).mono fun s hs t ht ↦ (hxp t).deriv ▸
      (hs.1 t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC₁ hκ₁ hs.2)
  · exact hwx.mono fun k hk s hs t ht ↦ (hx t).deriv ▸
      (hk s hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC' hC₁ hκ₁' (by linarith))
  · exact hwm.mono fun k hk s hs t ht ↦ (hxm t).deriv ▸
      (hk s hs t ht).trans (mul_exp_mul_le_mul_exp_mul hC' hC₁ hκ₁' (by linarith))
  · exact hwp.mono fun k hk s hs t ht ↦ (hxp t).deriv ▸
      (hk s hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC' hC₁ hκ₁' (by linarith))

end TauCeti.SymplecticForm
