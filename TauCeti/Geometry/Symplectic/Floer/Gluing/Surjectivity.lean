/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.NeckConstraint
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Analysis.Calculus.LevelCrossing
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Floer cylinders converging to a broken trajectory lie in the glued family

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `u` and `v` be Floer
trajectories forming a trajectory broken once at a nondegenerate one-periodic orbit `x`. The gluing
theorem gives, for every large gluing parameter `R`, a Floer cylinder `w_R + ξ_R` near the pre-glued
map `w_R = TauCeti.Floer.preglue x u v R`, normalized by the neck constraints
`TauCeti.CylinderSobolev.neckConstraint`: it meets a hyperplane transverse to `u` at
`zu - (R, 0)` and one transverse to `v` at `zv + (R, 0)`
(`TauCeti.SymplecticForm.`
`exists_eventually_exists_neckConstraint_eq_zero_ae_floer_preglue_add`).

This file proves that near the broken trajectory there are no other Floer cylinders up to
translation. Let `w_k` be Floer cylinders converging to `(u, v)` with gluing parameters `R_k → ∞`,
without loss of energy at the ends. Then there are translations `a_k → 0` and gluing parameters
`R'_k` with `R'_k - R_k → 0` such that `w_k (· + (a_k, 0)) = w_{R'_k} + ξ_{R'_k}` on the whole
cylinder, for every large `k`
(`exists_tendsto_eventually_comp_add_eq_preglue_add_continuousValue`, in the namespace
`TauCeti.SymplecticForm`). This is the surjectivity of the gluing map onto a neighbourhood of the
broken trajectory.

The proof has three steps.

* **The slices.** Since `u` crosses the first hyperplane transversely, so do the translates of
  `w_k`, at heights `s_k → 0` (`TauCeti.exists_tendsto_eventually_eq_of_tendsto_of_hasDerivAt`),
  and likewise at heights `s'_k → 0` for `v`. The translation by `a_k = (s_k + s'_k) / 2` and the
  parameter `R'_k = R_k + (s'_k - s_k) / 2` put both crossings where the neck constraints want them.
* **The a priori estimate.** The translated cylinders converge to the broken trajectory with the
  parameters `R'_k`, so their differences from `w_{R'_k}` tend to zero in `W^{1,q}` (`TauCeti.`
  `SymplecticForm.`
  `eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction`).
* **Uniqueness.** The difference solves the constrained equation, so it is `ξ_{R'_k}`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of gluing.
-/

public section

open Filter Set Function MeasureTheory Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V]

/-- Locally uniform convergence to a continuous limit is not affected by translations that tend to
zero. -/
private theorem tendstoLocallyUniformly_comp_add {β ι : Type*} [UniformSpace β] {l : Filter ι}
    {f : ι → ℝ × ℝ → β} {g : ℝ × ℝ → β} (hf : TendstoLocallyUniformly f g l) (hg : Continuous g)
    {s : ι → ℝ} (hs : Tendsto s l (𝓝 0)) :
    TendstoLocallyUniformly (fun k z ↦ f k (z + (s k, 0))) g l := by
  have ho : Tendsto (fun k ↦ -((s k, 0) : ℝ × ℝ)) l (𝓝 0) := by
    simpa only [Prod.mk_zero_zero, neg_zero] using
      (hs.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))).neg
  refine tendstoLocallyUniformlyOn_univ.1 ?_
  simpa only [add_zero, image_id', sub_neg_eq_add, sub_zero] using
    (tendstoLocallyUniformlyOn_univ.2 hf).comp_sub_of_tendsto isOpen_univ hg.continuousOn ho

variable [NormedSpace ℝ V]

/-- If continuous maps `f k` converge to `g` pointwise and the functional `m` crosses its level at
`z₀` along `s ↦ g (z₀ + (s, 0))` with nonzero speed, then it crosses that level along `f k` at
heights `s k → 0`. -/
private theorem exists_tendsto_eventually_apply_add_eq {ι : Type*} {l : Filter ι}
    {f : ι → ℝ × ℝ → V} {g : ℝ × ℝ → V} (hf : ∀ k, Continuous (f k))
    (hfg : TendstoLocallyUniformly f g l) {z₀ : ℝ × ℝ} (hg : DifferentiableAt ℝ g z₀)
    {m : V →L[ℝ] ℝ} (hm : m (fderiv ℝ g z₀ (1, 0)) ≠ 0) :
    ∃ s : ι → ℝ, Tendsto s l (𝓝 0) ∧ ∀ᶠ k in l, m (f k (z₀ + (s k, 0))) = m (g z₀) := by
  have hline : HasDerivAt (fun s : ℝ ↦ z₀ + (s, (0 : ℝ))) (1, 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).const_add z₀
  have hg' : HasFDerivAt g (fderiv ℝ g z₀) (z₀ + ((0 : ℝ), (0 : ℝ))) := by
    simpa only [Prod.mk_zero_zero, add_zero] using hg.hasFDerivAt
  have h := exists_tendsto_eventually_eq_of_tendsto_of_hasDerivAt (l := l)
    (f := fun k s ↦ m (f k (z₀ + (s, 0)))) (g := fun s ↦ m (g (z₀ + (s, 0))))
    (.of_forall fun k ↦ m.continuous.comp ((hf k).comp (by fun_prop)))
    (.of_forall fun s ↦ (m.continuous.tendsto _).comp (hfg.tendsto_at _))
    (m.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hg'.comp_hasDerivAt (0 : ℝ) hline)) hm
  simpa only [Prod.mk_zero_zero, add_zero] using h

/-- **Matching the two slices by a translation and a change of the gluing parameter.** Let the
translates `w k (· - (R k, 0))` and `w k (· + (R k, 0))` of continuous maps converge locally
uniformly to `u` and `v`, and let `lu`, `lv` cross their levels at `zu`, `zv` along `u`, `v` with
nonzero speed. Then there are translations `a k → 0` and parameters `R' k` with `R' k - R k → 0`
such that `w k (· + (a k, 0))` passes through the level of `lu` at `zu - (R' k, 0)` and that of
`lv` at `zv + (R' k, 0)`; and `w k` at the translates by `a k ∓ R' k` is `w k (· ∓ (R k, 0))`
translated by an amount tending to zero. -/
private theorem exists_tendsto_eventually_neck_levels_eq {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × ℝ → V} {u v : ℝ × ℝ → V} {R : ι → ℝ} (hw : ∀ k, Continuous (w k))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l) {zu zv : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u zu) (hv : DifferentiableAt ℝ v zv) {lu lv : V →L[ℝ] ℝ}
    (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0) (hlv : lv (fderiv ℝ v zv (1, 0)) ≠ 0) :
    ∃ a R' s s' : ι → ℝ, Tendsto a l (𝓝 0) ∧ Tendsto (fun k ↦ R' k - R k) l (𝓝 0) ∧
      Tendsto s l (𝓝 0) ∧ Tendsto s' l (𝓝 0) ∧
      (∀ k (z : ℝ × ℝ), z - (R' k, 0) + (a k, 0) = z + (s k, 0) - (R k, 0)) ∧
      (∀ k (z : ℝ × ℝ), z + (R' k, 0) + (a k, 0) = z + (s' k, 0) + (R k, 0)) ∧
      (∀ᶠ k in l, lu (w k (zu - (R' k, 0) + (a k, 0))) = lu (u zu)) ∧
      ∀ᶠ k in l, lv (w k (zv + (R' k, 0) + (a k, 0))) = lv (v zv) := by
  obtain ⟨s, hs, hsu⟩ :=
    exists_tendsto_eventually_apply_add_eq (fun k ↦ (hw k).comp (by fun_prop)) hwu hu hlu
  obtain ⟨s', hs', hsv⟩ :=
    exists_tendsto_eventually_apply_add_eq (fun k ↦ (hw k).comp (by fun_prop)) hwv hv hlv
  have h₁ (k : ι) (z : ℝ × ℝ) : z - (R k + (s' k - s k) / 2, 0) + ((s k + s' k) / 2, 0) =
      z + (s k, 0) - (R k, 0) := by
    ext <;> simp; ring
  have h₂ (k : ι) (z : ℝ × ℝ) : z + (R k + (s' k - s k) / 2, 0) + ((s k + s' k) / 2, 0) =
      z + (s' k, 0) + (R k, 0) := by
    ext <;> simp; ring
  refine ⟨fun k ↦ (s k + s' k) / 2, fun k ↦ R k + (s' k - s k) / 2, s, s',
    by simpa using (hs.add hs').div_const 2, by simpa using (hs'.sub hs).div_const 2, hs, hs', h₁,
    h₂, ?_, ?_⟩
  · filter_upwards [hsu] with k hk
    rw [h₁]
    exact hk
  · filter_upwards [hsv] with k hk
    rw [h₂]
    exact hk

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

/-- **Uniqueness applied to one cylinder.** Let `w` be a Floer cylinder passing through the levels
of `lu` and `lv` on the two sides of the neck, whose difference from the pre-glued map has the jet
of `η ∈ W^{1,q}`. If the constrained weak solutions of norm at most `r` near the pre-glued map are
all equal to `ξ`, and `‖η‖ ≤ r`, then `w = w_R + ξ`. -/
private theorem eq_preglue_add_continuousValue_of_ae_eq_jet {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ∞) {x : ℝ → V} {u v w : ℝ × ℝ → V} {R r : ℝ}
    (hw : Differentiable ℝ w) (hwper : ∀ s t, w (s, t + 1) = w (s, t))
    (hwF : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) w z : ℝ × ℝ →ₗ[ℝ] V))
    (hp : Differentiable ℝ (preglue x u v R))
    (hpper : ∀ s t, preglue x u v R (s, t + 1) = preglue x u v R (s, t)) {zu zv : ℝ × ℝ}
    {lu lv : V →L[ℝ] ℝ} (hzu : zu.1 - R ≤ -1) (hzv : 1 ≤ zv.1 + R)
    (hu : lu (w (zu - (R, 0))) = lu (u zu)) (hv : lv (w (zv + (R, 0))) = lv (v zv))
    {ξ η : CylinderSobolev.W1p V q}
    (hη : (η : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure] jet (w - preglue x u v R))
    (hηr : ‖η‖ ≤ r)
    (hξ : ∀ η : CylinderSobolev.W1p V q, neckConstraint q zu zv lu lv R η = 0 → ‖η‖ ≤ r →
      (∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
            (J z.2 (preglue x u v R z + continuousValue q η z)).toLinearMap.toContinuousLinearMap
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue q η z)) = 0) →
          η = ξ) (z : ℝ × ℝ) :
    w z = preglue x u v R z + continuousValue q ξ z := by
  have h : ⇑(continuousValue q η) = w - preglue x u v R :=
    coe_continuousValue_eq_of_ae_eq_jet hq hqt (hw.continuous.sub hp.continuous)
      (fun s t ↦ by simp only [Pi.sub_apply, hwper, hpper]) η hη
  have hc : neckConstraint q zu zv lu lv R η = 0 := by
    rw [neckConstraint_eq_zero_iff (x := x) (u := u) (v := v) hzu hzv, h, Pi.sub_apply,
      Pi.sub_apply, add_sub_cancel, add_sub_cancel]
    exact ⟨hu, hv⟩
  have hweak := ω.ae_floer_add_of_floerOperator_eq_zero hq hqt
    (J := fun p y ↦ (J p.2 y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    (Kt := fun p ↦ H p.2) hp hw hpper hwper (fun z hz ↦ by
      rw [floerOperator_def]
      exact (ω.isComplexLinearMap_perturbedFDeriv_iff _ _ _ _ z).1 (hwF z hz)) hη
  rw [← hξ η hc hηr (by
    simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using hweak), h,
    Pi.sub_apply, add_sub_cancel]

/-- **Every Floer cylinder close to a broken trajectory is a glued one.** Let `H`, `J`, `K`, the
orbits `x`, `x₋`, `x₊`, the maps `u`, `v` and the Floer cylinders `w_k` with gluing parameters
`R_k → ∞` be as in
`eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction`: the translates
`w_k(s - R_k, t)` and `w_k(s + R_k, t)` converge to `u` and `v` in `C¹`, locally uniformly, and the
actions of the loops of `w_k` tend to those of `x₋` and `x₊` at the ends. Let `2 < q < ∞`, let
`zu`, `zv` be points and `lu`, `lv` functionals with `lu (∂s u zu) ≠ 0` and `lv (∂s v zv) ≠ 0`.

Let `ξ_R ∈ W^{1,q}` and `r > 0` be such that for every large `R`, every `η` with `‖η‖ ≤ r` that
satisfies the neck constraints and for which `w_R + η` solves the Floer equation almost everywhere
is `ξ_R`; for regular trajectories of index one they are provided by
`exists_eventually_exists_neckConstraint_eq_zero_ae_floer_preglue_add`. Then there are `a_k → 0`
and `R'_k` with `R'_k - R_k → 0` such that, for every large `k`, the translate `w_k(s + a_k, t)` is
the glued cylinder `w_{R'_k} + ξ_{R'_k}` at every point of the plane. -/
theorem exists_tendsto_eventually_comp_add_eq_preglue_add_continuousValue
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
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) {zu zv : ℝ × ℝ} {lu lv : V →L[ℝ] ℝ}
    (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0) (hlv : lv (fderiv ℝ v zv (1, 0)) ≠ 0) {r : ℝ}
    (hr : 0 < r) {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : CylinderSobolev.W1p V q, neckConstraint q zu zv lu lv R η = 0 →
      ‖η‖ ≤ r → (∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
            (J z.2 (preglue x u v R z + continuousValue q η z)).toLinearMap.toContinuousLinearMap
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue q η z)) = 0) →
          η = ξ R) :
    ∃ a R' : ι → ℝ, Tendsto a l (𝓝 0) ∧ Tendsto (fun k ↦ R' k - R k) l (𝓝 0) ∧
      ∀ᶠ k in l, ∀ z,
        w k (z + (a k, 0)) = preglue x u v (R' k) z + continuousValue q (ξ (R' k)) z := by
  -- Translate `w k` by `a k` and change `R k` to `R' k`, so as to meet both slices.
  obtain ⟨a, R', s, s', ha, hR', hs, hs', h₁, h₂, hcu, hcv⟩ :=
    exists_tendsto_eventually_neck_levels_eq (fun k ↦ (hw k).continuous) hwu hwv
      (hu.differentiable two_ne_zero zu) (hv.differentiable two_ne_zero zv) hlu hlv
  have hR'top : Tendsto R' l atTop := by
    simpa using hR'.add_atTop hR
  refine ⟨a, R', ha, hR', ?_⟩
  -- The translates satisfy the hypotheses of the a priori estimate with the parameters `R' k`.
  have hcu1 := hu.continuous_fderiv two_ne_zero
  have hcv1 := hv.continuous_fderiv two_ne_zero
  have hest := eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction
    hH hHper hW hJ hJper hK hKW hJt hL hnd hx hxper hxK hxm hxmper hxmK hxp hxpper hxpK hu hv hup
    hvp hκ₀ hux hum hvx hvxp hR'top (w := fun k z ↦ w k (z + (a k, 0)))
    (fun k ↦ (hw k).comp (by fun_prop)) (fun k s ↦ by simpa using hwper k (s + a k))
    (fun k s t ↦ by simpa using hwK k (s + a k) t)
    (fun k z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_add_right (a k) z
      (hwF k _ ⟨mem_univ _, by simpa using hz.2⟩))
    (hAwm.mono fun k h ↦ by
      simpa [comp_def] using h.comp (tendsto_atBot_add_const_right atBot (a k) tendsto_id))
    (hAwp.mono fun k h ↦ by
      simpa [comp_def] using h.comp (tendsto_atTop_add_const_right atTop (a k) tendsto_id))
    (by simpa only [h₁] using tendstoLocallyUniformly_comp_add hwu hu.continuous hs)
    (by simpa only [fderiv_comp_add_right, h₁] using tendstoLocallyUniformly_comp_add hdwu hcu1 hs)
    (by simpa only [h₂] using tendstoLocallyUniformly_comp_add hwv hv.continuous hs')
    (by simpa only [fderiv_comp_add_right, h₂] using tendstoLocallyUniformly_comp_add hdwv hcv1 hs')
    q hqt hr
  filter_upwards [hest, hcu, hcv, hR'top.eventually hξ, hR'top.eventually_ge_atTop (zu.1 + 1),
    hR'top.eventually_ge_atTop (1 - zv.1)] with k ⟨η, hη, hηr⟩ hku hkv hk hzu hzv
  -- The translate is a constrained solution near the pre-glued map, so it is `w_{R' k} + ξ (R' k)`.
  exact eq_preglue_add_continuousValue_of_ae_eq_jet (w := fun z ↦ w k (z + (a k, 0))) hq hqt
    (((hw k).differentiable three_ne_zero).comp (by fun_prop))
    (fun s t ↦ by simpa using hwper k (s + a k) t)
    (fun z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_add_right (a k) z
      (hwF k _ ⟨mem_univ _, by simpa using hz.2⟩))
    (differentiable_preglue (fun t ↦ (hx t).differentiableAt) (hu.differentiable two_ne_zero)
      (hv.differentiable two_ne_zero))
    (periodic_preglue hxper hup hvp) (by linarith) (by linarith) hku hkv hη hηr hk

end InnerProductSpace

end TauCeti.SymplecticForm
