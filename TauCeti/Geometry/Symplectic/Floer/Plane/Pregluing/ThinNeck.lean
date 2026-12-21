/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.APriori
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck

/-!
# Thin necks of PSS planes converging to a broken PSS plane

Let `w_k` be maps of the PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose end, read in
the end lift `φ(s, t) = exp (2π (s + i t))` of the positive plane
(`TauCeti.Floer.PSSPlane.cylindricalEndLift`), solves the Floer equation
`∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` beyond a height `R₁`, with values there in a compact set
`K` on which every one-periodic orbit of `H` is nondegenerate. Suppose that the `w_k` converge to a
plane `u` broken at an orbit `x` into a Floer cylinder `v` from `x` to `x₊`, with gluing parameters
`R_k → ∞`:

* `w_k → u` in `C¹`, locally uniformly on the plane;
* read in `φ`, the translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹`, locally uniformly;
* no energy is lost at the end: the loops of `u` read in `φ` have actions tending to `A_H(x)`, those
  of `v` to `A_H(x)` and `A_H(x₊)`, and for all large `k` those of `w_k` to `A_H(x₊)`.

This file proves that the neck and the end of such a sequence are thin, and hence that it satisfies
uniform exponential bounds on the neck and on the end, proved here as (in the namespace
`TauCeti.Floer.PSSPlane`)
`exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`: with
constants `C`, `κ > 0` and `ρ ≥ 0` independent of `k`, for all large `k` the readings of `w_k` in
`φ` are within `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ`, and within `C e^{-κ (s - 2 R_k)}` of that over `x₊` for `s ≥ 2 R_k + ρ`.
These are the conclusions of the neck bounds read in a chart (in the namespace
`TauCeti.SymplecticForm`)
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_neck`, for the chart `φ`
on the whole plane, with its hypotheses on the neck and the end derived from the convergence and
the actions at the end rather than assumed, as for pairs of pants (in the namespace
`TauCeti.SymplecticForm`) in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`.
They are, after `X_{H_t}(y(t)) = y'(t)`, the hypotheses on `w_k` of the convergence of the
orthonormal jets of `w_k - w_{R_k}`
(`TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`),
through which they feed the surjectivity argument for gluing of `Plane/Pregluing/Surjectivity.lean`;
this file does not prove gluing itself.

The readings `w_k ∘ φ` are Floer half-cylinders beyond the height `R₁`, of period one in `t`. Their
necks and ends are thin by the energy accounting and the isolation of nondegenerate orbits for
half-cylinders (`TauCeti.SymplecticForm.`
`eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck` and
`TauCeti.SymplecticForm.`
`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end`), which ask only
for the convergence of the loops of the readings at `t = 0` and in action. On the side of `u` it
follows from the convergence on the plane read through `φ`
(`TauCeti.SymplecticForm.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn`),
and on the side of `v` from the convergence of the translates
(`TauCeti.SymplecticForm.tendsto_hamiltonianAction_comp_add`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
-/

public section

open Filter Set Function Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped NNReal Manifold

namespace TauCeti.Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

open SymplecticForm in
/-- **Uniform neck and end bounds for PSS planes converging to a broken PSS plane.** Let `H`, `J`,
`W` and `K` be as in the neck bounds read in a chart (in the namespace `TauCeti.SymplecticForm`)
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_neck`, with the
suspension of `X_H` globally Lipschitz and every one-periodic orbit of `H` in `K` nondegenerate,
and let `x`, `x₊` be one-periodic orbits of `H` in `K`. Let `u` be a `C¹` map on the plane whose
reading in the end lift `φ` of the positive plane converges to `x` at `t = 0` and in action, and
`v` a `C¹` map whose loops have actions tending to `A_H(x)` as `s → -∞` and to `A_H(x₊)` as
`s → ∞`, with `v(s, 0) → x₊(0)`. Let `w_k` be `C³` maps on the plane whose readings beyond the
height `R₁` lie in `K` and solve the Floer equation of `(J, H)`, with actions tending to `A_H(x₊)`
for all large `k`, and `R_k → ∞`, such that `w_k → u` in `C¹` locally uniformly and the translates
`w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`,
and `C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ`. -/
theorem exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, 0)) atTop (𝓝 (x 0)))
    (hAux : Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ realChart positive.cylindricalEndLift) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (w k ∘ realChart positive.cylindricalEndLift) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (w k ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwu : TendstoLocallyUniformly w u l)
    (hdwu : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0)))
      (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * Real.exp (-(κ * (s - 2 * R k)))) := by
  set φ := realChart positive.cylindricalEndLift
  have hφ : ContDiff ℝ 3 φ := contDiff_realChart positive.contDiff_cylindricalEndLift
  -- The readings `w_k ∘ φ` are Floer half-cylinders beyond the height `R₁`.
  have hrC (k : ι) : ContDiffOn ℝ 3 (w k ∘ φ) (Ioi R₁ ×ˢ univ) := ((hw k).comp hφ).contDiffOn
  have hrper (k : ι) (s : ℝ) (_ : s ∈ Ioi R₁) : Periodic (fun t ↦ (w k ∘ φ) (s, t)) 1 :=
    periodic_comp_realChart_cylindricalEndLift _ (w k) s
  -- The loops of the readings converge to those of `u` at every height, and to those of `v` at
  -- the heights `s + 2 R_k`.
  have hslice : ∀ᶠ s in atTop,
      Tendsto (fun k ↦ (w k ∘ φ) (s, 0)) l (𝓝 ((u ∘ φ) (s, 0))) ∧
      Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ (w k ∘ φ) (s, t))) l
        (𝓝 (ω.hamiltonianAction H (fun t ↦ (u ∘ φ) (s, t)))) :=
    .of_forall fun s ↦ ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn
      hH.continuous isOpen_univ hu.contDiffOn (fun k ↦ ((hw k).of_le (by norm_num)).contDiffOn)
      (tendstoLocallyUniformlyOn_univ.2 hwu) (tendstoLocallyUniformlyOn_univ.2 hdwu)
      (hφ.of_le (by norm_num)) (a₀ := s - 1) (mapsTo_univ _ _) (sub_one_lt s)
  have hR2 : Tendsto (fun k ↦ 2 * R k) l atTop := hR.const_mul_atTop two_pos
  have hAv (s : ℝ) := ω.tendsto_hamiltonianAction_comp_add hH.continuous (s := s)
    (.of_forall fun k ↦ (((hw k).comp hφ).of_le (by norm_num)).contDiffOn) hv hwv hdwv
  -- The return maps at the asymptotic orbits fix no nonzero vector.
  have hdy {y : ℝ → V} (hyper : Periodic y 1)
      (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hyK : ∀ t, y t ∈ K)
      (ξ : V) (hξ : dysonSeriesLeft
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 ξ = ξ) : ξ = 0 :=
    ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL (hH.of_le (by norm_num)) hy
      (hnd y hyper hy hyK) hξ
  refine exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_neck
    hH hHper hW hJ hJper hK hKW hJt hx (by simpa using hxper 0) (hdy hxper hx hxK)
    hxp (by simpa using hxpper 0) (hdy hxpper hxp hxpK) hφ (U := univ) (a₀ := 0)
    (fun _ _ ↦ mem_univ _) realChart_positive_add_one (hR.eventually_ge_atTop 0)
    (fun k ↦ (hw k).contDiffOn) hwK hwF ?_ ?_
  -- The neck is thin.
  · exact eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck hH hHper hW
      hJ hJper hK hKW hJt hL hnd hxper hx hxK hux hAux hAvx hR2 hrC hrper
      (fun k s hs t ↦ hwK k (s, t) (le_of_lt hs)) (fun k z hz ↦ hwF k z (le_of_lt hz.1))
      (hslice.mono fun _ h ↦ h.1) (hslice.mono fun _ h ↦ h.2) (.of_forall hAv)
  -- The end beyond the neck is thin.
  · exact eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end hH
      hHper hW hJ hJper hK hKW hJt hL hnd hxpper hxp hxpK hvxp hAvxp
      (hR2.eventually_ge_atTop 0) hrC hrper (fun k s hs t ↦ hwK k (s, t) (le_of_lt hs))
      (fun k z hz ↦ hwF k z (le_of_lt hz.1)) hAwxp
      (.of_forall fun s ↦ by simpa only [Prod.mk_add_mk, add_zero] using
        (hwv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (s, 0)))
      (.of_forall hAv)

end TauCeti.Floer.PSSPlane
