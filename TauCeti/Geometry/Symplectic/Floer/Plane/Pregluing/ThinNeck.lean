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
`∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of a Hamiltonian `H₋` on a neck, at the heights
`R₁ < s < 2 R_k - S₀`, and that of a Hamiltonian `H₊` beyond it, at the heights
`s > max R₁ (2 R_k + S₀)`, with values there in a compact set `K` on which every one-periodic orbit
of `H₋` and of `H₊` is nondegenerate. Suppose that the `w_k` converge to a plane `u` broken at an
orbit `x` of `H₋` into a cylinder `v` from `x` to an orbit `x₊` of `H₊`, with gluing parameters
`R_k → ∞`:

* `w_k → u` in `C¹`, locally uniformly on the plane;
* read in `φ`, the translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹`, locally uniformly;
* no energy is lost at the end: the loops of `u` read in `φ` have actions tending to `A_{H₋}(x)`,
  those of `v` to `A_{H₋}(x)` and `A_{H₊}(x₊)`, and for all large `k` those of `w_k` to
  `A_{H₊}(x₊)`.

The cylinder `v` is a Floer cylinder of `H₋ = H₊` when the `w_k` solve the Floer equation of one
PSS plane, and a continuation cylinder from `H₋` to `H₊` when they solve that of a PSS plane with a
continuation neck at `2 R_k` (`TauCeti.Floer.PSSPlane.continuationPerturbation`).

This file proves that the neck and the end of such a sequence are thin, and hence that it satisfies
uniform exponential bounds on the neck and on the end, proved here as (in the namespace
`TauCeti.Floer.PSSPlane`)
`exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`: with
constants `C`, `κ > 0` and `ρ ≥ 0` independent of `k`, for all large `k` the readings of `w_k` in
`φ` are within `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ`, and within `C e^{-κ (s - 2 R_k)}` of that over `x₊` for `s ≥ 2 R_k + ρ`.
These are the conclusions of the decay theorem (in the namespace `TauCeti.SymplecticForm`)
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck_of_isOpen`,
with its hypotheses on the neck and the end derived from the convergence and the actions at the end
rather than assumed, as for pairs of pants (in the namespace `TauCeti.SymplecticForm`) in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`.
They are, after `X_{H_t}(y(t)) = y'(t)`, the hypotheses on `w_k` of the convergence of the
orthonormal jets of `w_k - w_{R_k}`
(`TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`),
through which they feed the surjectivity of gluing; this file does not prove gluing itself.

The readings `w_k ∘ φ` are `C³` cylinders of period one in `t`. Their necks and ends are thin by
the energy accounting and the isolation of nondegenerate orbits on the neck, which lies in the
region of `H₋`
(`TauCeti.SymplecticForm.`
`eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Ioo`), and on the
end, which lies in the region of `H₊`
(`TauCeti.SymplecticForm.`
`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd_of_max_lt`).
These ask only for the convergence of the loops of the readings at `t = 0` and in action. On the
side of `u` it follows from the convergence on the plane read through `φ`
(`TauCeti.SymplecticForm.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn`),
and on the side of `v` from the convergence of the translates
(`TauCeti.SymplecticForm.tendsto_hamiltonianAction_comp_add`).

The hypothesis that the readings solve the Floer equation of a cylinder holds far out on the end
for solutions of the Floer equation of the data of a PSS plane, or of a PSS plane with a
continuation neck, since there the data are those of the end
(`TauCeti.Floer.PSSPlane.`
`isComplexLinearMap_perturbedFDeriv_comp_realChart_of_floerOperator_eq_zero`).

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
  {ω : SymplecticForm V} {K : Set V}

open SymplecticForm in
/-- **Solutions on the plane read on its end as Floer cylinders.** Let `(J, K_s, K_t)` be Floer
data on the positive PSS plane which at the image `φ(ζ)` of a point `ζ = (s, t)` with `s ≥ 2` under
the end lift `φ` are the structure `J_e(t)` and the perturbation of the plane given by a period-one
`C¹` Hamiltonian `G`. If a map `w`, differentiable at `φ(ζ)`, solves the Floer equation of these
data at `φ(ζ)`, then its reading `w ∘ φ` solves the Floer equation
`∂_s v + J_e(t) (∂_t v - X_{G_t}(v)) = 0` of the cylinder at `ζ`. This is how the readings of the
planes in the thin-neck theorem below arise, for the data of a PSS plane or of a PSS plane with a
continuation neck (`TauCeti.Floer.PSSPlane.continuationPerturbation`). -/
theorem isComplexLinearMap_perturbedFDeriv_comp_realChart_of_floerOperator_eq_zero
    {G : ℝ → V → ℝ} (hG : Periodic G 1) (hGs : ContDiff ℝ 1 (uncurry G))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hJ : J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : Ks (realChart positive.cylindricalEndLift ζ) = fun y ↦ positive.perturbation G
      (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1)
    (hKt : Kt (realChart positive.cylindricalEndLift ζ) = fun y ↦ positive.perturbation G
      (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I)
    {w : ℝ × ℝ → V} (hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
      (realChart positive.cylindricalEndLift ζ) = 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Je ζ.2 ((w ∘ realChart positive.cylindricalEndLift) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ G z.2) (w ∘ realChart positive.cylindricalEndLift)
        ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  have h := (ω.floerOperator_eq_zero_iff J
    (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) w
    (realChart positive.cylindricalEndLift ζ)).1
    ((ω.floerOperator_congr_data w rfl hKs hKt).symm.trans hF)
  rw [hJ] at h
  exact isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift (T₀ := 2)
    (fun _ y _ hw ↦ perturbation_eq_smul_endAngularForm hw y) hG
    (by rw [endSign_positive, one_mul]; exact hζ) hw
    ((hGs.differentiable one_ne_zero).comp ((differentiable_const _).prodMk differentiable_id) _) h

open SymplecticForm in
/-- **Uniform neck and end bounds for PSS planes converging to a broken PSS plane.** Let `H₋`,
`H₊` be `C³` Hamiltonians of period one in time and `J₋`, `J₊` families of almost complex
structures of period one, `C²` on open sets `W₋, W₊ ⊇ ℝ × K` and tamed by `ω` on a compact set `K`,
such that the suspensions of the Hamiltonian vector fields are globally Lipschitz and every
one-periodic orbit of `H₋` or of `H₊` in `K` is nondegenerate. Let `x` be a one-periodic orbit of
`H₋` and `x₊` one of `H₊`, both in `K`. Let `u` be a `C¹` map on the plane whose reading in the end
lift `φ` of the positive plane converges to `x` at `t = 0` and in action, and `v` a `C¹` map whose
loops have actions tending to `A_{H₋}(x)` as `s → -∞` and to `A_{H₊}(x₊)` as `s → ∞`, with
`v(s, 0) → x₊(0)`. Let `w_k` be `C³` maps on the plane and `R_k → ∞` such that the readings
`w_k ∘ φ` lie in `K` and solve the Floer equation of `(J₋, H₋)` at the heights
`R₁ < s < 2 R_k - S₀` and that of `(J₊, H₊)` at the heights `s > max R₁ (2 R_k + S₀)`, with actions
tending to `A_{H₊}(x₊)` for all large `k`, and such that `w_k → u` in `C¹` locally uniformly and
the translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` of `H₋` on the neck
`|s - R_k| ≤ R_k - ρ`, and `C e^{-κ (s - 2 R_k)}` to that over `x₊` of `H₊` for `s ≥ 2 R_k + ρ`.
A Floer cylinder `v` breaking off the end is the case `H₋ = H₊`, `J₋ = J₊`; a continuation
cylinder from `H₋` to `H₊`, breaking off a plane with a continuation neck at `2 R_k`, is the case
`S₀ = 1`. -/
theorem exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Wm Wp : Set (ℝ × V)}
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) (hWm : IsOpen Wm)
    (hJm : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) Wm)
    (hJmper : Periodic Jm 1) (hKWm : univ ×ˢ K ⊆ Wm) (hJmt : ∀ t, ∀ y ∈ K, ω.Tames (Jm t y))
    {Lm : ℝ≥0} (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) (hWp : IsOpen Wp)
    (hJp : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) Wp)
    (hJpper : Periodic Jp 1) (hKWp : univ ×ˢ K ⊆ Wp) (hJpt : ∀ t, ∀ y ∈ K, ω.Tames (Jp t y))
    {Lp : ℝ≥0} (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hK : IsCompact K) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, 0)) atTop (𝓝 (x 0)))
    (hAux : Tendsto (fun s ↦ ω.hamiltonianAction Hm
        (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction Hm x)))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction Hm (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction Hm x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction Hp (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction Hp xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    {R₁ S₀ : ℝ}
    (hwKm : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ζ.1 < 2 * R k - S₀ →
      (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K)
    (hwKp : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → 2 * R k + S₀ < ζ.1 →
      (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K)
    (hwFm : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ζ.1 < 2 * R k - S₀ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jm ζ.2 ((w k ∘ realChart positive.cylindricalEndLift) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2)
          (w k ∘ realChart positive.cylindricalEndLift) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hwFp : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → 2 * R k + S₀ < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jp ζ.2 ((w k ∘ realChart positive.cylindricalEndLift) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2)
          (w k ∘ realChart positive.cylindricalEndLift) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction Hp
        (fun t ↦ (w k ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction Hp xp)))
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
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
              C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
              C * Real.exp (-(κ * (s - 2 * R k)))) := by
  set φ := realChart positive.cylindricalEndLift
  have hφ : ContDiff ℝ 3 φ := contDiff_realChart positive.contDiff_cylindricalEndLift
  -- The readings `w_k ∘ φ` are `C³` cylinders with loops of period one.
  have hr (k : ι) : ContDiff ℝ 3 (w k ∘ φ) := (hw k).comp hφ
  have hrper (k : ι) (s : ℝ) : Periodic (fun t ↦ (w k ∘ φ) (s, t)) 1 :=
    periodic_comp_realChart_cylindricalEndLift _ (w k) s
  -- The loops of the readings converge to those of `u` at every height, and to those of `v` at
  -- the heights `s + 2 R_k`.
  have hslice (s : ℝ) := ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn
    hHm.continuous isOpen_univ hu.contDiffOn (fun k ↦ ((hw k).of_le (by norm_num)).contDiffOn)
    (tendstoLocallyUniformlyOn_univ.2 hwu) (tendstoLocallyUniformlyOn_univ.2 hdwu)
    (hφ.of_le (by norm_num)) (a₀ := s - 1) (mapsTo_univ _ _) (sub_one_lt s)
  have hR2 : Tendsto (fun k ↦ 2 * R k) l atTop := hR.const_mul_atTop two_pos
  -- The neck lies at the heights `max R₁ S₀ < s < 2 R_k - max R₁ S₀`, where `H₋` governs.
  set a₀ := max R₁ S₀
  have hU (k : ι) : Ioo (0 + a₀) (2 * R k - a₀) ⊆ Ioo R₁ (2 * R k - S₀) := fun s hs ↦
    ⟨by linarith [hs.1, le_max_left R₁ S₀], by linarith [hs.2, le_max_right R₁ S₀]⟩
  refine
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck_of_isOpen
    hHm hHmper hWm hJm hJmper hKWm hJmt hHp hHpper hWp hJp hJpper hKWp hJpt hK hx
    (by simpa using hxper 0) (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLm
      (hHm.of_le (by norm_num)) hx (hndm x hxper hx hxK))
    hxp (by simpa using hxpper 0) (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLp
      (hHp.of_le (by norm_num)) hxp (hndp xp hxpper hxp hxpK))
    (Um := fun k ↦ Ioo R₁ (2 * R k - S₀)) (Up := fun k ↦ Ioi R₁ ∩ Ioi (2 * R k + S₀))
    (fun _ ↦ isOpen_Ioo) (fun _ ↦ isOpen_Ioi.inter isOpen_Ioi) (fun k ↦ (hr k).contDiffOn)
    (fun k s _ ↦ hrper k s)
    (fun k s hs t ↦ hwKm k (s, t) hs.1 hs.2) (fun k s hs t ↦ hwKp k (s, t) hs.1 hs.2)
    (fun k z hz ↦ hwFm k z hz.1.1 hz.1.2) (fun k z hz ↦ hwFp k z hz.1.1 hz.1.2)
    (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
  -- The neck is thin, at heights `T > max R₁ S₀`.
  · obtain ⟨T, hT, hTa⟩ :=
      ((eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Ioo hHm
        hHmper hWm hJm hJmper hK hKWm hJmt hLm hndm hxper hx hxK hux hAux hAvx
        (b := fun _ ↦ 0) (c := fun k ↦ 2 * R k) (a₀ := a₀) (by simpa only [sub_zero] using hR2)
        (fun k ↦ (hr k).contDiffOn) (fun k s _ ↦ hrper k s)
        (fun k s hs t ↦ hwKm k (s, t) (hU k hs).1 (hU k hs).2)
        (fun k z hz ↦ hwFm k z (hU k hz.1).1 (hU k hz.1).2)
        (.of_forall fun s ↦ by simpa only [add_zero] using (hslice s).1)
        (.of_forall fun s ↦ by simpa only [add_zero] using (hslice s).2)
        (.of_forall fun s ↦ ω.tendsto_hamiltonianAction_comp_add hHm.continuous (s := s)
          (.of_forall fun k ↦ ((hr k).of_le (by norm_num)).contDiffOn) hv hwv hdwv) δ hδ).and
        (eventually_gt_atTop a₀)).exists
    exact ⟨T, hT.mono fun k hk ↦ ⟨fun s hs ↦ ⟨by linarith [hs.1, le_max_left R₁ S₀],
      by linarith [hs.2, le_max_right R₁ S₀]⟩, by simpa only [zero_add] using hk⟩⟩
  -- The end beyond the neck is thin, at heights `T > S₀`, once `2 R_k + T > R₁`.
  · obtain ⟨T, hT, hTS⟩ :=
      ((eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd_of_max_lt
        hHp hHpper hWp hJp hJpper hK hKWp hJpt hLp hndp hxpper hxp hxpK hv hvxp hAvxp hR2 hr
        hrper (fun k s hs t ↦ hwKp k (s, t) hs.1 hs.2) (fun k z hz ↦ hwFp k z hz.1.1 hz.1.2)
        hAwxp hwv hdwv δ hδ).and (eventually_gt_atTop (max S₀ 0))).exists
    exact ⟨T, (hT.and (hR2.eventually_gt_atTop R₁)).mono fun k hk b ↦ ⟨fun s hs ↦
      ⟨mem_Ioi.2 (by linarith [hs.1, hk.2, le_max_right S₀ 0]),
        mem_Ioi.2 (by linarith [hs.1, le_max_left S₀ 0])⟩, hk.1 b⟩⟩

end TauCeti.Floer.PSSPlane
