/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cayley.Perturbation
public import TauCeti.Geometry.Symplectic.Floer.Transversality.WeakCokernel
import TauCeti.Geometry.Symplectic.Floer.Linearization.Unperturbed

/-!
# Localized Cayley variations detect the cokernel of the linearized Floer operator

Let `u` solve the Floer equation `∂_s u + J'(∂_t u - X_H(u)) = 0`, and write `J'` in Cayley
coordinates at a reference structure `J`. A change `C` of the coordinate changes the equation, up to
an invertible factor, by `C (∂_s u - J (∂_t u - X_H(u)))`. The vector
`∂_s u - J (∂_t u - X_H(u))`, the *Cayley defect*, does not vanish where `∂_s u ≠ 0`. This file
proves that a covector field in the weak cokernel of the linearized operator `D_u` that also
annihilates these variations, for `C` localized near the regular points of `u`, vanishes almost
everywhere: it vanishes at the regular points, where a localized variation would detect it, and then
everywhere by unique continuation for the adjoint of `D_u`.

## Main results

* `TauCeti.SymplecticForm.fderiv_sub_apply_ne_zero_of_floerOperator_eq_zero`: the Cayley defect does
  not vanish where `∂_s u` does not.
* `TauCeti.SymplecticForm.continuous_cayleyDefect`: the Cayley defect of a `C¹` map is continuous.
* `ae_eq_zero_of_integral_floerLinearization_of_integral_antilinearAverage`, in the namespace
  `TauCeti.SymplecticForm`: the weak cokernel of the universal operator is zero.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.SymplecticForm

open ContinuousLinearMap (antilinearAverage antilinearAverage_eq_self)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J J' : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
  {u : ℝ × ℝ → V} {z : ℝ × ℝ}

/-- **The Cayley defect does not vanish where `∂_s u` does not.** If `u` solves the Floer equation
of `J'` at `z` and `ω` tames both `J` and `J'`, then `∂_s u - J (∂_t u - X_H(u))` vanishes only
where `∂_s u` does: it is `-(J + J') (∂_t u - X_H(u))`. -/
theorem fderiv_sub_apply_ne_zero_of_floerOperator_eq_zero (hJ : ω.Tames (J z.2 (u z)))
    (hJ' : ω.Tames (J' z.2 (u z)))
    (hF : ω.floerOperator (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0) (hz : fderiv ℝ u z (1, 0) ≠ 0) :
    fderiv ℝ u z (1, 0) - J z.2 (u z) (fderiv ℝ u z (0, 1) -
      ω.hamiltonianVectorField (H z.2) (u z)) ≠ 0 := by
  set τ := fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (H z.2) (u z)
  have hF' : fderiv ℝ u z (1, 0) + J' z.2 (u z) τ = 0 := by
    simpa only [floerOperator_zero_left, LinearMap.coe_toContinuousLinearMap'] using hF
  have hs := eq_neg_of_add_eq_zero_left hF'
  intro h
  have hτ : τ ≠ 0 := fun h0 ↦ hz (by rw [hs, h0, map_zero, neg_zero])
  have h' : J' z.2 (u z) τ = -J z.2 (u z) τ := by
    rw [hs, sub_eq_zero] at h
    rw [← h, neg_neg]
  have h₁ := hJ τ hτ
  have h₂ := hJ' τ hτ
  beta_reduce at h₁ h₂
  rw [h', map_neg] at h₂
  linarith

/-- The Cayley defect `∂_s u - J (∂_t u - X_H(u))` of a `C¹` map is continuous. -/
theorem continuous_cayleyDefect
    (hJ : Continuous fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiff ℝ 1 u) :
    Continuous fun z : ℝ × ℝ ↦ fderiv ℝ u z (1, 0) - J z.2 (u z) (fderiv ℝ u z (0, 1) -
      ω.hamiltonianVectorField (H z.2) (u z)) := by
  have hg : Continuous fun z : ℝ × ℝ ↦ (z.2, u z) := continuous_snd.prodMk hu.continuous
  have hdu (e : ℝ × ℝ) : Continuous fun z ↦ fderiv ℝ u z e :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (hdu _).sub ((hJ.comp hg).clm_apply
    ((hdu _).sub ((ω.continuous_uncurry_hamiltonianVectorField hH).comp hg)))

/-- The localized variations at a regular point `z₀`: if `η' ∘ A` annihilates the first-order
changes of the Floer operator under all perturbations supported in the neighbourhood `W` of
`(t₀, u z₀)`, then `η' z₀ = 0`. -/
private theorem eq_zero_of_mem_regularPoints
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ t y, ω.Compatible (J t y)) (hJ't : ∀ t y, ω.Tames (J' t y))
    (hH : ContDiff ℝ 3 (uncurry H)) (hu : ContDiff ℝ 1 u)
    (hF : ∀ z, ω.floerOperator (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0) {xm xp : ℝ → V}
    (hm : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (xm t)))
    (hp : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (xp t))) {η' : ℝ × ℝ → V →L[ℝ] ℝ} {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Floer.regularPoints u xm xp) (hη' : ∀ᶠ z in 𝓝 z₀, ContinuousAt η' z)
    {W : Set (ℝ × V)} (hW : W ∈ 𝓝 (z₀.2, u z₀)) {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A)
    (hAu : IsUnit (A z₀))
    (hY : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ (⊤ : ℕ∞) Y → HasCompactSupport Y → tsupport Y ⊆ W →
      (∀ p, Y p ∈ ω.skewEndomorphisms) →
        ∫ z, η' z (A z (antilinearAverage (J z.2 (u z)).toLinearMap.toContinuousLinearMap
          (Y (z.2, u z)) (fderiv ℝ u z (1, 0) - J z.2 (u z) (fderiv ℝ u z (0, 1) -
            ω.hamiltonianVectorField (H z.2) (u z))))) = 0) :
    η' z₀ = 0 := by
  obtain ⟨hd, hzm, hzp, hzs⟩ := Floer.mem_regularPoints.1 hz₀
  have h := eq_zero_of_forall_mem_compatibleTangentSpace_integral_eq_zero
    (μ := (volume : Measure (ℝ × ℝ))) (J := fun q : ℝ × V ↦ J q.1 q.2) hJ
    (fun q ↦ (hJc q.1 q.2).invariant) (u := fun z : ℝ × ℝ ↦ (z.2, u z))
    (η := fun z ↦ η' z ∘L A z) (z₀ := z₀) (hJc _ _).tames
    (.of_forall fun z ↦ (continuous_snd.prodMk hu.continuous).continuousAt)
    (.of_forall fun z ↦
      (continuous_cayleyDefect hJ.continuous (hH.of_le (by norm_num)) hu).continuousAt)
    (hη'.mono fun z hz ↦ hz.clm_comp hA.continuousAt)
    (comap_nhds_le_nhds_of_forall_slice_eq_imp_eq (fun _ ↦ hu.continuous.continuousAt)
      (hm z₀.2) (hp z₀.2) hzm hzp hzs)
    (fderiv_sub_apply_ne_zero_of_floerOperator_eq_zero (hJc _ _).tames (hJ't _ _) (hF z₀)
      (by simpa [stdComplexLineReal_eq] using hd)) hW fun Y hY₁ hY₂ hY₃ hY₄ ↦ by
        refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans (hY Y hY₁ hY₂ hY₃ fun p ↦
          mem_skewEndomorphisms.2 (mem_compatibleTangentSpace.1 (hY₄ p)).2)
        simp only [ContinuousLinearMap.comp_apply]
        rw [antilinearAverage_eq_self (J := J z.2 (u z)) rfl
          (compatibleTangentSpace_le_tangentSpace (hY₄ (z.2, u z)))]
  obtain ⟨a, ha⟩ := hAu
  ext v
  have := DFunLike.congr_fun h ((↑a⁻¹ : V →L[ℝ] V) v)
  simpa [← ha, ← mul_apply_eq_comp] using this

/-- **Localized Cayley variations kill the weak cokernel.** Let `J` be a smooth family of structures
compatible with `ω`, `J'` a `C²` family of structures tamed by `ω`, and `H` a `C³` Hamiltonian. Let
`u` be a `C²` solution of the Floer equation of `(J', H)` such that `u(s, t')` tends to `xm(t)` as
`s → -∞` and `t' → t`, and to `xp(t)` as `s → +∞` and `t' → t`. Let `Ω` be a connected open subset
of the plane, and `η` a covector field, locally `L^q` on `Ω`, `q > 1`, annihilating `D_u ξ`, for the
structures `J'`, for every smooth `ξ` compactly supported in `Ω`.

Let `U ⊆ Ω` be a nonempty open set of regular points of `u` relative to `xm` and `xp`
(`TauCeti.Floer.regularPoints`), over which `W` is a neighbourhood of the graph `(t, u(s, t))`, and
suppose that the field `η ∘ A`, for a continuous family `A` of invertible endomorphisms, annihilates
the first-order changes `C (∂_s u - J (∂_t u - X_H(u)))`, with `C = (Y + J Y J) / 2`, for all smooth
compactly supported fields `Y` of `ω`-skew endomorphisms with support in `W`. Then `η = 0` almost
everywhere on `Ω`. -/
theorem ae_eq_zero_of_integral_floerLinearization_of_integral_antilinearAverage
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ t y, ω.Compatible (J t y))
    (hJ' : ContDiff ℝ 2 fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJ't : ∀ t y, ω.Tames (J' t y)) (hH : ContDiff ℝ 3 (uncurry H)) (hu : ContDiff ℝ 2 u)
    (hF : ∀ z, ω.floerOperator (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0) {xm xp : ℝ → V}
    (hm : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (xm t)))
    (hp : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (xp t))) {η : ℝ × ℝ → V →L[ℝ] ℝ} {q : ℝ≥0∞}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hq : 1 < q) (hη : MemLpLoc q Ω η)
    (hD : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∫ z, η z (ω.floerLinearization (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun z ↦ H z.2) u ξ z) = 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (hUr : U ⊆ Floer.regularPoints u xm xp)
    {W : Set (ℝ × V)} (hW : ∀ z ∈ U, W ∈ 𝓝 (z.2, u z)) {A : ℝ × ℝ → V →L[ℝ] V}
    (hA : Continuous A) (hAu : ∀ z, IsUnit (A z))
    (hY : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ (⊤ : ℕ∞) Y → HasCompactSupport Y → tsupport Y ⊆ W →
      (∀ p, Y p ∈ ω.skewEndomorphisms) →
        ∫ z, η z (A z (antilinearAverage (J z.2 (u z)).toLinearMap.toContinuousLinearMap
          (Y (z.2, u z)) (fderiv ℝ u z (1, 0) - J z.2 (u z) (fderiv ℝ u z (0, 1) -
            ω.hamiltonianVectorField (H z.2) (u z))))) = 0) :
    η =ᵐ[volume.restrict Ω] 0 := by
  have hg : ContDiff ℝ 3 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hJ2 : ContDiff ℝ ((1 : ℕ) + 1) (uncurry fun (z : ℝ × ℝ) y ↦
      (J' z.2 y).toLinearMap.toContinuousLinearMap) := by
    rw [show ((1 : ℕ) : WithTop ℕ∞) + 1 = 2 by norm_num]
    exact hJ'.comp (hg.of_le (by norm_num))
  have hH3 : ContDiff ℝ ((1 : ℕ) + 2) (uncurry fun z : ℝ × ℝ ↦ H z.2) := by
    rw [show ((1 : ℕ) : WithTop ℕ∞) + 2 = 3 by norm_num]
    exact hH.comp hg
  have hu2 : ContDiff ℝ ((1 : ℕ) + 1) u := by
    rwa [show ((1 : ℕ) : WithTop ℕ∞) + 1 = 2 by norm_num]
  -- `η` has a `C¹` representative `η'`.
  obtain ⟨η', hη', hae⟩ :=
    exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero hΩ
      (k := 1) (fun _ _ ↦ hJ2.contDiffAt) (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ hH3.contDiffAt)
      (fun _ _ ↦ hu2.contDiffAt) (fun z _ ↦ by ext v; simp) hq hη hD
  have hη1 : ContDiffOn ℝ 1 η' Ω := by simpa using hη'
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  -- The representative vanishes on `U`, by localized variations at the regular points.
  have h0 : EqOn η' 0 U := fun z₀ hz₀ ↦
    eq_zero_of_mem_regularPoints hJ hJc hJ't hH hu1 hF hm hp (hUr hz₀)
      ((hΩ.eventually_mem (hUΩ hz₀)).mono fun z hz ↦
        hη1.continuousOn.continuousAt (hΩ.mem_nhds hz)) (hW z₀ hz₀) hA (hAu z₀)
      fun Y hY₁ hY₂ hY₃ hY₄ ↦ (integral_congr_ae (hae.mono fun z hz ↦ by simp only [hz])).trans
        (hY Y hY₁ hY₂ hY₃ hY₄)
  -- Unique continuation for the adjoint equation.
  have hJ1 (z : ℝ × ℝ) : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × V ↦
      (J' p.1.2 p.2).toLinearMap.toContinuousLinearMap) (z, u z) :=
    (hJ2.of_le (by norm_num)).contDiffAt
  have hH2 (z : ℝ × ℝ) : ContDiffAt ℝ 2 (uncurry fun z : ℝ × ℝ ↦ H z.2) (z, u z) :=
    (hH3.of_le (by norm_num)).contDiffAt
  have hD' := (forall_integral_apply_floerLinearization_eq_zero_iff (ω := ω)
    (J := fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    (Kt := fun z ↦ H z.2) hΩ
    (fun z _ ↦ hJ1 z) (fun _ _ ↦ contDiffAt_const) (fun z _ ↦ hH2 z) (fun _ _ ↦ hu1.contDiffAt)
    fun z hz ↦ hη1.contDiffAt (hΩ.mem_nhds hz)).1 fun ξ hξ hξc hξΩ ↦
      (integral_congr_ae (hae.mono fun z hz ↦ by simp only [hz])).symm.trans (hD ξ hξ hξc hξΩ)
  have h1 := eqOn_zero_of_floerLinearizationAdjoint_eq_zero_of_eqOn_zero hΩ hΩc
    (fun z _ ↦ hJ1 z) (fun z _ ↦ by ext v; simp) (fun _ _ ↦ contDiffAt_const)
    (fun z _ ↦ hH2 z) hu1.contDiffOn hη1 (fun _ hz ↦ hD' hz) hU hUne hUΩ h0
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
  exact hz.trans (h1 hzΩ)

end TauCeti.SymplecticForm
