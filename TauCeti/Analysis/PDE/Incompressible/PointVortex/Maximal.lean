/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.PointVortex.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.Maximal
import TauCeti.Topology.Constructions.Pi

/-!
# Maximal solutions of the point-vortex system

Through every configuration of point vortices with pairwise distinct positions, and at every time,
there passes exactly one maximal solution of the point-vortex system. Its interval of existence is
open. If an endpoint of that interval is finite, the configuration leaves every compact set of
collision-free configurations as the endpoint is approached: the motion ends by a collision or by an
escape. Every other solution on an interval through the same data is a restriction of the maximal
one.

Translations, rotations and the scaling `z ↦ λ z`, `t ↦ λ² t` with `λ > 0` map maximal solutions to
maximal solutions with the same circulations. Reversing time reverses all circulations, and so does
reflecting the plane in the real axis.

## Main declarations

* `TauCeti.PointVortex.IsMaximalSolution`: `z` is a maximal solution, with interval of existence
  `I`.
* `TauCeti.PointVortex.IsSolutionOn.eqOn`: uniqueness on any interval.
* `TauCeti.PointVortex.exists_isMaximalSolution`: existence of maximal solutions.
* `TauCeti.PointVortex.IsMaximalSolution.subset_and_eqOn`,
  `TauCeti.PointVortex.IsMaximalSolution.eq_and_eqOn`: the maximal solution extends every solution
  through the same data, and is unique.
* `TauCeti.PointVortex.IsMaximalSolution.eventually_notMem_nhdsLT` and
  `TauCeti.PointVortex.IsMaximalSolution.eventually_notMem_nhdsGT`: collision or escape at a finite
  endpoint.
* `TauCeti.PointVortex.IsMaximalSolution.translate`,
  `TauCeti.PointVortex.IsMaximalSolution.rotate`, `TauCeti.PointVortex.IsMaximalSolution.scale`,
  `TauCeti.PointVortex.IsMaximalSolution.reverse`: the symmetries, cases of
  `TauCeti.PointVortex.IsMaximalSolution.affine`; and
  `TauCeti.PointVortex.IsMaximalSolution.reflect`,
  `TauCeti.PointVortex.IsMaximalSolution.comp_equiv`.

## References

* P. K. Newton, *The N-Vortex Problem: Analytical Techniques*, Applied Mathematical Sciences 145,
  Springer (2001), Chapter 2.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), §2.6.
-/

public section

noncomputable section

namespace TauCeti.PointVortex

open Filter Function Set Topology
open scoped ComplexConjugate NNReal Pointwise

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {Γ : ι → ℝ} {z w : ℝ → ι → ℂ} {I J s : Set ℝ} {t₀ : ℝ}

/-! ### Uniqueness -/

/-- **Uniqueness.** Two solutions of the point-vortex system on an interval which agree at one time
agree throughout. -/
theorem IsSolutionOn.eqOn (hz : IsSolutionOn Γ z s) (hw : IsSolutionOn Γ w s)
    (hs : s.OrdConnected) (ht₀ : t₀ ∈ s) (h : z t₀ = w t₀) : EqOn z w s :=
  IsIntegralCurveOn.eqOn_of_contDiffAt (v := velocity Γ) hz.hasDerivWithinAt hw.hasDerivWithinAt
    hs.isPreconnected (fun t ht ↦ (analyticOnNhd_velocity Γ _ (hz.injective t ht)).contDiffAt)
    ht₀ h

/-! ### Maximal solutions -/

/-- `z` is a maximal solution of the point-vortex system with circulations `Γ`, and `I` is its
interval of existence: `z` is a solution on the nonempty interval `I`, and no solution on a larger
interval extends it. Values of `z` outside `I` play no role. -/
structure IsMaximalSolution (Γ : ι → ℝ) (z : ℝ → ι → ℂ) (I : Set ℝ) : Prop where
  /-- A maximal solution is a solution. -/
  isSolutionOn : IsSolutionOn Γ z I
  /-- The times of existence form an interval. -/
  ordConnected : I.OrdConnected
  /-- The interval of existence is nonempty. -/
  nonempty : I.Nonempty
  /-- No solution on a larger interval extends a maximal solution. -/
  eq_of_subset : ∀ (J : Set ℝ) (w : ℝ → ι → ℂ), J.OrdConnected → I ⊆ J → IsSolutionOn Γ w J →
    EqOn w z I → J = I

/-- A solution for all times is maximal. -/
theorem IsSolutionOn.isMaximalSolution (h : IsSolutionOn Γ z univ) :
    IsMaximalSolution Γ z univ where
  isSolutionOn := h
  ordConnected := ordConnected_univ
  nonempty := univ_nonempty
  eq_of_subset _ _ _ hJ _ _ := univ_subset_iff.1 hJ

/-- The times and configurations on which the point-vortex system is posed. -/
private def domain (ι : Type*) : Set (ℝ × (ι → ℂ)) :=
  {p | Injective p.2}

/-- The point-vortex vector field, as a field on times and configurations. -/
private def field (Γ : ι → ℝ) (p : ℝ × (ι → ℂ)) : ι → ℂ :=
  velocity Γ p.2

omit [Fintype ι] in
private theorem isOpen_domain [Finite ι] : IsOpen (domain ι) :=
  isOpen_setOf_injective.preimage continuous_snd

private theorem continuousOn_domain (Γ : ι → ℝ) :
    ContinuousOn (field Γ) (domain ι) :=
  (analyticOnNhd_velocity Γ).continuousOn.comp continuousOn_snd fun _ hp ↦ hp

private theorem exists_lipschitzOnWith_domain (Γ : ι → ℝ) (p : ℝ × (ι → ℂ)) (hp : p ∈ domain ι) :
    ∃ (K : ℝ≥0) (s : Set (ℝ × (ι → ℂ))), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ field Γ (r, x)) {x | (r, x) ∈ s} := by
  obtain ⟨K, U, hU, hK⟩ :=
    (analyticOnNhd_velocity Γ _ hp).contDiffAt.exists_lipschitzOnWith
  exact ⟨K, Prod.snd ⁻¹' U, continuous_snd.continuousAt hU, fun _ ↦ hK⟩

private theorem IsSolutionOn.forall_mem_domain (h : IsSolutionOn Γ z s) :
    ∀ t ∈ s, HasDerivWithinAt z (field Γ (t, z t)) s t ∧ (t, z t) ∈ domain ι := fun t ht ↦
  ⟨h.hasDerivWithinAt t ht, h.injective t ht⟩

private theorem isSolutionOn_odeMaximalSolution (Γ : ι → ℝ) (t₀ : ℝ) (z₀ : ι → ℂ) :
    IsSolutionOn Γ (odeMaximalSolution (field Γ) (domain ι) t₀ z₀)
      (odeMaximalInterval (field Γ) (domain ι) t₀ z₀) where
  injective _ ht :=
    prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval (V := field Γ) (U := domain ι) ht
  hasDerivWithinAt _ ht :=
    (hasDerivAt_odeMaximalSolution (exists_lipschitzOnWith_domain Γ) ht).hasDerivWithinAt

/-- **Existence of maximal solutions.** Through every configuration without collisions, at every
time, passes a maximal solution of the point-vortex system. By
`TauCeti.PointVortex.IsMaximalSolution.eq_and_eqOn` it is unique. -/
theorem exists_isMaximalSolution (Γ : ι → ℝ) (t₀ : ℝ) {z₀ : ι → ℂ} (hz₀ : Injective z₀) :
    ∃ z I, IsMaximalSolution Γ z I ∧ t₀ ∈ I ∧ z t₀ = z₀ := by
  have hL := exists_lipschitzOnWith_domain Γ
  have h₀ := (self_mem_odeMaximalInterval_iff (t₀ := t₀) (x₀ := z₀) isOpen_domain
    (continuousOn_domain Γ) hL).2 hz₀
  refine ⟨_, _, ⟨isSolutionOn_odeMaximalSolution Γ t₀ z₀, ordConnected_odeMaximalInterval, ⟨t₀, h₀⟩,
    fun J w hJ hIJ hw hwz ↦ hIJ.antisymm' ?_⟩, h₀, odeMaximalSolution_self⟩
  have hw₀ : w t₀ = z₀ := (hwz h₀).trans odeMaximalSolution_self
  simpa only [hw₀] using subset_odeMaximalInterval hL isOpen_domain (continuousOn_domain Γ) hJ
    (hIJ h₀) hw.forall_mem_domain

namespace IsMaximalSolution

private theorem eq_odeMaximalInterval_and_eqOn (h : IsMaximalSolution Γ z I) (ht₀ : t₀ ∈ I) :
    odeMaximalInterval (field Γ) (domain ι) t₀ (z t₀) = I ∧
      EqOn (odeMaximalSolution (field Γ) (domain ι) t₀ (z t₀)) z I := by
  have hL := exists_lipschitzOnWith_domain Γ
  have heq := eqOn_odeMaximalSolution_of_ordConnected hL isOpen_domain (continuousOn_domain Γ)
    h.ordConnected ht₀ h.isSolutionOn.forall_mem_domain
  exact ⟨h.eq_of_subset _ _ ordConnected_odeMaximalInterval
    (subset_odeMaximalInterval hL isOpen_domain (continuousOn_domain Γ) h.ordConnected ht₀
      h.isSolutionOn.forall_mem_domain) (isSolutionOn_odeMaximalSolution Γ t₀ (z t₀)) heq, heq⟩

/-- The interval of existence of a maximal solution is open. -/
theorem isOpen (h : IsMaximalSolution Γ z I) : IsOpen I := by
  obtain ⟨t₀, ht₀⟩ := h.nonempty
  rw [← (h.eq_odeMaximalInterval_and_eqOn ht₀).1]
  exact isOpen_odeMaximalInterval

/-- **The maximal solution extends every solution.** A solution on an interval `J` that meets a
maximal solution at some time lives within its interval of existence, and agrees with it. -/
theorem subset_and_eqOn (h : IsMaximalSolution Γ z I) (hw : IsSolutionOn Γ w J)
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ I) (ht₀' : t₀ ∈ J) (h₀ : w t₀ = z t₀) :
    J ⊆ I ∧ EqOn w z J := by
  have hsub := subset_odeMaximalInterval (exists_lipschitzOnWith_domain Γ) isOpen_domain
    (continuousOn_domain Γ) hJ ht₀' hw.forall_mem_domain
  rw [h₀, (h.eq_odeMaximalInterval_and_eqOn ht₀).1] at hsub
  exact ⟨hsub, hw.eqOn (h.isSolutionOn.mono hsub) hJ ht₀' h₀⟩

/-- **Uniqueness of the maximal solution.** Two maximal solutions which agree at one time have the
same interval of existence and agree on it. -/
theorem eq_and_eqOn (h : IsMaximalSolution Γ z I) (hw : IsMaximalSolution Γ w J)
    (ht₀ : t₀ ∈ I) (ht₀' : t₀ ∈ J) (h₀ : w t₀ = z t₀) : J = I ∧ EqOn w z I := by
  have hJI := h.subset_and_eqOn hw.isSolutionOn hw.ordConnected ht₀ ht₀' h₀
  have hIJ := hw.subset_and_eqOn h.isSolutionOn h.ordConnected ht₀' ht₀ h₀.symm
  exact ⟨hJI.1.antisymm hIJ.1, hIJ.2.symm⟩

/-! ### Collision or escape at a finite endpoint -/

omit [Fintype ι] in
private theorem isCompact_and_subset_domain {C : Set (ι → ℂ)} (hC : IsCompact C)
    (hinj : ∀ y ∈ C, Injective y) (b : ℝ) :
    IsCompact (Metric.closedBall b 1 ×ˢ C) ∧ Metric.closedBall b 1 ×ˢ C ⊆ domain ι :=
  ⟨(isCompact_closedBall b 1).prod hC, fun p hp ↦ hinj p.2 hp.2⟩

/-- **Collision or escape at a finite final time.** If the interval of existence ends at the finite
time `b`, then as `t → b⁻` the configuration leaves every compact set of configurations without
collisions. -/
theorem eventually_notMem_nhdsLT (h : IsMaximalSolution Γ z I) {b : ℝ} (hb : IsLUB I b)
    {C : Set (ι → ℂ)} (hC : IsCompact C) (hinj : ∀ y ∈ C, Injective y) :
    ∀ᶠ t in 𝓝[<] b, z t ∉ C := by
  obtain ⟨t₀, ht₀⟩ := h.nonempty
  obtain ⟨hI, heq⟩ := h.eq_odeMaximalInterval_and_eqOn ht₀
  have hbI : b ∉ I := fun hbI ↦ by
    obtain ⟨c, hbc, hc⟩ := exists_Ico_subset_of_mem_nhds (h.isOpen.mem_nhds hbI) (exists_gt b)
    obtain ⟨d, hbd, hdc⟩ := exists_between hbc
    exact (hb.1 (hc ⟨hbd.le, hdc⟩)).not_gt hbd
  have hlt : t₀ < b := (hb.1 ht₀).lt_of_ne fun h' ↦ hbI (h' ▸ ht₀)
  have hout := eventually_notMem_nhdsLT_odeMaximalSolution (exists_lipschitzOnWith_domain Γ)
    isOpen_domain (continuousOn_domain Γ) (hI ▸ hb) (isCompact_and_subset_domain hC hinj b).1
    (isCompact_and_subset_domain hC hinj b).2
  filter_upwards [hout, Ioo_mem_nhdsLT hlt,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds b one_pos)] with t ht htb htball hzC
  obtain ⟨c, hc, htc⟩ := (lt_isLUB_iff hb).1 htb.2
  rw [heq (h.ordConnected.out ht₀ hc ⟨htb.1.le, htc.le⟩)] at ht
  exact ht ⟨htball, hzC⟩

/-! ### Symmetries -/

/-- Let `e` act on configurations, with left inverse `e'`. If `e` together with the change of the
time scale by `c ≠ 0`, and `e'` together with the inverse change, map solutions to solutions, then
`e` maps maximal solutions to maximal solutions. -/
private theorem transfer {Γ' : κ → ℝ} (h : IsMaximalSolution Γ z I) {c : ℝ} (hc : c ≠ 0)
    {e : (ι → ℂ) → κ → ℂ} {e' : (κ → ℂ) → ι → ℂ} (hee' : LeftInverse e' e)
    (he : ∀ (w : ℝ → ι → ℂ) (s : Set ℝ), IsSolutionOn Γ w s →
      IsSolutionOn Γ' (fun t ↦ e (w (c * t))) ((c * ·) ⁻¹' s))
    (he' : ∀ (w : ℝ → κ → ℂ) (s : Set ℝ), IsSolutionOn Γ' w s →
      IsSolutionOn Γ (fun t ↦ e' (w (c⁻¹ * t))) ((c⁻¹ * ·) ⁻¹' s)) :
    IsMaximalSolution Γ' (fun t ↦ e (z (c * t))) ((c * ·) ⁻¹' I) := by
  have hord (r : ℝ) {s : Set ℝ} (hs : s.OrdConnected) : ((r * ·) ⁻¹' s).OrdConnected := by
    rcases le_total 0 r with hr | hr
    · exact hs.preimage_mono fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hr
    · exact hs.preimage_anti fun _ _ hxy ↦ mul_le_mul_of_nonpos_left hxy hr
  refine ⟨he z I h.isSolutionOn, hord c h.ordConnected, ?_, fun J w hJ hIJ hw hwz ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h.nonempty
    exact ⟨c⁻¹ * t, by simpa [mul_inv_cancel_left₀ hc] using ht⟩
  · -- Carry the larger solution back, and use the maximality of `z`.
    have hback := h.eq_of_subset _ _ (hord c⁻¹ hJ)
      (fun t ht ↦ hIJ (by simpa [mul_inv_cancel_left₀ hc] using ht)) (he' w J hw)
      (fun t ht ↦ by
        have := hwz (x := c⁻¹ * t) (by simpa [mul_inv_cancel_left₀ hc] using ht)
        simp only [this, mul_inv_cancel_left₀ hc, hee' _])
    rw [← hback, ← preimage_comp]
    simp [Function.comp_def, inv_mul_cancel_left₀ hc]

/-- **Similarities and changes of the time scale.** If `z` is a maximal solution with circulations
`Γ`, then for `a ≠ 0` and `c ≠ 0` the curve `t ↦ a z(c t) + b` is a maximal solution with
circulations `c |a|² Γ`. -/
theorem affine (h : IsMaximalSolution Γ z I) {a : ℂ} (ha : a ≠ 0) (b : ℂ) {c : ℝ} (hc : c ≠ 0) :
    IsMaximalSolution ((c * ‖a‖ ^ 2) • Γ) (fun t j ↦ a * z (c * t) j + b) ((c * ·) ⁻¹' I) := by
  refine h.transfer hc (e := fun x j ↦ a * x j + b) (e' := fun x j ↦ a⁻¹ * x j + -(a⁻¹ * b))
    (fun x ↦ by ext j; simp [mul_add, ha]) (fun w s hw ↦ hw.affine ha b c) fun w s hw ↦ ?_
  convert hw.affine (inv_ne_zero ha) (-(a⁻¹ * b)) c⁻¹ using 1
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [smul_smul, norm_inv]
  field_simp
  simp

/-- **Translations** map maximal solutions to maximal solutions. -/
theorem translate (h : IsMaximalSolution Γ z I) (b : ℂ) :
    IsMaximalSolution Γ (fun t j ↦ z t j + b) I := by
  simpa using h.affine one_ne_zero b one_ne_zero

/-- **Rotations** `z ↦ e^{iα} z` map maximal solutions to maximal solutions. -/
theorem rotate (h : IsMaximalSolution Γ z I) (α : ℝ) :
    IsMaximalSolution Γ (fun t j ↦ Complex.exp (α * Complex.I) * z t j) I := by
  simpa [Complex.norm_exp_ofReal_mul_I] using
    h.affine (Complex.exp_ne_zero (α * Complex.I)) 0 one_ne_zero

/-- **Scaling.** For `r > 0`, scaling the plane by `r` and time by `r²` maps maximal solutions to
maximal solutions. -/
theorem scale (h : IsMaximalSolution Γ z I) {r : ℝ} (hr : 0 < r) :
    IsMaximalSolution Γ (fun t j ↦ r * z (t / r ^ 2) j) ((· / r ^ 2) ⁻¹' I) := by
  have hr' : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  simpa [inv_mul_cancel₀ hr', div_eq_inv_mul] using
    h.affine (Complex.ofReal_ne_zero.2 hr.ne') 0 (inv_ne_zero hr')

/-- **Time reversal.** Reversing time maps maximal solutions to maximal solutions with the opposite
circulations. -/
theorem reverse (h : IsMaximalSolution Γ z I) :
    IsMaximalSolution (-Γ) (fun t ↦ z (-t)) (-I) := by
  simpa using h.affine one_ne_zero 0 (neg_ne_zero.2 (one_ne_zero (α := ℝ)))

/-- **Reflection.** The mirror image of a maximal solution in the real axis is a maximal solution
with the opposite circulations. -/
theorem reflect (h : IsMaximalSolution Γ z I) :
    IsMaximalSolution (-Γ) (fun t j ↦ conj (z t j)) I := by
  simpa using h.transfer (Γ' := -Γ) one_ne_zero (e := fun x j ↦ conj (x j))
    (e' := fun x j ↦ conj (x j)) (fun x ↦ by simp)
    (fun w s hw ↦ by simpa using hw.reflect) (fun w s hw ↦ by simpa using hw.reflect)

/-- **Relabelling.** Relabelling the vortices of a maximal solution, together with their
circulations, gives a maximal solution. -/
theorem comp_equiv (h : IsMaximalSolution Γ z I) (σ : κ ≃ ι) :
    IsMaximalSolution (Γ ∘ σ) (fun t ↦ z t ∘ σ) I := by
  simpa using h.transfer (Γ' := Γ ∘ σ) one_ne_zero (e := (· ∘ σ)) (e' := (· ∘ σ.symm))
    (fun x ↦ by simp [Function.comp_def]) (fun w s hw ↦ by simpa using hw.comp_equiv σ)
    (fun w s hw ↦ by simpa [Function.comp_def] using hw.comp_equiv σ.symm)

/-- **Collision or escape at a finite initial time.** If the interval of existence begins at the
finite time `a`, then as `t → a⁺` the configuration leaves every compact set of configurations
without collisions. -/
theorem eventually_notMem_nhdsGT (h : IsMaximalSolution Γ z I) {a : ℝ} (ha : IsGLB I a)
    {C : Set (ι → ℂ)} (hC : IsCompact C) (hinj : ∀ y ∈ C, Injective y) :
    ∀ᶠ t in 𝓝[>] a, z t ∉ C := by
  have hrev := h.reverse.eventually_notMem_nhdsLT (isLUB_neg'.2 ha) hC hinj
  exact (tendsto_neg_nhdsGT.eventually hrev).mono fun t ht ↦ by rwa [neg_neg] at ht

end IsMaximalSolution

end TauCeti.PointVortex
