/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
import TauCeti.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Energy estimates for weakly coupled elliptic systems

For a finite family of `H¹(Ω)` functions coupled through bounded first- and zeroth-order
coefficients, `TauCeti.PDE.exists_forcing_energyFormH1_principal_eq_of_system` puts the coupling
of each component in `L²(Ω)` and reduces its weak equation to a scalar principal-part equation.
`TauCeti.PDE.sum_norm_lowerOrderL_mul_le` bounds the coupling uniformly over the components.

`TauCeti.PDE.UniformlyEllipticOn.exists_sum_norm_le_of_system` gives the Dirichlet energy estimate
`∑_β ‖u_β‖_{H¹(Ω)} ≤ C (∑_β ‖u_β‖_{L²(Ω)} + ∑_β ‖f_β‖_{L²(Ω)})` on any open domain. These results
supply the forcing and first-order estimates used in boundary regularity for systems.

## References

L. C. Evans, *Partial Differential Equations*, Section 6.2.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {κ : Type*} [Fintype κ]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
  {b : κ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : κ → κ → EuclideanSpace ℝ ι → ℝ}
  {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2}

/-- **The forcing of one component of a weakly coupled system.** If `u_β ∈ H¹(Ω)` solve the
system `-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` weakly, with `f_β ∈ L²(Ω)` and
essentially bounded `b_{αβ}, c_{αβ}`, then `u_β` solves the scalar equation `-∂ᵢ(aⁱʲ ∂ⱼu_β) = g`
for some `g ∈ L²(Ω)` with `‖g‖ ≤ ‖f_β‖ + ∑_α ‖Λ_{αβ}‖ ‖u_α‖_{H¹(Ω)}`, where
`Λ_{αβ} : H¹(Ω) → L²(Ω)` is the lower-order operator `w ↦ ⟪b_{αβ}, ∇w⟫ + c_{αβ} w`. -/
theorem exists_forcing_energyFormH1_principal_eq_of_system
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega))
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (β : κ) :
    ∃ g : Lp ℝ 2 (mu.restrict Omega), (∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      ‖g‖ ≤ ‖f β‖ + ∑ α, ‖lowerOrderL (hb α β) (hc α β)‖ * ‖u α‖ := by
  refine ⟨f β + ∑ α, lowerOrderL (hb α β) (hc α β) (u α), fun v ↦ ?_, ?_⟩
  · rw [hu β v]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (f β) (∑ α, lowerOrderL (hb α β) (hc α β) (u α)),
      Lp.coeFn_fun_finsetSum Finset.univ fun α ↦ lowerOrderL (hb α β) (hc α β) (u α),
      ae_all_iff.2 fun α ↦ lowerOrderL_apply_ae (hb α β) (hc α β) (u α)] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂]
    simp only [h₃]
  · refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    exact Finset.sum_le_sum fun α _ ↦ (lowerOrderL (hb α β) (hc α β)).le_opNorm (u α)

/-- The coupling of a weakly coupled system is bounded by a constant, depending only on the
coefficients, times the sum of the `H¹` norms of the components. -/
theorem sum_norm_lowerOrderL_mul_le (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) (u : κ → W1p mu Omega 2) (β : κ) :
    ∑ α, ‖lowerOrderL (hb α β) (hc α β)‖ * ‖u α‖ ≤
      (∑ α, ∑ β, ‖lowerOrderL (hb α β) (hc α β)‖) * ∑ α, ‖u α‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (Finset.single_le_sum (fun β' _ ↦ norm_nonneg (lowerOrderL (hb α β') (hc α β')))
    (Finset.mem_univ β)).trans (Finset.single_le_sum (f := fun α ↦
      ∑ β', ‖lowerOrderL (hb α β') (hc α β')‖) (fun α' _ ↦
        Finset.sum_nonneg fun β' _ ↦ norm_nonneg (lowerOrderL (hb α' β') (hc α' β')))
    (Finset.mem_univ α))

/-- **The energy estimate for weakly coupled systems.** Let `a` be uniformly elliptic on `Ω` and
let `b_{αβ}, c_{αβ} ∈ L∞(Ω)`. There is a constant `C`, depending only on these data, such that
every weak solution `u_β ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` in `Ω`, `u_β = 0` on `∂Ω`,

with `f_β ∈ L²(Ω)`, satisfies `∑_β ‖u_β‖_{H¹(Ω)} ≤ C (∑_β ‖u_β‖_{L²(Ω)} + ∑_β ‖f_β‖_{L²(Ω)})`.
It follows from Gårding's inequality for each component, the equation tested against the
component itself, and Young's inequality. No boundedness or regularity of `Ω` is assumed. -/
theorem UniformlyEllipticOn.exists_sum_norm_le_of_system [DecidableEq ι]
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ham : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) :
    ∃ C : ℝ, ∀ {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2},
      (∀ β, u β ∈ w1p0Submodule mu Omega 2) →
      (∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
          c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∑ β, ‖u β‖ ≤ C * (∑ β, ‖W1p.value (u β)‖ + ∑ β, ‖f β‖) := by
  have hlam : 0 < lam := ha.pos
  set M := ∑ α, ∑ β, ‖lowerOrderL (hb α β) (hc α β)‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β' _ ↦
    norm_nonneg (lowerOrderL (hb α β') (hc α β'))
  set q := lam / (2 * (Fintype.card κ + 1))
  have hq : 0 < q := by positivity
  refine ⟨(M + (lam / 2 + 1)) / q + 1, fun {f u} hu0 hu ↦ ?_⟩
  set S := ∑ β, ‖u β‖
  set T := ∑ β, ‖W1p.value (u β)‖
  set F := ∑ β, ‖f β‖
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcomp (β : κ) : lam / 2 * ‖u β‖ ^ 2 ≤
      (lam / 2 * T + F + M * S) * ‖W1p.value (u β)‖ := by
    obtain ⟨g, hg, hgle⟩ := exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β
    have hgar := ha.garding_energyFormH1_self_norm (beta := 0) (gamma := 0) (b := 0) (c := 0) ham
      aestronglyMeasurable_zero aestronglyMeasurable_zero (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (u β)
    have hE : energyFormH1 a 0 0 (u β) (u β) ≤ ‖g‖ * ‖W1p.value (u β)‖ := by
      have h := hg ⟨u β, hu0 β⟩
      exact h.trans_le (by simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]
        using real_inner_le_norm g (W1p.value (u β)))
    have hgM : ‖g‖ ≤ F + M * S :=
      hgle.trans (add_le_add (Finset.single_le_sum (fun α _ ↦ norm_nonneg (f α))
        (Finset.mem_univ β)) (sum_norm_lowerOrderL_mul_le hb hc u β))
    have htT : ‖W1p.value (u β)‖ ≤ T :=
      Finset.single_le_sum (fun α _ ↦ norm_nonneg (W1p.value (u α))) (Finset.mem_univ β)
    have ht0 := norm_nonneg (W1p.value (u β))
    have hlT := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htT ht0) (half_pos hlam).le
    rw [zero_pow two_ne_zero, zero_div, add_zero] at hgar
    nlinarith [mul_le_mul_of_nonneg_right hgM ht0]
  have hsum : lam / 2 * ∑ β, ‖u β‖ ^ 2 ≤ (lam / 2 * T + F + M * S) * T := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun β _ ↦ hcomp β
  have hCS : S ^ 2 ≤ (Fintype.card κ + 1) * ∑ β, ‖u β‖ ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun β ↦ ‖u β‖)).trans
      (mul_le_mul_of_nonneg_right (by simp) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hqS : q * S ^ 2 ≤ lam / 2 * ∑ β, ‖u β‖ ^ 2 := by
    calc q * S ^ 2 ≤ q * ((Fintype.card κ + 1) * ∑ β, ‖u β‖ ^ 2) := by gcongr
      _ = lam / 2 * ∑ β, ‖u β‖ ^ 2 := by simp only [q]; field_simp
  refine le_mul_of_mul_sq_le hq (by positivity) hM0 (_root_.add_nonneg hT0 hF0) ?_
  nlinarith [mul_nonneg hM0 hS0, mul_nonneg (mul_nonneg hM0 hS0) hF0, mul_nonneg hT0 hF0,
    mul_nonneg hlam.le (mul_nonneg hT0 hF0), mul_nonneg hlam.le (sq_nonneg F), sq_nonneg F]

end TauCeti.PDE
