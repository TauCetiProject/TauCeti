/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.Action
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.ConnectingOrbit
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact

/-!
# How much a homotopy of Floer data raises the action

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, let `Q ⊆ M`, and let `(G, J)` be a
homotopy of Floer data that is constant for `s ≤ -r` and for `s ≥ r`. Along a continuation cylinder
`u` with values in `Q`, from an orbit `x₀` of the Hamiltonian at `s = -∞` to an orbit `x₁` of the
one at `s = +∞`, the actions of the two ends satisfy

`A₁(x₁) = A₀(x₀) - E(u) - ∫∫ (∂ₛG)(s, t, u(s, t)) ds dt`,

and the energy `E(u)` is not negative. So the action rises by at most the number
`-∫∫ (∂ₛG)(s, t, u(s, t)) ds dt`. We say that `δ` is an *action shift bound* of the homotopy
(`TauCeti.SmoothTwoForm.IsActionShiftBound`) if this number is at most `δ` for all continuation
cylinders `u` with values in `Q`. This file gives the usual action shift bounds, and proves the
action estimate for the orbits of the translation flow of the space of shifted cylinders
(`TauCeti.SmoothTwoForm.shiftedCylinderFlow`), from which the compactified moduli spaces of
continuation cylinders are built.

The bound `δ` may be negative: if `G = H + ε(s)`, then `ε(-r) - ε(r)` is an action shift bound,
whatever the sign of `ε'` in between.

## Main definitions

* `TauCeti.SmoothTwoForm.IsActionShiftBound`: `δ` bounds the rise of the action along the
  continuation cylinders of a homotopy.

## Main results

Action shift bounds, in the namespace `TauCeti.SmoothTwoForm`:

* `isActionShiftBound_setIntegral`: the integral of a function `k(s) ≥ -∂ₛG(s, t, p)`, for instance
  `k(s) = max_{t, p} (-∂ₛG)(s, t, p)`.
* `isActionShiftBound_zero_of_monotone`: the bound `0`, if `G` is nondecreasing in `s`.
* `isActionShiftBound_of_eq_add`: the bound `ε(-r) - ε(r)`, if `G(s, t) = H(t) + ε(s)`.
* `isActionShiftBound_of_reparam`: the bound `∫₀¹ k(t) dt` for `G(s, t) = K(β(s), t)` with `β`
  nondecreasing, where `k(t) ≥ -∂_ϑK(ϑ, t, p)`.
* `isActionShiftBound_of_reparam_of_sub_le`: the bound `∫₀¹ h(t) dt + ε` for the same homotopy, if
  the path `K` is `ε`-close to the linear one and `h(t) ≥ K(0, t, p) - K(1, t, p)`.
* `exists_isActionShiftBound`: some bound, if `Q` is compact.

The action estimate, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy`:

* `antitone_shiftedAction_sub_integral`: the action corrected by `∫_{-∞}^s k` does not increase
  along a shifted cylinder.
* `shiftedAction_le_add_of_mem_unstableSet_inter_stableSet`: an orbit of the translation flow at a
  finite shift raises the action by at most any action shift bound.
* `shiftedAction_le_of_mem_unstableSet_inter_stableSet`: an orbit over an end `±∞` does not raise
  the action.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 3.22 and Corollaries 3.24
  and 3.25. There continuation maps run from the positive end to the negative one, so the signs of
  `∂ₛG` are opposite to those here.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the energy of continuation cylinders.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold NNReal

namespace TauCeti

namespace SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {G : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M} {r : ℝ≥0}
  {δ δ' : ℝ}

/-- **Action shift bounds of a homotopy.** The number `δ` bounds
`-∫∫_{[-r, r] × [0, 1]} (∂ₛG)(s, t, u(s, t)) ds dt` for every continuation cylinder `u` of the
homotopy `(G, J)` with values in `Q`. By the energy identity, this number bounds the rise of the
action along `u`. -/
def IsActionShiftBound (ω : SmoothTwoForm I M) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) (δ : ℝ) : Prop :=
  ∀ u : ℝ × ℝ → M, IsShiftedFloerCylinder ω r G J Q 0 u →
    -∫ z in Icc (-(r : ℝ)) r ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal ≤ δ

/-- Action shift bounds, unfolded. -/
theorem isActionShiftBound_iff :
    ω.IsActionShiftBound r G J Q δ ↔ ∀ u : ℝ × ℝ → M, IsShiftedFloerCylinder ω r G J Q 0 u →
      -∫ z in Icc (-(r : ℝ)) r ×ˢ Icc 0 1,
        fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal ≤ δ :=
  Iff.rfl

/-- A number larger than an action shift bound is an action shift bound. -/
theorem IsActionShiftBound.mono (h : ω.IsActionShiftBound r G J Q δ) (hδ : δ ≤ δ') :
    ω.IsActionShiftBound r G J Q δ' :=
  fun u hu ↦ (h u hu).trans hδ

/-! ### The usual action shift bounds -/

/-- **The general action shift bound.** If `-∂ₛG(s, t, p) ≤ k(s)` for `s ∈ [-r, r]`, `t ∈ [0, 1]`
and `p ∈ Q`, for an integrable function `k`, then `∫_{-r}^r k` is an action shift bound. For compact
`Q` one may take `k(s) = max_{t, p} (-∂ₛG)(s, t, p)`. -/
theorem isActionShiftBound_setIntegral
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {k : ℝ → ℝ}
    (hk : IntegrableOn k (Icc (-(r : ℝ)) r))
    (hGk : ∀ s ∈ Icc (-(r : ℝ)) r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Q,
      -deriv (fun s ↦ G (s, t) p) s ≤ k s) :
    ω.IsActionShiftBound r G J Q (∫ s in Icc (-(r : ℝ)) r, k s) :=
  fun _ hu ↦ neg_setIntegral_fderiv_le_setIntegral hG (hu.contMDiff.of_le (by simp)) hk
    fun z hz ↦ hGk z.1 hz.1 z.2 hz.2 _ (hu.mem z)

/-- **Monotone homotopies do not raise the action**: if `G` is nondecreasing in `s` at the points of
`Q`, then `0` is an action shift bound. -/
theorem isActionShiftBound_zero_of_monotone
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Q, Monotone fun s ↦ G (s, t) p) :
    ω.IsActionShiftBound r G J Q 0 := by
  refine fun u hu ↦ neg_nonpos.2
    (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_)
  by_cases hd : DifferentiableAt ℝ (fun w ↦ G w (u z)) z
  · rw [stdComplexLineReal_eq, fderiv_apply_mk_one_zero hd]
    exact (hmono z.2 hz.2 _ (hu.mem z)).deriv_nonneg
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- **Adding a function of `s`.** If `G(s, t) = H(t) + ε(s)`, then `ε(-r) - ε(r)` is an action shift
bound. It is negative if `ε(-r) < ε(r)`, even if `ε` decreases in between. -/
theorem isActionShiftBound_of_eq_add
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H' : ℝ → M → ℝ} {ε : ℝ → ℝ}
    (hGε : ∀ s t p, G (s, t) p = H' t p + ε s) :
    ω.IsActionShiftBound r G J Q (ε (-r) - ε r) := by
  intro u hu
  -- The function `ε` is `C¹`, being `G(·, 0)` at a point of `M`, up to a constant.
  have hε : ContDiff ℝ 1 ε := by
    have hG0 : ContDiff ℝ 1 fun s ↦ G (s, 0) (u 0) :=
      contMDiff_iff_contDiff.1 (hG.comp
        ((contDiff_id.prodMk contDiff_const).contMDiff.prodMk contMDiff_const))
    simpa [hGε] using hG0.sub (contDiff_const (c := H' 0 (u 0)))
  have hε' := hε.continuous_deriv le_rfl
  refine (isActionShiftBound_setIntegral (k := fun s ↦ -deriv ε s) hG hε'.neg.integrableOn_Icc
    (fun s _ t _ p _ ↦ by simp [hGε]) u hu).trans_eq ?_
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self r.coe_nonneg), intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hε.differentiable one_ne_zero s)
      (hε'.intervalIntegrable _ _), neg_sub]

section Reparam

variable {K : ℝ × ℝ → M → ℝ} {β : ℝ → ℝ}

/-- **The action shift bound of a reparametrized path.** Let `G(s, t) = K(β(s), t)` for a `C¹` path
`K(ϑ, ·)` of time-dependent Hamiltonians and a nondecreasing `C¹` function `β` with `β = 0` on
`(-∞, -r]` and `β = 1` on `[r, ∞)`. If `-∂_ϑK(ϑ, t, p) ≤ k(t)` for `ϑ, t ∈ [0, 1]` and `p ∈ Q`, for
an integrable function `k`, then `∫₀¹ k` is an action shift bound, whatever the profile `β`. For
compact `Q` one may take `k(t) = max_{ϑ, p} (-∂_ϑK)(ϑ, t, p)`. -/
theorem isActionShiftBound_of_reparam
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ -(r : ℝ), β s = 0) (hβ₁ : ∀ s ≥ (r : ℝ), β s = 1)
    {k : ℝ → ℝ} (hk : IntegrableOn k (Icc 0 1))
    (hKk : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Q,
      -deriv (fun θ ↦ K (θ, t) p) θ ≤ k t) :
    ω.IsActionShiftBound r (fun z ↦ K (β z.1, z.2)) J Q (∫ t in Icc 0 1, k t) := by
  intro u hu
  have hle := neg_setIntegral_fderiv_reparam_le hK hβ hβm (hu.contMDiff.of_le (by simp))
    (neg_le_self r.coe_nonneg) hk fun z hz ↦ hKk (β z.1)
      ⟨(hβ₀ _ le_rfl).ge.trans (hβm hz.1.1), (hβm hz.1.2).trans (hβ₁ _ le_rfl).le⟩ z.2 hz.2 _
      (hu.mem z)
  rwa [hβ₀ _ le_rfl, hβ₁ _ le_rfl, sub_zero, one_mul] at hle

/-- **The action shift bound of a path close to the linear one.** Let `G(s, t) = K(β(s), t)` as in
`isActionShiftBound_of_reparam`. If `∂_ϑK(ϑ, t, p) ≥ K(1, t, p) - K(0, t, p) - ε` and
`K(0, t, p) - K(1, t, p) ≤ h(t)` for `ϑ, t ∈ [0, 1]` and `p ∈ Q`, for an integrable function `h`,
then `∫₀¹ h + ε` is an action shift bound. The linear path satisfies the first condition with
`ε = 0`. -/
theorem isActionShiftBound_of_reparam_of_sub_le
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ -(r : ℝ), β s = 0) (hβ₁ : ∀ s ≥ (r : ℝ), β s = 1) {ε : ℝ}
    (hε : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Q,
      K (1, t) p - K (0, t) p - ε ≤ deriv (fun θ ↦ K (θ, t) p) θ)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Icc 0 1))
    (hKh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Q, K (0, t) p - K (1, t) p ≤ h t) :
    ω.IsActionShiftBound r (fun z ↦ K (β z.1, z.2)) J Q ((∫ t in Icc 0 1, h t) + ε) := by
  have hε' : IntegrableOn (fun _ ↦ ε) (Icc (0 : ℝ) 1) := integrableOn_const measure_Icc_lt_top.ne
  simpa [integral_add hh hε'] using isActionShiftBound_of_reparam (ω := ω) (J := J) (Q := Q) hK hβ
    hβm hβ₀ hβ₁ (k := fun t ↦ h t + ε) (hh.add hε')
    fun θ hθ t ht p hp ↦ by linarith [hε θ hθ t ht p hp, hKh t ht p hp]

end Reparam

/-- **Every homotopy has an action shift bound** on a compact set `Q`, which may be taken
nonnegative. -/
theorem exists_isActionShiftBound
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hQ : IsCompact Q) :
    ∃ δ, 0 ≤ δ ∧ ω.IsActionShiftBound r G J Q δ := by
  have hG' := continuousOn_fderiv_of_contMDiffOn (g := G) isOpen_univ isOpen_univ hG.contMDiffOn
  rw [univ_prod_univ, continuousOn_univ] at hG'
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -(r : ℝ)) (b := r)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod hQ |>.bddAbove_image
      (hG'.clm_apply continuous_const).neg.continuousOn (f := fun q ↦
        -fderiv ℝ (fun w ↦ G w q.2) q.1 stdComplexLineReal)
  refine ⟨_, setIntegral_nonneg measurableSet_Icc fun _ _ ↦ le_max_right B 0,
    isActionShiftBound_setIntegral (ω := ω) (J := J) hG (k := fun _ ↦ max B 0)
      (integrableOn_const measure_Icc_lt_top.ne) fun s hs t ht p hp ↦ ?_⟩
  have hd : DifferentiableAt ℝ (fun w ↦ G w p) (s, t) :=
    (contMDiff_iff_contDiff.1 (hG.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
      one_ne_zero _
  have hle := hB (mem_image_of_mem _ (mk_mem_prod (mk_mem_prod hs ht) hp))
  rw [stdComplexLineReal_eq, fderiv_apply_mk_one_zero hd] at hle
  exact hle.trans (le_max_left _ _)

/-! ### The action estimate along the orbits of the translation flow -/

namespace IsNondegenerate.IsFloerHomotopy

/-- A shifted cylinder at shift `0` solves the Floer equation of the homotopy. -/
private theorem floer_eq {u : ℝ × ℝ → M} (hu : IsShiftedFloerCylinder ω r G J Q 0 u) (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0 := by
  simpa only [shiftPoint_zero] using
    isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu.isComplexLinearMap z)

/-- The action of the translate by `s` of a cylinder at shift `0` is the action of its loop at `s`,
for the Hamiltonian `G(s, ·)`. -/
private theorem shiftedAction_flow_of_fst_eq_zero {x : shiftedCylinderSpace ω r G J Q}
    (hx : x.val.1 = 0) (s : ℝ) :
    shiftedAction α r G (shiftedCylinderFlow ω r G J Q s x).val =
      -pathIntegral α.val (fun t ↦ x.val.2 (s, t)) 0 1 -
        ∫ t in 0..1, G (s, t) (x.val.2 (s, t)) := by
  simp only [shiftedAction_shiftedCylinderFlow, hx, shiftPoint_zero]

/-- Every shifted cylinder at a finite shift is a translate of one at shift `0`. -/
private theorem fst_flow_neg {x : shiftedCylinderSpace ω r G J Q} {a : ℝ} (hx : x.val.1 = a) :
    (shiftedCylinderFlow ω r G J Q (-a) x).val.1 = 0 := by
  rw [fst_shiftedCylinderFlow, hx, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

variable [FiniteDimensional ℝ E] {hω : ω.IsNondegenerate}

/-- The homotopy is the Hamiltonian of its end `-∞` for `s ≤ -r`, and that of its end `+∞` for
`s ≥ r`. -/
private theorem hamiltonian_eq_ends (h : hω.IsFloerHomotopy r G J) :
    (∀ s ≤ -(r : ℝ), ∀ t, G (s, t) = G (-(r : ℝ), t)) ∧
      ∀ s ≥ (r : ℝ), ∀ t, G (s, t) = G ((r : ℝ), t) :=
  ⟨fun s hs t ↦ by rw [← h.hamiltonian_clamp, EReal.clamp_of_le_neg (EReal.coe_le_coe hs)],
    fun s hs t ↦ by rw [← h.hamiltonian_clamp, EReal.clamp_of_coe_le (EReal.coe_le_coe hs)]⟩

/-- **The corrected action does not increase along a cylinder.** Let `k` be integrable with
`-∂ₛG(s, t, p) ≤ k(s)` for all `s`, all `t ∈ [0, 1]` and all `p ∈ Q`. Along a shifted cylinder at a
finite shift `a`, the action minus the correction `∫_{-∞}^{a + s} k` does not increase with `s`. -/
theorem antitone_shiftedAction_sub_integral (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val) {k : ℝ → ℝ} (hk : Integrable k)
    (hGk : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Q, -deriv (fun s ↦ G (s, t) p) s ≤ k s)
    {x : shiftedCylinderSpace ω r G J Q} {a : ℝ} (hx : x.val.1 = a) :
    Antitone fun s ↦ shiftedAction α r G (shiftedCylinderFlow ω r G J Q s x).val -
      ∫ σ in Iic (a + s), k σ := by
  -- It suffices to treat the translate of `x` at shift `0`.
  suffices h0 : ∀ y : shiftedCylinderSpace ω r G J Q, y.val.1 = 0 → Antitone fun s ↦
      shiftedAction α r G (shiftedCylinderFlow ω r G J Q s y).val - ∫ σ in Iic s, k σ by
    have hcomp := (h0 _ (fst_flow_neg hx)).comp_monotone (monotone_id.const_add a)
    simpa only [comp_def, id, ← Flow.map_add, add_neg_cancel_comm] using hcomp
  intro y hy s s' hs
  have hu := isShiftedFloerCylinder_val y
  rw [hy] at hu
  have hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G) := h.contMDiff.of_le (by simp)
  have hle := hω.neg_pathIntegral_sub_integral_le_sub_integral_Icc_of_mextDeriv_eq hα hG
    (hu.contMDiff.of_le (by simp)) (fun z ↦ hu.apply_add_one z.1 z.2) hs
    (fun z ↦ J z (y.val.2 z)) (fun z _ ↦ h.tames _ _) fun z _ ↦ floer_eq hu z
  have hcurv := neg_setIntegral_fderiv_le_setIntegral (a := s) (b := s') hG
    (hu.contMDiff.of_le (by simp)) hk.integrableOn fun z hz ↦ hGk z.1 z.2 hz.2 _ (hu.mem z)
  have hsub := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := k) (a := s) (b := s')
    hk.integrableOn hk.integrableOn
  rw [intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc] at hsub
  simp only [shiftedAction_flow_of_fst_eq_zero hy]
  linarith

variable [I.Boundaryless] [T2Space M] {x y y' : shiftedCylinderSpace ω r G J Q}

/-- **The action estimate at a finite shift.** An orbit of the translation flow that runs from `y`
to `y'` and consists of cylinders at finite shifts raises the action by at most any action shift
bound `δ` of the homotopy. -/
theorem shiftedAction_le_add_of_mem_unstableSet_inter_stableSet (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) (hδ : ω.IsActionShiftBound r G J Q δ)
    (hx : x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet y ∩
      (shiftedCylinderFlow ω r G J Q).stableSet y') {a : ℝ} (ha : x.val.1 = a) :
    shiftedAction α r G y'.val ≤ shiftedAction α r G y.val + δ := by
  -- Replace `x` by its translate at shift `0`.
  wlog h0 : x.val.1 = 0 generalizing x a
  · exact this (x := shiftedCylinderFlow ω r G J Q (-a) x) (a := 0)
      ⟨Flow.isInvariant_unstableSet _ y _ hx.1, Flow.isInvariant_stableSet _ y' _ hx.2⟩
      ((fst_flow_neg ha).trans EReal.coe_zero.symm) (fst_flow_neg ha)
  have hu := isShiftedFloerCylinder_val x
  rw [h0] at hu
  have hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G) := h.contMDiff.of_le (by simp)
  obtain ⟨hG₀, hG₁⟩ := h.hamiltonian_eq_ends
  have hA := h.continuous_shiftedAction (Q := Q) hα hQ
  have hbot := (hA.tendsto y).comp (Flow.mem_unstableSet.1 hx.1)
  have htop := (hA.tendsto y').comp (Flow.mem_stableSet.1 hx.2)
  simp only [comp_def, shiftedAction_flow_of_fst_eq_zero h0] at hbot htop
  have hle := hω.le_sub_of_tendsto_of_mextDeriv_eq hα hG (hu.contMDiff.of_le (by simp))
    (fun z ↦ hu.apply_add_one z.1 z.2) (fun z ↦ J z (x.val.2 z)) (fun z _ ↦ h.tames _ _)
    (fun z _ ↦ floer_eq hu z)
    (integrableOn_univ_prod_fderiv hG (hu.contMDiff.of_le (by simp)) hG₀ hG₁) hbot htop
  rw [setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hG₀ hG₁] at hle
  linarith [hδ _ hu]

/-- **The action estimate over an end.** An orbit of the translation flow over `±∞`, which is a
Floer cylinder of the data of this end, does not raise the action. -/
theorem shiftedAction_le_of_mem_unstableSet_inter_stableSet (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hx : x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet y ∩
      (shiftedCylinderFlow ω r G J Q).stableSet y') (hend : x.val.1 = ⊥ ∨ x.val.1 = ⊤) :
    shiftedAction α r G y'.val ≤ shiftedAction α r G y.val := by
  -- The tilted action decreases for a large tilt, and the tilt is constant over an end.
  obtain ⟨m₀, hm₀⟩ := h.exists_forall_tiltedAction_lt hα hQ
  let g : shiftedCylinderSpace ω r G J Q → ℝ := fun z ↦ tiltedAction α r G (m₀ + 1) z.val
  have hg : Continuous g := h.continuous_tiltedAction hα hQ (m₀ + 1)
  have hanti := Flow.antitone_apply_of_lt (g := g) (hm₀ _ (lt_add_one m₀)) x
  have hle : g y' ≤ g y :=
    (Flow.le_of_mem_stableSet_of_antitone hx.2 hg.continuousAt hanti).trans
      (Flow.le_of_mem_unstableSet_of_antitone hx.1 hg.continuousAt hanti)
  have hfst : y'.val.1 = y.val.1 := by
    rcases fst_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet hx with
      h' | ⟨⟨a, ha⟩, -⟩ | h'
    · rw [h'.2.1, h'.2.2]
    · simp [ha] at hend
    · rw [h'.2.1, h'.2.2]
  simpa only [g, tiltedAction_def, hfst, sub_le_sub_iff_right] using hle

end IsNondegenerate.IsFloerHomotopy

end SmoothTwoForm

end TauCeti
