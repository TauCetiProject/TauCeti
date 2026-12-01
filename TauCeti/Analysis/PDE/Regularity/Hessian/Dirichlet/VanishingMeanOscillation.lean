/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GraphPatch
public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.VanishingMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# The global `W^{2,p}` estimate on a `C^{1,1}` domain for VMO coefficients

Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`): near each frontier point, in some ball, `Ω` is the region
`{z | φ z < ⟪z, ν⟫}` above the graph of a `C¹` function `φ` over a hyperplane `ν^⊥`, invariant
along the unit vector `ν`, whose derivative is bounded and Lipschitz. Consider strong solutions
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of the non-divergence-form equation

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` in `Ω`,

whose principal coefficients `A` are bounded on `ℝ^{n+1}`, of vanishing mean oscillation, and
uniformly elliptic on an open set containing `closure Ω`, neither symmetric nor continuous in
general, and whose lower-order coefficients `b` and `c` are bounded and measurable. This file
proves the global estimates of Gilbarg–Trudinger's Theorems 9.13 and 9.14, stated there for
continuous coefficients, for such coefficients. For VMO coefficients the global estimate is due to
Chiarenza, Frasca and Longo. Norms without a subscript are those of `Lᵖ(Ω)`.

* **The Hessian estimate**
  (`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_hasC11GraphBoundary`):
  `‖D²u‖ ≤ C (‖f‖ + ‖∇u‖ + ‖u‖)`.
* **The `W^{2,p}` estimate** (`TauCeti.PDE.exists_norm_le_of_memVMO_of_hasC11GraphBoundary`):
  `‖u‖_{W^{2,p}(Ω)} ≤ C (‖f‖ + ‖u‖)`.

The constants depend on `Ω`, `p` and the coefficients, not on `u` or `f`.

## The argument

* **Near a boundary point.** The shear `Φ = TauCeti.shearAlong φ ν`, `Φ y = y + φ y ν`, maps the
  half-space `{0 < ⟪y, ν⟫}` onto the region above the graph, with inverse the shear by `-φ`. Since
  `Dφ` is bounded and Lipschitz on all of `ℝ^{n+1}`, both shears are changes of variables of order
  one (`TauCeti.Wkp.isChangeOfVariables_one_shearAlong`) with Lipschitz derivatives
  (`TauCeti.lipschitzWith_fderiv_shearAlong`), `Φ` is Lipschitz and preserves Lebesgue measure
  (`TauCeti.measurePreserving_shearAlong`), and the derivative of the inverse shear along `Φ` is
  bounded and uniformly continuous. These are the hypotheses of the estimate near a boundary
  portion straightened by a `C^{1,1}` chart
  (`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv`): the
  global conditions on the chart are what carry vanishing mean oscillation from `A` to the
  pulled-back coefficients.
* **Near an interior point.** Inside a ball contained in `Ω`, the domain agrees with a half-space
  containing the ball, and the estimate near a flat boundary portion
  (`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq`) applies with no
  boundary condition.
* **Covering.** Finitely many of these neighbourhoods cover the compact closure of `Ω`, and the
  `Lᵖ` norm on `Ω` is at most the sum of those on the pieces.
* **Absorbing the gradient.** A set with `C^{1,1}` graph boundary has Lipschitz graph boundary,
  so it is a Lipschitz domain and the Rellich–Kondrachov theorem
  (`TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomain`) gives Ehrling's inequality
  `‖u‖_{W^{1,p}} ≤ ε ‖D²u‖ + C_ε ‖u‖`, which absorbs `‖∇u‖` into the left side
  (`TauCeti.exists_norm_le_mul_add_of_norm_iteratedGradient_le`).

The restriction `p > 2` comes from the estimate near a flat boundary portion.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 9.13 and 9.14 with their proofs.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace
open scoped ENNReal NNReal ContDiff

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- A local estimate on `Ω ∩ closedBall x ρ`, for solutions `u` with `ψ u ∈ W^{1,p}_0(Ω)` for every
smooth `ψ` compactly supported in `U`, gives one on `Ω ∩ ball x ρ` for `u ∈ W^{1,p}_0(Ω)`, which has
this property for every `U`. -/
private theorem lpNorm_iteratedGradient_inter_ball_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {Omega : Opens E}
    {U : Set E} {x : E} {ρ R : ℝ} {u : Wkp volume Omega p 2}
    (hu : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (h : (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * value 2 u x) →
      lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ closedBall x ρ)) ≤ R) :
    lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ ball x ρ)) ≤ R := by
  refine (lpNorm_mono_measure ((Lp.memLp _).mono_measure
    (Measure.restrict_mono inter_subset_left le_rfl))
    (Measure.restrict_mono (inter_subset_inter_right _ ball_subset_closedBall) le_rfl)).trans
    (h fun ψ hψ hψc _ => ?_)
  simpa only [value_firstOrder] using W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu

/-- **The estimate near a boundary point.** Let `x₀` be a point near which, in `ball x₀ r`, `Ω` is
the region above the graph of a `C¹` height `φ` invariant along the unit vector `ν`, with `Dφ`
bounded by `G` and `G`-Lipschitz, and let `A` be elliptic on `ball x₀ r`. Then the `W^{2,p}`
estimate holds on `Ω ∩ ball x₀ (r / 2)` for solutions in `W^{1,p}_0(Ω)`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_ball_inter_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x₀ ν : E} {φ : E → ℝ} {G : ℝ≥0} {r : ℝ}
    (hν : ‖ν‖ = 1) (hφ : ContDiff ℝ 1 φ) (hφν : ∀ z (t : ℝ), φ (z + t • ν) = φ z)
    (hG : ∀ z, ‖fderiv ℝ φ z‖ ≤ G) (hGL : LipschitzWith G (fderiv ℝ φ)) (hr : 0 < r)
    (hpatch : ball x₀ r ∩ (Omega : Set E) = ball x₀ r ∩ {z | φ z < ⟪z, ν⟫_ℝ})
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ}
    (hlam : 0 < lam) (hell : ∀ y ∈ ball x₀ r, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
      lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ ball x₀ (r / 2))) ≤
        C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hν1 : ‖ν‖ ≤ 1 := hν.le
  set Φ := shearAlong φ ν
  set Ψ := shearAlong (-φ) ν
  have hΨΦ' : ∀ x, Ψ (Φ x) = x := shearAlong_neg_shearAlong hφν
  have hΦΨ' : ∀ y, Φ (Ψ y) = y := shearAlong_shearAlong_neg hφν
  -- The chart: `U` is the ball, `U'` its preimage under the shear, `H` the half-space.
  let U : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have hU : (U : Set E) = ball x₀ r := Opens.coe_mk
  have hΦc : Continuous Φ := (differentiable_shearAlong hφd).continuous
  let U' : Opens E := ⟨Φ ⁻¹' ball x₀ r, isOpen_ball.preimage hΦc⟩
  have hU' : (U' : Set E) = Φ ⁻¹' ball x₀ r := Opens.coe_mk
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const
    (continuous_id.inner continuous_const)⟩
  have hH : (H : Set E) = Φ ⁻¹' {z | φ z < ⟪z, ν⟫_ℝ} :=
    Opens.coe_mk.trans (preimage_shearAlong_setOf_lt_inner hν hφν).symm
  have hφG : LipschitzWith G φ := lipschitzWith_of_nnNorm_fderiv_le hφd fun z => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hG z
  -- The inverse shear is the shear by `-φ`, which satisfies the same bounds.
  have hφn : ContDiff ℝ 1 (-φ) := hφ.neg
  have hφnL : LipschitzWith G (fderiv ℝ (-φ)) := by
    rw [show fderiv ℝ (-φ) = -fderiv ℝ φ from funext fun z => fderiv_neg]
    exact hGL.neg
  have hΦ : IsChangeOfVariables 1 U' U Φ (1 + G) 1 :=
    isChangeOfVariables_one_shearAlong hν1 hφ hφν (fun z _ => hG z) fun x hx => by
      rw [hU', mem_preimage] at hx
      rwa [hU]
  have hΨ : IsChangeOfVariables 1 U U' Ψ (1 + G) 1 :=
    isChangeOfVariables_one_shearAlong hν1 hφn (neg_apply_add_smul_eq hφν)
      (fun z _ => by rw [fderiv_neg, norm_neg]; exact hG z) fun y hy => by
      rw [hU, ← hΦΨ' y] at hy
      rwa [hU', mem_preimage]
  have himage : Φ '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U := by
    rw [hH, hU', hU, ← preimage_inter, image_preimage_eq _ fun y => ⟨Ψ y, hΦΨ' y⟩, inter_comm,
      ← hpatch, inter_comm]
  obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv hp
    hp_top (H := H) (t₀ := 0) (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero))
    (fun _ => Opens.mem_mk) hΦ (lipschitzWith_fderiv_shearAlong hν1 hφd hGL).lipschitzOnWith hΨ
    (lipschitzWith_fderiv_shearAlong hν1 (hφn.differentiable one_ne_zero) hφnL).lipschitzOnWith
    (fun x _ => hΨΦ' x) (fun y _ => hΦΨ' y) himage (lipschitzWith_shearAlong hν1 hφG)
    (K₀ := 1) (by rw [(measurePreserving_shearAlong volume hφ.continuous.measurable hφν).map_eq,
      one_smul])
    ((lipschitzWith_fderiv_shearAlong hν1 (hφn.differentiable one_ne_zero) hφnL).comp
      (lipschitzWith_shearAlong hν1 hφG)).uniformContinuous
    (N := 1 + G) (fun x => norm_fderiv_shearAlong_neg_le hν1 (hφd _) (hG _))
    (isCompact_closedBall x₀ (r / 2)) (by rw [hU]; exact closedBall_subset_ball (half_lt_self hr))
    hA hAΛ hlam (fun y hy => hell y (by rwa [hU] at hy)) hb hbβ hc hcγ
  exact ⟨C, fun u f hu heq => lpNorm_iteratedGradient_inter_ball_le hu fun h0 => hC u f h0 heq⟩

/-- **The estimate near an interior point.** If `ball x ρ ⊆ Ω` and `A` is elliptic on it, the
`W^{2,p}` estimate holds on `Ω ∩ ball x (ρ / 2)`. Inside the ball, `Ω` agrees with a half-space
containing the ball, and no boundary condition is needed. -/
private theorem exists_lpNorm_iteratedGradient_le_of_ball_subset {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hρΩ : ball x ρ ⊆ (Omega : Set E)) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ ball x ρ, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
      lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ ball x (ρ / 2))) ≤
        C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  -- The half-space `{⟪x, ν⟫ - ρ < ⟪y, ν⟫}` for a unit vector `ν` contains `ball x ρ`.
  set ν : E := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  let H : Opens E := ⟨{y | ⟪x, ν⟫_ℝ - ρ < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const
    (continuous_id.inner continuous_const)⟩
  have hH : (H : Set E) = {y | ⟪x, ν⟫_ℝ - ρ < ⟪y, ν⟫_ℝ} := Opens.coe_mk
  let U : Opens E := ⟨ball x ρ, isOpen_ball⟩
  have hU : (U : Set E) = ball x ρ := Opens.coe_mk
  have hUH : (U : Set E) ⊆ H := fun y hy => by
    rw [hU, mem_ball_iff_norm] at hy
    have h := abs_real_inner_le_norm (y - x) ν
    rw [hν, mul_one, inner_sub_left] at h
    rw [hH, mem_ofPred_eq]
    linarith [(abs_le.1 h).1]
  have hΩU : (Omega : Set E) ∩ U = (H : Set E) ∩ U := by
    rw [inter_eq_right.2 (by rw [hU]; exact hρΩ), inter_eq_right.2 hUH]
  have hell' : ∀ y ∈ (U : Set E), A y ∈ ellipticCLMSet lam Λ := fun y hy => by
    rw [hU] at hy
    refine mem_ellipticCLMSet_iff.2 ⟨fun ξ => by rw [real_inner_comm]; exact hell y hy ξ,
      fun η ξ => (abs_real_inner_le_norm _ _).trans ?_⟩
    calc ‖η‖ * ‖A y ξ‖ ≤ ‖η‖ * (‖A y‖ * ‖ξ‖) := by gcongr; exact (A y).le_opNorm ξ
      _ ≤ ‖η‖ * (Λ * ‖ξ‖) := by gcongr; exact hAΛ y
      _ = Λ * ‖η‖ * ‖ξ‖ := by ring
  obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq hp hp_top hA hlam
    (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)) (fun _ => Opens.mem_mk) hΩU hell'
    (isCompact_closedBall x (ρ / 2)) (by rw [hU]; exact closedBall_subset_ball (half_lt_self hρ))
    hb hbβ hc hcγ
  exact ⟨C, fun u f hu heq => lpNorm_iteratedGradient_inter_ball_le hu fun h0 => hC u f h0 heq⟩

/-- **The estimate near a point of the closure.** Under the hypotheses of
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_hasC11GraphBoundary`, every point `x` of
the closure of `Ω` has an open neighbourhood `V` on whose part in `Ω` the `W^{2,p}` estimate holds
for solutions in `W^{1,p}_0(Ω)`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_mem_closure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ}
    (hlam : 0 < lam) {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ)
    {x : E} (hx : x ∈ closure (Omega : Set E)) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∃ C : ℝ,
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ V)) ≤
          C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨ρ₀, hρ₀, hρ₀W⟩ := Metric.isOpen_iff.1 hW x (hΩW hx)
  by_cases hxΩ : x ∈ (Omega : Set E)
  · obtain ⟨ρ₁, hρ₁, hρ₁Ω⟩ := Metric.isOpen_iff.1 Omega.isOpen x hxΩ
    set ρ := min ρ₀ ρ₁
    have hρ : 0 < ρ := lt_min hρ₀ hρ₁
    obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_ball_subset hp hp_top hρ
      ((ball_subset_ball (min_le_right _ _)).trans hρ₁Ω) hA hAΛ hlam
      (fun y hy => hell y (hρ₀W (ball_subset_ball (min_le_left _ _) hy))) hb hbβ hc hcγ
    exact ⟨ball x (ρ / 2), isOpen_ball, mem_ball_self (half_pos hρ), C, hC⟩
  · obtain ⟨ν, φ, G, r, hν, hφ, hφν, hG, hGL, hr, hpatch⟩ :=
      Set.hasC11GraphBoundary_iff.1 hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
    set ρ := min ρ₀ r
    have hρ : 0 < ρ := lt_min hρ₀ hr
    have hpatch' : ball x ρ ∩ (Omega : Set E) = ball x ρ ∩ {z | φ z < ⟪z, ν⟫_ℝ} := by
      have hsub : ball x ρ ⊆ ball x r := ball_subset_ball (min_le_right _ _)
      rw [← inter_eq_left.2 hsub, inter_assoc, hpatch, ← inter_assoc]
    obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_ball_inter_eq hp hp_top hν hφ hφν hG
      hGL hρ hpatch' hA hAΛ hlam
      (fun y hy => hell y (hρ₀W (ball_subset_ball (min_le_left _ _) hy))) hb hbβ hc hcγ
    exact ⟨ball x (ρ / 2), isOpen_ball, mem_ball_self (half_pos hρ), C, hC⟩

/-- **The global Calderón–Zygmund estimate on a bounded `C^{1,1}` domain for VMO coefficients.**
Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary. Let `A`
be a field of endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation, bounded by `Λ` on
`ℝ^{n+1}` and elliptic with constant `λ > 0` on an open set `W ⊇ closure Ω`, and let `b` and `c`
be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere on `Ω`. Then there is a constant `C`
such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖D²u‖_{Lᵖ(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

This is Gilbarg–Trudinger's Theorem 9.13 for coefficients of vanishing mean oscillation in place of
continuous ones, with the gradient term still on the right. -/
theorem exists_norm_iteratedGradient_le_of_memVMO_of_hasC11GraphBoundary {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ}
    (hlam : 0 < lam) {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
      ‖iteratedGradient 1 u‖ ≤ C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  have hloc := fun x hx => exists_lpNorm_iteratedGradient_le_of_mem_closure hp hp_top hbdry hA
    hAΛ hlam hW hΩW hell hb hbβ hc hcγ (x := x) hx
  -- Finitely many such neighbourhoods cover the compact closure of `Ω`; sum the estimates.
  choose! V hVo hxV C hC using hloc
  obtain ⟨t, htΩ, hcover⟩ := hΩ.isCompact_closure.elim_nhds_subcover V
    fun x hx => (hVo x hx).mem_nhds (hxV x hx)
  refine ⟨∑ x ∈ t, C x, fun u f hu heq => ?_⟩
  have hcoverΩ : (Omega : Set E) ⊆ ⋃ x ∈ t, (Omega : Set E) ∩ V x := fun y hy => by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover (subset_closure hy))
    exact mem_iUnion₂.2 ⟨x, hxt, hy, hyx⟩
  calc ‖iteratedGradient 1 u‖
      = lpNorm (iteratedGradient 1 u) p (volume.restrict (Omega : Set E)) :=
        Lp.norm_eq_lpNorm_of_ae_eq (Filter.EventuallyEq.refl _ _)
    _ ≤ ∑ x ∈ t, lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ V x)) :=
        lpNorm_restrict_le_sum_of_subset_biUnion (one_le_two.trans hp.le) hcoverΩ fun x _ =>
          (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    _ ≤ ∑ x ∈ t, C x * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) :=
        Finset.sum_le_sum fun x hxt => hC x (htΩ x hxt) u f hu heq
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- **The global `W^{2,p}` estimate on a bounded `C^{1,1}` domain for VMO coefficients**
(Gilbarg–Trudinger, Theorem 9.14, for coefficients of vanishing mean oscillation). Under the
hypotheses of `TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_hasC11GraphBoundary`,
there is a constant `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖u‖_{W^{2,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. -/
theorem exists_norm_le_of_memVMO_of_hasC11GraphBoundary {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ} (hlam : 0 < lam) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
      ‖u‖ ≤ C * (‖f‖ + ‖value 2 u‖) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_iteratedGradient_le_of_memVMO_of_hasC11GraphBoundary hp hp_top
    hΩ hbdry hA hAΛ hlam hW hΩW hell hb hbβ hc hcγ
  -- A set with `C^{1,1}` graph boundary is a Lipschitz domain, so forgetting the second
  -- derivatives is compact by Rellich–Kondrachov, and Ehrling's inequality absorbs `‖∇u‖`.
  have hK : IsCompactOperator (Wkp.lowerOrderL (mu := (volume : Measure E)) (Omega := Omega)
      (p := p) 1) :=
    isCompactOperator_lowerOrderL_of_isCompactOperator_valueL
      (W1p.isCompactOperator_valueL_of_isLipschitzDomain
        (hbdry.hasC1GraphBoundary.hasLipschitzGraphBoundary.isLipschitzDomain
          (finrank_euclideanSpace_fin (𝕜 := ℝ))) hΩ) 1
  obtain ⟨C, hC⟩ := exists_norm_le_mul_add_of_norm_iteratedGradient_le hK C₀
  exact ⟨C, fun u f hu0 heq => hC u (norm_nonneg f) (hC₀ u f hu0 heq)⟩

end PDE

end TauCeti
