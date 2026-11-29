/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.HigherOrder
public import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Interior smoothness for weakly coupled elliptic systems

Let `a` be uniformly elliptic on an open set `Ω` of Euclidean space, with entries smooth on `Ω`,
and let `b_{αβ}` and `c_{αβ}` be smooth on `Ω`, for indices `α, β` in a finite type. A family
`u_β ∈ H¹(Ω)` is a weak solution of the weakly coupled system

`-∂ᵢ(aⁱʲ ∂ⱼu_β) = ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` in `Ω`

if `∫_Ω ⟨∇v, a ∇u_β⟩ = ∫_Ω ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α) v` for every `β` and every
`v ∈ H¹₀(Ω)`. The principal part is the same scalar operator for every component, and the
components are coupled only through the lower-order terms. This file proves that every component
agrees almost everywhere on `Ω` with a smooth function
(`TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_system`).

The proof is a bootstrap. If every `u_α` lies in `H^{k+1}` near a compact subset of `Ω`, the
right-hand side of the equation of `u_β` lies in `W^{k,2}` there, since multiplication by the
smooth coefficients preserves `W^{k,2}`
(`TauCeti.Wkp.exists_value_ae_eq_mul_of_contDiffOn`), and interior `H^{k+2}` regularity of the
scalar equation (`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn`)
puts `u_β` in `H^{k+2}` on a smaller set. So every component lies in every `H^m_loc(Ω)`, and is
smooth (`TauCeti.exists_contDiffOn_ae_eq_of_forall_wkp`).
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- The lower-order terms `⟪b, ∇u⟫ + c u` of `u ∈ H^{k+1}(Ω)`, for coefficients smooth on a
neighbourhood of the compact set `closure Ω`, lie in `W^{k,2}(Ω)`. -/
private theorem exists_wkp_value_ae_eq_inner_gradient_add_mul
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b U)
    (hc : ContDiffOn ℝ ∞ c U) (hΩ : IsCompact (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hΩU : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ U) (k : ℕ) {u : W1p mu Omega 2}
    (w : Wkp mu Omega 2 (k + 1)) (hw : Wkp.value (k + 1) w = W1p.value u) :
    ∃ G : Wkp mu Omega 2 k, (Wkp.value k G : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x := by
  set e := EuclideanSpace.basisFun ι ℝ
  choose D hD using fun i ↦ Wkp.exists_hasWeakLineDerivOn_value k w (e i)
  rw [hw] at hD
  choose M hM using fun i ↦ Wkp.exists_value_ae_eq_mul_of_contDiffOn hU.uniqueDiffOn hΩ hΩU k
    ((hb.inner ℝ (contDiffOn_const (c := e i))).of_le (by simp)) (D i)
  obtain ⟨N, hN⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn hU.uniqueDiffOn hΩ hΩU
    k (hc.of_le (by simp)) (Wkp.lowerOrder k w)
  refine ⟨∑ i, M i + N, ?_⟩
  have hDi : ∀ᵐ x ∂mu.restrict Omega, ∀ i, Wkp.value k (D i) x = ⟪e i, W1p.gradient u x⟫_ℝ :=
    Filter.eventually_all.2 fun i ↦ by
      filter_upwards [(hD i).ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (e i))] with x hx
      rw [hx, innerSL_apply_apply, real_inner_comm]
  have hMi : ∀ᵐ x ∂mu.restrict Omega, ∀ i, Wkp.value k (M i) x = ⟪b x, e i⟫_ℝ *
      Wkp.value k (D i) x := Filter.eventually_all.2 hM
  have hval : Wkp.value k (Wkp.lowerOrder k w) = W1p.value u := by rw [← Wkp.value_succ, hw]
  rw [Wkp.value_add]
  filter_upwards [Lp.coeFn_add (Wkp.value k (∑ i, M i)) (Wkp.value k N),
    Wkp.value_finsetSum_ae k Finset.univ M, hDi, hMi, hN] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, h₅, hval, ← e.sum_inner_mul_inner (b x) (W1p.gradient u x)]
  simp only [h₄, h₃]

variable {κ : Type*} [Fintype κ] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : κ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : κ → κ → EuclideanSpace ℝ ι → ℝ}
  {u : κ → W1p mu Omega 2}

/-- The bootstrap: every component of a weak solution of the system lies in `H^{k+1}` on every
open set whose closure is compact and contained in `Ω`. -/
private theorem exists_wkp_value_eq_of_system [DecidableEq ι] {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Omega)
    (hb : ∀ α β, ContDiffOn ℝ ∞ (b α β) Omega) (hc : ∀ α β, ContDiffOn ℝ ∞ (c α β) Omega)
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (k : ℕ) {V : Opens (EuclideanSpace ℝ ι)}
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) (β : κ) :
    ∃ Z : Wkp mu V 2 (k + 1), Wkp.value (k + 1) Z =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) (u β)) := by
  induction k generalizing V β with
  | zero => exact ⟨W1p.restrictL _ (u β), Wkp.value_one _⟩
  | succ k ih =>
    obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
      exists_open_between_and_isCompact_closure hV Omega.isOpen hVΩ
    set W : Opens (EuclideanSpace ℝ ι) := ⟨W₀, hW₀⟩
    have hWΩ : W ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ₀)
    have hVW : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW₀)
    have hWΩ' : (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hWΩ
    -- The right-hand side of the equation of `u_β` lies in `W^{k+1,2}(W)`.
    choose G hG using fun α ↦ exists_wkp_value_ae_eq_inner_gradient_add_mul
      (u := W1p.restrictL hWΩ (u α)) Omega.isOpen (hb α β) (hc α β) hWc hWΩ₀ k
      (ih (V := W) hWc hWΩ₀ α).choose (ih (V := W) hWc hWΩ₀ α).choose_spec
    have huW (v : W1p0 mu W 2) : energyFormH1 a 0 0 (W1p.restrictL hWΩ (u β)) (v : W1p mu W 2) =
        ∫ x in W, Wkp.value k (∑ α, G α) x * W1p.value (v : W1p mu W 2) x ∂mu := by
      rw [energyFormH1_restrictL_eq_setIntegral hWΩ (hu β) v]
      refine integral_congr_ae ?_
      filter_upwards [Wkp.value_finsetSum_ae k Finset.univ G, ae_all_iff.2 hG,
        ae_all_iff.2 fun α ↦ W1p.value_restrictL_ae hWΩ (u α),
        ae_all_iff.2 fun α ↦ W1p.gradient_restrictL_ae hWΩ (u α)] with x h₁ h₂ h₃ h₄
      simp only [h₁, h₂, h₃, h₄]
    obtain ⟨Z, hZ⟩ := (ha.mono_set hWΩ').exists_value_eq_value_restrictL_of_contDiffOn k
      (fun i j ↦ ((hsmooth i j).mono hWΩ').of_le (by simp))
      contDiffOn_const contDiffOn_const huW hV hVW₀
    exact ⟨Z, by rw [hZ, W1p.restrictL_restrictL]⟩

/-- **Interior smoothness for weakly coupled elliptic systems.** Let `a` be uniformly elliptic on
`Ω`, with entries smooth on `Ω`, let the coefficients `b_{αβ}` and `c_{αβ}` be smooth on `Ω`, and
let `u_β ∈ H¹(Ω)` solve the system `-∂ᵢ(aⁱʲ ∂ⱼu_β) = ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` weakly
in `Ω`. Then every `u_β` agrees almost everywhere on `Ω` with a function smooth on `Ω`.

No boundary condition is imposed, nothing is assumed about `∂Ω`, and the coefficients need not
be bounded on `Ω`. -/
theorem UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_system [DecidableEq ι] {lam Lam : ℝ}
    {u : κ → W1p volume Omega 2}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Omega)
    (hb : ∀ α β, ContDiffOn ℝ ∞ (b α β) Omega) (hc : ∀ α β, ContDiffOn ℝ ∞ (c α β) Omega)
    (hu : ∀ β (v : W1p0 volume Omega 2), energyFormH1 a 0 0 (u β) (v : W1p volume Omega 2) =
      ∫ x in Omega, (∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p volume Omega 2) x)
    (β : κ) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ g Omega ∧
      (W1p.value (u β) : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g := by
  refine exists_contDiffOn_ae_eq_of_locally fun x hx ↦ ?_
  obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x (R / 2), isOpen_ball⟩
  have hBc : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ closedBall x (R / 2) :=
    closure_ball_subset_closedBall
  have hBΩ : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ Omega :=
    hBc.trans ((closedBall_subset_closedBall (half_le_self hR.le)).trans hRΩ)
  have hBK : IsCompact (closure (B : Set (EuclideanSpace ℝ ι))) :=
    (isCompact_closedBall x (R / 2)).of_isClosed_subset isClosed_closure hBc
  have hm (m : ℕ) : ∃ w : Wkp volume B 2 m, (Wkp.value m w : EuclideanSpace ℝ ι → ℝ)
      =ᵐ[volume.restrict (B : Set _)] W1p.value (u β) := by
    obtain ⟨Z, hZ⟩ := exists_wkp_value_eq_of_system ha hsmooth hb hc hu m hBK hBΩ β
    exact ⟨Wkp.lowerOrder m Z, by rw [← Wkp.value_succ, hZ]; exact W1p.value_restrictL_ae _ _⟩
  obtain ⟨g, hg, hug⟩ := exists_contDiffOn_ae_eq_of_forall_wkp hm
  exact ⟨B, isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)), g, hg, hug⟩

end TauCeti.PDE
