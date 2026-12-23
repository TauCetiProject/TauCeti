/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.OpenSet.ContMDiffHolderOn
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Reindex
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.DivergenceForm
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp.PositiveOrder

/-!
# Interior regularity of finite order for divergence-form equations

Let `Ω ⊆ ℝⁿ` be open, let `a` be a uniformly elliptic coefficient field on `Ω`, and let `u ∈ H¹(Ω)`
be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`,

that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω f φ` for every test function `φ`. This file proves two interior
regularity theorems of every finite order `k`, in every dimension `n`.

* **Hölder data** (`TauCeti.PDE.UniformlyEllipticOn.exists_contMDiffHolderOn_add_two_ae_eq`). For
  `0 < α < 1`, if `f` is `C^{k,α}` and the entries of `a` are `C^{k+1,α}` near each point of `Ω`,
  then `u` has a representative which is `C^{k+2,α}` near each point of `Ω`. This is interior
  Schauder regularity of higher order.
* **Classical data** (`TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_succ_ae_eq`). If `f` is
  of class `Cᵏ` and the entries of `a` are of class `C^{k+1}` on `Ω`, then `u` has a representative
  of class `C^{k+1}` on `Ω`.

No boundary condition and no global integrability of `f` is assumed. The local Hölder classes are
those of `TauCeti.ContMDiffHolderOn`.

The gain in classical derivatives does not depend on `n`, unlike the regularity obtained from
the `L²` scale through the Sobolev embedding, which loses `n / 2` derivatives. This is what a
semilinear equation `-∂ᵢ(aⁱʲ ∂ⱼu) = F(x, u)` needs: if `u` is `Cᵏ`, then so is `F(x, u)`, and `u`
is `C^{k+1}`. So a continuous weak solution is smooth in every dimension
(`TauCeti.Analysis.PDE.Regularity.Semilinear`).

## The argument

A continuous datum is locally bounded, and the Schauder estimate for divergence-form equations
makes `∇u` locally Hölder, so `u` has a `C¹` representative `g`. For Hölder data, induct on `k`. The
case `k = 0` is interior `C^{2,α}` regularity
(`exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_contDiffOn`). For the
induction step, a derivative `∂ₑg` solves the equation with datum
`∂ₑf + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼg + ∂ₑaⁱʲ ∂ᵢ∂ⱼg)`, which is one order less regular than `f`, so `∂ₑg` is
`C^{k+2,α}` for every `e`, and `g` is `C^{k+3,α}`
(`TauCeti.contMDiffHolderOn_succ_iff_fderiv_apply`). Classical data of order `k + 1` are
`C^{k,1/2}`, which gives the second theorem.

The Schauder estimates are stated for `EuclideanSpace ℝ (Fin (n + 1))`. The equation is carried
there by relabelling the coordinates (`TauCeti.Analysis.PDE.EnergyForm.Reindex`).

## Main results

* `TauCeti.PDE.UniformlyEllipticOn.exists_contMDiffHolderOn_add_two_ae_eq`: a weak solution of
  `-∂ᵢ(aⁱʲ ∂ⱼu) = f` with `a` locally `C^{k+1,α}` and `f` locally `C^{k,α}` has a representative
  which is locally `C^{k+2,α}`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_succ_ae_eq`: a weak solution of
  `-∂ᵢ(aⁱʲ ∂ⱼu) = f` with `a` of class `C^{k+1}` and `f` of class `Cᵏ` has a representative of class
  `C^{k+1}`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 6.17 and 8.32.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5.
-/

public section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions InnerProductSpace Manifold NNReal

namespace TauCeti

namespace PDE

variable {n k : ℕ} {α : ℝ≥0}

/-- The Euclidean space of dimension `m`. -/
local notation "E[" m "]" => EuclideanSpace ℝ (Fin m)

variable {Ω : Opens E[n + 1]} {a : E[n + 1] → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
  {f g : E[n + 1] → ℝ} {u : W1p volume Ω 2}

/-- A weak solution against test functions solves the equation against `H¹₀` on every open
set with compact closure in `Ω`, when the coefficients and the datum are continuous. -/
private theorem forall_energyFormH1_restrictL_eq_of_continuousOn
    (ha : ∀ i j, ContinuousOn (fun x ↦ a x i j) Ω) (hf : ContinuousOn f Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x)
    {V : Opens E[n + 1]} (hV : IsCompact (closure (V : Set E[n + 1])))
    (hVΩ : closure (V : Set E[n + 1]) ⊆ Ω) (hVΩ' : V ≤ Ω) (v : W1p0 volume V 2) :
    energyFormH1 a 0 0 (W1p.restrictL hVΩ' u) (v : W1p volume V 2) =
      ∫ x in V, f x * W1p.value (v : W1p volume V 2) x :=
  forall_energyFormH1_restrictL_eq_setIntegral hVΩ'
    (memLp_energyIntegrand_of_continuousOn hV
      ((continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ha i j).mono hVΩ)
      continuousOn_const continuousOn_const) hu
    ((hf.mono hVΩ).memLp_restrict_of_subset_isCompact hV V.isOpen.measurableSet subset_closure 2) v

/-- **Continuous data give `C¹` solutions.** -/
private theorem UniformlyEllipticOn.exists_contDiffOn_one_ae_eq
    (hell : UniformlyEllipticOn (Ω : Set E[n + 1]) a lam Lam)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Ω) (hf : ContinuousOn f Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x) :
    ∃ g : E[n + 1] → ℝ, ContDiffOn ℝ 1 g Ω ∧ W1p.value u =ᵐ[volume.restrict Ω] g := by
  -- The precise representative of `∇u` is Hölder near every point.
  have hP : ContinuousOn
      (preciseRepresentative volume (W1p.gradient u : E[n + 1] → E[n + 1])) Ω := fun x hx ↦ by
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
    have hS : IsCompact (closedBall x r) := isCompact_closedBall x r
    obtain ⟨δ, hδ, hSδ⟩ := hS.exists_cthickening_subset_open Ω.isOpen hrΩ
    have hth := thickening_subset_cthickening δ (closedBall x r)
    obtain ⟨K, hK⟩ := exists_holderOnWith_matrixBilinearForm_of_contDiffOn Ω.isOpen ha
      hS.cthickening hSδ (α := 1 / 2) (by norm_num)
    obtain ⟨C, -, h⟩ :=
      exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp
        (n := n) (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) le_rfl (q := ⊤) le_top
        (by norm_num) (lam := lam) (Lam := Lam) (M := K * δ ^ ((1 / 2 : ℝ≥0) : ℝ))
    have hH := h (hell.mono_set hrΩ) (hK.mono hth) ((HolderWith.zero (C := 0)).holderOnWith _)
      le_rfl ((hf.mono hSδ).memLp_restrict_of_subset_isCompact hS.cthickening
        isOpen_thickening.measurableSet hth ⊤)
      (fun φ ↦ (hu φ).trans (by simp)) hδ (hth.trans hSδ)
    exact ((hH.continuousOn (by norm_num)).continuousAt
      (closedBall_mem_nhds x hr)).continuousWithinAt
  obtain ⟨g, hg, hug, -⟩ :=
    W1p.exists_contDiffOn_one_ae_eq_of_continuousOn_preciseRepresentative u le_rfl hP
  exact ⟨g, hg, hug⟩

/-- **`C^{0,α}` data give `C^{2,α}` solutions.** A continuous representative of a weak solution is
locally `C^{2,α}` when the datum is locally `C^{0,α}` and the coefficients are locally `C^{1,α}`. -/
private theorem UniformlyEllipticOn.contMDiffHolderOn_two (hα₀ : 0 < α) (hα₁ : α < 1)
    (hell : UniformlyEllipticOn (Ω : Set E[n + 1]) a lam Lam)
    (ha : ∀ i j, ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) 1 α (fun x ↦ a x i j) Ω)
    (hf : ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) 0 α f Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x)
    (hg : ContinuousOn g Ω) (hug : W1p.value u =ᵐ[volume.restrict Ω] g) :
    ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) 2 α g Ω := by
  simp only [contMDiffHolderOn_iff_contDiffOn_and_holderOnWith Ω.isOpen, Nat.cast_one] at ha hf
  have hfc : ContinuousOn f Ω := hf.1.continuousOn
  refine contMDiffHolderOn_iff.2 fun x hx ↦ ?_
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  let V : Opens E[n + 1] := ⟨ball x r, isOpen_ball⟩
  have hVc : closure (V : Set E[n + 1]) ⊆ closedBall x r := closure_ball_subset_closedBall
  have hV : IsCompact (closure (V : Set E[n + 1])) :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure hVc
  have hVΩ : closure (V : Set E[n + 1]) ⊆ Ω := hVc.trans hrΩ
  have hVΩ' : V ≤ Ω := subset_closure.trans hVΩ
  have hnear (y) (hy : y ∈ V) : ∃ s > 0, ball y s ⊆ closedBall x r :=
    (Metric.isOpen_iff.1 V.isOpen y hy).imp fun _ hs ↦ ⟨hs.1, hs.2.trans ball_subset_closedBall⟩
  -- On the closed ball, the datum is Hölder, and so are the derivatives of all entries of `a`.
  obtain ⟨Cf, hCf⟩ := hf.2 _ hrΩ (isCompact_closedBall x r)
  rw [holderOnWith_iteratedFDeriv_zero_iff] at hCf
  obtain ⟨Ca, hCa⟩ : ∃ C, ∀ p : Fin (n + 1) × Fin (n + 1),
      HolderOnWith C α (fderiv ℝ fun y ↦ a y p.1 p.2) (closedBall x r) :=
    exists_forall_holderOnWith_of_finite fun p ↦ ((ha p.1 p.2).2 _ hrΩ
      (isCompact_closedBall x r)).imp fun _ ↦ holderOnWith_iteratedFDeriv_one_iff.1
  obtain ⟨g', hg', hug', hgH⟩ :=
    exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_contDiffOn hα₀ hα₁
      (hell.mono_set hVΩ') (fun i j ↦ (ha i j).1.mono hVΩ')
      (fun y hy ↦ (hnear y hy).imp fun _ hs ↦ ⟨hs.1, Ca, fun i j ↦ (hCa (i, j)).mono hs.2⟩)
      ((hfc.mono hVΩ).memLp_restrict_of_subset_isCompact hV V.isOpen.measurableSet
        subset_closure 2)
      (fun y hy ↦ (hnear y hy).imp fun _ hs ↦ ⟨hs.1, Cf, hCf.mono hs.2⟩)
      (forall_energyFormH1_restrictL_eq_of_continuousOn (fun i j ↦ (ha i j).1.continuousOn) hfc hu
        hV hVΩ hVΩ')
  -- The continuous functions `g` and `g'` agree almost everywhere, hence everywhere, on `V`.
  have hae : g =ᵐ[volume.restrict V] g' := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVΩ' hug, W1p.value_restrictL_ae hVΩ' u,
      hug'] with y h₁ h₂ h₃
    rw [← h₁, ← h₂, h₃]
  have hgg' : EqOn g g' V :=
    Measure.eqOn_open_of_ae_eq hae V.isOpen (hg.mono hVΩ') hg'.continuousOn
  have hxV : x ∈ V := mem_ball_self hr
  exact (contMDiffHolderOn_iff.1 ((contMDiffHolderOn_iff_contDiffOn_and_holderOnWith V.isOpen).2
    ⟨by exact_mod_cast hg', hgH⟩) x hxV).congr_of_eventuallyEq
      (hgg'.eventuallyEq_of_mem (V.isOpen.mem_nhds hxV))

/-- The right-hand side of the equation solved by `∂ₑg` when `g` solves
`-∂ᵢ(aⁱʲ ∂ⱼg) = f`. -/
private noncomputable def derivForcing (a : E[n + 1] → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (f g : E[n + 1] → ℝ) (e x : E[n + 1]) : ℝ :=
  fderiv ℝ f x e + ∑ i, ∑ j,
    (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y e) x (EuclideanSpace.basisFun _ ℝ i) *
        fderiv ℝ g x (EuclideanSpace.basisFun _ ℝ j) +
      fderiv ℝ (fun y ↦ a y i j) x e *
        fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun _ ℝ j)) x
          (EuclideanSpace.basisFun _ ℝ i))

/-- The datum of the differentiated equation is one order less regular than `f`. -/
private theorem contMDiffHolderOn_derivForcing (hα : α ≤ 1)
    (ha : ∀ i j, ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) (k + 2) α (fun x ↦ a x i j) Ω)
    (hf : ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) (k + 1) α f Ω)
    (hg : ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) (k + 2) α g Ω) (e : E[n + 1]) :
    ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) k α (derivForcing a f g e) Ω := by
  have hD {j : ℕ} {h : E[n + 1] → ℝ} (hh : ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) (j + 1) α h Ω)
      (v : E[n + 1]) : ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) j α (fun x ↦ fderiv ℝ h x v) Ω :=
    ((contMDiffHolderOn_succ_iff_fderiv_apply Ω.isOpen).1 hh).2 v
  have hlow {h : E[n + 1] → ℝ} (hh : ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) (k + 1) α h Ω) :
      ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) k α h Ω :=
    hh.of_le k.le_succ hα (by gcongr; exact k.le_succ)
  exact (hD hf e).add (.sum fun i _ ↦ .sum fun j _ ↦
    ((hD (hD (ha i j) e) _).mul hα (hlow (hD hg _))).add
      ((hlow (hD (ha i j) e)).mul hα (hD (hD hg _) _)))

/-- **The differentiated equation.** If `f` is `C¹` and the weak solution `u` has a `C²`
representative `g`, then on every relatively compact open set `∂ₑg` represents a weak solution of
the equation with datum `derivForcing a f g e`. -/
private theorem exists_value_ae_eq_fderiv_and_energyFormH1_eq
    (ha : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j) Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x)
    (hg : ContDiffOn ℝ 2 g Ω) (hug : W1p.value u =ᵐ[volume.restrict Ω] g)
    {V : Opens E[n + 1]} (hV : IsCompact (closure (V : Set E[n + 1])))
    (hVΩ : closure (V : Set E[n + 1]) ⊆ Ω) (e : E[n + 1]) :
    ∃ d : W1p volume V 2, W1p.value d =ᵐ[volume.restrict V] (fun x ↦ fderiv ℝ g x e) ∧
      ∀ φ : 𝓓(V, ℝ), energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume V 2 φ) =
        ∫ x in V, derivForcing a f g e x * φ x := by
  have hVΩ' : V ≤ Ω := subset_closure.trans hVΩ
  have hdg (e : E[n + 1]) : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ g x e) Ω :=
    (hg.fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply contDiffOn_const
  choose D hD hD' using fun e : E[n + 1] ↦
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2)
      (Omega := V) Ω.isOpen (hdg e) hV subset_closure hVΩ
  -- Classical derivatives on `V` are weak derivatives.
  have hweak {h : E[n + 1] → ℝ} (hh : ContDiffOn ℝ 1 h Ω) (e : E[n + 1]) :
      HasWeakLineDerivOn volume V h (fun x ↦ fderiv ℝ h x e) e := by
    exact (hh.mono hVΩ').hasWeakFDerivOn_fderiv.hasWeakLineDerivOn e
  have huV : W1p.value (W1p.restrictL hVΩ' u) =ᵐ[volume.restrict V] g :=
    (W1p.value_restrictL_ae hVΩ' u).trans (ae_restrict_of_ae_restrict_of_subset hVΩ' hug)
  have hgV : ContDiffOn ℝ 1 g V := (hg.mono hVΩ').of_le (by norm_num)
  have hdw (e : E[n + 1]) : HasWeakLineDerivOn volume V (W1p.value (W1p.restrictL hVΩ' u))
      (W1p.value (D e)) e :=
    ((hweak (hg.of_le (by norm_num)) e).congr_ae huV.symm).congr_ae_deriv (hD e).symm
  refine ⟨D e, hD e, fun φ ↦ ?_⟩
  have huφ (φ : 𝓓(V, ℝ)) : energyFormH1 a 0 0 (W1p.restrictL hVΩ' u)
      (W1p.ofTestFunctionₗ volume V 2 φ) = ∫ x in V, f x * φ x := by
    rw [forall_energyFormH1_restrictL_eq_of_continuousOn (fun i j ↦ (ha i j).continuousOn)
      hf.continuousOn hu hV hVΩ hVΩ' ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
    rw [hx]
  rw [energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn
    (fun i j ↦ (ha i j).mono hVΩ') huφ (hdw e) (fun j ↦ hdw _) (hweak hf e) φ]
  refine integral_congr_ae ?_
  have hDi : ∀ᵐ x ∂volume.restrict V, ∀ j : Fin (n + 1),
      W1p.gradient (D (EuclideanSpace.basisFun _ ℝ j)) x =
        gradient (fun x ↦ fderiv ℝ g x (EuclideanSpace.basisFun _ ℝ j)) x :=
    Filter.eventually_all.2 fun j ↦ hD' _
  filter_upwards [hDi, W1p.gradient_ae_eq_of_contDiffOn _ hgV huV] with x h₁ h₂
  simp only [derivForcing, h₁, h₂, inner_gradient_left]

/-- **Two derivatives in the Hölder scale.** A continuous representative of a weak solution is
locally `C^{k+2,α}` when the datum is locally `C^{k,α}` and the coefficients are locally
`C^{k+1,α}`. -/
private theorem UniformlyEllipticOn.contMDiffHolderOn_add_two (hα₀ : 0 < α) (hα₁ : α < 1)
    (hell : UniformlyEllipticOn (Ω : Set E[n + 1]) a lam Lam)
    (ha : ∀ i j, ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) (k + 1) α (fun x ↦ a x i j) Ω)
    (hf : ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) k α f Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x)
    (hg : ContinuousOn g Ω) (hug : W1p.value u =ᵐ[volume.restrict Ω] g) :
    ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) (k + 2) α g Ω := by
  induction k generalizing Ω f g with
  | zero => exact hell.contMDiffHolderOn_two hα₀ hα₁ ha hf hu hg hug
  | succ k ih =>
    have hdiff {j m : ℕ} {h : E[n + 1] → ℝ}
        (hh : ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) j α h Ω) (hm : m ≤ j) : ContDiffOn ℝ m h Ω :=
      (contMDiffOn_iff_contDiffOn.1 hh.contMDiffOn).of_le (by exact_mod_cast hm)
    have ha' (i j) : ContMDiffHolderOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ) (k + 1) α (fun x ↦ a x i j) Ω :=
      (ha i j).of_le (k + 1).le_succ hα₁.le (by gcongr; exact k.le_succ)
    have hgk := ih hell ha' (hf.of_le k.le_succ hα₁.le (by gcongr; exact k.le_succ)) hu hg hug
    have hg2 : ContDiffOn ℝ 2 g Ω := hdiff hgk (Nat.le_add_left 2 k)
    refine (contMDiffHolderOn_succ_iff_fderiv_apply Ω.isOpen).2
      ⟨hg2.differentiableOn two_ne_zero, fun e ↦ contMDiffHolderOn_iff.2 fun x hx ↦ ?_⟩
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
    let V : Opens E[n + 1] := ⟨ball x r, isOpen_ball⟩
    have hVc : closure (V : Set E[n + 1]) ⊆ closedBall x r := closure_ball_subset_closedBall
    have hVΩ : (V : Set E[n + 1]) ⊆ Ω := ball_subset_closedBall.trans hrΩ
    obtain ⟨d, hd, hdeq⟩ := exists_value_ae_eq_fderiv_and_energyFormH1_eq
      (fun i j ↦ hdiff (ha i j) (Nat.le_add_left 2 k)) (hdiff hf (Nat.le_add_left 1 k)) hu hg2 hug
      ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure hVc) (hVc.trans hrΩ) e
    exact contMDiffHolderOn_iff.1 (ih (hell.mono_set hVΩ) (fun i j ↦ (ha' i j).mono hVΩ)
      ((contMDiffHolderOn_derivForcing hα₁.le ha hf hgk e).mono hVΩ) hdeq
      (((hg2.fderiv_of_isOpen Ω.isOpen (m := 1) (by norm_num)).clm_apply
        contDiffOn_const).continuousOn.mono hVΩ) hd) x (mem_ball_self hr)

section FiniteIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {u : W1p volume Ω 2}

/-- **The `C¹` representative and its Hölder regularity.** For `C¹` coefficients and a continuous
datum, a weak solution has a `C¹` representative, and this representative gains two derivatives over
the datum in the Hölder scale. The index type is an arbitrary finite type: the Schauder estimates
apply after relabelling the coordinates. -/
private theorem UniformlyEllipticOn.exists_contDiffOn_one_ae_eq_and_contMDiffHolderOn
    (hell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Ω) (hf : ContinuousOn f Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ 1 g Ω ∧ W1p.value u =ᵐ[volume.restrict Ω] g ∧
      ∀ {k : ℕ} {α : ℝ≥0}, 0 < α → α < 1 →
        (∀ i j, ContMDiffHolderOn 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ) (k + 1) α (fun x ↦ a x i j) Ω) →
        ContMDiffHolderOn 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ) k α f Ω →
        ContMDiffHolderOn 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ) (k + 2) α g Ω := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m := ⟨_, rfl⟩
  cases m with
  | zero =>
    -- A zero-dimensional space is a point, so every function on it is constant.
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hm
    exact ⟨fun _ ↦ W1p.value u 0, contDiffOn_const,
      .of_forall fun y ↦ congrArg (W1p.value u) (Subsingleton.elim y 0),
      fun _ _ _ _ ↦ (contMDiffHolder_const _).contMDiffHolderOn⟩
  | succ n =>
    let σ : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
    let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
    let Ω' : Opens E[n + 1] := ⟨L ⁻¹' Ω, Ω.isOpen.preimage L.continuous⟩
    have hL : MapsTo L Ω' Ω := fun _ h ↦ h
    have hL' : MapsTo L.symm Ω Ω' := fun x hx ↦ by simpa [Ω', L.apply_symm_apply] using hx
    have hell' := (hell.comp hL).submatrix σ
    have hu' (φ : 𝓓(Ω', ℝ)) : energyFormH1 (fun y ↦ (a (L y)).submatrix σ σ) 0 0
        (W1p.compAffineIsometryEquivL L.toAffineIsometryEquiv rfl u)
        (W1p.ofTestFunctionₗ volume Ω' 2 φ) = ∫ y in Ω', f (L y) * φ y := by
      simpa [Pi.zero_def] using
        energyFormH1_submatrix_compAffineIsometryEquivL_eq_setIntegral σ rfl hu φ
    obtain ⟨g, hg, hug⟩ := hell'.exists_contDiffOn_one_ae_eq
      (fun i j ↦ (ha (σ i) (σ j)).comp L.contDiff.contDiffOn hL)
      (hf.comp L.continuous.continuousOn hL) hu'
    refine ⟨g ∘ L.symm, hg.comp L.symm.contDiff.contDiffOn hL', ?_, fun hα₀ hα₁ ha' hf' ↦ ?_⟩
    · have hΩ : (Ω : Set (EuclideanSpace ℝ ι)) = L.symm ⁻¹' Ω' := by
        ext x
        simp [Ω', L.apply_symm_apply]
      have hmp := (L.symm.measurePreserving.restrict_of_preimage_eq Ω'.isOpen.measurableSet
        hΩ).quasiMeasurePreserving
      filter_upwards [hmp.ae hug,
        hmp.ae (W1p.value_compAffineIsometryEquivL_ae L.toAffineIsometryEquiv rfl u)] with x h₁ h₂
      rw [Function.comp_apply, ← h₁, h₂, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        L.apply_symm_apply]
    · have hLs (j : ℕ) : ContMDiffOn 𝓘(ℝ, E[n + 1]) 𝓘(ℝ, EuclideanSpace ℝ ι) j L Ω' :=
        L.contDiff.contMDiff.contMDiffOn
      exact (hell'.contMDiffHolderOn_add_two hα₀ hα₁
        (fun i j ↦ (ha' (σ i) (σ j)).comp_contMDiffOn hα₁.le (hLs _) Ω'.isOpen hL)
        (hf'.comp_contMDiffOn hα₁.le (hLs _) Ω'.isOpen hL) hu' hg.continuousOn hug).comp_contMDiffOn
          hα₁.le L.symm.contDiff.contMDiff.contMDiffOn Ω.isOpen hL'

/-- **Higher-order interior Schauder regularity.** Let `0 < α < 1`, let `Ω ⊆ ℝⁿ` be open, let `a`
be uniformly elliptic on `Ω` with entries `C^{k+1,α}` near each point of `Ω`, and let `f` be
`C^{k,α}` near each point of `Ω`. If `u ∈ H¹(Ω)` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f`, in the
sense that `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω f φ` for every test function `φ` on `Ω`, then `u` agrees almost
everywhere on `Ω` with a function which is `C^{k+2,α}` near each point of `Ω`. The coefficients have
one derivative more than the datum because the equation is in divergence form, so that `∂ᵢ` falls on
`aⁱʲ`. No boundary condition is imposed on `u`, and `f` need not be integrable on `Ω`. -/
theorem UniformlyEllipticOn.exists_contMDiffHolderOn_add_two_ae_eq (hα₀ : 0 < α) (hα₁ : α < 1)
    (hell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : ∀ i j,
      ContMDiffHolderOn 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ) (k + 1) α (fun x ↦ a x i j) Ω)
    (hf : ContMDiffHolderOn 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ) k α f Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x) :
    ∃ g : EuclideanSpace ℝ ι → ℝ,
      ContMDiffHolderOn 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ) (k + 2) α g Ω ∧
        W1p.value u =ᵐ[volume.restrict Ω] g := by
  obtain ⟨g, -, hug, h⟩ := hell.exists_contDiffOn_one_ae_eq_and_contMDiffHolderOn
    (fun i j ↦ (contMDiffOn_iff_contDiffOn.1 (ha i j).contMDiffOn).of_le
      (by exact_mod_cast Nat.le_add_left 1 k)) hf.contMDiffOn.continuousOn hu
  exact ⟨g, h hα₀ hα₁ ha hf, hug⟩

/-- **Interior regularity with `Cᵏ` data.** Let `Ω ⊆ ℝⁿ` be open, let `a` be uniformly elliptic on
`Ω` with entries of class `C^{k+1}` on `Ω`, and let `f` be of class `Cᵏ` on `Ω`. If `u ∈ H¹(Ω)` is a
weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f`, in the sense that `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω f φ` for every test
function `φ` on `Ω`, then `u` agrees almost everywhere on `Ω` with a function of class `C^{k+1}` on
`Ω`. The dimension `n` is arbitrary, no boundary condition is imposed on `u`, and `f` need not be
integrable on `Ω`. -/
theorem UniformlyEllipticOn.exists_contDiffOn_succ_ae_eq
    (hell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : ∀ i j, ContDiffOn ℝ (k + 1) (fun x ↦ a x i j) Ω) (hf : ContDiffOn ℝ k f Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ (k + 1) g Ω ∧
      W1p.value u =ᵐ[volume.restrict Ω] g := by
  cases k with
  | zero =>
    obtain ⟨g, hg, hug, -⟩ := hell.exists_contDiffOn_one_ae_eq_and_contMDiffHolderOn
      (by simpa using ha) hf.continuousOn hu
    exact ⟨g, by simpa using hg, hug⟩
  | succ k =>
    -- A function of class `C^{j+1}` is locally `C^{j,1/2}`.
    have hhalf {j : ℕ} {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (j + 1 : ℕ) h Ω) :
        ContMDiffHolderOn 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ) j (1 / 2) h Ω :=
      hh.contMDiffOn.contMDiffHolderOn Ω.isOpen (by norm_num)
    obtain ⟨g, hg, hug⟩ := hell.exists_contMDiffHolderOn_add_two_ae_eq (k := k) (by norm_num)
      (by norm_num) (fun i j ↦ hhalf (by exact_mod_cast ha i j)) (hhalf hf) hu
    exact ⟨g, by exact_mod_cast contMDiffOn_iff_contDiffOn.1 hg.contMDiffOn, hug⟩

end FiniteIndex

end PDE

end TauCeti
