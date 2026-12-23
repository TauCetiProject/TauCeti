/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.DivergenceForm
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Interior regularity of finite order for divergence-form equations with `Cᵏ` data

Let `Ω ⊆ ℝⁿ` be open, let `a` be a uniformly elliptic coefficient field with entries smooth on `Ω`,
and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`,

that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω f φ` for every test function `φ`. This file proves that `u` has a
representative of class `C^{k+1}` on `Ω` whenever `f` is of class `Cᵏ` on `Ω`, in every dimension
`n` (`TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_succ_ae_eq`). No boundary condition and no
global integrability of `f` is assumed.

The gain of one classical derivative does not depend on `n`, unlike the regularity obtained from
the `L²` scale through the Sobolev embedding, which loses `n / 2` derivatives. This is what a
semilinear equation `-∂ᵢ(aⁱʲ ∂ⱼu) = F(x, u)` needs: if `u` is `Cᵏ`, then so is `F(x, u)`, and `u`
is `C^{k+1}`. So a continuous weak solution is smooth in every dimension.

## The argument

For `k = 0` the datum is locally bounded, and the Schauder estimate for divergence-form equations
makes `∇u` locally Hölder. For `k ≥ 1` the datum is of class `C^{k-1}` with locally Hölder
derivatives of order `k - 1`, and the solution gains two derivatives in this scale. For `k = 1`
this is interior `C^{2,α}` regularity
(`exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_contDiffOn`). For the
induction step, a derivative `∂ₑu` solves the equation with datum
`∂ₑf + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu)`, which is one order less regular than `f`.

## Main results

* `TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_succ_ae_eq`: a weak solution of
  `-∂ᵢ(aⁱʲ ∂ⱼu) = f` with smooth `a` and `f` of class `Cᵏ` has a representative of class `C^{k+1}`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 6.17 and 8.32.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5.
-/

public section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ContDiff Distributions InnerProductSpace NNReal

namespace TauCeti

namespace PDE

/-! ### Local Hölder classes of finite order -/

section LocallyHolder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The class `C^{k,1/2}_loc(Ω)`, defined by recursion on `k` through directional derivatives: `f`
is locally `1/2`-Hölder for `k = 0`, and for `k + 1` it is `C¹` with all directional derivatives in
the class of order `k`. -/
private def IsLocallyHolder (Ω : Set V) : ℕ → (V → ℝ) → Prop
  | 0, f => ∀ x ∈ Ω, ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L (1 / 2) f (ball x r)
  | k + 1, f => ContDiffOn ℝ 1 f Ω ∧ ∀ e, IsLocallyHolder Ω k fun x ↦ fderiv ℝ f x e

variable {Ω : Set V} {f g : V → ℝ} {k : ℕ}

private theorem IsLocallyHolder.congr (hΩ : IsOpen Ω) (hf : IsLocallyHolder Ω k f)
    (h : EqOn g f Ω) : IsLocallyHolder Ω k g := by
  induction k generalizing f g with
  | zero =>
    intro x hx
    obtain ⟨r, hr, L, hL⟩ := hf x hx
    obtain ⟨s, hs, hsΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    refine ⟨min r s, lt_min hr hs, L, (hL.mono (ball_subset_ball (min_le_left _ _))).congr ?_⟩
    exact fun y hy ↦ (h (hsΩ (ball_subset_ball (min_le_right _ _) hy))).symm
  | succ k ih =>
    refine ⟨hf.1.congr h, fun e ↦ ih (hf.2 e) fun x hx ↦ ?_⟩
    rw [(h.eventuallyEq_of_mem (hΩ.mem_nhds hx)).fderiv_eq]

private theorem IsLocallyHolder.of_locally
    (h : ∀ x ∈ Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ IsLocallyHolder U k f) : IsLocallyHolder Ω k f := by
  induction k generalizing f with
  | zero =>
    intro x hx
    obtain ⟨U, -, hxU, hf⟩ := h x hx
    exact hf x hxU
  | succ k ih =>
    refine ⟨contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_, fun e ↦ ih fun x hx ↦ ?_⟩
    · obtain ⟨U, hU, hxU, hf⟩ := h x hx
      exact ⟨U, hU, hxU, hf.1.mono inter_subset_right⟩
    · obtain ⟨U, hU, hxU, hf⟩ := h x hx
      exact ⟨U, hU, hxU, hf.2 e⟩

private theorem IsLocallyHolder.mono {U : Set V} (hUΩ : U ⊆ Ω) (hf : IsLocallyHolder Ω k f) :
    IsLocallyHolder U k f := by
  induction k generalizing f with
  | zero => exact fun x hx ↦ hf x (hUΩ hx)
  | succ k ih => exact ⟨hf.1.mono hUΩ, fun e ↦ ih (hf.2 e)⟩

private theorem isLocallyHolder_zero_of_contDiffOn_one [FiniteDimensional ℝ V] (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) : IsLocallyHolder Ω 0 f := by
  intro x hx
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
  obtain ⟨C, hC⟩ := hf.exists_holderOnWith_of_isOpen hΩ (α := 1 / 2) (by norm_num)
    (isCompact_closedBall x r) hrΩ
  exact ⟨r, hr, C, hC.mono ball_subset_closedBall⟩

/-- A function of class `C^{k+1}` on an open set lies in `C^{k,1/2}_loc`. -/
private theorem isLocallyHolder_of_contDiffOn [FiniteDimensional ℝ V] (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (k + 1) f Ω) : IsLocallyHolder Ω k f := by
  induction k generalizing f with
  | zero => exact isLocallyHolder_zero_of_contDiffOn_one hΩ (by simpa using hf)
  | succ k ih =>
    exact ⟨hf.of_le (by exact_mod_cast Nat.le_add_left 1 (k + 1)), fun e ↦
      ih ((hf.fderiv_of_isOpen hΩ (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const)⟩

private theorem IsLocallyHolder.of_succ [FiniteDimensional ℝ V] (hΩ : IsOpen Ω)
    (hf : IsLocallyHolder Ω (k + 1) f) : IsLocallyHolder Ω k f := by
  induction k generalizing f with
  | zero => exact isLocallyHolder_zero_of_contDiffOn_one hΩ hf.1
  | succ k ih => exact ⟨hf.1, fun e ↦ ih (hf.2 e)⟩

private theorem IsLocallyHolder.contDiffOn [FiniteDimensional ℝ V] (hΩ : IsOpen Ω)
    (hf : IsLocallyHolder Ω k f) : ContDiffOn ℝ k f Ω := by
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    obtain ⟨r, hr, L, hL⟩ := hf x hx
    exact ((hL.continuousOn (by norm_num)).continuousAt (ball_mem_nhds x hr)).continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    exact ⟨hf.1.differentiableOn one_ne_zero, by simp,
      contDiffOn_clm_apply.2 fun e ↦ ih (hf.2 e)⟩

private theorem IsLocallyHolder.add (hΩ : IsOpen Ω) (hf : IsLocallyHolder Ω k f)
    (hg : IsLocallyHolder Ω k g) : IsLocallyHolder Ω k fun x ↦ f x + g x := by
  induction k generalizing f g with
  | zero =>
    intro x hx
    obtain ⟨r, hr, L, hL⟩ := hf x hx
    obtain ⟨s, hs, M, hM⟩ := hg x hx
    exact ⟨min r s, lt_min hr hs, _, (hL.mono (ball_subset_ball (min_le_left _ _))).add
      (hM.mono (ball_subset_ball (min_le_right _ _)))⟩
  | succ k ih =>
    refine ⟨hf.1.add hg.1, fun e ↦ (ih (hf.2 e) (hg.2 e)).congr hΩ fun x hx ↦ ?_⟩
    have hx' := hΩ.mem_nhds hx
    simp [fderiv_fun_add ((hf.1.contDiffAt hx').differentiableAt one_ne_zero)
      ((hg.1.contDiffAt hx').differentiableAt one_ne_zero)]

private theorem IsLocallyHolder.sum [FiniteDimensional ℝ V] {ι : Type*} (hΩ : IsOpen Ω)
    (s : Finset ι) {F : ι → V → ℝ} (hF : ∀ i, IsLocallyHolder Ω k (F i)) :
    IsLocallyHolder Ω k fun x ↦ ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocallyHolder_of_contDiffOn hΩ (contDiffOn_const (c := (0 : ℝ)))
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hF i).add hΩ ih

/-- Multiplication by a function smooth on `Ω` preserves `C^{k,1/2}_loc(Ω)`. -/
private theorem IsLocallyHolder.contDiffOn_mul [FiniteDimensional ℝ V] (hΩ : IsOpen Ω)
    {ψ : V → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω) (hf : IsLocallyHolder Ω k f) :
    IsLocallyHolder Ω k fun x ↦ ψ x * f x := by
  induction k generalizing ψ f with
  | zero =>
    intro x hx
    obtain ⟨r, hr, L, hL⟩ := hf x hx
    obtain ⟨s, hs, M, hM⟩ :=
      isLocallyHolder_zero_of_contDiffOn_one hΩ (hψ.of_le (by simp)) x hx
    obtain ⟨C, hC⟩ := (ContinuousLinearMap.mul ℝ ℝ).exists_holderOnWith_comp₂_of_isBounded
      (isBounded_ball (x := x) (r := min r s)) (hM.mono (ball_subset_ball (min_le_right _ _)))
      (hL.mono (ball_subset_ball (min_le_left _ _)))
    exact ⟨min r s, lt_min hr hs, C, by simpa using hC⟩
  | succ k ih =>
    refine ⟨(hψ.of_le (by simp)).mul hf.1, fun e ↦ ?_⟩
    have hψ' : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ ψ x e) Ω :=
      (hψ.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
    refine ((ih hψ (hf.2 e)).add hΩ (ih hψ' (hf.of_succ hΩ))).congr hΩ fun x hx ↦ ?_
    have hx' := hΩ.mem_nhds hx
    rw [fderiv_fun_mul ((hψ.contDiffAt hx').differentiableAt (by simp))
      ((hf.1.contDiffAt hx').differentiableAt one_ne_zero)]
    simp [mul_comm]

end LocallyHolder

/-! ### The regularity theorem -/

section Regularity

variable {n k : ℕ}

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
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω) (hf : ContinuousOn f Ω)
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
    obtain ⟨K, hK⟩ := exists_holderOnWith_matrixBilinearForm_of_contDiffOn Ω.isOpen
      (fun i j ↦ (ha i j).of_le (by simp)) hS.cthickening hSδ (α := 1 / 2) (by norm_num)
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

/-- The derivatives of the entries of a smooth coefficient field are Hölder near every point, with
one constant for all entries. -/
private theorem exists_ball_holderOnWith_fderiv_of_contDiffOn {s : Set E[n + 1]} (hs : IsOpen s)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) s) :
    ∀ x ∈ s, ∃ r > 0, ∃ L : ℝ≥0, ∀ i j,
      HolderOnWith L (1 / 2) (fderiv ℝ fun y ↦ a y i j) (ball x r) := fun x hx ↦ by
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hx)
  choose L hL using fun i j ↦ ((ha i j).fderiv_of_isOpen hs (m := 1)
    (by simp)).exists_holderOnWith_of_isOpen hs (α := 1 / 2) (by norm_num)
      (isCompact_closedBall x r) hrs
  refine ⟨r, hr, ∑ i, ∑ j, L i j, fun i j ↦ ((hL i j).mono ball_subset_closedBall).mono_const ?_⟩
  exact (Finset.single_le_sum (f := fun j ↦ L i j) (fun _ _ ↦ zero_le)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, L i j)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i))

/-- **Hölder data give `C^{2,1/2}` solutions.** -/
private theorem UniformlyEllipticOn.isLocallyHolder_two
    (hell : UniformlyEllipticOn (Ω : Set E[n + 1]) a lam Lam)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω) (hf : IsLocallyHolder (Ω : Set E[n + 1]) 0 f)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x)
    (hg : ContinuousOn g Ω) (hug : W1p.value u =ᵐ[volume.restrict Ω] g) :
    IsLocallyHolder (Ω : Set E[n + 1]) 2 g := by
  have hfc : ContinuousOn f Ω := (hf.contDiffOn Ω.isOpen).continuousOn
  refine .of_locally fun x hx ↦ ?_
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  let V : Opens E[n + 1] := ⟨ball x r, isOpen_ball⟩
  have hVc : closure (V : Set E[n + 1]) ⊆ closedBall x r := closure_ball_subset_closedBall
  have hV : IsCompact (closure (V : Set E[n + 1])) :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure hVc
  have hVΩ : closure (V : Set E[n + 1]) ⊆ Ω := hVc.trans hrΩ
  have hVΩ' : V ≤ Ω := subset_closure.trans hVΩ
  obtain ⟨g', hg', hug', hgH⟩ :=
    exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_contDiffOn (α := 1 / 2)
      (by norm_num) (by norm_num) (hell.mono_set hVΩ')
      (fun i j ↦ ((ha i j).mono hVΩ').of_le (by simp))
      (exists_ball_holderOnWith_fderiv_of_contDiffOn V.isOpen fun i j ↦ (ha i j).mono hVΩ')
      ((hfc.mono hVΩ).memLp_restrict_of_subset_isCompact hV V.isOpen.measurableSet
        subset_closure 2)
      (hf.mono hVΩ')
      (forall_energyFormH1_restrictL_eq_of_continuousOn (fun i j ↦ (ha i j).continuousOn) hfc hu
        hV hVΩ hVΩ')
  -- The continuous functions `g` and `g'` agree almost everywhere, hence everywhere, on `V`.
  have hae : g =ᵐ[volume.restrict V] g' := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVΩ' hug, W1p.value_restrictL_ae hVΩ' u,
      hug'] with y h₁ h₂ h₃
    rw [← h₁, ← h₂, h₃]
  have hgg' : EqOn g g' V :=
    Measure.eqOn_open_of_ae_eq hae V.isOpen (hg.mono hVΩ') hg'.continuousOn
  refine ⟨V, V.isOpen, mem_ball_self hr, IsLocallyHolder.congr V.isOpen
    ⟨hg'.of_le (by simp), fun e ↦ ⟨(hg'.fderiv_of_isOpen V.isOpen (by norm_num)).clm_apply
      contDiffOn_const, fun e' y hy ↦ ?_⟩⟩ hgg'⟩
  -- The second directional derivatives of `g'` are evaluations of `D²g'`.
  obtain ⟨s, hs, hsV⟩ := nhds_basis_closedBall.mem_iff.1 (V.isOpen.mem_nhds hy)
  obtain ⟨C, hC⟩ := hgH _ hsV (isCompact_closedBall y s)
  refine ⟨s, hs, _, ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E[n + 1]) ℝ
    ![e', e]).lipschitzWith.comp_holderOnWith (hC.mono ball_subset_closedBall)).congr fun z hz ↦ ?_⟩
  have hz' := V.isOpen.mem_nhds (hsV (ball_subset_closedBall hz))
  have hd : DifferentiableAt ℝ (fderiv ℝ g') z :=
    ((hg'.fderiv_of_isOpen V.isOpen (m := 1) (by norm_num)).contDiffAt hz').differentiableAt
      one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const e)]
  simp [iteratedFDeriv_two_apply]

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

private theorem IsLocallyHolder.derivForcing (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω)
    (hf : IsLocallyHolder (Ω : Set E[n + 1]) (k + 1) f)
    (hg : IsLocallyHolder (Ω : Set E[n + 1]) (k + 2) g) (e : E[n + 1]) :
    IsLocallyHolder (Ω : Set E[n + 1]) k (derivForcing a f g e) := by
  have hda (i j) : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y e) Ω :=
    ((ha i j).fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
  refine (hf.2 e).add Ω.isOpen (.sum Ω.isOpen _ fun i ↦ .sum Ω.isOpen _ fun j ↦ ?_)
  exact (((hg.2 _).of_succ Ω.isOpen).contDiffOn_mul Ω.isOpen
    (((hda i j).fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const)).add Ω.isOpen
      (((hg.2 _).2 _).contDiffOn_mul Ω.isOpen (hda i j))

/-- **The differentiated equation.** If `f` is `C¹` and the weak solution `u` has a `C²`
representative `g`, then on every relatively compact open set `∂ₑg` represents a weak solution of
the equation with datum `derivForcing a f g e`. -/
private theorem exists_value_ae_eq_fderiv_and_energyFormH1_eq
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω) (hf : ContDiffOn ℝ 1 f Ω)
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
    (fun i j ↦ ((ha i j).mono hVΩ').of_le (by simp)) huφ (hdw e) (fun j ↦ hdw _) (hweak hf e) φ]
  refine integral_congr_ae ?_
  have hDi : ∀ᵐ x ∂volume.restrict V, ∀ j : Fin (n + 1),
      W1p.gradient (D (EuclideanSpace.basisFun _ ℝ j)) x =
        gradient (fun x ↦ fderiv ℝ g x (EuclideanSpace.basisFun _ ℝ j)) x :=
    Filter.eventually_all.2 fun j ↦ hD' _
  filter_upwards [hDi, W1p.gradient_ae_eq_of_contDiffOn _ hgV huV] with x h₁ h₂
  simp only [derivForcing, h₁, h₂, inner_gradient_left]

/-- **Two derivatives in the Hölder scale.** If `f` lies in `C^{k,1/2}_loc(Ω)`, then a continuous
representative of a weak solution lies in `C^{k+2,1/2}_loc(Ω)`. -/
private theorem UniformlyEllipticOn.isLocallyHolder_add_two
    (hell : UniformlyEllipticOn (Ω : Set E[n + 1]) a lam Lam)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω) (hf : IsLocallyHolder (Ω : Set E[n + 1]) k f)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x)
    (hg : ContinuousOn g Ω) (hug : W1p.value u =ᵐ[volume.restrict Ω] g) :
    IsLocallyHolder (Ω : Set E[n + 1]) (k + 2) g := by
  induction k generalizing Ω f g with
  | zero => exact hell.isLocallyHolder_two ha hf hu hg hug
  | succ k ih =>
    have hgk := ih hell ha (hf.of_succ Ω.isOpen) hu hg hug
    have hg2 : ContDiffOn ℝ 2 g Ω :=
      (hgk.contDiffOn Ω.isOpen).of_le (by exact_mod_cast Nat.le_add_left 2 k)
    refine ⟨hg2.of_le (by norm_num), fun e ↦ .of_locally fun x hx ↦ ?_⟩
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
    let V : Opens E[n + 1] := ⟨ball x r, isOpen_ball⟩
    have hVc : closure (V : Set E[n + 1]) ⊆ closedBall x r := closure_ball_subset_closedBall
    have hVΩ : (V : Set E[n + 1]) ⊆ Ω := ball_subset_closedBall.trans hrΩ
    obtain ⟨d, hd, hdeq⟩ := exists_value_ae_eq_fderiv_and_energyFormH1_eq ha hf.1 hu hg2 hug
      ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure hVc) (hVc.trans hrΩ) e
    exact ⟨V, V.isOpen, mem_ball_self hr, ih (hell.mono_set hVΩ) (fun i j ↦ (ha i j).mono hVΩ)
      ((hf.derivForcing ha hgk e).mono hVΩ) hdeq
      (((hg2.fderiv_of_isOpen Ω.isOpen (m := 1) (by norm_num)).clm_apply
        contDiffOn_const).continuousOn.mono hVΩ) hd⟩

/-- **Interior regularity with `Cᵏ` data.** Let `Ω ⊆ ℝᵐ` be open, let `a` be uniformly elliptic on
`Ω` with entries smooth on `Ω`, and let `f` be of class `Cᵏ` on `Ω`. If `u ∈ H¹(Ω)` is a weak
solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f`, in the sense that `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω f φ` for every test
function `φ` on `Ω`, then `u` agrees almost everywhere on `Ω` with a function of class `C^{k+1}` on
`Ω`. The dimension `m` is arbitrary, no boundary condition is imposed on `u`, and `f` need not be
integrable on `Ω`. -/
theorem UniformlyEllipticOn.exists_contDiffOn_succ_ae_eq {m : ℕ}
    {Ω : Opens E[m]} {a : E[m] → Matrix (Fin m) (Fin m) ℝ}
    (hell : UniformlyEllipticOn (Ω : Set E[m]) a lam Lam)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω) {f : E[m] → ℝ}
    (hf : ContDiffOn ℝ k f Ω) {u : W1p volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x) :
    ∃ g : E[m] → ℝ, ContDiffOn ℝ (k + 1) g Ω ∧
      W1p.value u =ᵐ[volume.restrict Ω] g := by
  cases m with
  | zero =>
    -- A zero-dimensional space is a point, so every function on it is constant.
    exact ⟨fun _ ↦ W1p.value u 0, contDiffOn_const,
      .of_forall fun y ↦ congrArg (W1p.value u) (Subsingleton.elim y 0)⟩
  | succ n =>
    obtain ⟨g, hg, hug⟩ := hell.exists_contDiffOn_one_ae_eq ha hf.continuousOn hu
    refine ⟨g, ?_, hug⟩
    cases k with
    | zero => simpa using hg
    | succ k =>
      exact_mod_cast (hell.isLocallyHolder_add_two ha
        (isLocallyHolder_of_contDiffOn Ω.isOpen (by exact_mod_cast hf)) hu hg.continuousOn
        hug).contDiffOn Ω.isOpen

end Regularity

end PDE

end TauCeti
