/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.BigOperators.Finset.Range
public import TauCeti.Analysis.Complex.UpperHalfPlane.Growth

/-!
# Rankin–Cohen brackets of vector-valued weak forms

This file constructs the all-order Rankin–Cohen bracket using ordinary normalized derivatives.
The values lie in Mathlib's native algebraic tensor product.  In particular, this is not the
first-order Serre derivative of a product.

The analytic input is kept on actual functions on the upper half-plane.  The definitions below
also record the precise every-cusp exponential-growth condition; later sections prove that the
bracket inherits it and identify its shifted Laurent coefficients, including the carry caused by
renormalising the two shifts.
-/

@[expose] public noncomputable section

open Asymptotics Complex Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm TensorProduct Topology

namespace TauCeti.RankinCohen

variable {V W V' W' T : Type*}

/-! ## Actual vector-valued functions and their ordinary derivatives -/

/-- The ordinary normalized derivative `D = (2 π i)⁻¹ d/dτ` of a Banach-space-valued
function.  For scalar-valued functions this is the coordinate-free counterpart of
`Derivative.normalizedDerivOfComplex`. -/
def normalizedDeriv [NormedAddCommGroup V] [NormedSpace ℂ V] (F : ℍ → V) : ℍ → V :=
  fun τ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ • (fderiv ℂ (F ∘ ofComplex) (τ : ℂ)) 1

/-- On scalar functions, the coordinate-free definition is the existing native normalised
derivative. -/
theorem normalizedDeriv_complex (F : ℍ → ℂ) :
    normalizedDeriv F = Derivative.normalizedDerivOfComplex F := by
  funext τ
  simp only [normalizedDeriv, Derivative.normalizedDerivOfComplex, smul_eq_mul]
  rw [fderiv_apply_one_eq_deriv]

/-- The ordinary normalized derivative is additive on actual differentiable vector-valued
functions. -/
theorem normalizedDeriv_add [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F G : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet) :
    normalizedDeriv (F + G) = normalizedDeriv F + normalizedDeriv G := by
  funext τ
  have hFτ : DifferentiableAt ℂ (F ∘ ofComplex) (τ : ℂ) :=
    (hF τ τ.im_pos).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hGτ : DifferentiableAt ℂ (G ∘ ofComplex) (τ : ℂ) :=
    (hG τ τ.im_pos).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  simp only [normalizedDeriv, Pi.add_apply]
  rw [show (F + G) ∘ ofComplex = (F ∘ ofComplex) + (G ∘ ofComplex) by rfl,
    fderiv_add hFτ hGτ]
  simp

/-- Upper-half-plane manifold differentiability into a normed complex vector space is the
usual complex differentiability in the `ofComplex` chart. -/
theorem mdifferentiableAt_vector_iff [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : ℍ → V} {τ : ℍ} :
    MDiffAt F τ ↔ DifferentiableAt ℂ (F ∘ ofComplex) (τ : ℂ) := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · exact (ofComplex_apply τ ▸ hF).comp _ (mdifferentiableAt_ofComplex τ.im_pos)
  · simpa only [Function.comp_def, ofComplex_apply] using hF.comp τ (mdifferentiable_coe τ)

/-- Global version of `mdifferentiableAt_vector_iff`. -/
theorem mdifferentiable_vector_iff [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : ℍ → V} :
    MDiff F ↔ DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet := by
  refine ⟨fun h z hz ↦ ?_, fun h ⟨z, hz⟩ ↦ ?_⟩
  · exact (mdifferentiableAt_vector_iff.mp (h ⟨z, hz⟩)).differentiableWithinAt
  · exact mdifferentiableAt_vector_iff.mpr <| (h z hz).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)

/-- Complex differentiability on the upper half-plane is preserved by the Banach-valued
ordinary normalized derivative. -/
theorem normalizedDeriv_differentiableOn [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) :
    DifferentiableOn ℂ (normalizedDeriv F ∘ ofComplex) upperHalfPlaneSet := by
  have hfd : DifferentiableOn ℂ (fderiv ℂ (F ∘ ofComplex)) upperHalfPlaneSet :=
    (hF.analyticOnNhd isOpen_upperHalfPlaneSet).fderiv.differentiableOn
  have happ : DifferentiableOn ℂ
      ((ContinuousLinearMap.apply ℂ V (1 : ℂ)) ∘ fderiv ℂ (F ∘ ofComplex))
      upperHalfPlaneSet :=
    (ContinuousLinearMap.apply ℂ V (1 : ℂ)).comp_differentiableOn hfd
  refine (happ.const_smul ((2 * (Real.pi : ℂ) * I)⁻¹)).congr ?_
  intro z hz
  simp [normalizedDeriv, Function.comp_def, ofComplex_apply_of_im_pos hz]

/-- The ordinary normalized derivative commutes with a continuous complex-linear map. -/
theorem normalizedDeriv_comp_continuousLinearMap
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →L[ℂ] W) {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) :
    normalizedDeriv (fun τ ↦ L (F τ)) = fun τ ↦ L (normalizedDeriv F τ) := by
  funext τ
  have hτ : DifferentiableAt ℂ (F ∘ ofComplex) (τ : ℂ) :=
    (hF τ τ.im_pos).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  rw [normalizedDeriv, normalizedDeriv]
  change (2 * (Real.pi : ℂ) * I)⁻¹ • fderiv ℂ (L ∘ (F ∘ ofComplex)) (τ : ℂ) 1 =
    L ((2 * (Real.pi : ℂ) * I)⁻¹ • fderiv ℂ (F ∘ ofComplex) (τ : ℂ) 1)
  rw [L.fderiv_comp_left hτ]
  simp

/-- The scalar defect appearing when an ordinary normalized derivative is moved through an
`SL₂(ℤ)` slash action. -/
def slashAnomaly (γ : SL(2, ℤ)) : ℍ → ℂ :=
  fun τ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * ((γ 1 0 : ℂ) / denom γ τ)

/-- The slash anomaly is holomorphic on the upper half-plane. -/
theorem slashAnomaly_mdifferentiable (γ : SL(2, ℤ)) : MDiff (slashAnomaly γ) := by
  exact mdifferentiable_const.mul
    (mdifferentiable_const.div (mdifferentiable_denom γ) (denom_ne_zero γ))

/-- The normalized derivative of the slash anomaly is its negative square. -/
theorem normalizedDerivOfComplex_slashAnomaly (γ : SL(2, ℤ)) :
    Derivative.normalizedDerivOfComplex (slashAnomaly γ) = -(slashAnomaly γ) ^ 2 := by
  ext τ
  have hcomp : (slashAnomaly γ ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      fun z ↦ ((2 * (Real.pi : ℂ) * I)⁻¹ * (γ 1 0 : ℂ)) *
        denom γ z ^ (-1 : ℤ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [slashAnomaly, ofComplex_apply_of_im_pos hz, div_eq_mul_inv, mul_assoc]
  simp only [Derivative.normalizedDerivOfComplex, Pi.neg_apply, Pi.pow_apply,
    (((hasDerivAt_denom_zpow γ (-1) τ).const_mul
      ((2 * (Real.pi : ℂ) * I)⁻¹ * (γ 1 0 : ℂ))).congr_of_eventuallyEq hcomp).deriv]
  push_cast [show ((γ : GL (Fin 2) ℝ)) 1 0 = (γ 1 0 : ℝ) by norm_cast]
  rw [slashAnomaly]
  field_simp [denom_ne_zero]

/-- The `r`-th ordinary normalized derivative. -/
def jet [NormedAddCommGroup V] [NormedSpace ℂ V] (r : ℕ) (F : ℍ → V) : ℍ → V :=
  (normalizedDeriv^[r]) F

@[simp]
theorem jet_zero [NormedAddCommGroup V] [NormedSpace ℂ V] (F : ℍ → V) : jet 0 F = F := by
  simp [jet]

@[simp]
theorem jet_succ [NormedAddCommGroup V] [NormedSpace ℂ V] (r : ℕ) (F : ℍ → V) :
    jet (r + 1) F = normalizedDeriv (jet r F) := by
  simp [jet, Function.iterate_succ_apply']

/-- Every ordinary jet of a Banach-valued holomorphic function is holomorphic. -/
theorem jet_differentiableOn [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : ℍ → V} (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) (r : ℕ) :
    DifferentiableOn ℂ (jet r F ∘ ofComplex) upperHalfPlaneSet := by
  induction r with
  | zero => simpa using hF
  | succ r ihr => simpa only [jet_succ] using normalizedDeriv_differentiableOn ihr

/-- A fixed-order additive formula needs only the jets below that order to be differentiable. -/
theorem jet_add_of_finite_jet_diff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {F G : ℍ → V} (n : ℕ)
    (hF : ∀ j < n, DifferentiableOn ℂ (jet j F ∘ ofComplex) upperHalfPlaneSet)
    (hG : ∀ j < n, DifferentiableOn ℂ (jet j G ∘ ofComplex) upperHalfPlaneSet) :
    jet n (F + G) = jet n F + jet n G := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum := ih (fun j hj ↦ hF j (by omega)) (fun j hj ↦ hG j (by omega))
    rw [jet_succ, jet_succ, jet_succ, hsum,
      normalizedDeriv_add (hF n (by omega)) (hG n (by omega))]

/-- Fixed-order map compatibility also needs only finite differentiable jet data. -/
theorem jet_map_of_finite_jet_diff {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →L[ℂ] W) {F : ℍ → V} (n : ℕ)
    (hF : ∀ j < n, DifferentiableOn ℂ (jet j F ∘ ofComplex) upperHalfPlaneSet) :
    jet n (fun τ ↦ L (F τ)) = fun τ ↦ L (jet n F τ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmap := ih (fun j hj ↦ hF j (by omega))
    rw [jet_succ, jet_succ, hmap,
      normalizedDeriv_comp_continuousLinearMap L (hF n (by omega))]

/-- Limits preserve the closed two-branch relation. -/
private theorem closed_zero_or_eq [NormedAddCommGroup V] {α : Type*} {l : Filter α} [NeBot l]
    {a b : α → V} {a₀ b₀ : V}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hab : ∀ᶠ z in l, a z = 0 ∨ a z = b z) : a₀ = 0 ∨ a₀ = b₀ := by
  have hc : IsClosed {p : V × V | p.1 = 0 ∨ p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_snd)
  exact hc.mem_of_tendsto (ha.prodMk_nhds hb) hab

/-- At a common zero the slopes are themselves a two-branch selection. -/
private theorem deriv_selection_of_zero [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : ℂ → V} {f' g' : V} {x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hx : g x = 0) (hs : ∀ᶠ z in 𝓝 x, f z = 0 ∨ f z = g z) :
    f' = 0 ∨ f' = g' := by
  have hfx : f x = 0 := (mem_of_mem_nhds hs).elim id (·.trans hx)
  apply closed_zero_or_eq hf.tendsto_slope hg.tendsto_slope
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with z hz
  rcases hz with hz | hz
  · left
    simp [slope_def_module, hfx, hz]
  · right
    simp [slope_def_module, hfx, hx, hz]

/-- A differentiable local selection has one of its two possible branch derivatives. -/
theorem deriv_selection [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : ℂ → V} {f' g' : V} {x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hs : ∀ᶠ z in 𝓝 x, f z = 0 ∨ f z = g z) : f' = 0 ∨ f' = g' := by
  by_cases hx : g x = 0
  · exact deriv_selection_of_zero hf hg hx hs
  · rcases mem_of_mem_nhds hs with hfx | hfx
    · have hne : f x ≠ g x := by simpa [hfx] using (Ne.symm hx)
      have he : ∀ᶠ z in 𝓝 x, f z ≠ g z :=
        (hf.continuousAt.ne_iff_eventually_ne hg.continuousAt).mp hne
      have hz : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hs, he] with z hz hne
        exact hz.resolve_right hne
      left
      exact (hf.congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const x (0 : V))
    · have hne : f x ≠ 0 := hfx ▸ hx
      have he : ∀ᶠ z in 𝓝 x, f z ≠ 0 := hf.continuousAt.eventually_ne hne
      have hz : f =ᶠ[𝓝 x] g := by
        filter_upwards [hs, he] with z hz hne
        exact hz.resolve_left hne
      right
      exact (hf.congr_of_eventuallyEq hz.symm).unique hg

/-- Totalized differentiation into an incomplete space selects a completion derivative or zero. -/
private theorem completion_deriv_selection [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℂ → V}
    {g : ℂ → UniformSpace.Completion V} {x : ℂ}
    (hg : DifferentiableAt ℂ g x)
    (hs : ∀ᶠ z in 𝓝 x,
      (↑(f z) : UniformSpace.Completion V) = 0 ∨ (↑(f z) : UniformSpace.Completion V) = g z) :
    (↑(deriv f x) : UniformSpace.Completion V) = 0 ∨
      (↑(deriv f x) : UniformSpace.Completion V) = deriv g x := by
  by_cases hf : DifferentiableAt ℂ f x
  · let e : V →L[ℂ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
    have he : HasDerivAt (e ∘ f) (e (deriv f x)) x :=
      e.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
    exact deriv_selection he hg.hasDerivAt hs
  · left
    simp [deriv_zero_of_not_differentiableAt hf]

/-- The normalized derivative retains the completion's zero-or-analytic-branch selection. -/
private theorem completion_normalizedDeriv_selection
    [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℍ → V}
    {G : ℍ → UniformSpace.Completion V}
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet)
    (hs : ∀ τ, (↑(F τ) : UniformSpace.Completion V) = 0 ∨
      (↑(F τ) : UniformSpace.Completion V) = G τ) (τ : ℍ) :
    (↑(normalizedDeriv F τ) : UniformSpace.Completion V) = 0 ∨
      (↑(normalizedDeriv F τ) : UniformSpace.Completion V) = normalizedDeriv G τ := by
  have hd : DifferentiableAt ℂ (G ∘ ofComplex) (τ : ℂ) :=
    (hG τ τ.im_pos).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hsel := completion_deriv_selection (f := F ∘ ofComplex) hd
    (Eventually.of_forall fun z ↦ hs (ofComplex z))
  simp only [normalizedDeriv, fderiv_apply_one_eq_deriv, UniformSpace.Completion.coe_smul]
  rcases hsel with h | h
  · left
    rw [h, smul_zero]
  · right
    rw [h]

/-- Each actual jet into an incomplete target is zero or the corresponding Banach-valued jet. -/
theorem completion_jet_selection [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) (r : ℕ) (τ : ℍ) :
    (↑(jet r F τ) : UniformSpace.Completion V) = 0 ∨
      (↑(jet r F τ) : UniformSpace.Completion V) =
        jet r (fun z ↦ (↑(F z) : UniformSpace.Completion V)) τ := by
  let e : V →L[ℂ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have hG : DifferentiableOn ℂ
      ((fun z ↦ (↑(F z) : UniformSpace.Completion V)) ∘ ofComplex) upperHalfPlaneSet :=
    e.comp_differentiableOn hF
  induction r generalizing τ with
  | zero => right; rfl
  | succ r ih =>
    simp only [jet_succ]
    exact completion_normalizedDeriv_selection (jet_differentiableOn hG r) ih τ

/-- Actual incomplete-space jets obey the Banach jet's pointwise norm estimate. -/
theorem norm_jet_le_completion [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) (r : ℕ) (τ : ℍ) :
    ‖jet r F τ‖ ≤ ‖jet r (fun z ↦ (↑(F z) : UniformSpace.Completion V)) τ‖ := by
  rcases completion_jet_selection hF r τ with h | h
  · have hn := congrArg norm h
    simp only [UniformSpace.Completion.norm_coe, norm_zero] at hn
    exact hn.le.trans (norm_nonneg _)
  · simpa using (congrArg norm h).le

private theorem norm_deriv_comp_le_exp_on_unit_sphere
    [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    {C' c A : ℝ} (hC' : 0 ≤ C') (hc : 0 < c)
    (hA : ∀ u : ℍ, A ≤ u.im → ‖F u‖ ≤ c * Real.exp (C' * u.im))
    (τ : ℍ) (hτA : A + 1 ≤ τ.im) (hτtwo : 2 ≤ τ.im) :
    ‖deriv (F ∘ ofComplex) (τ : ℂ)‖ ≤ c * Real.exp (C' * τ.im + C') := by
  have hball : Metric.closedBall (τ : ℂ) 1 ⊆ upperHalfPlaneSet := by
    intro z hz
    have hnorm : ‖z - (τ : ℂ)‖ ≤ 1 := by
      rw [← Complex.dist_eq]
      simpa [dist_comm] using hz
    have him : |z.im - τ.im| ≤ 1 :=
      (Complex.abs_im_le_norm (z - (τ : ℂ))).trans hnorm
    change 0 < z.im
    linarith [(abs_le.mp him).1]
  have hboundary : ∀ z ∈ Metric.sphere (τ : ℂ) 1,
      ‖(F ∘ ofComplex) z‖ ≤ c * Real.exp (C' * τ.im + C') := by
    intro z hz
    have hnorm : ‖z - (τ : ℂ)‖ ≤ 1 := le_of_eq (by simpa using hz)
    have him : |z.im - τ.im| ≤ 1 :=
      (Complex.abs_im_le_norm (z - (τ : ℂ))).trans hnorm
    have hz_pos : 0 < z.im := by linarith [(abs_le.mp him).1]
    have huA : A ≤ (ofComplex z).im := by
      rw [ofComplex_apply_of_im_pos hz_pos]
      change A ≤ z.im
      linarith [(abs_le.mp him).1]
    have him_le : C' * (ofComplex z).im ≤ C' * τ.im + C' := by
      rw [ofComplex_apply_of_im_pos hz_pos]
      change C' * z.im ≤ C' * τ.im + C'
      nlinarith [le_of_abs_le him]
    simpa only [Function.comp_apply] using
      ((hA (ofComplex z) huA).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him_le) hc.le))
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := (τ : ℂ)) (R := 1) (C := c * Real.exp (C' * τ.im + C'))
    zero_lt_one (hF.diffContOnCl_ball hball) hboundary

/-- Cauchy's estimate on unit discs sufficiently high in the upper half-plane shows that
exponential growth is preserved by one ordinary normalized derivative. -/
theorem normalizedDeriv_isBigO_exp [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : ℍ → V} (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) {C : ℝ}
    (hC : (fun τ ↦ ‖F τ‖) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ C' : ℝ, (fun τ ↦ ‖normalizedDeriv F τ‖) =O[atImInfty]
      fun τ ↦ Real.exp (C' * τ.im) := by
  let C' := max C 0
  have hCC' : C ≤ C' := le_max_left _ _
  have hC' := UpperHalfPlane.isBigO_exp_mul_im_of_le hCC' hC
  obtain ⟨c, hc_pos, hc⟩ := isBigO_iff'.mp hC'
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hc
  refine ⟨C', IsBigO.of_bound
    (‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * c * Real.exp C') ?_⟩
  apply (atImInfty_mem _).mpr
  refine ⟨max (A + 1) 2, fun τ hτ ↦ ?_⟩
  have hτA : A + 1 ≤ τ.im := (le_max_left _ _).trans hτ
  have hτtwo : 2 ≤ τ.im := (le_max_right _ _).trans hτ
  have hA' : ∀ u : ℍ, A ≤ u.im → ‖F u‖ ≤ c * Real.exp (C' * u.im) := by
    intro u hu
    have hbound := hA u hu
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp] at hbound
    simpa only [abs_of_nonneg (norm_nonneg _)] using hbound
  have hderiv' := norm_deriv_comp_le_exp_on_unit_sphere hF (le_max_right C 0)
    hc_pos hA' τ hτA hτtwo
  change ‖‖normalizedDeriv F τ‖‖ ≤
    (‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * c * Real.exp C') *
      ‖Real.exp (C' * τ.im)‖
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simp only [normalizedDeriv, fderiv_apply_one_eq_deriv, norm_smul]
  calc
    ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * ‖deriv (F ∘ ofComplex) (τ : ℂ)‖ ≤
        ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * (c * Real.exp (C' * τ.im + C')) :=
      mul_le_mul_of_nonneg_left hderiv' (norm_nonneg _)
    _ = (‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * c * Real.exp C') *
        ‖Real.exp (C' * τ.im)‖ := by
      rw [Real.exp_add, Real.norm_eq_abs, Real.abs_exp]
      ring

/-- Every ordinary jet of a holomorphic Banach-valued function with exponential growth again
has exponential growth.  No finite-image or periodicity hypothesis is used. -/
private theorem jet_exists_isBigO_exp_of_complete
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : ℍ → V} (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) {C : ℝ}
    (hC : (fun τ ↦ ‖F τ‖) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im))
    (r : ℕ) : ∃ C' : ℝ, (fun τ ↦ ‖jet r F τ‖) =O[atImInfty]
      fun τ ↦ Real.exp (C' * τ.im) := by
  induction r with
  | zero => exact ⟨C, by simpa only [jet_zero] using hC⟩
  | succ r ih =>
      obtain ⟨C', hC'⟩ := ih
      simpa only [jet_succ] using
        normalizedDeriv_isBigO_exp (jet_differentiableOn hF r) hC'

/-- Exponential jet growth does not require completeness of the original target. -/
theorem jet_exists_isBigO_exp [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) {C : ℝ}
    (hC : (fun τ ↦ ‖F τ‖) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im))
    (r : ℕ) : ∃ C' : ℝ, (fun τ ↦ ‖jet r F τ‖) =O[atImInfty]
      fun τ ↦ Real.exp (C' * τ.im) := by
  let e : V →L[ℂ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have hG := e.comp_differentiableOn hF
  have hCG : (fun τ ↦ ‖e (F τ)‖) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
    simpa only [e, UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe] using hC
  obtain ⟨C', hC'⟩ := jet_exists_isBigO_exp_of_complete hG hCG r
  refine ⟨C', ?_⟩
  have hj : (fun τ ↦ ‖jet r F τ‖) =O[atImInfty] fun τ ↦ ‖jet r (e ∘ F) τ‖ :=
    IsBigO.of_bound' (Eventually.of_forall fun τ ↦ by
      simpa only [norm_norm, e, Function.comp_def, UniformSpace.Completion.coe_toComplL]
        using norm_jet_le_completion hF r τ)
  exact hj.trans hC'

/-- Banach-valued Cauchy estimate for the ordinary normalized derivative. -/
private theorem norm_normalizedDeriv_le [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) {z : ℍ} {M : ℝ}
    (hM : ∀ w : ℍ, z.im / 2 ≤ w.im → ‖F w‖ ≤ M) :
    ‖normalizedDeriv F z‖ ≤ M / (Real.pi * z.im) := by
  have h2 : 0 < z.im / 2 := half_pos z.im_pos
  have him : ∀ w ∈ Metric.closedBall (z : ℂ) (z.im / 2), z.im / 2 ≤ w.im :=
    fun w hw ↦ by
      have h := (Complex.abs_im_le_norm (w - (z : ℂ))).trans
        (mem_closedBall_iff_norm.mp hw)
      rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at h
      linarith [h.1]
  have hbd (w) (hw : w ∈ Metric.sphere (z : ℂ) (z.im / 2)) :
      ‖(F ∘ ofComplex) w‖ ≤ M := by
    have hwim := him w (Metric.sphere_subset_closedBall hw)
    rw [Function.comp_apply, ofComplex_apply_of_im_pos (h2.trans_le hwim)]
    exact hM _ hwim
  have hd : ‖deriv (F ∘ ofComplex) (z : ℂ)‖ ≤ M / (z.im / 2) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h2
      (hF.diffContOnCl_ball fun w hw ↦ h2.trans_le (him w hw)) hbd
  have hnorm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [norm_inv, abs_of_pos Real.pi_pos]
  calc
    ‖normalizedDeriv F z‖ = (2 * Real.pi)⁻¹ * ‖deriv (F ∘ ofComplex) (z : ℂ)‖ := by
      rw [normalizedDeriv, fderiv_apply_one_eq_deriv, norm_smul, hnorm]
    _ ≤ (2 * Real.pi)⁻¹ * (M / (z.im / 2)) := by gcongr
    _ = M / (Real.pi * z.im) := by ring

/-- The ordinary normalized derivative of a bounded Banach-valued holomorphic function tends to
zero at `i∞`. -/
theorem isZeroAtImInfty_normalizedDeriv [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hb : IsBoundedAtImInfty F) : IsZeroAtImInfty (normalizedDeriv F) := by
  rw [isBoundedAtImInfty_iff] at hb
  obtain ⟨M, A, hMA⟩ := hb
  rw [isZeroAtImInfty_iff]
  intro ε hε
  refine ⟨max (2 * A) (M / (Real.pi * ε)), fun z hz ↦ ?_⟩
  obtain ⟨hzA, hzε⟩ := max_le_iff.mp hz
  have _hM : 0 ≤ M := (norm_nonneg _).trans (hMA z (by linarith [z.im_pos]))
  refine (norm_normalizedDeriv_le hF fun w hw ↦ hMA w (by linarith)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(div_le_iff₀ (show (0 : ℝ) < Real.pi * ε by positivity)).mp hzε]

/-- Every ordinary jet of a bounded holomorphic Banach-valued function is bounded. -/
private theorem isBoundedAtImInfty_jet_of_complete
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : ℍ → V} (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hb : IsBoundedAtImInfty F) (r : ℕ) : IsBoundedAtImInfty (jet r F) := by
  induction r with
  | zero => simpa only [jet_zero] using hb
  | succ r ih =>
      rw [jet_succ]
      exact (isZeroAtImInfty_normalizedDeriv (jet_differentiableOn hF r) ih).isBoundedAtImInfty

/-- Bounded jet growth does not require completeness of the original target. -/
theorem isBoundedAtImInfty_jet [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hb : IsBoundedAtImInfty F) (r : ℕ) : IsBoundedAtImInfty (jet r F) := by
  let e : V →L[ℂ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have hG := e.comp_differentiableOn hF
  have hBG : IsBoundedAtImInfty (e ∘ F) := by
    simpa only [isBoundedAtImInfty_iff, Function.comp_apply,
      e, UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe] using hb
  obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.mp (isBoundedAtImInfty_jet_of_complete hG hBG r)
  exact isBoundedAtImInfty_iff.mpr ⟨M, A,
    fun τ hτ ↦ (norm_jet_le_completion hF r τ).trans (hMA τ hτ)⟩

/-- Every positive ordinary jet of a bounded holomorphic Banach-valued function vanishes at
`i∞`. -/
private theorem isZeroAtImInfty_jet_succ_of_complete
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : ℍ → V} (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hb : IsBoundedAtImInfty F) (r : ℕ) : IsZeroAtImInfty (jet (r + 1) F) := by
  rw [jet_succ]
  exact isZeroAtImInfty_normalizedDeriv (jet_differentiableOn hF r)
    (isBoundedAtImInfty_jet_of_complete hF hb r)

/-- Every positive jet of bounded holomorphic input vanishes even in an incomplete target. -/
theorem isZeroAtImInfty_jet_succ [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hb : IsBoundedAtImInfty F) (r : ℕ) : IsZeroAtImInfty (jet (r + 1) F) := by
  let e : V →L[ℂ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have hG := e.comp_differentiableOn hF
  have hBG : IsBoundedAtImInfty (e ∘ F) := by
    simpa only [isBoundedAtImInfty_iff, Function.comp_apply,
      e, UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe] using hb
  have hz := isZeroAtImInfty_iff.mp (isZeroAtImInfty_jet_succ_of_complete hG hBG r)
  refine isZeroAtImInfty_iff.mpr fun ε hε ↦ ?_
  obtain ⟨A, hA⟩ := hz ε hε
  exact ⟨A, fun τ hτ ↦ (norm_jet_le_completion hF (r + 1) τ).trans (hA τ hτ)⟩

/-- Every ordinary jet commutes with a continuous complex-linear map. -/
theorem jet_comp_continuousLinearMap
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →L[ℂ] W) {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) (r : ℕ) :
    jet r (fun τ ↦ L (F τ)) = fun τ ↦ L (jet r F τ) := by
  exact jet_map_of_finite_jet_diff L r fun j _ ↦ jet_differentiableOn hF j

/-- Every ordinary scalar jet of a holomorphic function remains holomorphic. -/
theorem jet_complex_mdifferentiable {F : ℍ → ℂ} (hF : MDiff F) (r : ℕ) : MDiff (jet r F) := by
  induction r with
  | zero => simpa using hF
  | succ r ihr =>
      simpa only [jet_succ, normalizedDeriv_complex] using
        Derivative.normalizedDerivOfComplex_mdifferentiable ihr

/-- Weight-`k` slash of a vector-valued function, before applying a representation. -/
def slash [AddCommMonoid V] [Module ℂ V]
    (k : ℤ) (g : SL(2, ℤ)) (F : ℍ → V) : ℍ → V :=
  fun τ ↦ (denom (g : GL (Fin 2) ℝ) τ ^ (-k) : ℂ) •
    F (g • τ)

/-- Vector slash commutes with a complex-linear map. -/
theorem slash_comp_linearMap
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (L : V →ₗ[ℂ] W) (k : ℤ) (γ : SL(2, ℤ)) (F : ℍ → V) :
    slash k γ (fun τ ↦ L (F τ)) = fun τ ↦ L (slash k γ F τ) := by
  funext τ
  change (denom (γ : GL (Fin 2) ℝ) τ ^ (-k) : ℂ) •
      L (F (γ • τ)) =
    L ((denom (γ : GL (Fin 2) ℝ) τ ^ (-k) : ℂ) • F (γ • τ))
  exact (L.map_smul (denom (γ : GL (Fin 2) ℝ) τ ^ (-k)) (F (γ • τ))).symm

/-- Vector slash preserves complex differentiability on the upper half-plane. -/
theorem slash_differentiableOn [NormedAddCommGroup V] [NormedSpace ℂ V]
    (k : ℤ) (γ : SL(2, ℤ)) {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) :
    DifferentiableOn ℂ (slash k γ F ∘ ofComplex) upperHalfPlaneSet := by
  have hFm : MDiff F := mdifferentiable_vector_iff.mpr hF
  have hcomp : MDiff (fun τ : ℍ ↦ F (γ • τ)) :=
    hFm.comp (mdifferentiable_smul (g := (γ : GL (Fin 2) ℝ)) (by simp))
  have hfactor : MDiff (fun τ : ℍ ↦ denom (γ : GL (Fin 2) ℝ) τ ^ (-k)) :=
    mdifferentiable_denom_zpow (γ : GL (Fin 2) ℝ) (-k)
  change DifferentiableOn ℂ
    (((fun τ : ℍ ↦ (denom (γ : GL (Fin 2) ℝ) τ ^ (-k) : ℂ) •
      F (γ • τ))) ∘ ofComplex) upperHalfPlaneSet
  exact (mdifferentiable_vector_iff.mp hfactor).smul (mdifferentiable_vector_iff.mp hcomp)

/-- On scalar-valued functions the vector slash is Mathlib's native `SL₂(ℤ)` slash action. -/
theorem slash_complex (k : ℤ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    slash k γ F = F ∣[k] γ := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  simp only [slash, smul_eq_mul]
  ring

/-- Moving from the `r`-th to the `(r+1)`-st ordinary jet adds precisely one slash-anomaly
correction.  This is the analytic recurrence from which the all-order jet formula is derived. -/
theorem slash_jet_succ_complex (k r : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) (hF : MDiff F) :
    slash ((k + 2 * (r + 1) : ℕ) : ℤ) γ (jet (r + 1) F) =
      normalizedDeriv (slash ((k + 2 * r : ℕ) : ℤ) γ (jet r F)) +
        fun τ ↦ ((k + 2 * r : ℕ) : ℂ) * slashAnomaly γ τ *
          slash ((k + 2 * r : ℕ) : ℤ) γ (jet r F) τ := by
  have hweight : ((k + 2 * r : ℕ) : ℤ) + 2 = ((k + 2 * (r + 1) : ℕ) : ℤ) := by
    push_cast
    ring
  have h := Derivative.normalizedDerivOfComplex_SL_slash
    (k := ((k + 2 * r : ℕ) : ℤ)) (jet_complex_mdifferentiable hF r) (γ := γ)
  rw [← slash_complex, ← normalizedDeriv_complex] at h
  have hjet : Derivative.normalizedDerivOfComplex (jet r F) = jet (r + 1) F := by
    rw [← normalizedDeriv_complex, ← jet_succ]
  rw [hjet] at h
  rw [← hweight]
  funext τ
  have hτ := congrFun h τ
  have hslash := congrFun
    (slash_complex (((k + 2 * r : ℕ) : ℤ) + 2) γ (jet (r + 1) F)) τ
  simp only [Pi.sub_apply] at hτ
  simp only [Pi.add_apply, slashAnomaly]
  push_cast at hτ hslash ⊢
  linear_combination hslash - hτ

/-- An actual vector-valued weak form.  Its growth condition is uniform for every chosen cusp
translate, and does not assume that the image of the representation is finite. -/
structure IsVectorValuedWeakForm [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → V)
    (ρ : Representation ℂ Γ V) : Prop where
  /-- The underlying function is genuinely holomorphic. -/
  differentiable : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet
  /-- The vector-valued transformation law. -/
  slash_eq : ∀ γ : Γ, slash k γ F = fun τ ↦ ρ γ (F τ)
  /-- Exponential growth at every cusp, with no finite-image hypothesis. -/
  exists_isBigO_exp : ∀ g : SL(2, ℤ), ∃ C : ℝ,
    (fun τ ↦ ‖slash k g F τ‖) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)

/-! ## The all-order bracket -/

/-- The scalar coefficient of the `r`-th summand of the order-`n` bracket. -/
def coefficient (k l n r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * Nat.choose (k + n - 1) (n - r) * Nat.choose (l + n - 1) r

/-- Reversing the summation index gives exactly the sign in the tensor-flip skew law. -/
theorem coefficient_swap (k l n r : ℕ) (hr : r ≤ n) :
    coefficient l k n r = (-1 : ℂ) ^ n * coefficient k l n (n - r) := by
  have hn : n = (n - r) + r := by omega
  have hnr : n - (n - r) = r := by omega
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - r) = (-1 : ℂ) ^ r := by
    have hpow : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n - r) * (-1 : ℂ) ^ r := by
      calc
        (-1 : ℂ) ^ n = (-1 : ℂ) ^ ((n - r) + r) := congrArg ((-1 : ℂ) ^ ·) hn
        _ = (-1 : ℂ) ^ (n - r) * (-1 : ℂ) ^ r := pow_add _ _ _
    rw [hpow]
    calc
      ((-1 : ℂ) ^ (n - r) * (-1 : ℂ) ^ r) * (-1 : ℂ) ^ (n - r) =
          (-1 : ℂ) ^ r *
            ((-1 : ℂ) ^ (n - r) * (-1 : ℂ) ^ (n - r)) := by ring
      _ = (-1 : ℂ) ^ r := by rw [← mul_pow]; norm_num
  simp only [coefficient, hnr]
  rw [← hsign]
  ring

/-- After the two iterated slash-derivative formulas are expanded and a pair of surviving jet
orders is fixed, the remaining anomaly coefficient has this universal kernel. -/
def anomalyKernel (s q : ℕ) : ℂ :=
  (-1) ^ q * (s.choose q : ℂ)

/-- Coefficient of the surviving `i`-th jet in the transformation formula for the `r`-th
ordinary derivative of a weight-`k` function.  Terms with `i > r` vanish definitionally through
the binomial coefficient. -/
def jetAnomalyCoefficient (k r i : ℕ) : ℂ :=
  (r.choose i : ℂ) * ((k + i).ascFactorial (r - i) : ℂ)

@[simp]
theorem jetAnomalyCoefficient_self (k r : ℕ) : jetAnomalyCoefficient k r r = 1 := by
  simp [jetAnomalyCoefficient]

theorem jetAnomalyCoefficient_eq_zero_of_lt (k : ℕ) {r i : ℕ} (hri : r < i) :
    jetAnomalyCoefficient k r i = 0 := by
  simp [jetAnomalyCoefficient, Nat.choose_eq_zero_of_lt hri]

/-- Factorial normal form of the closed jet coefficient. -/
theorem jetAnomalyCoefficient_eq_factorial_div (k : ℕ) {r i : ℕ}
    (hk : 0 < k + i) (hir : i ≤ r) :
    jetAnomalyCoefficient k r i =
      ((r.factorial : ℂ) * ((k + r - 1).factorial : ℂ)) /
        ((i.factorial : ℂ) * ((r - i).factorial : ℂ) *
          ((k + i - 1).factorial : ℂ)) := by
  have hindex : k + i + (r - i) - 1 = k + r - 1 := by omega
  have hfac := Nat.factorial_mul_ascFactorial' (k + i) (r - i) hk
  rw [hindex] at hfac
  have hasc : ((k + i).ascFactorial (r - i) : ℂ) =
      ((k + r - 1).factorial : ℂ) / ((k + i - 1).factorial : ℂ) := by
    rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero (k + i - 1)), mul_comm]
    exact_mod_cast hfac
  rw [jetAnomalyCoefficient, Nat.cast_choose ℂ hir, hasc]
  field_simp [Nat.factorial_ne_zero]

/-- Pascal recurrence for an interior jet coefficient. -/
theorem jetAnomalyCoefficient_succ_succ (k : ℕ) {r i : ℕ} (hir : i < r) :
    jetAnomalyCoefficient k (r + 1) (i + 1) = jetAnomalyCoefficient k r i +
      (k + r + i + 1 : ℕ) * jetAnomalyCoefficient k r (i + 1) := by
  let d := r - i - 1
  have hri : r - i = d + 1 := by omega
  have hri' : r - (i + 1) = d := by omega
  have hfirst : (k + i).ascFactorial (d + 1) =
      (k + i) * (k + i + 1).ascFactorial d := by
    rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
  have hchoose := congrArg (fun n : ℕ ↦ (n : ℂ)) (Nat.add_one_mul_choose_eq r i)
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hchoose
  simp only [jetAnomalyCoefficient, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub,
    hri, hri', hfirst, Nat.ascFactorial_succ]
  push_cast
  have hindex : (i : ℂ) + (d : ℂ) + 1 = (r : ℂ) := by
    exact_mod_cast (show i + d + 1 = r by omega)
  linear_combination hchoose * (((k + i + 1).ascFactorial d : ℕ) : ℂ) +
    hindex * (((r.choose i : ℕ) : ℂ) + ((r.choose (i + 1) : ℕ) : ℂ)) *
      (((k + i + 1).ascFactorial d : ℕ) : ℂ)

/-- Pascal recurrence including the top boundary. -/
theorem jetAnomalyCoefficient_succ_succ_of_le (k : ℕ) {r i : ℕ}
    (hir : i ≤ r) :
    jetAnomalyCoefficient k (r + 1) (i + 1) = jetAnomalyCoefficient k r i +
      (k + r + i + 1 : ℕ) * jetAnomalyCoefficient k r (i + 1) := by
  rcases hir.eq_or_lt with h | h
  · subst i
    simp [jetAnomalyCoefficient]
  · exact jetAnomalyCoefficient_succ_succ k h

/-- Recurrence at the zeroth surviving jet. -/
theorem jetAnomalyCoefficient_succ_zero (k r : ℕ) :
    jetAnomalyCoefficient k (r + 1) 0 =
      (k + r : ℕ) * jetAnomalyCoefficient k r 0 := by
  simp [jetAnomalyCoefficient, Nat.ascFactorial_succ]

/-- One summand in the explicit all-order scalar jet expansion. -/
def jetSlashExpansionTerm (k r i : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) : ℍ → ℂ :=
  jetAnomalyCoefficient k r i • ((slashAnomaly γ) ^ (r - i) * jet i F)

/-- The explicit all-order scalar jet expansion predicted by repeated use of
`slash_jet_succ_complex`. -/
def jetSlashExpansion (k r : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i ∈ Finset.range (r + 1), jetSlashExpansionTerm k r i γ F

/-- Banach-valued version of the explicit all-order jet expansion. -/
def vectorJetSlashExpansion [NormedAddCommGroup V] [NormedSpace ℂ V]
    (k r : ℕ) (γ : SL(2, ℤ)) (F : ℍ → V) : ℍ → V :=
  fun τ ↦ ∑ i ∈ Finset.range (r + 1), jetAnomalyCoefficient k r i •
    (slashAnomaly γ τ ^ (r - i) • jet i F τ)

/-- The scalar and Banach-valued presentations of the expansion agree. -/
theorem vectorJetSlashExpansion_complex (k r : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    vectorJetSlashExpansion k r γ F = jetSlashExpansion k r γ F := by
  funext τ
  simp [vectorJetSlashExpansion, jetSlashExpansion, jetSlashExpansionTerm, smul_eq_mul]

/-- The vector expansion commutes with continuous linear maps. -/
theorem vectorJetSlashExpansion_comp_continuousLinearMap
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →L[ℂ] W) (k r : ℕ) (γ : SL(2, ℤ)) {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) :
    vectorJetSlashExpansion k r γ (fun τ ↦ L (F τ)) =
      fun τ ↦ L (vectorJetSlashExpansion k r γ F τ) := by
  funext τ
  simp only [vectorJetSlashExpansion, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [congrFun (jet_comp_continuousLinearMap L hF i) τ]

@[simp]
theorem jetSlashExpansion_zero (k : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    jetSlashExpansion k 0 γ F = F := by
  funext τ
  simp [jetSlashExpansion, jetSlashExpansionTerm]

/-- An order-`r` expansion can be embedded in any larger rectangular range: all newly added
coefficients vanish. -/
theorem jetSlashExpansion_eq_sum_range_of_le (k : ℕ) {r n : ℕ} (hrn : r ≤ n)
    (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    jetSlashExpansion k r γ F =
      ∑ i ∈ Finset.range (n + 1), jetSlashExpansionTerm k r i γ F := by
  rw [jetSlashExpansion]
  have hsplit := Finset.sum_range_add
    (f := fun i ↦ jetSlashExpansionTerm k r i γ F) (r + 1) (n - r)
  rw [show r + 1 + (n - r) = n + 1 by omega] at hsplit
  rw [hsplit]
  symm
  rw [add_eq_left]
  apply Finset.sum_eq_zero
  intro q _hq
  funext τ
  simp only [jetSlashExpansionTerm, Pi.smul_apply, smul_eq_mul]
  rw [jetAnomalyCoefficient_eq_zero_of_lt k (by omega)]
  simp

/-- Every supported expansion term is holomorphic. -/
theorem jetSlashExpansionTerm_mdifferentiable (k r i : ℕ)
    (γ : SL(2, ℤ)) {F : ℍ → ℂ} (hF : MDiff F) :
    MDiff (jetSlashExpansionTerm k r i γ F) :=
  (((slashAnomaly_mdifferentiable γ).pow (r - i)).mul
    (jet_complex_mdifferentiable hF i)).const_smul (jetAnomalyCoefficient k r i)

/-- The finite all-order jet expansion is holomorphic. -/
theorem jetSlashExpansion_mdifferentiable (k r : ℕ) (γ : SL(2, ℤ))
    {F : ℍ → ℂ} (hF : MDiff F) : MDiff (jetSlashExpansion k r γ F) :=
  MDifferentiable.sum fun i _ ↦ jetSlashExpansionTerm_mdifferentiable k r i γ hF

/-- The normalized derivative commutes with a finite sum of holomorphic scalar functions. -/
theorem normalizedDerivOfComplex_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, MDiff (F i)) :
    Derivative.normalizedDerivOfComplex (∑ i ∈ s, F i) =
      ∑ i ∈ s, Derivative.normalizedDerivOfComplex (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change Derivative.normalizedDerivOfComplex (fun _ : ℍ ↦ (0 : ℂ)) = 0
      exact Derivative.normalizedDerivOfComplex_const 0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha,
        Derivative.normalizedDerivOfComplex_add _ _ (hF a (Finset.mem_insert_self a s))
          (MDifferentiable.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Differentiating one supported expansion term either raises its surviving jet or raises the
anomaly degree. -/
theorem normalizedDerivOfComplex_jetSlashExpansionTerm (k r : ℕ) {i : ℕ} (hir : i ≤ r)
    (γ : SL(2, ℤ)) {F : ℍ → ℂ} (hF : MDiff F) :
    Derivative.normalizedDerivOfComplex (jetSlashExpansionTerm k r i γ F) = fun τ ↦
      -((r - i : ℕ) : ℂ) * jetAnomalyCoefficient k r i *
          slashAnomaly γ τ ^ (r - i + 1) * jet i F τ +
        jetAnomalyCoefficient k r i * slashAnomaly γ τ ^ (r - i) * jet (i + 1) F τ := by
  have hX := slashAnomaly_mdifferentiable γ
  have hXi := hX.pow (r - i)
  have hjet := jet_complex_mdifferentiable hF i
  rw [jetSlashExpansionTerm,
    Derivative.normalizedDerivOfComplex_smul _ _ (hXi.mul hjet),
    Derivative.normalizedDerivOfComplex_mul _ _ hXi hjet,
    Derivative.normalizedDerivOfComplex_pow _ _ hX,
    normalizedDerivOfComplex_slashAnomaly,
    ← normalizedDeriv_complex, ← jet_succ]
  funext τ
  simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply,
    Pi.natCast_apply, smul_eq_mul]
  by_cases hi : i = r
  · subst i
    simp
  · have hir' : i < r := lt_of_le_of_ne hir hi
    rw [show r - i + 1 = (r - i - 1) + 2 by omega, pow_add]
    ring

private def jetSlashExpansionLow (k r i : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) : ℍ → ℂ :=
  fun τ ↦ ((k + r + i : ℕ) : ℂ) * jetAnomalyCoefficient k r i *
    slashAnomaly γ τ ^ (r + 1 - i) * jet i F τ

private def jetSlashExpansionHigh (k r i : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) : ℍ → ℂ :=
  fun τ ↦ jetAnomalyCoefficient k r i * slashAnomaly γ τ ^ (r - i) * jet (i + 1) F τ

private theorem jetSlashExpansionTerm_succ_zero (k r : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    jetSlashExpansionTerm k (r + 1) 0 γ F = jetSlashExpansionLow k r 0 γ F := by
  funext τ
  rw [jetSlashExpansionTerm, jetAnomalyCoefficient_succ_zero k r]
  simp only [Pi.smul_apply, smul_eq_mul, Nat.sub_zero]
  rw [jetSlashExpansionLow]
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.sub_zero, Nat.add_zero, jet_zero, mul_assoc]

private theorem jetSlashExpansionTerm_succ_succ (k r i : ℕ)
    (hi : i < r + 1) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    jetSlashExpansionTerm k (r + 1) (i + 1) γ F =
      jetSlashExpansionLow k r (i + 1) γ F + jetSlashExpansionHigh k r i γ F := by
  have hir : i ≤ r := by omega
  funext τ
  rw [jetSlashExpansionTerm, jetAnomalyCoefficient_succ_succ_of_le k hir]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [jetSlashExpansionLow, jetSlashExpansionHigh]
  rw [show r + 1 - (i + 1) = r - i by omega]
  simp only [Pi.mul_apply, Pi.pow_apply]
  push_cast
  ring

private theorem jetSlashExpansionLow_top (k r : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    jetSlashExpansionLow k r (r + 1) γ F = 0 := by
  funext τ
  rw [jetSlashExpansionLow, jetAnomalyCoefficient_eq_zero_of_lt k (Nat.lt_succ_self r)]
  simp

/-- The explicit finite jet expansion satisfies the same analytic recurrence as a slashed
ordinary derivative.  The proof reindexes the raised-jet contribution rather than hiding it in
an assumed all-order transformation law. -/
theorem jetSlashExpansion_succ (k r : ℕ) (γ : SL(2, ℤ))
    {F : ℍ → ℂ} (hF : MDiff F) :
    jetSlashExpansion k (r + 1) γ F =
      Derivative.normalizedDerivOfComplex (jetSlashExpansion k r γ F) +
        fun τ ↦ ((k + 2 * r : ℕ) : ℂ) * slashAnomaly γ τ *
          jetSlashExpansion k r γ F τ := by
  have hreindex := Finset.sum_range_succ_eq_sum_range_add
    (f := fun i ↦ jetSlashExpansionTerm k (r + 1) i γ F)
    (g := fun i ↦ jetSlashExpansionLow k r i γ F)
    (h := fun i ↦ jetSlashExpansionHigh k r i γ F) (n := r + 1)
    (jetSlashExpansionTerm_succ_zero k r γ F)
    (fun i hi ↦ jetSlashExpansionTerm_succ_succ k r i hi γ F)
  rw [jetSlashExpansionLow_top, add_zero] at hreindex
  rw [jetSlashExpansion, hreindex]
  rw [show jetSlashExpansion k r γ F =
    ∑ i ∈ Finset.range (r + 1), jetSlashExpansionTerm k r i γ F by rfl]
  rw [normalizedDerivOfComplex_finset_sum (Finset.range (r + 1))
    (fun i ↦ jetSlashExpansionTerm k r i γ F)
    (fun i _hi ↦ jetSlashExpansionTerm_mdifferentiable k r i γ hF)]
  funext τ
  simp only [Finset.sum_apply, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hterm := congrFun
    (normalizedDerivOfComplex_jetSlashExpansionTerm k r hir γ hF) τ
  rw [hterm]
  rw [jetSlashExpansionTerm]
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  rw [jetSlashExpansionLow, jetSlashExpansionHigh]
  rw [show r + 1 - i = (r - i) + 1 by omega, pow_succ']
  rw [Nat.cast_sub hir]
  push_cast
  ring

/-- All ordinary scalar jets transform by the explicit finite anomaly expansion, whose base
function is the original slash. -/
theorem slash_jet_eq_jetSlashExpansion_slash (k r : ℕ) (γ : SL(2, ℤ))
    {F : ℍ → ℂ} (hF : MDiff F) :
    slash ((k + 2 * r : ℕ) : ℤ) γ (jet r F) =
      jetSlashExpansion k r γ (slash (k : ℤ) γ F) := by
  have hslash : MDiff (slash (k : ℤ) γ F) := by
    rw [slash_complex]
    exact hF.slash k γ
  induction r with
  | zero => simp
  | succ r ihr =>
      rw [slash_jet_succ_complex k r γ F hF, ihr]
      rw [normalizedDeriv_complex]
      exact (jetSlashExpansion_succ k r γ hslash).symm

/-- Finite-dimensional vector-valued ordinary jets obey the same explicit all-order slash
expansion.  The proof separates vectors by continuous basis coordinates and uses the scalar
identity above. -/
theorem slash_jet_eq_vectorJetSlashExpansion_slash
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (k r : ℕ) (γ : SL(2, ℤ)) {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) :
    slash ((k + 2 * r : ℕ) : ℤ) γ (jet r F) =
      vectorJetSlashExpansion k r γ (slash (k : ℤ) γ F) := by
  let b := Module.finBasis ℂ V
  funext τ
  apply b.ext_elem
  intro i
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  have hLF : MDiff (fun z ↦ L (F z)) := by
    apply mdifferentiable_iff.mpr
    exact L.comp_differentiableOn hF
  change L (slash ((k + 2 * r : ℕ) : ℤ) γ (jet r F) τ) =
    L (vectorJetSlashExpansion k r γ (slash (k : ℤ) γ F) τ)
  calc
    L (slash ((k + 2 * r : ℕ) : ℤ) γ (jet r F) τ) =
        slash ((k + 2 * r : ℕ) : ℤ) γ (fun z ↦ L (jet r F z)) τ := by
      exact (congrFun (slash_comp_linearMap L.toLinearMap _ γ (jet r F)) τ).symm
    _ = slash ((k + 2 * r : ℕ) : ℤ) γ (jet r (fun z ↦ L (F z))) τ := by
      rw [jet_comp_continuousLinearMap L hF r]
    _ = jetSlashExpansion k r γ (slash (k : ℤ) γ (fun z ↦ L (F z))) τ := by
      exact congrFun (slash_jet_eq_jetSlashExpansion_slash k r γ hLF) τ
    _ = vectorJetSlashExpansion k r γ
        (slash (k : ℤ) γ (fun z ↦ L (F z))) τ := by
      rw [vectorJetSlashExpansion_complex]
    _ = vectorJetSlashExpansion k r γ
        (fun z ↦ L (slash (k : ℤ) γ F z)) τ := by
      have hL : slash (k : ℤ) γ (fun z ↦ L (F z)) = fun z ↦ L (slash (k : ℤ) γ F z) :=
        slash_comp_linearMap L.toLinearMap k γ F
      rw [hL]
    _ = L (vectorJetSlashExpansion k r γ (slash (k : ℤ) γ F) τ) := by
      rw [vectorJetSlashExpansion_comp_continuousLinearMap L k r γ
        (slash_differentiableOn k γ hF)]

end TauCeti.RankinCohen
