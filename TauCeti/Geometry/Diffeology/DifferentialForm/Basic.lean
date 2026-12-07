/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Diffeology.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Differential forms on diffeological spaces

A *differential `k`-form* on a diffeological space `X`, with values in a real normed space `F`
(`TauCeti.Diffeology.DifferentialForm X F k`), assigns to every plot `p : ℝⁿ → X` a smooth
`k`-form `ω_p` on `ℝⁿ`, compatibly with smooth reparametrization: `ω_(p ∘ f) = f^* ω_p` for every
smooth map `f : ℝᵐ → ℝⁿ`. The forms on plots are indexed by the plots only, so a form is
determined by its values on plots (`TauCeti.Diffeology.DifferentialForm.ext`). The form on a plot at
a point only depends on the germ of the plot there: if a plot agrees near `u` with another plot
reparametrized by a map smooth near `u`, the two forms correspond at `u` under that map
(`TauCeti.Diffeology.DifferentialForm.toFun_apply_eq_of_eqOn`).

Forms of each degree form a real vector space. The exterior derivative acts plotwise,
`(d ω)_p = d (ω_p)`, which is compatible with reparametrization because the flat exterior
derivative commutes with pullback (`extDeriv_pullback`); it satisfies `d ∘ d = 0`
(`TauCeti.Diffeology.DifferentialForm.extDeriv_extDeriv`). A smooth map `g : X → Y` pulls forms
back by `(g^* ω)_p = ω_(g ∘ p)`; pullback is functorial and commutes with the exterior derivative.
A continuous bilinear pairing `μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃` gives a plotwise paired wedge product
(`TauCeti.Diffeology.DifferentialForm.wedgeWith`), which is bilinear, commutes with pullback and
satisfies the Leibniz rule `d (σ ∧ τ) = dσ ∧ τ + (-1) ^ k σ ∧ dτ`
(`TauCeti.Diffeology.DifferentialForm.toFun_extDeriv_wedgeWith_apply`). Real-valued forms have the
wedge product `TauCeti.Diffeology.DifferentialForm.wedge`, the case of multiplication.

On a finite-dimensional real normed space `E` with its standard diffeology, plotwise forms are
exactly the smooth forms on `E`: a smooth form `ω` gives the plotwise form `p ↦ p^* ω`
(`TauCeti.Diffeology.DifferentialForm.ofForm`), every plotwise form arises in this way from a
unique smooth form (`TauCeti.Diffeology.DifferentialForm.toForm`), and the two exterior
derivatives agree (`TauCeti.Diffeology.DifferentialForm.extDeriv_ofForm`).

Plotwise forms are the forms on mapping spaces such as `C^∞(X, M)` with their functional
diffeology, where no manifold structure is available; fibre integration of forms on such spaces is
the basis of transgression.

## Main declarations

* `TauCeti.Diffeology.DifferentialForm`: differential forms on a diffeological space.
* `TauCeti.Diffeology.DifferentialForm.toFun_apply_eq_of_eqOn`: locality of forms on plots.
* `TauCeti.Diffeology.DifferentialForm.extDeriv`, `extDeriv_extDeriv`: the exterior derivative
  and `d ∘ d = 0`.
* `TauCeti.Diffeology.DifferentialForm.pullback`: pullback along a smooth map, with
  `pullback_id`, `pullback_comp` and `pullback_extDeriv`.
* `TauCeti.Diffeology.DifferentialForm.wedgeWith`, `toFun_extDeriv_wedgeWith_apply`: the wedge
  product along a continuous bilinear pairing and the Leibniz rule.
* `TauCeti.Diffeology.DifferentialForm.wedge`, `toFun_extDeriv_wedge_apply`: the wedge product
  of real-valued forms and the Leibniz rule.
* `TauCeti.Diffeology.DifferentialForm.ofForm`, `TauCeti.Diffeology.DifferentialForm.toForm`:
  the identification of plotwise forms on a finite-dimensional normed space with smooth forms.

## References

* P. Iglesias-Zemmour, *Diffeology*, Mathematical Surveys and Monographs **185**, American
  Mathematical Society (2013), Chapter 6 (differential forms, their pullbacks, exterior
  derivative and wedge product).
-/

public noncomputable section

open Function Set
open scoped ContDiff

namespace TauCeti.Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

variable (X : Type*) [DiffeologicalSpace X] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (k : ℕ)

/-- A **differential `k`-form** on a diffeological space `X` with values in a real normed space
`F`: for every plot `p : ℝⁿ → X`, a smooth `k`-form `toFun p hp` on `ℝⁿ`, such that for every
smooth map `f : ℝᵐ → ℝⁿ` the form on the plot `p ∘ f` is the pullback `f^* (toFun p hp)`. -/
structure DifferentialForm where
  /-- The form on the domain `ℝⁿ` of a plot `p : ℝⁿ → X`. -/
  toFun : ∀ {n : ℕ} (p : 𝔼ⁿ → X), _root_.Diffeology.IsPlot p → 𝔼ⁿ → 𝔼ⁿ [⋀^Fin k]→L[ℝ] F
  /-- The form on the domain of each plot is smooth. -/
  contDiff_toFun' : ∀ {n : ℕ} (p : 𝔼ⁿ → X) (hp : _root_.Diffeology.IsPlot p),
    ContDiff ℝ ∞ (toFun p hp)
  /-- The form on a reparametrized plot `p ∘ f` is the pullback along `f` of the form on `p`. -/
  toFun_comp' : ∀ {n m : ℕ} (p : 𝔼ⁿ → X) (hp : _root_.Diffeology.IsPlot p) (f : 𝔼ᵐ → 𝔼ⁿ)
    (hf : ContDiff ℝ ∞ f) (x : 𝔼ᵐ),
    toFun (p ∘ f) (_root_.Diffeology.isPlot_reparam hp hf) x =
      (toFun p hp (f x)).compContinuousLinearMap (fderiv ℝ f x)

namespace DifferentialForm

variable {X F k}

/-- The form on the domain of each plot is smooth. -/
theorem contDiff_toFun (σ : DifferentialForm X F k) {n : ℕ} (p : 𝔼ⁿ → X)
    (hp : _root_.Diffeology.IsPlot p) : ContDiff ℝ ∞ (σ.toFun p hp) :=
  σ.contDiff_toFun' p hp

/-- The form on the domain of each plot is differentiable. -/
theorem differentiable_toFun (σ : DifferentialForm X F k) {n : ℕ} (p : 𝔼ⁿ → X)
    (hp : _root_.Diffeology.IsPlot p) : Differentiable ℝ (σ.toFun p hp) :=
  (σ.contDiff_toFun p hp).differentiable (by simp)

/-- The form on a reparametrized plot `p ∘ f` is the pullback along `f` of the form on `p`. -/
theorem toFun_comp (σ : DifferentialForm X F k) {n m : ℕ} (p : 𝔼ⁿ → X)
    (hp : _root_.Diffeology.IsPlot p) (f : 𝔼ᵐ → 𝔼ⁿ) (hf : ContDiff ℝ ∞ f) (x : 𝔼ᵐ) :
    σ.toFun (p ∘ f) (_root_.Diffeology.isPlot_reparam hp hf) x =
      (σ.toFun p hp (f x)).compContinuousLinearMap (fderiv ℝ f x) :=
  σ.toFun_comp' p hp f hf x

/-- The forms on equal plots are equal. -/
theorem toFun_congr (σ : DifferentialForm X F k) {n : ℕ} {p q : 𝔼ⁿ → X}
    (hp : _root_.Diffeology.IsPlot p) (hq : _root_.Diffeology.IsPlot q) (h : p = q) :
    σ.toFun p hp = σ.toFun q hq := by
  subst h
  rfl

/-- Two forms are equal when they agree on every plot. -/
@[ext]
theorem ext {σ τ : DifferentialForm X F k}
    (h : ∀ {n : ℕ} (p : 𝔼ⁿ → X) (hp : _root_.Diffeology.IsPlot p), σ.toFun p hp = τ.toFun p hp) :
    σ = τ := by
  cases σ
  cases τ
  congr
  funext n p hp
  exact h p hp

/-- **Locality of forms on plots.** If, on an open set `W` containing `u`, a plot `p` is a plot `q`
reparametrized by a map `g` which is smooth on `W`, then at `u` the form on `p` is the pullback
along `g` of the form on `q`. In particular, the form on a plot at a point only depends on the germ
of the plot there. -/
theorem toFun_apply_eq_of_eqOn (σ : DifferentialForm X F k) {n m : ℕ} {p : 𝔼ⁿ → X}
    (hp : _root_.Diffeology.IsPlot p) {q : 𝔼ᵐ → X} (hq : _root_.Diffeology.IsPlot q)
    {g : 𝔼ⁿ → 𝔼ᵐ} {W : Set 𝔼ⁿ} (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    (hpq : EqOn p (q ∘ g) W) {u : 𝔼ⁿ} (hu : u ∈ W) :
    σ.toFun p hp u = (σ.toFun q hq (g u)).compContinuousLinearMap (fderiv ℝ g u) := by
  -- Reparametrize by a diffeomorphism `h` of `ℝⁿ` onto a ball about `u` inside `W`, on which
  -- `p ∘ h = q ∘ (g ∘ h)` holds globally, and compare the two forms at `h 0 = u`.
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW u hu
  set h : OpenPartialHomeomorph 𝔼ⁿ 𝔼ⁿ := OpenPartialHomeomorph.univBall u r
  have hball (z : 𝔼ⁿ) : h z ∈ Metric.ball u r := by
    rw [← OpenPartialHomeomorph.univBall_target u hr]
    exact h.map_source (by simp [h, OpenPartialHomeomorph.univBall_source])
  have hh : ContDiff ℝ ∞ h := OpenPartialHomeomorph.contDiff_univBall
  have hgh : ContDiff ℝ ∞ (g ∘ h) := hg.comp_contDiff hh fun z ↦ hrW (hball z)
  have h0 : h 0 = u := OpenPartialHomeomorph.univBall_apply_zero u r
  have hgu : DifferentiableAt ℝ g u :=
    (hg.contDiffAt (hW.mem_nhds hu)).differentiableAt (by simp)
  -- The derivative of `h` at `0` is onto, since `h` has a differentiable right inverse near `u`.
  have hsurj : Function.Surjective (fderiv ℝ h 0) := by
    have hu_t : u ∈ h.target := by
      rw [OpenPartialHomeomorph.univBall_target u hr]
      exact Metric.mem_ball_self hr
    have hsymm : DifferentiableAt ℝ h.symm u :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt one_ne_zero
    have hs0 : h.symm u = 0 := OpenPartialHomeomorph.univBall_symm_apply_center u r
    have hev : h ∘ h.symm =ᶠ[nhds u] id := h.eventually_right_inverse hu_t
    have hid : fderiv ℝ (h ∘ h.symm) u = ContinuousLinearMap.id ℝ 𝔼ⁿ := by
      rw [hev.fderiv_eq, fderiv_id]
    rw [fderiv_comp u (hs0 ▸ (hh.differentiable (by simp)) (h.symm u)) hsymm, hs0] at hid
    exact fun v ↦ ⟨fderiv ℝ h.symm u v, by simpa using congrArg (fun L ↦ L v) hid⟩
  have key := σ.toFun_comp p hp h hh 0
  rw [σ.toFun_congr (_root_.Diffeology.isPlot_reparam hp hh)
      (_root_.Diffeology.isPlot_reparam hq hgh) (funext fun z ↦ hpq (hrW (hball z))),
    σ.toFun_comp q hq (g ∘ h) hgh 0, comp_apply, h0,
    fderiv_comp 0 (h0 ▸ hgu) ((hh.differentiable (by simp)) 0), h0] at key
  ext v
  choose w hw using fun i ↦ hsurj (v i)
  obtain rfl : ⇑(fderiv ℝ h 0) ∘ w = v := funext hw
  simpa [Function.comp_def] using congrArg (fun a ↦ a w) key.symm

/-! ### The vector space of forms -/

instance : Zero (DifferentialForm X F k) :=
  ⟨⟨fun _ _ _ ↦ 0, fun _ _ ↦ contDiff_const, fun _ _ _ _ _ ↦ by ext; simp⟩⟩

instance : Add (DifferentialForm X F k) :=
  ⟨fun σ τ ↦ ⟨fun p hp ↦ σ.toFun p hp + τ.toFun p hp,
    fun p hp ↦ (σ.contDiff_toFun p hp).add (τ.contDiff_toFun p hp),
    fun p hp f hf x ↦ by ext; simp [σ.toFun_comp p hp f hf, τ.toFun_comp p hp f hf]⟩⟩

instance : Neg (DifferentialForm X F k) :=
  ⟨fun σ ↦ ⟨fun p hp ↦ -σ.toFun p hp, fun p hp ↦ (σ.contDiff_toFun p hp).neg,
    fun p hp f hf x ↦ by ext; simp [σ.toFun_comp p hp f hf]⟩⟩

instance : Sub (DifferentialForm X F k) :=
  ⟨fun σ τ ↦ ⟨fun p hp ↦ σ.toFun p hp - τ.toFun p hp,
    fun p hp ↦ (σ.contDiff_toFun p hp).sub (τ.contDiff_toFun p hp),
    fun p hp f hf x ↦ by ext; simp [σ.toFun_comp p hp f hf, τ.toFun_comp p hp f hf]⟩⟩

section SMul

variable {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F] [ContinuousConstSMul R F]

instance : SMul R (DifferentialForm X F k) :=
  ⟨fun c σ ↦ ⟨fun p hp ↦ c • σ.toFun p hp, fun p hp ↦ (σ.contDiff_toFun p hp).const_smul c,
    fun p hp f hf x ↦ by ext; simp [σ.toFun_comp p hp f hf]⟩⟩

@[simp]
theorem toFun_smul (c : R) (σ : DifferentialForm X F k) {n : ℕ} (p : 𝔼ⁿ → X)
    (hp : _root_.Diffeology.IsPlot p) : (c • σ).toFun p hp = c • σ.toFun p hp :=
  (rfl)

end SMul

@[simp]
theorem toFun_zero {n : ℕ} (p : 𝔼ⁿ → X) (hp : _root_.Diffeology.IsPlot p) :
    (0 : DifferentialForm X F k).toFun p hp = 0 :=
  (rfl)

@[simp]
theorem toFun_add (σ τ : DifferentialForm X F k) {n : ℕ} (p : 𝔼ⁿ → X)
    (hp : _root_.Diffeology.IsPlot p) : (σ + τ).toFun p hp = σ.toFun p hp + τ.toFun p hp :=
  (rfl)

@[simp]
theorem toFun_neg (σ : DifferentialForm X F k) {n : ℕ} (p : 𝔼ⁿ → X)
    (hp : _root_.Diffeology.IsPlot p) : (-σ).toFun p hp = -σ.toFun p hp :=
  (rfl)

@[simp]
theorem toFun_sub (σ τ : DifferentialForm X F k) {n : ℕ} (p : 𝔼ⁿ → X)
    (hp : _root_.Diffeology.IsPlot p) : (σ - τ).toFun p hp = σ.toFun p hp - τ.toFun p hp :=
  (rfl)

instance : AddCommGroup (DifferentialForm X F k) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  nsmul n σ := n • σ
  nsmul_zero _ := ext fun _ _ ↦ zero_smul ℕ _
  nsmul_succ _ _ := ext fun _ _ ↦ succ_nsmul _ _
  zsmul n σ := n • σ
  zsmul_zero' _ := ext fun _ _ ↦ zero_smul ℤ _
  zsmul_succ' _ _ := ext fun _ _ ↦ by simp [add_smul]
  zsmul_neg' _ _ := ext fun _ _ ↦ by simp [negSucc_zsmul, add_smul]
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _

instance {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F] [ContinuousConstSMul R F] :
    Module R (DifferentialForm X F k) where
  one_smul _ := ext fun _ _ ↦ one_smul R _
  mul_smul _ _ _ := ext fun _ _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ _ ↦ zero_smul R _

/-! ### The exterior derivative -/

/-- The **exterior derivative** of a differential form on a diffeological space: on each plot, the
exterior derivative of the form on the domain of the plot. -/
def extDeriv (σ : DifferentialForm X F k) : DifferentialForm X F (k + 1) where
  toFun p hp := _root_.extDeriv (σ.toFun p hp)
  contDiff_toFun' p hp := contDiff_extDeriv (σ.contDiff_toFun p hp) (by simp)
  toFun_comp' p hp f hf x := by
    rw [funext (σ.toFun_comp p hp f hf)]
    exact extDeriv_pullback (σ.differentiable_toFun p hp _) hf.contDiffAt (by simp)

@[simp]
theorem toFun_extDeriv (σ : DifferentialForm X F k) {n : ℕ} (p : 𝔼ⁿ → X)
    (hp : _root_.Diffeology.IsPlot p) :
    σ.extDeriv.toFun p hp = _root_.extDeriv (σ.toFun p hp) :=
  (rfl)

@[simp]
theorem extDeriv_add (σ τ : DifferentialForm X F k) :
    (σ + τ).extDeriv = σ.extDeriv + τ.extDeriv :=
  ext fun p hp ↦ funext fun x ↦ _root_.extDeriv_add (σ.differentiable_toFun p hp x)
    (τ.differentiable_toFun p hp x)

@[simp]
theorem extDeriv_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (σ : DifferentialForm X F k) :
    (c • σ).extDeriv = c • σ.extDeriv :=
  ext fun p hp ↦ funext fun x ↦ by
    simp only [toFun_extDeriv, toFun_smul, _root_.extDeriv,
      fderiv_const_smul (σ.differentiable_toFun p hp x) c,
      ContinuousAlternatingMap.alternatizeUncurryFin_smul, Pi.smul_apply]

/-- The exterior derivative as a linear map over any scalar ring `R` acting on the values. -/
def extDerivₗ (R : Type*) [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] : DifferentialForm X F k →ₗ[R] DifferentialForm X F (k + 1) where
  toFun σ := σ.extDeriv
  map_add' := extDeriv_add
  map_smul' := extDeriv_smul

@[simp]
theorem extDerivₗ_apply (R : Type*) [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (σ : DifferentialForm X F k) : extDerivₗ R σ = σ.extDeriv :=
  (rfl)

@[simp]
theorem extDeriv_zero : (0 : DifferentialForm X F k).extDeriv = 0 :=
  map_zero (extDerivₗ ℝ)

@[simp]
theorem extDeriv_neg (σ : DifferentialForm X F k) : (-σ).extDeriv = -σ.extDeriv :=
  map_neg (extDerivₗ ℝ) σ

@[simp]
theorem extDeriv_sub (σ τ : DifferentialForm X F k) :
    (σ - τ).extDeriv = σ.extDeriv - τ.extDeriv :=
  map_sub (extDerivₗ ℝ) σ τ

/-- `d ∘ d = 0` for differential forms on a diffeological space. -/
@[simp]
theorem extDeriv_extDeriv (σ : DifferentialForm X F k) : σ.extDeriv.extDeriv = 0 :=
  ext fun p hp ↦ _root_.extDeriv_extDeriv (σ.contDiff_toFun p hp) (by simp)

/-! ### Pullback -/

variable {Y Z : Type*} [DiffeologicalSpace Y] [DiffeologicalSpace Z]

/-- The **pullback** of a differential form on `Y` along a smooth map `g : X → Y`: on a plot `p`
of `X`, the form of the plot `g ∘ p` of `Y`. -/
def pullback (g : X → Y) (hg : _root_.Diffeology.DSmooth g) (σ : DifferentialForm Y F k) :
    DifferentialForm X F k where
  toFun p hp := σ.toFun (g ∘ p) (hg _ p hp)
  contDiff_toFun' p hp := σ.contDiff_toFun (g ∘ p) (hg _ p hp)
  toFun_comp' p hp f hf x := σ.toFun_comp (g ∘ p) (hg _ p hp) f hf x

@[simp]
theorem toFun_pullback (g : X → Y) (hg : _root_.Diffeology.DSmooth g)
    (σ : DifferentialForm Y F k) {n : ℕ} (p : 𝔼ⁿ → X) (hp : _root_.Diffeology.IsPlot p) :
    (σ.pullback g hg).toFun p hp = σ.toFun (g ∘ p) (hg _ p hp) :=
  (rfl)

/-- Pullback along the identity is the identity. -/
@[simp]
theorem pullback_id (σ : DifferentialForm X F k) :
    σ.pullback id _root_.Diffeology.dSmooth_id = σ :=
  (rfl)

/-- Pullback reverses composition of smooth maps. -/
theorem pullback_comp (g : X → Y) (hg : _root_.Diffeology.DSmooth g) (h : Y → Z)
    (hh : _root_.Diffeology.DSmooth h) (σ : DifferentialForm Z F k) :
    σ.pullback (h ∘ g) (hh.comp hg) = (σ.pullback h hh).pullback g hg :=
  (rfl)

@[simp]
theorem pullback_zero (g : X → Y) (hg : _root_.Diffeology.DSmooth g) :
    (0 : DifferentialForm Y F k).pullback g hg = 0 :=
  (rfl)

@[simp]
theorem pullback_add (g : X → Y) (hg : _root_.Diffeology.DSmooth g)
    (σ τ : DifferentialForm Y F k) :
    (σ + τ).pullback g hg = σ.pullback g hg + τ.pullback g hg :=
  (rfl)

@[simp]
theorem pullback_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (g : X → Y) (hg : _root_.Diffeology.DSmooth g) (c : R)
    (σ : DifferentialForm Y F k) : (c • σ).pullback g hg = c • σ.pullback g hg :=
  (rfl)

@[simp]
theorem pullback_neg (g : X → Y) (hg : _root_.Diffeology.DSmooth g)
    (σ : DifferentialForm Y F k) : (-σ).pullback g hg = -σ.pullback g hg :=
  (rfl)

@[simp]
theorem pullback_sub (g : X → Y) (hg : _root_.Diffeology.DSmooth g)
    (σ τ : DifferentialForm Y F k) :
    (σ - τ).pullback g hg = σ.pullback g hg - τ.pullback g hg :=
  (rfl)

/-- Pullback commutes with the exterior derivative. -/
@[simp]
theorem pullback_extDeriv (g : X → Y) (hg : _root_.Diffeology.DSmooth g)
    (σ : DifferentialForm Y F k) : σ.extDeriv.pullback g hg = (σ.pullback g hg).extDeriv :=
  (rfl)

/-- Pullback along a smooth map, as a linear map over any scalar ring `R` acting on the values. -/
def pullbackₗ (R : Type*) [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (g : X → Y) (hg : _root_.Diffeology.DSmooth g) :
    DifferentialForm Y F k →ₗ[R] DifferentialForm X F k where
  toFun σ := σ.pullback g hg
  map_add' := pullback_add g hg
  map_smul' := pullback_smul g hg

@[simp]
theorem pullbackₗ_apply (R : Type*) [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (g : X → Y) (hg : _root_.Diffeology.DSmooth g)
    (σ : DifferentialForm Y F k) : pullbackₗ R g hg σ = σ.pullback g hg :=
  (rfl)

/-! ### The wedge product -/

section WedgeWith

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {l : ℕ}

/-- The **paired wedge product** of differential forms on a diffeological space along a continuous
bilinear pairing `μ`: on each plot, the paired wedge `ContinuousAlternatingMap.pairedWedge` of the
forms on the domain of the plot. -/
def wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm X F₁ k)
    (τ : DifferentialForm X F₂ l) : DifferentialForm X F₃ (k + l) where
  toFun p hp x := ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (σ.toFun p hp x)
    (τ.toFun p hp x)
  contDiff_toFun' p hp := contDiff_const.pairedWedge (σ.contDiff_toFun p hp)
    (τ.contDiff_toFun p hp)
  toFun_comp' p hp f hf x := by
    rw [σ.toFun_comp p hp f hf, τ.toFun_comp p hp f hf,
      ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap]

@[simp]
theorem toFun_wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm X F₁ k)
    (τ : DifferentialForm X F₂ l) {n : ℕ} (p : 𝔼ⁿ → X) (hp : _root_.Diffeology.IsPlot p) :
    (σ.wedgeWith μ τ).toFun p hp = fun x ↦
      ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (σ.toFun p hp x) (τ.toFun p hp x) :=
  (rfl)

@[simp]
theorem wedgeWith_add_left (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ σ' : DifferentialForm X F₁ k)
    (τ : DifferentialForm X F₂ l) :
    (σ + σ').wedgeWith μ τ = σ.wedgeWith μ τ + σ'.wedgeWith μ τ :=
  ext fun _ _ ↦ funext fun _ ↦ ContinuousAlternatingMap.pairedWedge_add_left _ _ _ _ _

@[simp]
theorem wedgeWith_add_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm X F₁ k)
    (τ τ' : DifferentialForm X F₂ l) :
    σ.wedgeWith μ (τ + τ') = σ.wedgeWith μ τ + σ.wedgeWith μ τ' :=
  ext fun _ _ ↦ funext fun _ ↦ ContinuousAlternatingMap.pairedWedge_add_right _ _ _ _ _

@[simp]
theorem wedgeWith_smul_left (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (c : ℝ) (σ : DifferentialForm X F₁ k)
    (τ : DifferentialForm X F₂ l) : (c • σ).wedgeWith μ τ = c • σ.wedgeWith μ τ :=
  ext fun _ _ ↦ funext fun _ ↦ ContinuousAlternatingMap.pairedWedge_smul_left _ _ _ _ _

@[simp]
theorem wedgeWith_smul_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (c : ℝ) (σ : DifferentialForm X F₁ k)
    (τ : DifferentialForm X F₂ l) : σ.wedgeWith μ (c • τ) = c • σ.wedgeWith μ τ :=
  ext fun _ _ ↦ funext fun _ ↦ ContinuousAlternatingMap.pairedWedge_smul_right _ _ _ _ _

@[simp]
theorem wedgeWith_zero_left (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (τ : DifferentialForm X F₂ l) :
    (0 : DifferentialForm X F₁ k).wedgeWith μ τ = 0 :=
  ext fun _ _ ↦ funext fun _ ↦ ContinuousAlternatingMap.pairedWedge_zero_left _ _ _

@[simp]
theorem wedgeWith_zero_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm X F₁ k) :
    σ.wedgeWith μ (0 : DifferentialForm X F₂ l) = 0 :=
  ext fun _ _ ↦ funext fun _ ↦ ContinuousAlternatingMap.pairedWedge_zero_right _ _ _

@[simp]
theorem wedgeWith_neg_left (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm X F₁ k)
    (τ : DifferentialForm X F₂ l) : (-σ).wedgeWith μ τ = -σ.wedgeWith μ τ := by
  rw [eq_neg_iff_add_eq_zero, ← wedgeWith_add_left, neg_add_cancel, wedgeWith_zero_left]

@[simp]
theorem wedgeWith_neg_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm X F₁ k)
    (τ : DifferentialForm X F₂ l) : σ.wedgeWith μ (-τ) = -σ.wedgeWith μ τ := by
  rw [eq_neg_iff_add_eq_zero, ← wedgeWith_add_right, neg_add_cancel, wedgeWith_zero_right]

@[simp]
theorem wedgeWith_sub_left (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ σ' : DifferentialForm X F₁ k)
    (τ : DifferentialForm X F₂ l) :
    (σ - σ').wedgeWith μ τ = σ.wedgeWith μ τ - σ'.wedgeWith μ τ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, wedgeWith_add_left, wedgeWith_neg_left]

@[simp]
theorem wedgeWith_sub_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm X F₁ k)
    (τ τ' : DifferentialForm X F₂ l) :
    σ.wedgeWith μ (τ - τ') = σ.wedgeWith μ τ - σ.wedgeWith μ τ' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, wedgeWith_add_right, wedgeWith_neg_right]

/-- Pullback commutes with the paired wedge product. -/
@[simp]
theorem pullback_wedgeWith {Y : Type*} [DiffeologicalSpace Y] (g : X → Y)
    (hg : _root_.Diffeology.DSmooth g) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm Y F₁ k)
    (τ : DifferentialForm Y F₂ l) :
    (σ.wedgeWith μ τ).pullback g hg = (σ.pullback g hg).wedgeWith μ (τ.pullback g hg) :=
  (rfl)

/-- **The Leibniz rule** `d (σ ∧ τ) = dσ ∧ τ + (-1) ^ k • σ ∧ dτ` for the paired wedge of a
`k`-form `σ` and a form `τ`, evaluated on each plot. The degrees `k + 1 + l` and `k + (l + 1)` are
identified with `k + l + 1` by `Fin.cast`. -/
theorem toFun_extDeriv_wedgeWith_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm X F₁ k)
    (τ : DifferentialForm X F₂ l) {n : ℕ} (p : 𝔼ⁿ → X) (hp : _root_.Diffeology.IsPlot p) (x : 𝔼ⁿ)
    (v : Fin (k + l + 1) → 𝔼ⁿ) :
    (σ.wedgeWith μ τ).extDeriv.toFun p hp x v =
      (σ.extDeriv.wedgeWith μ τ).toFun p hp x
          (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • (σ.wedgeWith μ τ.extDeriv).toFun p hp x
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) :=
  extDeriv_pairedWedge μ (σ.differentiable_toFun p hp x) (τ.differentiable_toFun p hp x) v

end WedgeWith

section Wedge

variable {l : ℕ}

/-- The **wedge product** of real-valued differential forms on a diffeological space: the paired
wedge product `TauCeti.Diffeology.DifferentialForm.wedgeWith` for multiplication, which on each
plot is the wedge product `ContinuousAlternatingMap.wedge` of the forms on the domain of the
plot. -/
def wedge (σ : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l) :
    DifferentialForm X ℝ (k + l) :=
  σ.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) τ

/-- The real wedge product is the paired wedge product for multiplication. -/
theorem wedge_def (σ : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l) :
    σ.wedge τ = σ.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) τ :=
  (rfl)

@[simp]
theorem toFun_wedge (σ : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l) {n : ℕ}
    (p : 𝔼ⁿ → X) (hp : _root_.Diffeology.IsPlot p) :
    (σ.wedge τ).toFun p hp = fun x ↦ (σ.toFun p hp x).wedge (τ.toFun p hp x) :=
  funext fun _ ↦ (ContinuousAlternatingMap.wedge_def _ _).symm

@[simp]
theorem wedge_add_left (σ σ' : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l) :
    (σ + σ').wedge τ = σ.wedge τ + σ'.wedge τ :=
  wedgeWith_add_left _ _ _ _

@[simp]
theorem wedge_add_right (σ : DifferentialForm X ℝ k) (τ τ' : DifferentialForm X ℝ l) :
    σ.wedge (τ + τ') = σ.wedge τ + σ.wedge τ' :=
  wedgeWith_add_right _ _ _ _

@[simp]
theorem wedge_smul_left (c : ℝ) (σ : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l) :
    (c • σ).wedge τ = c • σ.wedge τ :=
  wedgeWith_smul_left _ _ _ _

@[simp]
theorem wedge_smul_right (c : ℝ) (σ : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l) :
    σ.wedge (c • τ) = c • σ.wedge τ :=
  wedgeWith_smul_right _ _ _ _

@[simp]
theorem wedge_zero_left (τ : DifferentialForm X ℝ l) :
    (0 : DifferentialForm X ℝ k).wedge τ = 0 :=
  wedgeWith_zero_left _ _

@[simp]
theorem wedge_zero_right (σ : DifferentialForm X ℝ k) :
    σ.wedge (0 : DifferentialForm X ℝ l) = 0 :=
  wedgeWith_zero_right _ _

@[simp]
theorem wedge_neg_left (σ : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l) :
    (-σ).wedge τ = -σ.wedge τ :=
  wedgeWith_neg_left _ _ _

@[simp]
theorem wedge_neg_right (σ : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l) :
    σ.wedge (-τ) = -σ.wedge τ :=
  wedgeWith_neg_right _ _ _

@[simp]
theorem wedge_sub_left (σ σ' : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l) :
    (σ - σ').wedge τ = σ.wedge τ - σ'.wedge τ :=
  wedgeWith_sub_left _ _ _ _

@[simp]
theorem wedge_sub_right (σ : DifferentialForm X ℝ k) (τ τ' : DifferentialForm X ℝ l) :
    σ.wedge (τ - τ') = σ.wedge τ - σ.wedge τ' :=
  wedgeWith_sub_right _ _ _ _

/-- Pullback commutes with the wedge product. -/
@[simp]
theorem pullback_wedge {Y : Type*} [DiffeologicalSpace Y] (g : X → Y)
    (hg : _root_.Diffeology.DSmooth g) (σ : DifferentialForm Y ℝ k) (τ : DifferentialForm Y ℝ l) :
    (σ.wedge τ).pullback g hg = (σ.pullback g hg).wedge (τ.pullback g hg) :=
  (rfl)

/-- **The Leibniz rule** `d (σ ∧ τ) = dσ ∧ τ + (-1) ^ k • σ ∧ dτ` for a real-valued `k`-form `σ`,
evaluated on each plot. The degrees `k + 1 + l` and `k + (l + 1)` are identified with
`k + l + 1` by `Fin.cast`. -/
theorem toFun_extDeriv_wedge_apply (σ : DifferentialForm X ℝ k) (τ : DifferentialForm X ℝ l)
    {n : ℕ} (p : 𝔼ⁿ → X) (hp : _root_.Diffeology.IsPlot p) (x : 𝔼ⁿ)
    (v : Fin (k + l + 1) → 𝔼ⁿ) :
    (σ.wedge τ).extDeriv.toFun p hp x v =
      (σ.extDeriv.wedge τ).toFun p hp x (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • (σ.wedge τ.extDeriv).toFun p hp x
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) :=
  toFun_extDeriv_wedgeWith_apply _ σ τ p hp x v

end Wedge

/-! ### Forms on a finite-dimensional normed space -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DiffeologicalSpace E]
  [_root_.Diffeology.IsContDiffCompatible E]
  {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {l : ℕ}

/-- The differential form on a normed space `E` with a compatible diffeology given by a smooth
flat form `σ`: on a plot `p`, the pullback `p^* σ`. -/
def ofForm (σ : E → E [⋀^Fin k]→L[ℝ] F) (hσ : ContDiff ℝ ∞ σ) : DifferentialForm E F k where
  toFun p _ x := (σ (p x)).compContinuousLinearMap (fderiv ℝ p x)
  contDiff_toFun' p hp := contDiff_iff_contDiffAt.2 fun x ↦
    ContDiffAt.differentialForm_pullback (hp.contDiff.contDiffAt.of_le (by simp)) hσ.contDiffAt
  toFun_comp' p hp f hf x := by
    rw [comp_apply, fderiv_comp x (hp.contDiff.differentiable (by simp) _)
      (hf.differentiable (by simp) _)]
    exact (ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap _ _ _).symm

@[simp]
theorem toFun_ofForm (σ : E → E [⋀^Fin k]→L[ℝ] F) (hσ : ContDiff ℝ ∞ σ) {n : ℕ} (p : 𝔼ⁿ → E)
    (hp : _root_.Diffeology.IsPlot p) (x : 𝔼ⁿ) :
    (ofForm σ hσ).toFun p hp x = (σ (p x)).compContinuousLinearMap (fderiv ℝ p x) :=
  (rfl)

/-- The exterior derivative of the plotwise form given by a smooth flat form `σ` is the plotwise
form given by the flat exterior derivative of `σ`. -/
@[simp]
theorem extDeriv_ofForm (σ : E → E [⋀^Fin k]→L[ℝ] F) (hσ : ContDiff ℝ ∞ σ) :
    (ofForm σ hσ).extDeriv = ofForm (_root_.extDeriv σ) (contDiff_extDeriv hσ (by simp)) :=
  ext fun p hp ↦ funext fun x ↦ extDeriv_pullback ((hσ.differentiable (by simp)) _)
    hp.contDiff.contDiffAt (by simp)

@[simp]
theorem ofForm_zero : ofForm (0 : E → E [⋀^Fin k]→L[ℝ] F) contDiff_zero_fun = 0 := by
  ext
  simp

@[simp]
theorem ofForm_add (σ τ : E → E [⋀^Fin k]→L[ℝ] F) (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ) :
    ofForm (σ + τ) (hσ.add hτ) = ofForm σ hσ + ofForm τ hτ := by
  ext
  simp

@[simp]
theorem ofForm_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (σ : E → E [⋀^Fin k]→L[ℝ] F) (hσ : ContDiff ℝ ∞ σ) :
    ofForm (c • σ) (hσ.const_smul c) = c • ofForm σ hσ := by
  ext
  simp

@[simp]
theorem ofForm_neg (σ : E → E [⋀^Fin k]→L[ℝ] F) (hσ : ContDiff ℝ ∞ σ) :
    ofForm (-σ) hσ.neg = -ofForm σ hσ := by
  ext
  simp

@[simp]
theorem ofForm_sub (σ τ : E → E [⋀^Fin k]→L[ℝ] F) (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ) :
    ofForm (σ - τ) (hσ.sub hτ) = ofForm σ hσ - ofForm τ hτ := by
  ext
  simp

/-- The paired wedge product of the plotwise forms given by smooth flat forms `σ` and `τ` is the
plotwise form given by their pointwise paired wedge. -/
@[simp]
theorem wedgeWith_ofForm (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : E → E [⋀^Fin k]→L[ℝ] F₁)
    (hσ : ContDiff ℝ ∞ σ) (τ : E → E [⋀^Fin l]→L[ℝ] F₂) (hτ : ContDiff ℝ ∞ τ) :
    (ofForm σ hσ).wedgeWith μ (ofForm τ hτ) =
      ofForm (fun y ↦ ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (σ y) (τ y))
        (contDiff_const.pairedWedge hσ hτ) :=
  ext fun _ _ ↦ funext fun _ ↦
    (ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap _ _ _ _ _).symm

/-- The wedge product of the real-valued plotwise forms given by smooth flat forms `σ` and `τ` is
the plotwise form given by their pointwise wedge. -/
@[simp]
theorem wedge_ofForm (σ : E → E [⋀^Fin k]→L[ℝ] ℝ) (hσ : ContDiff ℝ ∞ σ)
    (τ : E → E [⋀^Fin l]→L[ℝ] ℝ) (hτ : ContDiff ℝ ∞ τ) :
    (ofForm σ hσ).wedge (ofForm τ hτ) = ofForm (fun y ↦ (σ y).wedge (τ y)) (hσ.wedge hτ) :=
  ext fun _ _ ↦ funext fun _ ↦ by simp

variable [FiniteDimensional ℝ E]

/-- The smooth flat form on a finite-dimensional normed space `E` underlying a differential form
on `E` with its standard diffeology. It is read off on the plot given by a linear
identification of `E` with a Euclidean space, and does not depend on that choice
(`TauCeti.Diffeology.DifferentialForm.ofForm_toForm`). -/
def toForm (σ : DifferentialForm E F k) : E → E [⋀^Fin k]→L[ℝ] F :=
  fun y ↦ (σ.toFun (toEuclidean (E := E)).symm
    (toEuclidean (E := E)).symm.contDiff.isPlot (toEuclidean y)).compContinuousLinearMap
      (toEuclidean (E := E) : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))

theorem toForm_apply (σ : DifferentialForm E F k) (y : E) :
    σ.toForm y = (σ.toFun (toEuclidean (E := E)).symm
      (toEuclidean (E := E)).symm.contDiff.isPlot (toEuclidean y)).compContinuousLinearMap
        (toEuclidean (E := E) : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  (rfl)

/-- The flat form underlying a differential form on a finite-dimensional normed space is
smooth. -/
theorem contDiff_toForm (σ : DifferentialForm E F k) : ContDiff ℝ ∞ σ.toForm := by
  set e := toEuclidean (E := E)
  -- `σ.toForm` is the pullback along `e` of the form on the plot `e.symm`.
  have h : σ.toForm = fun y ↦
      (σ.toFun e.symm e.symm.contDiff.isPlot (e y)).compContinuousLinearMap (fderiv ℝ e y) := by
    funext y
    rw [e.fderiv, toForm_apply]
  rw [h]
  exact contDiff_iff_contDiffAt.2 fun y ↦ ContDiffAt.differentialForm_pullback (r := ∞)
    e.contDiff.contDiffAt (σ.contDiff_toFun _ _).contDiffAt

/-- A smooth flat form is recovered from the plotwise form it defines. -/
@[simp]
theorem toForm_ofForm (σ : E → E [⋀^Fin k]→L[ℝ] F) (hσ : ContDiff ℝ ∞ σ) :
    (ofForm σ hσ).toForm = σ := by
  funext y
  ext v
  simp [toForm_apply, ContinuousLinearEquiv.fderiv]

/-- Every differential form on a finite-dimensional normed space with its standard diffeology is
the plotwise form given by its underlying smooth flat form. -/
@[simp]
theorem ofForm_toForm (σ : DifferentialForm E F k) : ofForm σ.toForm σ.contDiff_toForm = σ := by
  ext n p hp x v
  set e := toEuclidean (E := E)
  have hp' : ContDiff ℝ ∞ (e ∘ p) := e.contDiff.comp hp.contDiff
  have key := σ.toFun_comp e.symm e.symm.contDiff.isPlot (e ∘ p) hp' x
  rw [σ.toFun_congr _ hp (by ext; simp [e])] at key
  rw [toFun_ofForm, key, fderiv_comp x e.differentiableAt (hp.contDiff.differentiable (by simp) x),
    ContinuousLinearEquiv.fderiv]
  simp [toForm_apply, e, comp_def]

/-- The flat form underlying the exterior derivative of a differential form on a
finite-dimensional normed space is the flat exterior derivative of its underlying flat form. -/
@[simp]
theorem toForm_extDeriv (σ : DifferentialForm E F k) :
    σ.extDeriv.toForm = _root_.extDeriv σ.toForm := by
  conv_lhs => rw [← σ.ofForm_toForm]
  rw [extDeriv_ofForm, toForm_ofForm]

@[simp]
theorem toForm_zero : (0 : DifferentialForm E F k).toForm = 0 := by
  funext
  ext
  simp [toForm_apply]

@[simp]
theorem toForm_add (σ τ : DifferentialForm E F k) : (σ + τ).toForm = σ.toForm + τ.toForm := by
  funext
  ext
  simp [toForm_apply]

@[simp]
theorem toForm_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (σ : DifferentialForm E F k) :
    (c • σ).toForm = c • σ.toForm := by
  funext
  ext
  simp [toForm_apply]

@[simp]
theorem toForm_neg (σ : DifferentialForm E F k) : (-σ).toForm = -σ.toForm := by
  funext
  ext
  simp [toForm_apply]

@[simp]
theorem toForm_sub (σ τ : DifferentialForm E F k) : (σ - τ).toForm = σ.toForm - τ.toForm := by
  funext
  ext
  simp [toForm_apply]

/-- The flat form underlying a paired wedge product of differential forms on a
finite-dimensional normed space is the pointwise paired wedge of their underlying flat forms. -/
@[simp]
theorem toForm_wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (σ : DifferentialForm E F₁ k)
    (τ : DifferentialForm E F₂ l) :
    (σ.wedgeWith μ τ).toForm = fun y ↦
      ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (σ.toForm y) (τ.toForm y) :=
  funext fun _ ↦ ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap _ _ _ _ _

/-- The flat form underlying a wedge product of real-valued differential forms on a
finite-dimensional normed space is the pointwise wedge of their underlying flat forms. -/
@[simp]
theorem toForm_wedge (σ : DifferentialForm E ℝ k) (τ : DifferentialForm E ℝ l) :
    (σ.wedge τ).toForm = fun y ↦ (σ.toForm y).wedge (τ.toForm y) :=
  (toForm_wedgeWith _ σ τ).trans (funext fun _ ↦ (ContinuousAlternatingMap.wedge_def _ _).symm)

end NormedSpace

end DifferentialForm

end TauCeti.Diffeology
