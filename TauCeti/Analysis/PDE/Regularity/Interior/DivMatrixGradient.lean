/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# The divergence of a matrix field applied to a gradient

For a matrix field `a` and a scalar function `ψ`, `TauCeti.PDE.divMatrixGradient a ψ` is the
divergence `div(a ∇ψ) = ∑ᵢ ∂ᵢ ⟨eᵢ, a ∇ψ⟩` of the conormal gradient field in the standard
orthonormal basis. It is both the classical divergence-form elliptic operator and the zeroth-order
coefficient produced when commuting `-div(a ∇ ·)` past a cutoff `ψ`.

When the entries of `a` and the derivative of `g` are differentiable at `x`, the product rule gives

`div(a ∇g)(x) = ∑ᵢⱼ aⁱʲ(x) ∂ᵢ∂ⱼg(x) + ∑ᵢⱼ ∂ᵢaⁱʲ(x) ∂ⱼg(x)`.

So a nondivergence operator `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ` with `C¹` coefficients is the divergence-form
operator `div(a ∇ ·)` minus the first-order term with drift `(∑ᵢ ∂ᵢaⁱʲ)ⱼ`.

This file also records the basic properties of `divMatrixGradient`: support and local constancy
vanishing, Lipschitz conormal components for Lipschitz `a`, `Cᵏ` regularity from `Cᵏ⁺¹`
coefficients or conormal components, the constant-matrix Hessian contraction, integration by parts
against smooth compactly supported test functions for `C¹` conormal components, quantitative
pointwise bounds, and measurability.

## Main declarations

* `TauCeti.PDE.divMatrixGradient`: the divergence of the conormal gradient.
* `TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul`:
  the product rule for `div(a ∇g)`.
* `TauCeti.PDE.exists_lipschitzWith_matrixBilinearForm_gradient`: for a Lipschitz field `a` and
  smooth compactly supported `ψ`, each conormal component `⟨η, a ∇ψ⟩` is Lipschitz.
* `TauCeti.PDE.contDiff_divMatrixGradient`: `div(a ∇ψ)` is `Cᵏ` when `a` is `Cᵏ⁺¹` and `ψ` is
  `Cᵏ⁺²`, with the version `TauCeti.PDE.contDiffOn_divMatrixGradient` on an open set, and
  `TauCeti.PDE.contDiffOn_divMatrixGradient_of_conormal` when only the conormal components are
  known to be `Cᵏ⁺¹`.
* `TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply`: the classical Hessian contraction
  for a constant matrix.
* `TauCeti.PDE.integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient`:
  integration by parts for continuously differentiable conormal components.
* `TauCeti.PDE.norm_divMatrixGradient_le`: quantitative pointwise bound for `div(a ∇ψ)`.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff Distributions Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]

/-- The divergence `div(a ∇ψ) = ∑ᵢ ∂ᵢ ⟨eᵢ, a ∇ψ⟩` of the conormal field of `ψ`, computed in the
standard basis. It is the zeroth-order coefficient that commuting the operator `-div(a ∇ ·)` past
a cutoff `ψ` produces. For a Lipschitz field `a` and a smooth compactly supported `ψ`, the
directional derivatives exist almost everywhere and are bounded. -/
def divMatrixGradient (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, lineDeriv ℝ (fun y => matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i) (∇ ψ y)) x
    (EuclideanSpace.basisFun ι ℝ i)

/-- The defining formula for `divMatrixGradient`: the sum of the directional derivatives of the
conormal components in the standard basis. -/
theorem divMatrixGradient_def (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    divMatrixGradient a ψ x =
      ∑ i, lineDeriv ℝ (fun y => matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i)
        (∇ ψ y)) x (EuclideanSpace.basisFun ι ℝ i) := by
  rw [divMatrixGradient]

/-- **The divergence form of a nondivergence operator.** If the entries of `a` are
differentiable at `x` and the derivative of `g` is differentiable at `x`, then
`div(a ∇g)(x) = ∑ᵢⱼ aⁱʲ(x) ∂ᵢ∂ⱼg(x) + ∑ᵢⱼ ∂ᵢaⁱʲ(x) ∂ⱼg(x)`. -/
theorem divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y ↦ a y i j) x)
    (hg : DifferentiableAt ℝ (fderiv ℝ g) x) :
    divMatrixGradient a g x =
      (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) +
      ∑ i, ∑ j, fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.basisFun ι ℝ i) *
        fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ j) := by
  have hd (j : ι) : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j)) x :=
    hg.clm_apply (differentiableAt_const _)
  have hhess (i j : ι) : fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j)) x
      (EuclideanSpace.basisFun ι ℝ i) =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j) := by
    rw [fderiv_clm_apply hg (differentiableAt_const _)]
    simp
  have hflux (i : ι) : (fun y ↦ matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i)
      (∇ g y)) = fun y ↦ ∑ j, a y i j * fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j) := by
    simp only [matrixBilinearForm_basisFun_left, inner_gradient_left]
  have hterm (i j : ι) : DifferentiableAt ℝ
      (fun y ↦ a y i j * fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j)) x :=
    (ha i j).mul (hd j)
  rw [divMatrixGradient_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hflux, (DifferentiableAt.fun_sum fun j _ ↦ hterm i j).lineDeriv_eq_fderiv,
    fderiv_fun_sum fun j _ ↦ hterm i j, ← Finset.sum_add_distrib]
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_mul (ha i j) (hd j), ← hhess]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

section Properties

variable {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {K : ℝ≥0}

/-- `div(a ∇ψ)` vanishes off the support of `ψ`. -/
@[simp] theorem divMatrixGradient_eq_zero_of_notMem_tsupport {ψ : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∉ tsupport ψ) :
    divMatrixGradient a ψ x = 0 := by
  rw [divMatrixGradient_def]
  exact Finset.sum_eq_zero fun _ _ =>
    lineDeriv_of_notMem_tsupport (fun h => hx (tsupport_matrixBilinearForm_gradient_subset ψ _ h))
      _

/-- `div(a ∇ψ)` vanishes wherever `ψ` is locally constant. -/
theorem divMatrixGradient_eq_zero_of_eventuallyEq_const {ψ : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} {c : ℝ} (hψ : ψ =ᶠ[𝓝 x] fun _ => c) :
    divMatrixGradient a ψ x = 0 := by
  rw [divMatrixGradient_def]
  have hgrad : ∀ᶠ y in 𝓝 x, ∇ ψ y = 0 := hψ.eventually_nhds.mono
    fun y (hy : ψ =ᶠ[𝓝 y] fun _ => c) => hy.gradient_eq.trans (gradient_fun_const y c)
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [EventuallyEq.lineDeriv_eq (f := fun _ => (0 : ℝ)) (hgrad.mono fun y hy => by simp [hy])]
  simp [lineDeriv]

/-- For a Lipschitz field `a` and a smooth compactly supported `ψ`, every conormal
component `y ↦ ⟨η, a(y) ∇ψ(y)⟩` is Lipschitz. -/
theorem exists_lipschitzWith_matrixBilinearForm_gradient
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (η : EuclideanSpace ℝ ι) :
    ∃ L : ℝ≥0, LipschitzWith L fun y => matrixBilinearForm (a y) η (∇ ψ y) := by
  obtain ⟨Lg, hLg, hN⟩ :=
    (hψ.gradient_right (m := 1) (by simp)).exists_holderWith_and_norm_le_of_hasCompactSupport
      hψc.gradient le_rfl
  -- The conormal component is the Lipschitz functional `⟨η, a ·⟩` evaluated at `∇ ψ`; the
  -- functional is bounded on the compact support of `∇ ψ`, off which `∇ ψ` vanishes.
  have hf := (ContinuousLinearMap.lipschitzWith_apply η).comp hK
  obtain ⟨B, hB⟩ := hψc.gradient.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  let ev : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ).flip
  have hmain := ev.holderWith_comp₂_of_eq_zero (s := tsupport (∇ ψ)) (Mf := B.toNNReal)
    (Mg := Lg) ((holderWith_one.2 hf).holderOnWith _) hLg
    (fun x hx => (hB x hx).trans (Real.le_coe_toNNReal B)) (fun x _ => hN x)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  exact ⟨_, holderWith_one.1 hmain⟩

/-- On an open set where the conormal components `⟨eᵢ, a ∇ψ⟩` are differentiable,
`div(a ∇ψ)` is the sum of their Fréchet derivatives in the coordinate directions. -/
theorem divMatrixGradient_eqOn_sum_fderiv {s : Set (EuclideanSpace ℝ ι)} (hs : IsOpen s)
    {ψ : EuclideanSpace ℝ ι → ℝ}
    (hq : ∀ i, DifferentiableOn ℝ
      (fun y => matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i) (∇ ψ y)) s) :
    Set.EqOn (divMatrixGradient a ψ) (fun x => ∑ i, fderiv ℝ (fun y => matrixBilinearForm (a y)
        (EuclideanSpace.basisFun ι ℝ i) (∇ ψ y)) x (EuclideanSpace.basisFun ι ℝ i)) s :=
  fun x hx => by
    rw [divMatrixGradient_def]
    exact Finset.sum_congr rfl fun i _ =>
      ((hq i).differentiableAt (hs.mem_nhds hx)).lineDeriv_eq_fderiv

/-- **`div(a ∇ψ)` is `Cᵏ` where the conormal components are `Cᵏ⁺¹`.** On an open set `s`, if
each conormal component `⟨eᵢ, a ∇ψ⟩` is `Cᵏ⁺¹` on `s`, then `div(a ∇ψ)` is `Cᵏ` on `s`. -/
theorem contDiffOn_divMatrixGradient_of_conormal {k : WithTop ℕ∞}
    {s : Set (EuclideanSpace ℝ ι)} (hs : IsOpen s) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hq : ∀ i, ContDiffOn ℝ (k + 1)
      (fun y => matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i) (∇ ψ y)) s) :
    ContDiffOn ℝ k (divMatrixGradient a ψ) s :=
  (ContDiffOn.sum fun i _ => ((hq i).fderiv_of_isOpen hs le_rfl).clm_apply contDiffOn_const).congr
    (divMatrixGradient_eqOn_sum_fderiv hs fun i => (hq i).differentiableOn (by simp))

/-- **`div(a ∇ψ)` is `Cᵏ` on an open set for `Cᵏ⁺¹` coefficients.** If the entries of `a` are
`Cᵏ⁺¹` on an open set `s` and `ψ` is `Cᵏ⁺²` on `s`, then `div(a ∇ψ)` is `Cᵏ` on `s`. -/
theorem contDiffOn_divMatrixGradient {k : WithTop ℕ∞} {s : Set (EuclideanSpace ℝ ι)}
    (hs : IsOpen s) (ha : ∀ i j, ContDiffOn ℝ (k + 1) (fun x => a x i j) s)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiffOn ℝ (k + 2) ψ s) :
    ContDiffOn ℝ k (divMatrixGradient a ψ) s :=
  contDiffOn_divMatrixGradient_of_conormal hs fun _ =>
    contDiffOn_matrixBilinearForm_apply ha contDiffOn_const
      (hψ.gradient_of_isOpen hs (by rw [add_assoc, one_add_one_eq_two]))

/-- **`div(a ∇ψ)` is `Cᵏ` for `Cᵏ⁺¹` coefficients.** If the entries of `a` are `Cᵏ⁺¹` and `ψ` is
`Cᵏ⁺²`, then `div(a ∇ψ)` is `Cᵏ`. -/
theorem contDiff_divMatrixGradient {k : WithTop ℕ∞}
    (ha : ∀ i j, ContDiff ℝ (k + 1) fun x => a x i j) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ (k + 2) ψ) :
    ContDiff ℝ k (divMatrixGradient a ψ) :=
  contDiffOn_univ.1 (contDiffOn_divMatrixGradient isOpen_univ (fun i j => (ha i j).contDiffOn)
    hψ.contDiffOn)

section ClassicalOperator

variable {A : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}

/-- For a `C²` function, the divergence of its constant-matrix conormal gradient is the
contraction of the matrix against the classical Hessian. -/
theorem divMatrixGradient_eq_sum_fderiv_fderiv_apply
    (hg : ContDiffOn ℝ 2 g Omega) {x : EuclideanSpace ℝ ι} (hx : x ∈ Omega) :
    divMatrixGradient (fun _ => A) g x = ∑ j, ∑ i, A j i *
      fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ i)) x
        (EuclideanSpace.basisFun ι ℝ j) := by
  have hgder : ContDiffOn ℝ 1 (fderiv ℝ g) Omega :=
    hg.fderiv_of_isOpen Omega.isOpen (by norm_num)
  have hd := (hgder.differentiableOn one_ne_zero).differentiableAt (Omega.isOpen.mem_nhds hx)
  rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul
    (a := fun _ ↦ A) (fun _ _ ↦ differentiableAt_const _) hd]
  simp [fderiv_clm_apply hd (differentiableAt_const _)]

/-- The constant-coefficient operator applied to a `C²` function is continuous inside the
domain. -/
theorem continuousOn_divMatrixGradient (hg : ContDiffOn ℝ 2 g Omega) :
    ContinuousOn (divMatrixGradient (fun _ => A) g) Omega :=
  (contDiffOn_divMatrixGradient (a := fun _ => A) (k := 0) Omega.isOpen
    (fun _ _ => contDiffOn_const) (by simpa using hg)).continuousOn

/-- `div(A ∇ψ)` is continuous for smooth `ψ`. -/
theorem continuous_divMatrixGradient {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : Continuous (divMatrixGradient (fun _ => A) ψ) :=
  (contDiff_divMatrixGradient (a := fun _ => A) (k := 0) (fun _ _ => contDiff_const)
    (hψ.of_le (by simp))).continuous

/-- Integration by parts when the conormal components are continuously differentiable.
The test function is compactly supported in the open domain, so no boundary term occurs. -/
theorem integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient
    (hq : ∀ i, ContDiffOn ℝ 1
      (fun x ↦ matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i) (∇ g x)) Omega)
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) ∂mu =
      -∫ x, φ x * divMatrixGradient a g x ∂mu := by
  let b := EuclideanSpace.basisFun ι ℝ
  let q : ι → EuclideanSpace ℝ ι → ℝ := fun i y ↦ matrixBilinearForm (a y) (b i) (∇ g y)
  have hqd : ∀ i, LocallyIntegrableOn (fun x ↦ lineDeriv ℝ (q i) x (b i)) Omega mu :=
    fun i ↦ (((hq i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
      continuousOn_const).congr (fun x hx =>
        ((hq i).differentiableOn one_ne_zero |>.differentiableAt
          (Omega.isOpen.mem_nhds hx)).lineDeriv_eq_fderiv)
      |>.locallyIntegrableOn Omega.isOpen.measurableSet
  have hqweak : ∀ i, HasWeakLineDerivOn mu Omega (q i)
      (fun x ↦ lineDeriv ℝ (q i) x (b i)) (b i) := fun i =>
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((hq i).continuousOn.locallyIntegrableOn Omega.isOpen.measurableSet) (hqd i)
      (fun x hx ↦ ((hq i).differentiableOn one_ne_zero |>.differentiableAt
        (Omega.isOpen.mem_nhds hx)).lineDifferentiableAt.hasLineDerivAt)
  calc
    ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) ∂mu
      = ∑ i, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (b i) * q i x ∂mu := by
      have hint : ∀ i, Integrable
          (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (b i) * q i x) mu := fun i ↦ by
        simpa only [smul_eq_mul] using
          integrable_lineDeriv_smul_of_locallyIntegrableOn (hqweak i).locallyIntegrableOn φ (b i)
      rw [← integral_finsetSum _ (fun i _ ↦ hint i)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hφd : ∀ v, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v =
          fderiv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v := fun v =>
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      simpa only [hφd, ← inner_gradient_left] using (sum_inner_mul_matrixBilinearForm (A := a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x)).symm
    _ = -∫ x, φ x * divMatrixGradient a g x ∂mu := by
      simp_rw [← smul_eq_mul, (hqweak _).integral_lineDeriv_smul_eq_neg_integral_smul φ]
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ φ.integrable_smul (hqd i))]
      simp only [Finset.mul_sum, divMatrixGradient_def, b, q, smul_eq_mul]

/-- Every constant-matrix conormal component of a `C²` function is `C¹` on the open domain. -/
theorem _root_.ContDiffOn.matrixBilinearForm_gradient
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiffOn ℝ 2 g Omega) (η : EuclideanSpace ℝ ι) :
    ContDiffOn ℝ 1 (fun y ↦ matrixBilinearForm A η (∇ g y)) Omega := by
  have hg₁ : ContDiffOn ℝ 1 (∇ g) Omega := hg.gradient_of_isOpen Omega.isOpen (by norm_num)
  exact (matrixBilinearForm A η).contDiff.comp_contDiffOn hg₁

end ClassicalOperator

/-- `div(a ∇ψ)` is bounded, for a Lipschitz field `a` and a smooth compactly supported `ψ`. -/
theorem exists_norm_divMatrixGradient_le
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ C, ∀ x, ‖divMatrixGradient a ψ x‖ ≤ C := by
  choose L hL using fun i => exists_lipschitzWith_matrixBilinearForm_gradient hK hψ hψc
    (EuclideanSpace.basisFun ι ℝ i)
  refine ⟨∑ i, (L i : ℝ) * ‖EuclideanSpace.basisFun ι ℝ i‖, fun x => ?_⟩
  rw [divMatrixGradient_def]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => norm_lineDeriv_le_of_lipschitz ℝ (hL i))

/-- **A bound for `div(a ∇ψ)`.** If `‖a(x)‖ ≤ M` and `x ↦ a(x)` is `K`-Lipschitz, both in the
operator norm of the bilinear forms, and the gradient of `ψ` is bounded by `N` and `L`-Lipschitz,
then `|div(a ∇ψ)| ≤ n (K N + M L)` everywhere, where `n` is the dimension. -/
theorem norm_divMatrixGradient_le {M N L : ℝ} (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hN : ∀ x, ‖∇ ψ x‖ ≤ N) (hL : ∀ x y, ‖∇ ψ x - ∇ ψ y‖ ≤ L * ‖x - y‖)
    (x : EuclideanSpace ℝ ι) :
    ‖divMatrixGradient a ψ x‖ ≤ Fintype.card ι * (K * N + M * L) := by
  rw [divMatrixGradient_def]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i : ι, (K * N + M * L) := Finset.sum_le_sum fun i _ => ?_
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have he : ‖EuclideanSpace.basisFun ι ℝ i‖ = 1 := by simp
  have hL0 : 0 ≤ L := by
    have h := (norm_nonneg _).trans (hL (EuclideanSpace.basisFun ι ℝ i) 0)
    rwa [sub_zero, he, mul_one] at h
  have hM0 : 0 ≤ M := (norm_nonneg (matrixBilinearForm (a 0))).trans (hM 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  have h := norm_lineDeriv_le_of_lip' ℝ (f := fun y => matrixBilinearForm (a y)
    (EuclideanSpace.basisFun ι ℝ i) (∇ ψ y)) (x₀ := x) (v := EuclideanSpace.basisFun ι ℝ i)
    (C := K * N + M * L) (by positivity) (Eventually.of_forall fun y => ?_)
  · rwa [he, mul_one] at h
  -- Split the increment into the variation of the field and that of the gradient.
  set e := EuclideanSpace.basisFun ι ℝ i
  have hsplit : matrixBilinearForm (a y) e (∇ ψ y) - matrixBilinearForm (a x) e (∇ ψ x) =
      (matrixBilinearForm (a y) - matrixBilinearForm (a x)) e (∇ ψ y) +
        matrixBilinearForm (a x) e (∇ ψ y - ∇ ψ x) := by
    simp only [sub_apply, map_sub]
    ring
  have h1 : ‖(matrixBilinearForm (a y) - matrixBilinearForm (a x)) e (∇ ψ y)‖ ≤
      K * ‖y - x‖ * N := by
    refine ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_)
    rw [he, mul_one]
    gcongr
    · simpa [dist_eq_norm] using hK.dist_le_mul y x
    · exact hN y
  have h2 : ‖matrixBilinearForm (a x) e (∇ ψ y - ∇ ψ x)‖ ≤ M * (L * ‖y - x‖) := by
    refine ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_)
    rw [he, mul_one]
    gcongr
    · exact hM x
    · exact hL y x
  rw [hsplit]
  calc _ ≤ K * ‖y - x‖ * N + M * (L * ‖y - x‖) := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (K * N + M * L) * ‖y - x‖ := by ring

/-- `div(a ∇ψ)` is measurable, for a continuous field `a` and a smooth `ψ`. -/
theorem measurable_divMatrixGradient (ha : Continuous fun x => matrixBilinearForm (a x))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Measurable (divMatrixGradient a ψ) := by
  rw [funext (divMatrixGradient_def a ψ)]
  exact Finset.measurable_sum _ fun _ _ => measurable_lineDeriv
    ((ha.clm_apply continuous_const).clm_apply (ContDiff.continuous_gradient hψ (by simp)))

end Properties

end TauCeti.PDE
