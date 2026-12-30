/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Sorted
public import TauCeti.Geometry.Manifold.Complex.DdbarHermitianForm

/-!
# Eigenvalue functions and the complex Laplacian on a Hermitian manifold

Let `X` be a complex manifold modelled on `𝓘(ℂ, E)` with a Hermitian metric `κ`, a smooth two-form
compatible with multiplication by `i`, whose Hermitian form at `x` is the inner product `h_x`
(`TauCeti.twoFormHermitianForm`). For a real two-form `α` and a real function `φ`, the
**eigenvalue function** `x ↦ λ_κ[α + i ∂∂bar φ](x)` (`TauCeti.relEigenvalueFunction`) is the
decreasingly sorted eigenvalue vector of the Hermitian form
`H_{α + i ∂∂bar φ}(x) = H_α(x) + 2·L_φ(x)` (`TauCeti.ddbarHermitianForm`) relative to `h_x`
(`TauCeti.relEigenvalueVector`). With `φ = 0` it is `λ_κ[α]`, and with `α = 0` it is
`λ_κ[i ∂∂bar φ]`. The **complex Laplacian** of `φ` (`TauCeti.complexLaplacian`) is
`Δ_κ φ = Σ_j λ_j[i ∂∂bar φ]`.

## Main definitions

* `TauCeti.relEigenvalueFunction E κ α φ x`: the eigenvalue vector `λ_κ[α + i ∂∂bar φ](x)`.
* `TauCeti.complexLaplacian E κ φ x`: the complex Laplacian `Δ_κ φ(x)`.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.isRelEigenvalueVector_relEigenvalueFunction`: where `α` has
  type (1,1) and `φ` is `C²`, `λ_κ[α + i ∂∂bar φ](x)` is an eigenvalue vector of
  `H_{α + i ∂∂bar φ}(x)` relative to `h_x`.
* `TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_eq_of_isRelEigenvalueVector`: it is the
  only antitone one.
* `TauCeti.relEigenvalueFunction_add_ddbarForm`: where `φ` is `C²`, `λ_κ[α + i ∂∂bar φ]` is the
  eigenvalue vector of the real two-form `α + i ∂∂bar φ` built from `TauCeti.ddbarForm`.
* `TauCeti.relEigenvalueFunction_add_const`: where `φ` is `C²`, adding a constant to `φ` leaves
  `λ_κ[α + i ∂∂bar φ]` unchanged.
* `TauCeti.SmoothTwoForm.Compatible.forall_relEigenvalueFunction_pos_iff`: the eigenvalues are all
  positive exactly when `H_{α + i ∂∂bar φ}(x)` is positive definite.
* `TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_self`: `λ_κ[κ] = e`.
* `TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_add_smul_self`:
  `λ_κ[α + t·κ + i ∂∂bar φ] = λ_κ[α + i ∂∂bar φ] + t·e`.
* `TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_smul_left`:
  `λ_{s·κ}[α + i ∂∂bar φ] = s⁻¹·λ_κ[α + i ∂∂bar φ]` for `s > 0`.
* `TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_smul_smul`:
  `λ_κ[s·α + i ∂∂bar (s·φ)] = s·λ_κ[α + i ∂∂bar φ]` for `s ≥ 0`.
* `TauCeti.SmoothTwoForm.Compatible.sum_relEigenvalueFunction_eq_sum_re`:
  `Σ_j λ_j[α + i ∂∂bar φ] = tr_h H_{α + i ∂∂bar φ}`, the trace relative to `h_x`.
* `TauCeti.complexLaplacian_const`: `Δ_κ c = 0` for a constant `c`.
* `TauCeti.SmoothTwoForm.Compatible.complexLaplacian_eq_two_mul_sum`: `Δ_κ φ = 2·tr_h L_φ`, that is
  `Δ_κ φ(x) = 2·Σ_j Re L_φ(x)(b_j, b_j)` for any `h_x`-orthonormal basis `b`.
* `TauCeti.SmoothTwoForm.Compatible.complexLaplacian_add` and
  `TauCeti.SmoothTwoForm.Compatible.complexLaplacian_smul`: the complex Laplacian is real linear
  on `C²` potentials.
* `TauCeti.SmoothTwoForm.Compatible.complexLaplacian_sub`: the complex Laplacian respects
  subtraction of two `C²` potentials.

## References

* G. Székelyhidi, *Fully non-linear elliptic equations on compact Hermitian manifolds*,
  J. Differential Geom. 109 (2018), Section 2.
* B. Guo, D. H. Phong and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), Section 2.
-/

public section

open Complex Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

variable (E) in
/-- The **eigenvalue function** `λ_κ[α + i ∂∂bar φ](x)`: the decreasingly sorted eigenvalue vector
of the Hermitian form `H_{α + i ∂∂bar φ}(x)` relative to the Hermitian form `h_x` of `κ`. -/
def relEigenvalueFunction (κ : SmoothTwoForm 𝓘(ℝ, E) X) (α : RoughForm 𝓘(ℝ, E) X ℝ 2)
    (φ : X → ℝ) (x : X) : Fin (finrank ℂ E) → ℝ :=
  relEigenvalueVector (twoFormHermitianForm E κ.val x) (ddbarHermitianForm E α φ x)

variable (E) in
/-- The **complex Laplacian** `Δ_κ φ(x) = Σ_j λ_j[i ∂∂bar φ](x)` relative to the Hermitian
metric `κ`. -/
def complexLaplacian (κ : SmoothTwoForm 𝓘(ℝ, E) X) (φ : X → ℝ) (x : X) : ℝ :=
  ∑ j, relEigenvalueFunction E κ 0 φ x j

/-- Unfolding lemma for `relEigenvalueFunction`. -/
theorem relEigenvalueFunction_def (κ : SmoothTwoForm 𝓘(ℝ, E) X) (α : RoughForm 𝓘(ℝ, E) X ℝ 2)
    (φ : X → ℝ) (x : X) : relEigenvalueFunction E κ α φ x =
      relEigenvalueVector (twoFormHermitianForm E κ.val x) (ddbarHermitianForm E α φ x) :=
  (rfl)

/-- Unfolding lemma for `complexLaplacian`. -/
theorem complexLaplacian_def (κ : SmoothTwoForm 𝓘(ℝ, E) X) (φ : X → ℝ) (x : X) :
    complexLaplacian E κ φ x = ∑ j, relEigenvalueFunction E κ 0 φ x j :=
  (rfl)

/-- The eigenvalue function is sorted decreasingly. -/
theorem antitone_relEigenvalueFunction (κ : SmoothTwoForm 𝓘(ℝ, E) X)
    (α : RoughForm 𝓘(ℝ, E) X ℝ 2) (φ : X → ℝ) (x : X) :
    Antitone (relEigenvalueFunction E κ α φ x) :=
  antitone_relEigenvalueVector _ _

/-- **The eigenvalue function of the form `α + i ∂∂bar φ`.** Where `φ` is `C²`, the eigenvalues
`λ_κ[α + i ∂∂bar φ](x)` are those of the real two-form `α + i ∂∂bar φ` (`TauCeti.ddbarForm`). -/
theorem relEigenvalueFunction_add_ddbarForm (κ : SmoothTwoForm 𝓘(ℝ, E) X)
    (α : RoughForm 𝓘(ℝ, E) X ℝ 2) {φ : X → ℝ} {x : X} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    relEigenvalueFunction E κ (α + ddbarForm E φ) 0 x = relEigenvalueFunction E κ α φ x := by
  rw [relEigenvalueFunction_def, relEigenvalueFunction_def, ddbarHermitianForm_zero]
  congr 1
  ext u v
  exact twoFormHermitianForm_add_ddbarForm hφ u v

/-- **Adding a constant to the potential leaves the eigenvalues unchanged**: where `φ` is `C²`,
`λ_κ[α + i ∂∂bar (φ + a)](x) = λ_κ[α + i ∂∂bar φ](x)`. -/
theorem relEigenvalueFunction_add_const (κ : SmoothTwoForm 𝓘(ℝ, E) X)
    (α : RoughForm 𝓘(ℝ, E) X ℝ 2) {φ : X → ℝ} {x : X} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x)
    (a : ℝ) : relEigenvalueFunction E κ α (φ + fun _ ↦ a) x = relEigenvalueFunction E κ α φ x := by
  rw [relEigenvalueFunction_def, relEigenvalueFunction_def]
  congr 1
  ext u v
  rw [ddbarHermitianForm_add hφ contMDiff_const.contMDiffAt]
  simp

/-- A real two-form `α` with `α(v, i v) ≥ 0` for every `v` has nonnegative relative eigenvalues. -/
theorem relEigenvalueFunction_zero_nonneg (κ : SmoothTwoForm 𝓘(ℝ, E) X)
    {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {x : X} (hpos : ∀ v : E, 0 ≤ α x ![v, I • v])
    (i : Fin (finrank ℂ E)) : 0 ≤ relEigenvalueFunction E κ α 0 x i := by
  rw [relEigenvalueFunction_def, ddbarHermitianForm_zero]
  exact relEigenvalueVector_nonneg _ (fun v ↦ by simpa [twoFormHermitianForm_def] using hpos v) i

/-- **The complex Laplacian of a constant vanishes.** -/
@[simp]
theorem complexLaplacian_const (κ : SmoothTwoForm 𝓘(ℝ, E) X) (c : ℝ) (x : X) :
    complexLaplacian E κ (fun _ ↦ c) x = 0 := by
  have h0 : ddbarHermitianForm E 0 (fun _ ↦ c) x = fun _ _ ↦ 0 := by
    ext u v
    simp
  simp [complexLaplacian_def, relEigenvalueFunction_def, h0]

namespace SmoothTwoForm

variable {κ : SmoothTwoForm 𝓘(ℝ, E) X}
  {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ : X → ℝ} {x : X}

variable (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
include hκ

/-- **The eigenvalue function is an eigenvalue vector.** Where `α` has type (1,1) and `φ` is `C²`,
`λ_κ[α + i ∂∂bar φ](x)` is an eigenvalue vector of `H_{α + i ∂∂bar φ}(x)` relative to `h_x`. -/
theorem Compatible.isRelEigenvalueVector_relEigenvalueFunction
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    IsRelEigenvalueVector (twoFormHermitianForm E κ.val x) (ddbarHermitianForm E α φ x)
      (relEigenvalueFunction E κ α φ x) :=
  isRelEigenvalueVector_relEigenvalueVector_of_exists
    (hκ.exists_isRelEigenvalueVector_ddbarHermitianForm hα hφ)

/-- **Positive eigenvalues are positivity of the form.** Where `α` has type (1,1) and `φ` is `C²`,
the eigenvalues `λ_κ[α + i ∂∂bar φ](x)` are all positive exactly when the Hermitian form
`H_{α + i ∂∂bar φ}(x)` is positive definite. -/
theorem Compatible.forall_relEigenvalueFunction_pos_iff [FiniteDimensional ℂ E]
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    (∀ i, 0 < relEigenvalueFunction E κ α φ x i) ↔
      ∀ v : E, v ≠ 0 → 0 < (ddbarHermitianForm E α φ x v v).re := by
  have hμ := hκ.isRelEigenvalueVector_relEigenvalueFunction hα hφ
  rw [← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x), ← coe_ddbarSesqForm hα] at hμ
  simpa using hμ.forall_pos_iff

/-- **The eigenvalue function is the sorted eigenvalue vector.** Where `α` has type (1,1), an
antitone eigenvalue vector of `H_{α + i ∂∂bar φ}(x)` relative to `h_x` is
`λ_κ[α + i ∂∂bar φ](x)`. -/
theorem Compatible.relEigenvalueFunction_eq_of_isRelEigenvalueVector
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) {μ : Fin (finrank ℂ E) → ℝ}
    (hμ : IsRelEigenvalueVector (twoFormHermitianForm E κ.val x) (ddbarHermitianForm E α φ x) μ)
    (hμa : Antitone μ) : relEigenvalueFunction E κ α φ x = μ := by
  rw [relEigenvalueFunction_def]
  rw [← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x), ← coe_ddbarSesqForm hα]
    at hμ ⊢
  exact hμ.relEigenvalueVector_eq hμa

/-- **`λ_κ[κ] = e`.** -/
theorem Compatible.relEigenvalueFunction_self (x : X) :
    relEigenvalueFunction E κ κ.val 0 x = 1 :=
  hκ.relEigenvalueFunction_eq_of_isRelEigenvalueVector (hκ.invariant.apply_I_smul_I_smul x)
    (by rw [ddbarHermitianForm_zero]; exact (hκ.isRelEigenvalueVector_self_iff x).2 rfl)
    antitone_const

/-- **Shifting by the metric shifts the eigenvalues**: where `α` has type (1,1) and `φ` is `C²`,
`λ_κ[α + t·κ + i ∂∂bar φ] = λ_κ[α + i ∂∂bar φ] + t·e`. -/
theorem Compatible.relEigenvalueFunction_add_smul_self
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (t : ℝ) :
    relEigenvalueFunction E κ (α + t • κ.val) φ x =
      relEigenvalueFunction E κ α φ x + fun _ ↦ t := by
  have hform : ddbarHermitianForm E (α + t • κ.val) φ x = fun u v ↦
      ddbarHermitianForm E α φ x u v + (t : ℂ) * twoFormHermitianForm E κ.val x u v := by
    ext u v
    simp [ddbarHermitianForm_add_form, twoFormHermitianForm_smul]
  refine hκ.relEigenvalueFunction_eq_of_isRelEigenvalueVector (fun u v ↦ ?_) ?_
    ((antitone_relEigenvalueFunction κ α φ x).add_const t)
  · simp [hα, hκ.invariant.apply_I_smul_I_smul x]
  · rw [hform]
    exact (hκ.isRelEigenvalueVector_relEigenvalueFunction hα hφ).add_smul_self t

/-- **Scaling the metric scales the eigenvalues inversely**: where `α` has type (1,1), for `s > 0`,
`λ_{s·κ}[α + i ∂∂bar φ] = s⁻¹·λ_κ[α + i ∂∂bar φ]`. -/
theorem Compatible.relEigenvalueFunction_smul_left
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) {s : ℝ} (hs : 0 < s) :
    relEigenvalueFunction E (s • κ) α φ x = s⁻¹ • relEigenvalueFunction E κ α φ x := by
  have hform : twoFormHermitianForm E (s • κ).val x = fun u v ↦
      ((s : ℂ) • twoFormSesqForm E κ.val x (hκ.invariant.apply_I_smul_I_smul x)) u v := by
    ext u v
    simp [twoFormHermitianForm_smul]
  rw [relEigenvalueFunction_def, relEigenvalueFunction_def, hform,
    ← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x), ← coe_ddbarSesqForm hα]
  exact relEigenvalueVector_smul_left hs

/-- **Scaling the form and the potential scales the eigenvalues**: where `α` has type (1,1), for
`s ≥ 0`, `λ_κ[s·α + i ∂∂bar (s·φ)] = s·λ_κ[α + i ∂∂bar φ]`. -/
theorem Compatible.relEigenvalueFunction_smul_smul
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) {s : ℝ} (hs : 0 ≤ s) :
    relEigenvalueFunction E κ (s • α) (s • φ) x = s • relEigenvalueFunction E κ α φ x := by
  have hform : ddbarHermitianForm E (s • α) (s • φ) x =
      fun u v ↦ ((s : ℂ) • ddbarSesqForm E φ hα) u v := by
    ext u v
    simp only [ddbarHermitianForm_def, twoFormHermitianForm_smul, manifoldLeviForm_smul,
      LinearMap.smul_apply, ddbarSesqForm_apply, smul_eq_mul]
    ring
  rw [relEigenvalueFunction_def, relEigenvalueFunction_def, hform,
    ← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x), ← coe_ddbarSesqForm hα]
  exact relEigenvalueVector_smul_right hs

/-- **The sum of the eigenvalues is the trace**: where `α` has type (1,1) and `φ` is `C²`,
`Σ_j λ_j[α + i ∂∂bar φ](x) = Σ_j Re H_{α + i ∂∂bar φ}(x)(b_j, b_j)` for any family `b`
orthonormal for `h_x`. -/
theorem Compatible.sum_relEigenvalueFunction_eq_sum_re
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (b : Fin (finrank ℂ E) → E)
    (hb : ∀ i j, twoFormHermitianForm E κ.val x (b i) (b j) = if i = j then 1 else 0) :
    ∑ j, relEigenvalueFunction E κ α φ x j = ∑ j, (ddbarHermitianForm E α φ x (b j) (b j)).re := by
  rw [relEigenvalueFunction_def, ← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x),
    ← coe_ddbarSesqForm hα]
  exact sum_relEigenvalueVector_eq_sum_re_apply (hκ.invariant.isSymm_twoFormSesqForm x)
    (fun _ ↦ hκ.re_twoFormSesqForm_apply_self_pos x) (isSymm_ddbarSesqForm hα hφ) b
    fun i j ↦ by rw [twoFormSesqForm_apply]; exact hb i j

/-- **The complex Laplacian is twice the trace of the Levi form**: if `φ` is `C²` at `x`, then
`Δ_κ φ(x) = 2·Σ_j Re L_φ(x)(b_j, b_j)` for any family `b` orthonormal for `h_x`. -/
theorem Compatible.complexLaplacian_eq_two_mul_sum (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x)
    (b : Fin (finrank ℂ E) → E)
    (hb : ∀ i j, twoFormHermitianForm E κ.val x (b i) (b j) = if i = j then 1 else 0) :
    complexLaplacian E κ φ x = 2 * ∑ j, (manifoldLeviForm E φ x (b j) (b j)).re := by
  rw [complexLaplacian_def, hκ.sum_relEigenvalueFunction_eq_sum_re (fun _ _ ↦ by simp) hφ b hb,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ddbarHermitianForm_zero_form]
  simp

/-- The complex Laplacian respects addition where both potentials are twice continuously
differentiable. -/
theorem Compatible.complexLaplacian_add {u v : X → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 v x) :
    complexLaplacian E κ (u + v) x = complexLaplacian E κ u x + complexLaplacian E κ v x := by
  obtain ⟨b, hb⟩ := hκ.exists_orthonormal_family x
  rw [hκ.complexLaplacian_eq_two_mul_sum (hu.add hv) b hb,
    hκ.complexLaplacian_eq_two_mul_sum hu b hb, hκ.complexLaplacian_eq_two_mul_sum hv b hb,
    manifoldLeviForm_add hu hv]
  simp only [LinearMap.add_apply, Complex.add_re, Finset.sum_add_distrib, mul_add]

/-- The complex Laplacian respects real scalar multiplication where the potential is twice
continuously differentiable. -/
theorem Compatible.complexLaplacian_smul (a : ℝ) {u : X → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) :
    complexLaplacian E κ (a • u) x = a * complexLaplacian E κ u x := by
  obtain ⟨b, hb⟩ := hκ.exists_orthonormal_family x
  have hau : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (a • u) x := contMDiffAt_const.mul hu
  rw [hκ.complexLaplacian_eq_two_mul_sum hau b hb,
    hκ.complexLaplacian_eq_two_mul_sum hu b hb, manifoldLeviForm_smul]
  simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← Finset.mul_sum]
  ring

/-- Negating a potential negates its complex Laplacian where the potential is twice continuously
differentiable. -/
theorem Compatible.complexLaplacian_neg {u : X → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) :
    complexLaplacian E κ (-u) x = -complexLaplacian E κ u x := by
  simpa only [neg_one_smul, neg_one_mul] using hκ.complexLaplacian_smul (-1) hu

/-- The complex Laplacian respects subtraction where both potentials are twice continuously
differentiable. -/
theorem Compatible.complexLaplacian_sub {u v : X → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 v x) :
    complexLaplacian E κ (u - v) x = complexLaplacian E κ u x - complexLaplacian E κ v x := by
  have hneg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (-v) x := hv.neg
  rw [sub_eq_add_neg u v, hκ.complexLaplacian_add hu hneg, hκ.complexLaplacian_neg hv,
    sub_eq_add_neg]

end SmoothTwoForm

end TauCeti
