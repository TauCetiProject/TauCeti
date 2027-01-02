/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# The Witten deformation of the de Rham complex

For a smooth function `f` on a manifold `M` and a real parameter `t`, Witten's deformation of the
exterior derivative is the conjugate

`d_t = e^{-t f} ∘ d ∘ e^{t f}`

of `d` by multiplication with the positive function `e^{t f}`. By the Leibniz rule it is the
local operator `d_t φ = dφ + t df ∧ φ` (`TauCeti.wittenExtDerivₗ_apply`), that is
`d_t = d + t ε_f` for exterior multiplication `ε_f = df ∧ ·` by the differential of `f`
(`TauCeti.SmoothForm.extDerivWedgeₗ`, `TauCeti.wittenExtDerivₗ_eq_add_smul`), which at `t = 0` is
`d`. Since it is conjugate to `d`,
it squares to zero, and the smooth forms with `d_t` form a cochain complex, the *Witten complex*.
Multiplication by `e^{t f}` is an isomorphism from the Witten complex onto the de Rham complex
(`TauCeti.wittenComplexIso`), so the cohomology of `d_t` is de Rham cohomology for every `t`
(`TauCeti.wittenCohomologyIso`).

The point of the deformation is analytic. Once a Riemannian metric is chosen, the Laplacian
`d_t d_t^* + d_t^* d_t` of `d_t` is the Witten Laplacian, whose low-lying spectrum concentrates
near the critical points of a Morse function `f` as `t → ∞`; together with the isomorphism above,
this recovers the Morse inequalities and compares de Rham cohomology with Morse cohomology. The
metric, adjoint and spectral analysis are not treated here.

In degree zero, `d_t g = 0` exactly when `e^{t f} g` is locally constant
(`TauCeti.wittenExtDerivₗ_apply_eq_zero_iff_isLocallyConstant`). In particular `d_t` annihilates
`e^{-t f}` (`TauCeti.wittenExtDerivₗ_expSMulEquiv_neg_ofFunction_one`), and on a preconnected
manifold its kernel on functions consists of the constant multiples of `e^{-t f}`
(`TauCeti.wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul`); for `f = x²` on the line
and `t > 0` this is the Gaussian `e^{-t x²}`, which for the standard Euclidean metric is the ground
state of the harmonic oscillator obtained from the Witten Laplacian at a nondegenerate minimum.

## Main definitions

* `TauCeti.expSMulEquiv f t k`: multiplication of smooth `k`-forms by `e^{t f}`.
* `TauCeti.wittenExtDerivₗ f t k`: the Witten deformation `d_t` of the exterior derivative.
* `TauCeti.wittenComplex f t`: the cochain complex of smooth forms with differential `d_t`.
* `TauCeti.compactlySupportedForms.wittenExtDerivₗ f t k`: `d_t` on compactly supported forms.

## Main results

* `TauCeti.mextDeriv_exp_mul_smul`: `d (e^{t f} φ) = e^{t f} (dφ + t df ∧ φ)` for rough forms.
* `TauCeti.wittenExtDerivₗ_apply`: `d_t φ = dφ + t df ∧ φ`.
* `TauCeti.wittenExtDerivₗ_eq_add_smul`: `d_t = d + t ε_f` as linear maps.
* `TauCeti.expSMulEquiv_expSMulEquiv_of_forall_add_eq`: multiplications by exponentials compose.
* `TauCeti.wittenExtDerivₗ_expSMulEquiv_of_forall_add_eq`: if `t f + r g = s h`, multiplication by
  `e^{r g}` carries `d_s` for `h` to `d_t` for `f`.
* `ContMDiffMap.wittenExtDerivₗ_expSMulEquiv_neg`: conjugation by `e^{-t g}` turns `d_t` for `f`
  into `d_t` for `f - g`.
* `TauCeti.wittenExtDerivₗ_comp_wittenExtDerivₗ`, `TauCeti.wittenExtDerivₗ_wittenExtDerivₗ`:
  `d_t ∘ d_t = 0`.
* `TauCeti.wittenExtDerivₗ_eq_zero_of_finrank_le`: `d_t` vanishes from the top degree on.
* `TauCeti.wittenComplexIso`: multiplication by `e^{t f}` identifies the Witten complex with the
  de Rham complex.
* `TauCeti.wittenCohomologyIso`: the cohomology of `d_t` is de Rham cohomology.
* `ContMDiffMap.wittenExtDerivₗ_expSMulEquiv_sub`: multiplication by `e^{(s - t) f}` carries `d_s`
  to `d_t`.
* `TauCeti.exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms`: `α` is `d_t`-exact
  exactly when `e^{t f} α` is exact.
* `TauCeti.expSMulEquiv_mem_closedForms_iff`: `e^{t f} α` is closed exactly when `d_t α = 0`.
* `TauCeti.wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul`: on a preconnected manifold,
  `d_t g = 0` exactly when `g` is a constant multiple of `e^{-t f}`.
* `TauCeti.tsupport_expSMulEquiv`, `TauCeti.tsupport_wittenExtDerivₗ_subset`: multiplication by
  `e^{t f}` does not change supports and `d_t` does not enlarge them.
* `TauCeti.expSMulEquiv_mem_compactlySupportedForms_iff`,
  `TauCeti.wittenExtDerivₗ_mem_compactlySupportedForms`: multiplication by `e^{t f}` and `d_t`
  preserve compact support.
* `TauCeti.expSMulEquiv_mpullback`, `TauCeti.wittenExtDerivₗ_mpullback`: pullback along a smooth
  map `φ` carries multiplication by `e^{t f}` and `d_t` for `f` to those for `f ∘ φ`.
* `TauCeti.mpullback_expSMulEquiv_apply`: the value of the pullback of `e^{t f} α` is
  `e^{t f(φ x)}` times that of the pullback of `α`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2 (the deformed differential `d_t = e^{-tf} d e^{tf}` and its cohomology).
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
-/

public section

noncomputable section

open CategoryTheory Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

section RoughForm

variable [IsManifold I 1 M]

/-- **Conjugating the exterior derivative by `e^{t f}`.** At a point where `f` and the rough
form `φ` are differentiable, `d (e^{t f} φ) = e^{t f} (dφ + t df ∧ φ)`. The degree `0 + 1 + k` of
`df ∧ φ` is identified with `k + 1` by `Fin.cast`. -/
theorem mextDeriv_exp_mul_smul {f : M → ℝ} {φ : RoughForm I M ℝ k} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (φ y)) x)
    (t : ℝ) (v : Fin (k + 1) → TangentSpace I x) :
    mextDeriv (fun y ↦ Real.exp (t * f y) • φ y) x v =
      Real.exp (t * f x) * (mextDeriv φ x v +
        t * (mextDeriv (RoughForm.ofFunction I f)).wedge φ x
          (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega))) := by
  have hderiv : HasDerivAt (fun s ↦ Real.exp (t * s)) (Real.exp (t * f x) * t) (f x) := by
    simpa using ((hasDerivAt_id (f x)).const_mul t).exp
  have hexp : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ Real.exp (t * f y)) x :=
    (hderiv.differentiableAt.comp_mdifferentiableAt hf :)
  rw [mextDeriv_fun_smul hexp hφ v]
  simp only [RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    mextDeriv_ofFunction_comp_of_hasDerivAt hf hderiv,
    ContinuousAlternatingMap.pairedWedge_smul_left, _root_.smul_apply,
    smul_eq_mul]
  ring

end RoughForm

section SmoothForm

section Gauge

variable [IsManifold I 1 M]

variable (k) in
/-- Multiplication of smooth `k`-forms by the positive function `e^{t f}`, a linear automorphism
whose inverse is multiplication by `e^{-t f}`. -/
def expSMulEquiv (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) : SmoothForm I M ℝ k ≃ₗ[ℝ] SmoothForm I M ℝ k where
  toLinearMap := SmoothForm.funSMulₗ (ContMDiffMap.expMul f t)
  invFun := SmoothForm.funSMulₗ (ContMDiffMap.expMul f (-t))
  left_inv φ := Subtype.ext <| funext fun x ↦ by
    simp only [LinearMap.toFun_eq_coe, SmoothForm.coe_funSMulₗ, smul_smul,
      mul_comm (ContMDiffMap.expMul f (-t) x), ContMDiffMap.expMul_mul_expMul_neg, one_smul]
  right_inv φ := Subtype.ext <| funext fun x ↦ by
    simp only [LinearMap.toFun_eq_coe, SmoothForm.coe_funSMulₗ, smul_smul,
      ContMDiffMap.expMul_mul_expMul_neg, one_smul]

/-- The rough form underlying `e^{t f} φ` is the pointwise product. -/
@[simp]
theorem coe_expSMulEquiv (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (φ : SmoothForm I M ℝ k) :
    (expSMulEquiv k f t φ : RoughForm I M ℝ k) = fun x ↦ Real.exp (t * f x) • φ.val x := by
  simp [expSMulEquiv, ContMDiffMap.expMul_apply]

/-- Multiplication by `e^{t f}` is `SmoothForm.funSMulₗ` of the smooth function `e^{t f}`. -/
theorem expSMulEquiv_eq_funSMulₗ (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) :
    (expSMulEquiv k f t : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k) =
      SmoothForm.funSMulₗ (ContMDiffMap.expMul f t) :=
  (rfl)

/-- The inverse of multiplication by `e^{t f}` is multiplication by `e^{-t f}`. -/
@[simp]
theorem expSMulEquiv_symm (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) :
    (expSMulEquiv k f t).symm = expSMulEquiv k f (-t) :=
  LinearEquiv.ext fun _ ↦ rfl

/-- At `t = 0`, multiplication by `e^{t f}` is the identity. -/
@[simp]
theorem expSMulEquiv_zero (f : C^∞⟮I, M; ℝ⟯) : expSMulEquiv k f 0 = LinearEquiv.refl ℝ _ :=
  LinearEquiv.ext fun φ ↦ Subtype.ext <| by simp

/-- Multiplications by `e^{s f}` and `e^{t g}` compose to multiplication by `e^{r h}`, if
`s f + t g = r h`. -/
theorem expSMulEquiv_expSMulEquiv_of_forall_add_eq {f g h : C^∞⟮I, M; ℝ⟯} {s t r : ℝ}
    (hfg : ∀ x, s * f x + t * g x = r * h x) (φ : SmoothForm I M ℝ k) :
    expSMulEquiv k f s (expSMulEquiv k g t φ) = expSMulEquiv k h r φ :=
  Subtype.ext <| funext fun x ↦ by
    simp only [coe_expSMulEquiv, smul_smul, ← Real.exp_add, hfg]

end Gauge

variable [IsManifold I 2 M]

/-- **The Witten deformation of the exterior derivative**, `d_t = e^{-t f} ∘ d ∘ e^{t f}`, as a
linear map from smooth `k`-forms to smooth `(k + 1)`-forms. It is the local operator
`d_t φ = dφ + t df ∧ φ` (`TauCeti.wittenExtDerivₗ_apply`). -/
def wittenExtDerivₗ (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 1) :=
  (expSMulEquiv (k + 1) f (-t)).toLinearMap ∘ₗ mextDerivₗ I k ∘ₗ (expSMulEquiv k f t).toLinearMap

/-- The defining conjugation formula `d_t φ = e^{-t f} d (e^{t f} φ)`. -/
theorem wittenExtDerivₗ_def (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (φ : SmoothForm I M ℝ k) :
    wittenExtDerivₗ f t k φ = expSMulEquiv (k + 1) f (-t) (mextDerivₗ I k (expSMulEquiv k f t φ)) :=
  (rfl)

/-- **Multiplication by `e^{t f}` intertwines `d_t` with `d`:** `e^{t f} d_t φ = d (e^{t f} φ)`. -/
theorem expSMulEquiv_wittenExtDerivₗ (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (φ : SmoothForm I M ℝ k) :
    expSMulEquiv (k + 1) f t (wittenExtDerivₗ f t k φ) =
      mextDerivₗ I k (expSMulEquiv k f t φ) := by
  rw [wittenExtDerivₗ_def, ← expSMulEquiv_symm, LinearEquiv.apply_symm_apply]

/-- **Multiplication by an exponential intertwines Witten differentials**: if `t f + r g = s h`,
then multiplication by `e^{r g}` carries the Witten differential of `h` with parameter `s` to that
of `f` with parameter `t`, `d_{f,t} (e^{r g} φ) = e^{r g} d_{h,s} φ`. -/
theorem wittenExtDerivₗ_expSMulEquiv_of_forall_add_eq {f g h : C^∞⟮I, M; ℝ⟯} {t r s : ℝ}
    (hfg : ∀ x, t * f x + r * g x = s * h x) (φ : SmoothForm I M ℝ k) :
    wittenExtDerivₗ f t k (expSMulEquiv k g r φ) =
      expSMulEquiv (k + 1) g r (wittenExtDerivₗ h s k φ) := by
  refine (expSMulEquiv (k + 1) f t).injective ?_
  rw [expSMulEquiv_wittenExtDerivₗ, expSMulEquiv_expSMulEquiv_of_forall_add_eq hfg,
    expSMulEquiv_expSMulEquiv_of_forall_add_eq hfg, expSMulEquiv_wittenExtDerivₗ]

/-- Conjugation by `e^{-t g}` turns the Witten differential of `f` into that of `f - g`:
`d_{f,t} (e^{-t g} φ) = e^{-t g} d_{f-g,t} φ`. -/
theorem _root_.ContMDiffMap.wittenExtDerivₗ_expSMulEquiv_neg (f g : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (φ : SmoothForm I M ℝ k) :
    wittenExtDerivₗ f t k (expSMulEquiv k g (-t) φ) =
      expSMulEquiv (k + 1) g (-t) (wittenExtDerivₗ (f - g) t k φ) :=
  wittenExtDerivₗ_expSMulEquiv_of_forall_add_eq (fun x ↦ by
    rw [ContMDiffMap.coe_sub, Pi.sub_apply]
    ring) φ

/-- **Change of parameter**: multiplication by `e^{(s - t) f}` carries the Witten differential `d_s`
to `d_t`. -/
theorem _root_.ContMDiffMap.wittenExtDerivₗ_expSMulEquiv_sub (f : C^∞⟮I, M; ℝ⟯) (s t : ℝ)
    (φ : SmoothForm I M ℝ k) :
    wittenExtDerivₗ f t k (expSMulEquiv k f (s - t) φ) =
      expSMulEquiv (k + 1) f (s - t) (wittenExtDerivₗ f s k φ) :=
  wittenExtDerivₗ_expSMulEquiv_of_forall_add_eq (fun x ↦ by ring) φ

/-- **Witten-exact forms are the `e^{-t f}`-multiples of exact forms**: a `(k + 1)`-form `α` is
`d_t g` for some `k`-form `g` exactly when `e^{t f} α` is exact. -/
theorem exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (α : SmoothForm I M ℝ (k + 1)) :
    (∃ g, wittenExtDerivₗ f t k g = α) ↔ expSMulEquiv (k + 1) f t α ∈ exactForms I M (k + 1) := by
  rw [exactForms_succ]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, (expSMulEquiv_wittenExtDerivₗ f t g).symm⟩
  · rintro ⟨h, hh⟩
    refine ⟨expSMulEquiv k f (-t) h, (expSMulEquiv (k + 1) f t).injective ?_⟩
    rw [expSMulEquiv_wittenExtDerivₗ, ← expSMulEquiv_symm, LinearEquiv.apply_symm_apply, hh]

/-- **Witten-closed forms are the `e^{-t f}`-multiples of closed forms**: `e^{t f} α` is closed
exactly when `d_t α = 0`. -/
theorem expSMulEquiv_mem_closedForms_iff (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (α : SmoothForm I M ℝ k) :
    expSMulEquiv k f t α ∈ closedForms I M k ↔ wittenExtDerivₗ f t k α = 0 := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, ← expSMulEquiv_wittenExtDerivₗ,
    LinearEquiv.map_eq_zero_iff]

/-- **The Witten differential is the local operator `d_t φ = dφ + t df ∧ φ`.** The degree
`0 + 1 + k` of `df ∧ φ` is identified with `k + 1` by `Fin.cast`. -/
theorem wittenExtDerivₗ_apply (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (φ : SmoothForm I M ℝ k) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    (wittenExtDerivₗ f t k φ).val x v =
      mextDeriv φ.val x v + t * (mextDeriv (RoughForm.ofFunction I f)).wedge φ.val x
        (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) := by
  simp only [wittenExtDerivₗ_def, coe_expSMulEquiv, mextDerivₗ_apply,
    _root_.smul_apply, smul_eq_mul]
  rw [mextDeriv_exp_mul_smul (f.contMDiff.mdifferentiableAt (by simp)) (φ.mdifferentiableAt x),
    ← mul_assoc, ← Real.exp_add]
  simp

/-- **`d_t = d + t df ∧ ·` as an identity of linear maps**, where `df ∧ ·` is exterior
multiplication by the differential of `f` (`TauCeti.SmoothForm.extDerivWedgeₗ`). -/
theorem wittenExtDerivₗ_eq_add_smul (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ) :
    wittenExtDerivₗ f t k = mextDerivₗ I k + t • SmoothForm.extDerivWedgeₗ f k := by
  ext φ : 1
  apply Subtype.ext
  funext x
  ext v
  simp only [wittenExtDerivₗ_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    SmoothForm.extDerivWedgeₗ_apply, mextDerivₗ_apply]

/-- At `t = 0` the Witten differential is the exterior derivative. -/
@[simp]
theorem wittenExtDerivₗ_zero (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    wittenExtDerivₗ f 0 k = mextDerivₗ I k := by
  ext φ : 1
  apply Subtype.ext
  funext x
  ext v
  rw [wittenExtDerivₗ_apply, zero_mul, add_zero, mextDerivₗ_apply]

/-- **The Witten differential vanishes from the top degree on**: `d_t = 0` on `k`-forms when `k` is
at least the dimension of the model space, since there are no nonzero `(k + 1)`-forms. -/
theorem wittenExtDerivₗ_eq_zero_of_finrank_le [FiniteDimensional ℝ E]
    (hk : Module.finrank ℝ E ≤ k) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) : wittenExtDerivₗ f t k = 0 :=
  LinearMap.ext fun _ ↦ SmoothForm.eq_zero_of_finrank_lt (Nat.lt_succ_of_le hk) _

/-- **The Witten differential squares to zero.** -/
@[simp]
theorem wittenExtDerivₗ_comp_wittenExtDerivₗ (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ) :
    wittenExtDerivₗ f t (k + 1) ∘ₗ wittenExtDerivₗ f t k = 0 := by
  ext φ : 1
  rw [LinearMap.comp_apply, LinearMap.zero_apply, wittenExtDerivₗ_def (k := k + 1),
    expSMulEquiv_wittenExtDerivₗ, ← LinearMap.comp_apply (mextDerivₗ I (k + 1)),
    mextDerivₗ_comp_mextDerivₗ, LinearMap.zero_apply, map_zero]

/-- **The Witten differential squares to zero**, applied to a form: `d_t (d_t φ) = 0`. -/
@[simp]
theorem wittenExtDerivₗ_wittenExtDerivₗ (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ)
    (φ : SmoothForm I M ℝ k) : wittenExtDerivₗ f t (k + 1) (wittenExtDerivₗ f t k φ) = 0 :=
  LinearMap.congr_fun (wittenExtDerivₗ_comp_wittenExtDerivₗ f t k) φ

variable (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)

/-- **The Witten complex**: smooth real forms with the deformed differential `d_t`. -/
def wittenComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of ℝ (SmoothForm I M ℝ k))
    (fun k ↦ ModuleCat.ofHom (wittenExtDerivₗ f t k))
    (fun k ↦ ModuleCat.hom_ext (wittenExtDerivₗ_comp_wittenExtDerivₗ f t k))

/-- The canonical identification of the degree-`k` object of the Witten complex with smooth
`k`-forms. -/
def wittenComplexXIso (k : ℕ) :
    (wittenComplex f t).X k ≅ ModuleCat.of ℝ (SmoothForm I M ℝ k) := by
  unfold wittenComplex
  exact Iso.refl _

/-- Under the canonical identifications of the objects, the differential of the Witten complex is
the Witten differential. -/
@[reassoc]
theorem wittenComplex_d (k : ℕ) :
    (wittenComplex f t).d k (k + 1) ≫ (wittenComplexXIso f t (k + 1)).hom =
      (wittenComplexXIso f t k).hom ≫ ModuleCat.ofHom (wittenExtDerivₗ f t k) := by
  dsimp +instances [wittenComplexXIso, wittenComplex]
  simp

/-- The differential of the Witten complex, evaluated on an element. -/
theorem wittenComplex_d_apply (k : ℕ) (φ : (wittenComplex f t).X k) :
    (wittenComplex f t).d k (k + 1) φ =
      (wittenComplexXIso f t (k + 1)).inv
        (wittenExtDerivₗ f t k ((wittenComplexXIso f t k).hom φ)) := by
  rw [(Iso.eq_comp_inv _).mpr (wittenComplex_d f t k), ModuleCat.comp_apply,
    ModuleCat.comp_apply, ConcreteCategory.hom_ofHom]

/-- **Multiplication by `e^{t f}` identifies the Witten complex with the de Rham complex.** In
degree `k` the isomorphism is `expSMulEquiv k f t` (`TauCeti.wittenComplexIso_hom_f`). -/
def wittenComplexIso : wittenComplex f t ≅ deRhamComplex I M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ wittenComplexXIso f t k ≪≫ (expSMulEquiv k f t).toModuleIso ≪≫
      (deRhamComplexXIso I k).symm) <| by
    rintro k _ rfl
    have hcomm : (expSMulEquiv k f t).toModuleIso.hom ≫ ModuleCat.ofHom (mextDerivₗ I k) =
        ModuleCat.ofHom (wittenExtDerivₗ f t k) ≫ (expSMulEquiv (k + 1) f t).toModuleIso.hom := by
      ext φ : 2
      exact (expSMulEquiv_wittenExtDerivₗ f t φ).symm
    rw [(Iso.eq_comp_inv _).mpr (deRhamComplex_d I (M := M) k),
      (Iso.eq_comp_inv _).mpr (wittenComplex_d f t k)]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hcomm]

/-- In each degree, the isomorphism of the Witten complex with the de Rham complex is
multiplication by `e^{t f}`. -/
@[reassoc]
theorem wittenComplexIso_hom_f (k : ℕ) :
    (wittenComplexIso f t).hom.f k ≫ (deRhamComplexXIso I k).hom =
      (wittenComplexXIso f t k).hom ≫ ModuleCat.ofHom (expSMulEquiv k f t).toLinearMap := by
  simp [wittenComplexIso]

/-- The isomorphism of the Witten complex with the de Rham complex, evaluated on an element: it is
multiplication by `e^{t f}`. -/
theorem wittenComplexIso_hom_f_apply (k : ℕ) (x : (wittenComplex f t).X k) :
    (deRhamComplexXIso I k).hom ((wittenComplexIso f t).hom.f k x) =
      expSMulEquiv k f t ((wittenComplexXIso f t k).hom x) := by
  rw [← ModuleCat.comp_apply, wittenComplexIso_hom_f, ModuleCat.comp_apply,
    ConcreteCategory.hom_ofHom, LinearEquiv.coe_toLinearMap]

/-- **The cohomology of the Witten differential is de Rham cohomology**, for every smooth
function `f` and every parameter `t`. -/
def wittenCohomologyIso (k : ℕ) :
    (wittenComplex f t).homology k ≅ (deRhamComplex I M).homology k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (wittenComplexIso f t)

variable {f t}

/-- **In degree zero, `d_t g = 0` exactly when `e^{t f} g` is locally constant.** Thus the kernel of
`d_t` on functions consists of the locally constant multiples of `e^{-t f}`. -/
theorem wittenExtDerivₗ_apply_eq_zero_iff_isLocallyConstant (g : SmoothForm I M ℝ 0) :
    wittenExtDerivₗ f t 0 g = 0 ↔ IsLocallyConstant fun x ↦ Real.exp (t * f x) * g.val x 0 := by
  rw [← (expSMulEquiv 1 f t).map_eq_zero_iff, expSMulEquiv_wittenExtDerivₗ,
    ← mem_closedForms_iff_mextDerivₗ_eq_zero, mem_closedForms_zero_iff, coe_expSMulEquiv]
  simp only [_root_.smul_apply, smul_eq_mul]

/-- **`e^{-t f}` is annihilated by the Witten differential**: `d_t (e^{-t f} · 1) = 0`. For
`f = x²` on the line, with its nondegenerate minimum at `0`, and `t > 0`, this is the Gaussian
`e^{-t x²}`. -/
theorem wittenExtDerivₗ_expSMulEquiv_neg_ofFunction_one :
    wittenExtDerivₗ f t 0 (expSMulEquiv 0 f (-t) (SmoothForm.ofFunction (ContMDiffMap.const 1))) =
      0 := by
  rw [wittenExtDerivₗ_apply_eq_zero_iff_isLocallyConstant, coe_expSMulEquiv]
  simp only [_root_.smul_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, ContMDiffMap.const_apply, smul_eq_mul, mul_one, ← Real.exp_add,
    neg_mul, add_neg_cancel, Real.exp_zero]
  exact IsLocallyConstant.const 1

/-- **On a preconnected manifold, the kernel of `d_t` on functions is spanned by `e^{-t f}`**:
`d_t g = 0` exactly when `g` is a constant multiple of `e^{-t f}`. -/
theorem wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul [PreconnectedSpace M]
    (g : SmoothForm I M ℝ 0) :
    wittenExtDerivₗ f t 0 g = 0 ↔
      ∃ c : ℝ, g = c • expSMulEquiv 0 f (-t) (SmoothForm.ofFunction (ContMDiffMap.const 1)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- `e^{t f} g` is locally constant, hence constant on the preconnected `M`.
    obtain ⟨c, hc⟩ := ((wittenExtDerivₗ_apply_eq_zero_iff_isLocallyConstant g).1 h).exists_eq_const
    refine ⟨c, Subtype.ext <| funext fun x ↦ ?_⟩
    ext v
    rw [Subsingleton.elim v 0, show c = Real.exp (t * f x) * g.val x 0 from (congrFun hc x).symm]
    simp only [Submodule.coe_smul, Pi.smul_apply, coe_expSMulEquiv,
      _root_.smul_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
      ContMDiffMap.const_apply, smul_eq_mul, mul_one]
    rw [mul_right_comm, ← Real.exp_add]
    simp
  · rintro ⟨c, rfl⟩
    rw [map_smul, wittenExtDerivₗ_expSMulEquiv_neg_ofFunction_one, smul_zero]

end SmoothForm

section Support

variable [IsManifold I 1 M] {k : ℕ}

/-- Multiplication by the positive function `e^{t f}` does not change the support of a form. -/
theorem tsupport_expSMulEquiv (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (φ : SmoothForm I M ℝ k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (expSMulEquiv k f t φ).val =
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ.val := by
  have hsupp : Function.support (M := E [⋀^Fin k]→L[ℝ] ℝ) (expSMulEquiv k f t φ).val =
      Function.support (M := E [⋀^Fin k]→L[ℝ] ℝ) φ.val := by
    ext x
    simp [RoughForm.mem_support_iff, (Real.exp_pos _).ne']
  simp only [_root_.tsupport, hsupp]

/-- Multiplication by `e^{t f}` preserves compact support. -/
theorem expSMulEquiv_mem_compactlySupportedForms_iff (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    {φ : SmoothForm I M ℝ k} :
    expSMulEquiv k f t φ ∈ compactlySupportedForms I M k ↔ φ ∈ compactlySupportedForms I M k := by
  rw [mem_compactlySupportedForms, mem_compactlySupportedForms, tsupport_expSMulEquiv]

end Support

section WittenSupport

variable [IsManifold I 2 M] {k : ℕ}

/-- The Witten differential does not enlarge supports. -/
theorem tsupport_wittenExtDerivₗ_subset (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (φ : SmoothForm I M ℝ k) :
    _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (wittenExtDerivₗ f t k φ).val ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ.val := by
  rw [wittenExtDerivₗ_def, tsupport_expSMulEquiv, mextDerivₗ_apply, ← tsupport_expSMulEquiv f t φ]
  exact RoughForm.tsupport_mextDeriv_subset _

/-- The Witten differential of a compactly supported form is compactly supported. -/
theorem wittenExtDerivₗ_mem_compactlySupportedForms (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) {φ : SmoothForm I M ℝ k} (hφ : φ ∈ compactlySupportedForms I M k) :
    wittenExtDerivₗ f t k φ ∈ compactlySupportedForms I M (k + 1) := by
  rw [wittenExtDerivₗ_def, expSMulEquiv_mem_compactlySupportedForms_iff]
  exact mextDerivₗ_mem_compactlySupportedForms I
    ((expSMulEquiv_mem_compactlySupportedForms_iff f t).2 hφ)

namespace compactlySupportedForms

/-- The Witten differential `d_t` of compactly supported smooth forms, which does not enlarge
supports. -/
def wittenExtDerivₗ (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ) :
    compactlySupportedForms I M k →ₗ[ℝ] compactlySupportedForms I M (k + 1) :=
  (TauCeti.wittenExtDerivₗ f t k).restrict fun _ ↦ wittenExtDerivₗ_mem_compactlySupportedForms f t

/-- The Witten differential of a compactly supported form is its Witten differential as a smooth
form. -/
@[simp]
theorem coe_wittenExtDerivₗ (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ)
    (φ : compactlySupportedForms I M k) :
    (wittenExtDerivₗ f t k φ : SmoothForm I M ℝ (k + 1)) = TauCeti.wittenExtDerivₗ f t k φ :=
  (rfl)

/-- At `t = 0` the Witten differential of compactly supported forms is the exterior derivative. -/
@[simp]
theorem wittenExtDerivₗ_zero (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    wittenExtDerivₗ f 0 k = mextDerivₗ I M k := by
  ext φ : 2
  simp

/-- Successive Witten differentials of compactly supported forms compose to zero. -/
@[simp]
theorem wittenExtDerivₗ_comp_wittenExtDerivₗ (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (k : ℕ) :
    wittenExtDerivₗ f t (k + 1) ∘ₗ wittenExtDerivₗ f t k = 0 := by
  ext φ : 2
  simp

end compactlySupportedForms

end WittenSupport

/-! ### Naturality under pullback -/

section Pullback

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {k : ℕ}

/-- Pullback along a smooth map `φ` carries multiplication by `e^{t f}` to multiplication by
`e^{t (f ∘ φ)}`: `e^{t (f ∘ φ)} φ^* α = φ^* (e^{t f} α)`. -/
theorem expSMulEquiv_mpullback [IsManifold I 1 M] [IsManifold I' 1 M'] {φ : M → M'}
    (hφ : ContMDiff I I' ∞ φ) (f : C^∞⟮I', M'; ℝ⟯) (t : ℝ) (α : SmoothForm I' M' ℝ k) :
    expSMulEquiv k (f.comp ⟨φ, hφ⟩) t (SmoothForm.mpullback φ hφ α) =
      SmoothForm.mpullback φ hφ (expSMulEquiv k f t α) := by
  have hcomp (x : M) : f.comp ⟨φ, hφ⟩ x = f (φ x) := ContMDiffMap.comp_apply f ⟨φ, hφ⟩ x
  apply Subtype.ext
  funext x
  ext v
  simp [coe_expSMulEquiv, hcomp]

/-- The value of the pullback of `e^{t f} α` along any map `φ`:
`(φ^* (e^{t f} α))_x(v) = e^{t f(φ x)} (φ^* α)_x(v)`. -/
theorem mpullback_expSMulEquiv_apply [IsManifold I' 1 M'] (φ : M → M') (f : C^∞⟮I', M'; ℝ⟯)
    (t : ℝ) (α : SmoothForm I' M' ℝ k) (x : M) (v : Fin k → TangentSpace I x) :
    mpullback I I' φ (expSMulEquiv k f t α).val x v =
      Real.exp (t * f (φ x)) * mpullback I I' φ α.val x v := by
  rw [coe_expSMulEquiv, mpullback_fun_smul, smul_apply, smul_eq_mul]

/-- Pullback along a smooth map `φ` carries the Witten differential `d_t` of `f` to that of
`f ∘ φ`: `d_t^{f ∘ φ} φ^* α = φ^* d_t^f α`. -/
theorem wittenExtDerivₗ_mpullback [IsManifold I 2 M] [IsManifold I' 2 M'] {φ : M → M'}
    (hφ : ContMDiff I I' ∞ φ) (f : C^∞⟮I', M'; ℝ⟯) (t : ℝ) (α : SmoothForm I' M' ℝ k) :
    wittenExtDerivₗ (f.comp ⟨φ, hφ⟩) t k (SmoothForm.mpullback φ hφ α) =
      SmoothForm.mpullback φ hφ (wittenExtDerivₗ f t k α) := by
  rw [wittenExtDerivₗ_def, wittenExtDerivₗ_def, expSMulEquiv_mpullback,
    SmoothForm.mextDerivₗ_mpullback, expSMulEquiv_mpullback]

end Pullback

end TauCeti
