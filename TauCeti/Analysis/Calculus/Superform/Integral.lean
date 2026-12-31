/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Superform.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
public import TauCeti.LinearAlgebra.Basis.Fin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Topology.Algebra.ContinuousAffineMap

/-!
# The integral of a superform

Let `E` be a real vector space with a basis `b` of `r` elements, and `x₁, …, x_r` the coordinates
of `b`. A superform of top bidegree `(r, r)` is `f d'x₁ ∧ d''x₁ ∧ ⋯ ∧ d'x_r ∧ d''x_r` for a function
`f`, and its integral is `∫ f dx`. The coefficient `f` is the value of the superform on the
*interleaved basis* `(b₁, 0), (0, b₁), …, (b_r, 0), (0, b_r)` of `E × E`
(`Module.Basis.interleave`), and `dx` is the Haar measure of `b`. This is the normalization of
Chambert-Loir–Ducros and Gubler; the one of Lagerberg, who takes the coefficient of
`d'x₁ ∧ ⋯ ∧ d'x_r ∧ d''x₁ ∧ ⋯ ∧ d''x_r`, differs from it by the sign `(-1) ^ (r (r - 1) / 2)`.

Under a linear change of coordinates `A` the coefficient of a superform is multiplied by `(det A)²`,
and not by `det A` as for a differential form. So no orientation of `E` is needed: the integral
satisfies `∫ f^* α = |det f| ∫ α`, and it depends on the basis only through the absolute value of
the determinant, that is through the Haar measure of the basis.

## Main definitions

* `Module.Basis.superformIntegral`: the integral of a superform of degree `r * 2` on a space with a
  basis of `r` elements.

## Main results

* `Module.Basis.superformIntegral_smul_continuousDet`: the integral of
  `f d'x₁ ∧ d''x₁ ∧ ⋯ ∧ d'x_r ∧ d''x_r` is `∫ f dx`.
* `Module.Basis.superformIntegral_add`, `Module.Basis.superformIntegral_smul`: linearity on
  superforms with integrable coefficients. The coefficient of a continuous superform with compact
  support is integrable (`Module.Basis.integrable_apply_interleave`).
* `Module.Basis.superformIntegral_superformPullback`: the change of variables along an affine map
  between two spaces, and `Module.Basis.superformIntegral_superformPullback_self` for a map from a
  space to itself.
* `Module.Basis.apply_interleave_eq_zero_of_mem_bidegree`: a form of bidegree other than `(r, r)`
  vanishes on the interleaved basis, so it does not contribute to the integral.
* `Module.Basis.superformIntegral_eq_abs_det_smul`: the dependence on the basis.
* `Module.Basis.superformIntegral_extDerivAlong_eq_zero`: Stokes' theorem, `∫ d'β = 0` and
  `∫ d''β = 0` for a `C¹` superform `β` with compact support.
* `Module.Basis.superformIntegral_pairedWedge_extDerivAlong`: integration by parts for `d'` and
  `d''`, for a `C¹` superform with compact support and one that is `C¹` near this support.

## References

* W. Gubler, *Forms and currents on the analytification of an algebraic variety (after
  Chambert-Loir and Ducros)*, in: Nonarchimedean and Tropical Geometry, Springer, 2016, 2.4.
* A. Lagerberg, *Super currents and tropical geometry*, Math. Z. 270 (2012), Definition 1.6.
* A. Mihatsch, *δ-forms on Lubin–Tate space*, arXiv:2112.10018, §2.
-/

public section

noncomputable section

open ContinuousAlternatingMap MeasureTheory TauCeti
open scoped Finset

namespace Module.Basis

/-- The coefficient, for a basis `b'` of `E'`, of the pullback of a superform of top degree along an
affine map `f : E' → E` is the square of the determinant of `f` in the bases `b'` and `b` times the
coefficient of the superform for the basis `b` of `E`. -/
theorem superformPullback_apply_interleave {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {r n : ℕ} (b : Basis (Fin r) 𝕜 E) (h : r * 2 = n)
    (b' : Basis (Fin r) 𝕜 E') (f : E' →ᴬ[𝕜] E) (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) (x : E') :
    f.superformPullback α x (b'.interleave h) =
      b.det (f.contLinear ∘ b') ^ 2 • α (f x) (b.interleave h) := by
  have : FiniteDimensional 𝕜 E := b.finiteDimensional_of_finite
  -- In terms of the map `e : E → E'` with `e ∘ b = b'`, this is a pullback along `f' ∘ e`.
  let e : E ≃ₗ[𝕜] E' := b.equiv b' (Equiv.refl _)
  have he : b.map e = b' := by simp [e]
  let A : E →ₗ[𝕜] E := (f.contLinear : E' →ₗ[𝕜] E) ∘ₗ e
  have hdet : A.det = b.det (f.contLinear ∘ b') :=
    (b'.det_comp_basis b (f.contLinear : E' →ₗ[𝕜] E)).symm
  have key := congr($((α (f x)).toAlternatingMap.compLinearMap_eq_det_smul (b.interleave h)
    (A.prodMap A)) (b.interleave h))
  rw [← hdet, ← he, interleave_map]
  simpa [A, Function.comp_def, Prod.map, sq, LinearMap.det_prodMap] using key

/-- A form on `E × E` of bidegree other than `(r, r)` vanishes on the interleaved basis of a basis
of `E` with `r` elements, which consists of `r` vectors of `E × 0` and `r` vectors of `0 × E`. -/
theorem apply_interleave_eq_zero_of_mem_bidegree {R E F : Type*} [CommSemiring R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E] [AddCommMonoid F] [Module R F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul R F] {r n p q : ℕ}
    (b : Basis (Fin r) R E) (h : r * 2 = n) {φ : (E × E) [⋀^Fin n]→L[R] F}
    (hφ : φ ∈ bidegree R E E F (Fin n) p q)
    (hpq : ¬(p = r ∧ q = r)) : φ (b.interleave h) = 0 := by
  let e (i : Fin n) : Fin r × Fin 2 := finProdFinEquiv.symm (Fin.cast h.symm i)
  let s : Finset (Fin n) := Finset.univ.image fun j ↦ Fin.cast h (finProdFinEquiv (j, 0))
  have hs : #s = r := by
    rw [Finset.card_image_of_injective _ fun i j hij ↦ by simpa using hij, Finset.card_univ,
      Fintype.card_fin]
  have hb : ⇑(b.interleave h) = s.piecewise (fun i ↦ (b (e i).1, 0)) fun i ↦ (0, b (e i).1) := by
    funext i
    obtain ⟨⟨j, c⟩, rfl⟩ := ((finProdFinEquiv (m := r) (n := 2)).trans (finCongr h)).surjective i
    fin_cases c <;> simp [s, e, -finProdFinEquiv_symm_apply]
  rw [hb]
  refine mem_bidegree_iff.1 hφ s _ _ fun hc ↦ hpq ⟨hc.1.symm.trans hs, hc.2.symm.trans ?_⟩
  rw [Finset.card_compl, hs, Fintype.card_fin]
  omega

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {r n : ℕ}
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of a superform of degree `n = r * 2` on a space with a basis `b` of `r` elements:
the integral, for the Haar measure of `b`, of the coefficient of
`d'x₁ ∧ d''x₁ ∧ ⋯ ∧ d'x_r ∧ d''x_r`, where `x₁, …, x_r` are the coordinates of `b`. -/
def superformIntegral (b : Basis (Fin r) ℝ E) (h : r * 2 = n)
    (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) : F :=
  ∫ x, α x (b.interleave h) ∂b.addHaar

variable (b : Basis (Fin r) ℝ E) (h : r * 2 = n)

theorem superformIntegral_def (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b.superformIntegral h α = ∫ x, α x (b.interleave h) ∂b.addHaar :=
  (rfl)

/-- The coefficient of a continuous superform of top degree with compact support is integrable. -/
theorem integrable_apply_interleave {α : E → (E × E) [⋀^Fin n]→L[ℝ] F} (hα : Continuous α)
    (hc : HasCompactSupport α) : Integrable (fun x ↦ α x (b.interleave h)) b.addHaar :=
  (hα.eval_const _).integrable_of_hasCompactSupport (hc.mono fun x hx h0 ↦ hx (by simp [h0]))

@[simp]
theorem superformIntegral_zero :
    b.superformIntegral h (0 : E → (E × E) [⋀^Fin n]→L[ℝ] F) = 0 := by
  simp [superformIntegral_def]

@[simp]
theorem superformIntegral_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b.superformIntegral h (c • α) = c • b.superformIntegral h α := by
  simp [superformIntegral_def, integral_smul]

/-- The integral is additive on superforms with integrable coefficients, for instance on continuous
superforms with compact support (`Module.Basis.integrable_apply_interleave`). -/
theorem superformIntegral_add {α β : E → (E × E) [⋀^Fin n]→L[ℝ] F}
    (hα : Integrable (fun x ↦ α x (b.interleave h)) b.addHaar)
    (hβ : Integrable (fun x ↦ β x (b.interleave h)) b.addHaar) :
    b.superformIntegral h (α + β) = b.superformIntegral h α + b.superformIntegral h β := by
  simpa [superformIntegral_def] using integral_add hα hβ

@[simp]
theorem superformIntegral_neg (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b.superformIntegral h (-α) = -b.superformIntegral h α := by
  simp [superformIntegral_def, integral_neg]

/-- The integral of a difference of superforms with integrable coefficients is the difference of the
integrals. -/
theorem superformIntegral_sub {α β : E → (E × E) [⋀^Fin n]→L[ℝ] F}
    (hα : Integrable (fun x ↦ α x (b.interleave h)) b.addHaar)
    (hβ : Integrable (fun x ↦ β x (b.interleave h)) b.addHaar) :
    b.superformIntegral h (α - β) = b.superformIntegral h α - b.superformIntegral h β := by
  simpa [superformIntegral_def] using integral_sub hα hβ

/-- **The normalization of the integral.** The determinant form of the interleaved basis is
`d'x₁ ∧ d''x₁ ∧ ⋯ ∧ d'x_r ∧ d''x_r`, and the integral of its product with a function `f` is the
integral of `f`. -/
theorem superformIntegral_smul_continuousDet (f : E → ℝ) :
    b.superformIntegral h (fun x ↦ f x • (b.interleave h).continuousDet) =
      ∫ x, f x ∂b.addHaar := by
  simp [superformIntegral_def, det_self]

/-- **Change of variables for superforms.** Let `b` and `b'` be bases of `E` and `E'` with the same
number of elements. The integral for `b'` of the pullback of a superform along an affine map
`f : E' → E` is `|det f|` times the integral of the superform for `b`, where `det f` is the
determinant of `f` in the bases `b'` and `b`. The map need not be invertible: if `det f = 0`, then
both sides vanish. -/
theorem superformIntegral_superformPullback [MeasurableSpace E'] [BorelSpace E']
    (b' : Basis (Fin r) ℝ E') (f : E' →ᴬ[ℝ] E) (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b'.superformIntegral h (f.superformPullback α) =
      |b.det (f.contLinear ∘ b')| • b.superformIntegral h α := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have : FiniteDimensional ℝ E' := b'.finiteDimensional_of_finite
  -- Substitute `x = e y` for the map `e : E → E'` with `e ∘ b = b'`.
  let e : E ≃L[ℝ] E' := (b.equiv b' (Equiv.refl _)).toContinuousLinearEquiv
  have he : MeasurePreserving e b.addHaar b'.addHaar := b.measurePreserving_equiv b' (.refl _)
  have hdet : ((f.contLinear : E' →ₗ[ℝ] E) ∘ₗ (e : E →ₗ[ℝ] E')).det = b.det (f.contLinear ∘ b') :=
    (b'.det_comp_basis b (f.contLinear : E' →ₗ[ℝ] E)).symm
  have hf (y : E) : f 0 + f.contLinear (e y) = f (e y) :=
    (add_comm _ _).trans (congrFun f.decomp (e y)).symm
  have hcv := ((f.contLinear : E' →ₗ[ℝ] E) ∘ₗ (e : E →ₗ[ℝ] E')).integral_preimage_affine (f 0)
    (fun x ↦ α x (b.interleave h)) .univ b.addHaar
  simp only [Set.preimage_univ, Measure.restrict_univ, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, hf, hdet] at hcv
  have hmap := he.integral_comp e.toHomeomorph.measurableEmbedding
    fun x ↦ α (f x) (b.interleave h)
  simp only [superformIntegral_def, b.superformPullback_apply_interleave h b']
  rw [integral_smul, ← hmap, hcv, smul_smul, ← sq_abs, sq, mul_self_mul_inv]

/-- The integral of the pullback of a superform along an affine map `f` from a space to itself is
`|det f|` times the integral of the superform. -/
theorem superformIntegral_superformPullback_self (f : E →ᴬ[ℝ] E)
    (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b.superformIntegral h (f.superformPullback α) =
      |(f.contLinear : E →ₗ[ℝ] E).det| • b.superformIntegral h α := by
  rw [b.superformIntegral_superformPullback h, ← ContinuousLinearMap.coe_coe, det_comp, det_self,
    mul_one]

/-- The integral of a superform depends on the basis only through its Haar measure: for another
basis `b'` it is multiplied by the absolute value of the determinant of `b'` in the basis `b`. -/
theorem superformIntegral_eq_abs_det_smul (b' : Basis (Fin r) ℝ E)
    (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b'.superformIntegral h α = |b.det b'| • b.superformIntegral h α := by
  simpa using b.superformIntegral_superformPullback h b' (ContinuousAffineMap.id ℝ E) α

/-- **Stokes' theorem for superforms.** The integral of the exterior derivative along any linear map
`P : E × E → E`, in particular of `d'β` and of `d''β`, vanishes for a `C¹` superform `β` with
compact support. -/
theorem superformIntegral_extDerivAlong_eq_zero {m : ℕ} (h : r * 2 = m + 1) (P : E × E →L[ℝ] E)
    {β : E → (E × E) [⋀^Fin m]→L[ℝ] F} (hβ : ContDiff ℝ 1 β) (hc : HasCompactSupport β) :
    b.superformIntegral h (P.extDerivAlong β) = 0 :=
  P.integral_extDerivAlong_eq_zero hβ hc _

/-- **Integration by parts for superforms.** Let `D` be the exterior derivative along a linear map
`P : E × E → E`, for instance `d'` or `d''`. If `ψ` is a `C¹` superform with compact support and `φ`
is a superform of degree `k` that is `C¹` at every point of the support of `ψ`, then
`∫ φ ∧ Dψ = (-1) ^ (k + 1) ∫ Dφ ∧ ψ`. -/
theorem superformIntegral_pairedWedge_extDerivAlong {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {k l : ℕ}
    (h : r * 2 = k + (l + 1)) (P : E × E →L[ℝ] E)
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F) {φ : E → (E × E) [⋀^Fin k]→L[ℝ] F₁}
    {ψ : E → (E × E) [⋀^Fin l]→L[ℝ] F₂} (hφ : ∀ x ∈ tsupport ψ, ContDiffAt ℝ 1 φ x)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    b.superformIntegral h (fun x ↦ pairedWedge B B.continuous₂ (φ x) (P.extDerivAlong ψ x)) =
      (-1 : ℝ) ^ (k + 1) •
        b.superformIntegral (h.trans (by ring))
          fun x ↦ pairedWedge B B.continuous₂ (P.extDerivAlong φ x) (ψ x) := by
  simpa [superformIntegral_def] using P.integral_pairedWedge_extDerivAlong (μ := b.addHaar)
    B hφ hψ hc (b.interleave (show r * 2 = k + l + 1 by omega))

end Module.Basis
