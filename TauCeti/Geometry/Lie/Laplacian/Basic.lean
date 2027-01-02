/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantInner
public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
import TauCeti.Geometry.Lie.InvariantVectorField.RightTranslationDeriv
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic

/-!
# The Laplacian of an invariant inner product on a Lie group

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`, and let `B` be an
`Ad`-invariant inner product on `𝔤` (`TauCeti.AdInvariantInner`). For `X : 𝔤` write `R_X f` for the
derivative of `f` along the left-invariant vector field of `X`,
`(R_X f)(g) = d/ds f (g exp(s X))` at `s = 0`; it is
`TauCeti.frameDeriv I mulInvariantVectorField X f`. The **Laplacian** of `B` is the second-order
operator
`Δ f = ∑ᵢ R_{Xᵢ} (R_{X'ᵢ} f)`,
where `(Xᵢ)` is a basis of `𝔤` and `(X'ᵢ)` is its `B`-dual basis, so `B (X'ᵢ) (Xⱼ) = δᵢⱼ`. Writing
`X'ᵢ = ∑ⱼ B^{ij} Xⱼ` with the inverse `(B^{ij})` of the Gram matrix, this is
`Δ f = ∑ᵢⱼ B^{ij} R_{Xᵢ} R_{Xⱼ} f`, and for a `B`-orthonormal basis it is the sum of squares
`∑ᵢ R_{Xᵢ} ^ 2`. On a compact group this is the operator underlying the spectral theory and the
heat equation of the group.

On `C²` functions the operator does not depend on the basis
(`TauCeti.AdInvariantInner.laplacian_eq_sum_dualBasis`), because `(X, Y) ↦ R_X (R_Y f)` is bilinear
and `∑ᵢ Xᵢ ⊗ X'ᵢ` is the canonical tensor of `B` (`LinearMap.sum_apply_dualBasis_eq`). Every
function's Laplacian commutes with left translations, and, because `B` is invariant under `Ad a`
for every `a : G`, the Laplacian of a `C²` function commutes with right translations as well.
For the same reason it is also the sum of squares `∑ᵢ L_{Xᵢ} ^ 2` of the derivatives along the
right-invariant vector fields, `(L_X f)(g) = d/ds f (exp(s X) g)` at `s = 0`, and it commutes with
inversion.

## Main definitions

* `TauCeti.AdInvariantInner.laplacian B f`: the Laplacian `Δ f` of `f : G → F` for the invariant
  inner product `B`, with values in any real normed space `F`.

## Main results

* `TauCeti.AdInvariantInner.laplacian_eq_sum_dualBasis`: for every basis `(Xᵢ)` of `𝔤` with
  `B`-dual basis `(X'ᵢ)`, `Δ f = ∑ᵢ R_{Xᵢ} (R_{X'ᵢ} f)` for `C²` functions `f`.
* `TauCeti.AdInvariantInner.laplacian_eq_sum`: `Δ f = ∑ᵢ R_{Xᵢ} (R_{Xᵢ} f)` for every
  `B`-orthonormal basis and `C²` function `f`.
* `TauCeti.AdInvariantInner.laplacian_eq_sum_invariantDeriv`: the same sum written with the iterated
  invariant derivatives `TauCeti.invariantDeriv`, for `C²` functions `f`.
* `TauCeti.AdInvariantInner.laplacian_of_form_eq_smul`: replacing `B` by `s B` divides `Δ` by `s`.
* `TauCeti.AdInvariantInner.contMDiff_laplacian`: `Δ` maps `C^n` functions to `C^m` functions when
  `m + 2 ≤ n` and `m ≤ ∞`, and so smooth functions to smooth functions.
* `TauCeti.AdInvariantInner.laplacian_of_subsingleton`: on a group of dimension zero, `Δ = 0`.
* `TauCeti.AdInvariantInner.laplacian_add`, `laplacian_sub`, `laplacian_const_smul`,
  `laplacian_clm_comp`, `laplacian_const_smul_field`, `laplacian_neg`, `laplacian_const`,
  `laplacian_zero`: on `C²` functions `Δ` is linear and commutes with continuous linear maps of
  the target; for every function it commutes with multiplication by a scalar from a division
  semiring, such as a real number, and with negation; and it kills constants.
* `TauCeti.AdInvariantInner.laplacian_comp_mul_left`: `Δ` commutes with left translations, for
  every function.
* `TauCeti.AdInvariantInner.laplacian_comp_mul_right`: `Δ` commutes with right translations on
  `C²` functions.
* `TauCeti.AdInvariantInner.laplacian_eq_sum_dualBasis_right`,
  `TauCeti.AdInvariantInner.laplacian_eq_sum_right`: `Δ f = ∑ᵢ L_{Xᵢ} (L_{X'ᵢ} f)`, and
  `Δ f = ∑ᵢ L_{Xᵢ} (L_{Xᵢ} f)` for a `B`-orthonormal basis, for `C²` functions `f`.
* `TauCeti.AdInvariantInner.laplacian_comp_inv`: `Δ` commutes with inversion on `C²` functions.
* `TauCeti.AdInvariantInner.laplacian_clm_comp₂`, `TauCeti.AdInvariantInner.laplacian_mul`: the
  Leibniz rule `Δ (f h) = f Δ h + 2 ∑ᵢ (R_{Xᵢ} f) (R_{Xᵢ} h) + (Δ f) h` for `C²` functions.
* `TauCeti.AdInvariantInner.laplacian_eq_zero_of_isLocallyConstant`: locally constant functions are
  harmonic.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics 222, Springer, 2015, §10.2, for the Casimir element `∑ᵢ Xᵢ ^ 2` of an invariant inner
  product, whose action on functions is this operator.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

namespace AdInvariantInner

variable (B : AdInvariantInner I G)

/-- **The Laplacian of an invariant inner product** `B`: the operator
`Δ f = ∑ᵢ R_{Xᵢ} (R_{X'ᵢ} f)` for a basis `(Xᵢ)` of the Lie algebra and its `B`-dual basis
`(X'ᵢ)`, where `R_X` is differentiation along the left-invariant vector field of `X`. On `C²`
functions it does not depend on the basis (`TauCeti.AdInvariantInner.laplacian_eq_sum_dualBasis`)
and it is `∑ᵢ R_{Xᵢ} ^ 2` for a `B`-orthonormal basis
(`TauCeti.AdInvariantInner.laplacian_eq_sum`). -/
def laplacian (f : G → F) : G → F :=
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  ∑ i, frameDeriv I mulInvariantVectorField (b i)
    (frameDeriv I mulInvariantVectorField
      (B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b i) f)

/-- The Laplacian in the basis used to define it, for every function `f`. -/
theorem laplacian_def (f : G → F) :
    let b := Module.finBasis ℝ (GroupLieAlgebra I G)
    B.laplacian f = ∑ i, frameDeriv I mulInvariantVectorField (b i)
      (frameDeriv I mulInvariantVectorField
        (B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b i) f) :=
  (rfl)

variable {f : G → F}

omit [FiniteDimensional ℝ E] in
/-- The invariant derivatives `R_Y f` of a `C²` function are `C¹`, hence differentiable. -/
private theorem mdifferentiable_frameDeriv (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (Y : GroupLieAlgebra I G) :
    MDifferentiable I 𝓘(ℝ, F) (frameDeriv I mulInvariantVectorField Y f) :=
  have hY :
      ContMDiff I I.tangent 1 (fun g : G ↦ (mulInvariantVectorField Y g : TangentBundle I G)) :=
    (contMDiff_mulInvariantVectorField_infty Y).of_le (by simp)
  (hf.frameDeriv_of_add_one_le hY (by norm_num)).mdifferentiable one_ne_zero

/-- The second invariant derivative `(X, Y) ↦ (R_X (R_Y f))(g)` of a `C²` function at a point, as a
bilinear map on the Lie algebra. -/
private def secondDeriv (hf : ContMDiff I 𝓘(ℝ, F) 2 f) (g : G) :
    GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] F :=
  LinearMap.mk₂ ℝ (fun X Y ↦ frameDeriv I mulInvariantVectorField X
      (frameDeriv I mulInvariantVectorField Y f) g)
    (fun X X' Y ↦ by rw [frameDeriv_mulInvariantVectorField_add, Pi.add_apply])
    (fun c X Y ↦ by rw [frameDeriv_mulInvariantVectorField_smul, Pi.smul_apply])
    (fun X Y Y' ↦ by
      rw [frameDeriv_mulInvariantVectorField_add, frameDeriv_add _ _
        (mdifferentiable_frameDeriv hf Y) (mdifferentiable_frameDeriv hf Y'), Pi.add_apply])
    (fun c X Y ↦ by
      rw [frameDeriv_mulInvariantVectorField_smul,
        frameDeriv_const_smul _ _ c (mdifferentiable_frameDeriv hf Y), Pi.smul_apply])

/-- At each point, the Laplacian of a `C²` function is the trace with respect to `B` of its second
invariant derivative. -/
private theorem laplacian_apply_eq_traceOf (hf : ContMDiff I 𝓘(ℝ, F) 2 f) (g : G) :
    B.laplacian f g =
      B.form.toBilinForm.traceOf B.nondegenerate_toBilinForm (secondDeriv hf g).flip := by
  simp only [laplacian, Finset.sum_apply, LinearMap.BilinForm.traceOf_eq_sum_dualBasis _ _ _
    (Module.finBasis ℝ (GroupLieAlgebra I G)), LinearMap.flip_apply, secondDeriv,
    LinearMap.mk₂_apply]

/-- **The Laplacian does not depend on the basis.** For every finite basis `(Xᵢ)` of the Lie
algebra with `B`-dual basis `(X'ᵢ)`, the Laplacian of a `C²` function is
`∑ᵢ R_{Xᵢ} (R_{X'ᵢ} f)`. -/
theorem laplacian_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (GroupLieAlgebra I G)) (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    B.laplacian f = ∑ i, frameDeriv I mulInvariantVectorField (b i)
      (frameDeriv I mulInvariantVectorField
        (B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b i) f) :=
  funext fun g ↦ by
    simpa only [Finset.sum_apply, LinearMap.flip_apply, secondDeriv, LinearMap.mk₂_apply] using
      (B.laplacian_apply_eq_traceOf hf g).trans
        (B.form.toBilinForm.traceOf_eq_sum_dualBasis _ _ b)

/-- **The Laplacian is the sum of squares of an orthonormal basis**:
`Δ f = ∑ᵢ R_{Xᵢ} (R_{Xᵢ} f)` for every `B`-orthonormal basis `(Xᵢ)` of the Lie algebra and every
`C²` function `f`. -/
theorem laplacian_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (GroupLieAlgebra I G))
    (hb : ∀ i j, B.form (b i) (b j) = if i = j then 1 else 0)
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    B.laplacian f = ∑ i, frameDeriv I mulInvariantVectorField (b i)
      (frameDeriv I mulInvariantVectorField (b i) f) :=
  funext fun g ↦ by
    have hortho : B.form.toBilinForm.IsOrthoᵢ b := fun i j hij ↦ by
      simp only [Function.onFun, ContinuousLinearMap.toBilinForm_apply, hb, hij, ↓reduceIte]
    simpa only [Finset.sum_apply, ContinuousLinearMap.toBilinForm_apply, hb, ↓reduceIte, inv_one,
      one_smul, LinearMap.flip_apply, secondDeriv, LinearMap.mk₂_apply] using
      (B.laplacian_apply_eq_traceOf hf g).trans
        (B.form.toBilinForm.traceOf_eq_sum_inv_smul _ _ b hortho)

/-- **The Laplacian through iterated invariant derivatives**: for every finite basis `(Xᵢ)` of the
Lie algebra with `B`-dual basis `(X'ᵢ)`, the Laplacian of a `C²` function is
`∑ᵢ R_{Xᵢ} (R_{X'ᵢ} f)`, with each summand written as `TauCeti.invariantDeriv [] [Xᵢ, X'ᵢ] f`. -/
theorem laplacian_eq_sum_invariantDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (GroupLieAlgebra I G)) (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    B.laplacian f = ∑ i, invariantDeriv []
      [b i, B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b i] f := by
  simp only [B.laplacian_eq_sum_dualBasis b hf, invariantDeriv_nil_cons, invariantDeriv_nil_nil]

/-- **Regularity of the Laplacian**: the Laplacian of a `C^n` function is `C^m` when `m + 2 ≤ n`
and `m ≤ ∞`. In particular it maps smooth functions to smooth functions. -/
theorem contMDiff_laplacian {m n : WithTop ℕ∞} (hf : ContMDiff I 𝓘(ℝ, F) n f) (hmn : m + 2 ≤ n)
    (hm : m ≤ ∞) : ContMDiff I 𝓘(ℝ, F) m (B.laplacian f) := by
  have hm1 : m + 1 ≤ ∞ := by
    obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) hm)
    exact WithTop.coe_le_coe.2 le_top
  have hV {k : WithTop ℕ∞} (hk : k ≤ ∞) (X : GroupLieAlgebra I G) :
      ContMDiff I I.tangent k (fun g : G ↦ (mulInvariantVectorField X g : TangentBundle I G)) :=
    (contMDiff_mulInvariantVectorField_infty X).of_le hk
  have hmn' : m + 1 + 1 ≤ n := by rwa [add_assoc, one_add_one_eq_two]
  rw [laplacian_def, Finset.sum_fn]
  exact ContMDiff.sum fun i _ ↦
    (hf.frameDeriv_of_add_one_le (hV hm1 _) hmn').frameDeriv_of_add_one_le (hV hm _) le_rfl

/-- **On a group of dimension zero the Laplacian is zero**, for instance on a discrete group. -/
theorem laplacian_of_subsingleton [Subsingleton (GroupLieAlgebra I G)] (f : G → F) :
    B.laplacian f = 0 := by
  have h0 (X : GroupLieAlgebra I G) (u : G → F) :
      frameDeriv I mulInvariantVectorField X u = 0 := by
    rw [Subsingleton.elim X 0]
    funext g
    rw [frameDeriv_apply, mulInvariantVectorField_zero, Pi.zero_apply, map_zero, Pi.zero_apply]
  simp only [laplacian, h0, Finset.sum_const_zero]

/-- **Rescaling the inner product by `s` divides the Laplacian by `s`.** -/
theorem laplacian_of_form_eq_smul (B' : AdInvariantInner I G) {s : ℝ}
    (hB : ∀ X Y, B'.form X Y = s * B.form X Y) (f : G → F) :
    B'.laplacian f = s⁻¹ • B.laplacian f := by
  rcases subsingleton_or_nontrivial (GroupLieAlgebra I G) with h | h
  · rw [B'.laplacian_of_subsingleton, B.laplacian_of_subsingleton, smul_zero]
  obtain ⟨X, hX⟩ := exists_ne (0 : GroupLieAlgebra I G)
  have hs : s ≠ 0 := by
    rintro rfl
    exact (B'.pos X hX).ne' (by rw [hB, zero_mul])
  -- The `B'`-dual basis is `s⁻¹` times the `B`-dual basis, and `R_X` is linear in `X`.
  have hform : B'.form.toBilinForm = s • B.form.toBilinForm := by
    ext X Y
    simp [hB]
  rw [B'.laplacian_def, B.laplacian_def, Finset.smul_sum]
  simp only [hform, Basis.dualBasis_smul_apply _ _ B.nondegenerate_toBilinForm _ hs,
    frameDeriv_mulInvariantVectorField_smul, frameDeriv_const_smul_field]

/-! ### Linearity -/

/-- The Laplacian is additive on `C²` functions. -/
theorem laplacian_add {h : G → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hh : ContMDiff I 𝓘(ℝ, F) 2 h) :
    B.laplacian (f + h) = B.laplacian f + B.laplacian h := by
  rw [laplacian_def, laplacian_def, laplacian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frameDeriv_add _ _ (hf.mdifferentiable two_ne_zero) (hh.mdifferentiable two_ne_zero),
    frameDeriv_add _ _ (mdifferentiable_frameDeriv hf _) (mdifferentiable_frameDeriv hh _)]

/-- The Laplacian commutes with subtraction of `C²` functions. -/
theorem laplacian_sub {h : G → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hh : ContMDiff I 𝓘(ℝ, F) 2 h) :
    B.laplacian (f - h) = B.laplacian f - B.laplacian h := by
  rw [laplacian_def, laplacian_def, laplacian_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frameDeriv_sub _ _ (hf.mdifferentiable two_ne_zero) (hh.mdifferentiable two_ne_zero),
    frameDeriv_sub _ _ (mdifferentiable_frameDeriv hf _) (mdifferentiable_frameDeriv hh _)]

/-- The Laplacian of a `C²` function commutes with postcomposition by a continuous linear map. -/
theorem laplacian_clm_comp (L : F →L[ℝ] F') (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    B.laplacian (L ∘ f) = L ∘ B.laplacian f := by
  rw [laplacian_def, laplacian_def]
  funext g
  simp only [frameDeriv_clm_comp _ _ L (hf.mdifferentiable two_ne_zero),
    frameDeriv_clm_comp _ _ L (mdifferentiable_frameDeriv hf _), Finset.sum_apply,
    Function.comp_apply, map_sum]

/-- The Laplacian of a `C²` function commutes with multiplication by a constant. -/
theorem laplacian_const_smul {R : Type*} [Monoid R] [DistribMulAction R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    B.laplacian (c • f) = c • B.laplacian f := by
  rw [laplacian_def, laplacian_def, Finset.smul_sum]
  simp only [frameDeriv_const_smul _ _ c (hf.mdifferentiable two_ne_zero),
    frameDeriv_const_smul _ _ c (mdifferentiable_frameDeriv hf _)]

/-- A version of `TauCeti.AdInvariantInner.laplacian_const_smul` without smoothness hypothesis, for
a scalar in a division semiring such as `ℝ`: the Laplacian of every function commutes with
multiplication by a constant. -/
@[simp]
theorem laplacian_const_smul_field {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) (f : G → F) :
    B.laplacian (c • f) = c • B.laplacian f := by
  rw [laplacian_def, laplacian_def, Finset.smul_sum]
  simp only [frameDeriv_const_smul_field]

/-- The Laplacian commutes with negation, for every function `f`. -/
@[simp]
theorem laplacian_neg (f : G → F) : B.laplacian (-f) = -B.laplacian f := by
  rw [← neg_one_smul ℝ f, ← neg_one_smul ℝ (B.laplacian f), laplacian_const_smul_field]

/-- The Laplacian of a constant function is zero. -/
@[simp]
theorem laplacian_const (c : F) : B.laplacian (fun _ : G ↦ c) = 0 := by
  have h (X : GroupLieAlgebra I G) :
      frameDeriv I mulInvariantVectorField X (fun _ : G ↦ c) = 0 :=
    funext fun g ↦ by rw [frameDeriv_apply, mvfderiv_const, zero_apply,
      Pi.zero_apply]
  have h' (X : GroupLieAlgebra I G) :
      frameDeriv I mulInvariantVectorField X (0 : G → F) = 0 :=
    frameDeriv_zero _ X
  simp only [laplacian, h, h', Finset.sum_const_zero]

/-- The Laplacian of the zero function is zero. -/
@[simp]
theorem laplacian_zero : B.laplacian (0 : G → F) = 0 :=
  B.laplacian_const 0

/-- The Laplacian of a locally constant function is zero. -/
theorem laplacian_eq_zero_of_isLocallyConstant (hf : IsLocallyConstant f) : B.laplacian f = 0 := by
  simp only [laplacian_def, hf.frameDeriv_eq_zero, frameDeriv_zero, Finset.sum_const_zero]

/-! ### The Leibniz rule -/

section Leibniz

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ (GroupLieAlgebra I G))
  (hb : ∀ i j, B.form (b i) (b j) = if i = j then 1 else 0)
include hb

/-- **The Leibniz rule for the Laplacian** of a continuous bilinear map `L` applied to two `C²`
functions: `Δ (L(f, h)) = L(f, Δ h) + 2 ∑ᵢ L(R_{Xᵢ} f, R_{Xᵢ} h) + L(Δ f, h)` for a `B`-orthonormal
basis `(Xᵢ)`. -/
theorem laplacian_clm_comp₂ {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    (L : F →L[ℝ] F' →L[ℝ] F'') {h : G → F'} (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hh : ContMDiff I 𝓘(ℝ, F') 2 h) :
    B.laplacian (fun g ↦ L (f g) (h g)) = fun g ↦ L (f g) (B.laplacian h g) +
      2 • ∑ i, L (frameDeriv I mulInvariantVectorField (b i) f g)
        (frameDeriv I mulInvariantVectorField (b i) h g) + L (B.laplacian f g) (h g) := by
  have hfd := hf.mdifferentiable two_ne_zero
  have hhd := hh.mdifferentiable two_ne_zero
  have hL {u : G → F} {v : G → F'} (hu : MDifferentiable I 𝓘(ℝ, F) u)
      (hv : MDifferentiable I 𝓘(ℝ, F') v) : MDifferentiable I 𝓘(ℝ, F'') fun g ↦ L (u g) (v g) :=
    fun g ↦ (L.differentiableAt.comp_mdifferentiableAt (hu g)).clm_apply (hv g)
  have hLh : ContMDiff I 𝓘(ℝ, F'') 2 fun g ↦ L (f g) (h g) :=
    (L.contMDiff.comp hf).clm_apply hh
  funext g
  simp only [B.laplacian_eq_sum b hb hLh, B.laplacian_eq_sum b hb hf, B.laplacian_eq_sum b hb hh,
    Finset.sum_apply, map_sum, sum_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi := mdifferentiable_frameDeriv hf (b i)
  have hhi := mdifferentiable_frameDeriv hh (b i)
  rw [frameDeriv_clm_comp₂ _ _ L hfd hhd, frameDeriv_add _ _ (hL hfd hhi) (hL hfi hhd),
    frameDeriv_clm_comp₂ _ _ L hfd hhi, frameDeriv_clm_comp₂ _ _ L hfi hhd]
  simp only [Pi.add_apply]
  abel

/-- **The Leibniz rule for the Laplacian** of a product of `C²` functions with values in a normed
algebra: `Δ (f h) = f Δ h + 2 ∑ᵢ (R_{Xᵢ} f) (R_{Xᵢ} h) + (Δ f) h` for a `B`-orthonormal basis
`(Xᵢ)`. -/
theorem laplacian_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f h : G → A}
    (hf : ContMDiff I 𝓘(ℝ, A) 2 f) (hh : ContMDiff I 𝓘(ℝ, A) 2 h) :
    B.laplacian (f * h) = f * B.laplacian h +
      2 • ∑ i, frameDeriv I mulInvariantVectorField (b i) f *
        frameDeriv I mulInvariantVectorField (b i) h + B.laplacian f * h := by
  have hL := B.laplacian_clm_comp₂ b hb (ContinuousLinearMap.mul ℝ A) hf hh
  simp only [ContinuousLinearMap.mul_apply'] at hL
  rw [Pi.mul_def f h, hL]
  funext g
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Finset.sum_apply]

end Leibniz

/-! ### Translations -/

/-- **The Laplacian commutes with left translations**, for every function `f`:
`Δ (f (a ·)) = (Δ f) (a ·)`. -/
theorem laplacian_comp_mul_left (f : G → F) (a : G) :
    B.laplacian (fun x ↦ f (a * x)) = fun x ↦ B.laplacian f (a * x) := by
  have hL (a : G) : MDifferentiable I I (a * ·) :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := a)).mdifferentiable (by simp)
  funext x
  simp only [laplacian_def, Finset.sum_apply, frameDeriv_mulInvariantVectorField_comp_mul_left hL]

/-- **The Laplacian commutes with right translations** of `C²` functions:
`Δ (f (· a)) = (Δ f) (· a)`. This uses the invariance of `B` under `Ad a`, whether or not `a` lies
in the identity component. -/
theorem laplacian_comp_mul_right (hf : ContMDiff I 𝓘(ℝ, F) 2 f) (a : G) :
    B.laplacian (fun x ↦ f (x * a)) = fun x ↦ B.laplacian f (x * a) := by
  let Ad := Lie.adjointContinuousLinearEquiv (I := I) a⁻¹
  have hAd (X : GroupLieAlgebra I G) : Ad X = Lie.adjointContinuousLinearMap (I := I) a⁻¹ X := by
    rw [Lie.adjointContinuousLinearMap_eq_coe, ContinuousLinearEquiv.coe_coe]
  have hR : MDifferentiable I I (· * a) :=
    (contMDiff_mul_right (I := I) (n := ∞) (a := a)).mdifferentiable (by simp)
  have hfa : ContMDiff I 𝓘(ℝ, F) 2 (fun x ↦ f (x * a)) := hf.comp contMDiff_mul_right
  funext x
  -- `Ad a⁻¹` preserves `B` and carries the second derivative of `f` at `x * a` to that of
  -- `f (· * a)` at `x`, so the two traces agree.
  rw [B.laplacian_apply_eq_traceOf hfa, B.laplacian_apply_eq_traceOf hf]
  refine (LinearMap.BilinForm.traceOf_eq_of_linearEquiv (B := B.form.toBilinForm)
    Ad.toLinearEquiv _ _ (fun X Y ↦ ?_) (fun X Y ↦ ?_)).symm
  · rw [ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.toBilinForm_apply, hAd, hAd, B.ad_invariant]
  · -- Differentiating `f (· * a)` along `Y` is differentiating `f` along `Ad a⁻¹ Y` at `· * a`.
    have h := frameDeriv_comp (V := mulInvariantVectorField) (j := X)
      (V' := mulInvariantVectorField) (hf.mdifferentiable two_ne_zero) hR
      (fun x ↦ Lie.mfderiv_mul_right_mulInvariantVectorField a x X)
    have h' := frameDeriv_comp (V := mulInvariantVectorField) (j := Y)
      (V' := mulInvariantVectorField)
      (mdifferentiable_frameDeriv hf (Lie.adjointContinuousLinearMap a⁻¹ X)) hR
      (fun x ↦ Lie.mfderiv_mul_right_mulInvariantVectorField a x Y)
    simp only [LinearMap.flip_apply, secondDeriv, LinearMap.mk₂_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, hAd]
    rw [show (fun x ↦ f (x * a)) = f ∘ (· * a) from rfl, h, h', Function.comp_apply]

/-! ### Right-invariant vector fields and inversion -/

omit [FiniteDimensional ℝ E] in
/-- The second derivative of a `C²` function along two left-invariant vector fields, in terms of
right-invariant ones: `R_X (R_Y f) (g) = L_{Ad(g) Y} (L_{Ad(g) X} f) (g)`. -/
private theorem frameDeriv_frameDeriv_apply_eq_adjoint [CompleteSpace E]
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f) (X Y : GroupLieAlgebra I G) (g : G) :
    frameDeriv I mulInvariantVectorField X (frameDeriv I mulInvariantVectorField Y f) g =
      frameDeriv I mulRightInvariantVectorField (Lie.adjointContinuousLinearMap (I := I) g Y)
        (frameDeriv I mulRightInvariantVectorField
          (Lie.adjointContinuousLinearMap (I := I) g X) f) g := by
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.minSmoothness_of_isRCLikeNormedField
  rw [frameDeriv_mulInvariantVectorField_apply_eq_adjoint,
    frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm _ _
      (by simpa only [minSmoothness_of_isRCLikeNormedField] using hf),
    frameDeriv_mulInvariantVectorField_apply_eq_adjoint]

/-- **The Laplacian through right-invariant vector fields**: for every finite basis `(Xᵢ)` of the
Lie algebra with `B`-dual basis `(X'ᵢ)`, the Laplacian of a `C²` function is
`∑ᵢ L_{Xᵢ} (L_{X'ᵢ} f)`, where `L_X` is differentiation along the right-invariant vector field of
`X`. -/
theorem laplacian_eq_sum_dualBasis_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (GroupLieAlgebra I G)) (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    B.laplacian f = ∑ i, frameDeriv I mulRightInvariantVectorField (b i)
      (frameDeriv I mulRightInvariantVectorField
        (B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b i) f) := by
  funext g
  let Ad := (Lie.adjointContinuousLinearEquiv (I := I) g).toLinearEquiv
  have hAd (X : GroupLieAlgebra I G) : Ad X = Lie.adjointContinuousLinearMap (I := I) g X := by
    rw [Lie.adjointContinuousLinearMap_eq_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv]
  have hB (X Y : GroupLieAlgebra I G) : B.form (Ad X) (Ad Y) = B.form X Y := by
    rw [hAd, hAd, B.ad_invariant]
  -- Use the basis `c` which `Ad g` carries to the dual basis of `b`; its dual basis is carried
  -- to `b`.
  let c := (B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b).map Ad.symm
  have hc (i : ι) : Ad (c i) =
      B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b i := by
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
  have hc' : ⇑(B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm c) =
      fun i ↦ Ad.symm (b i) := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff _ _ _).2 fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ← hB, hc, LinearEquiv.apply_symm_apply, B.symm,
      ← ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
    simp only [eq_comm]
  rw [B.laplacian_eq_sum_dualBasis c hf, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frameDeriv_frameDeriv_apply_eq_adjoint hf, ← hAd, ← hAd, hc, hc',
    LinearEquiv.apply_symm_apply]

/-- **The Laplacian is the sum of squares of the right-invariant vector fields of an orthonormal
basis**: `Δ f = ∑ᵢ L_{Xᵢ} (L_{Xᵢ} f)` for every `B`-orthonormal basis `(Xᵢ)` of the Lie algebra and
every `C²` function `f`. -/
theorem laplacian_eq_sum_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (GroupLieAlgebra I G))
    (hb : ∀ i j, B.form (b i) (b j) = if i = j then 1 else 0)
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    B.laplacian f = ∑ i, frameDeriv I mulRightInvariantVectorField (b i)
      (frameDeriv I mulRightInvariantVectorField (b i) f) := by
  have hdual : ⇑(B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b) = b :=
    (LinearMap.BilinForm.dualBasis_eq_iff _ _ _).2 fun i j ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, hb]
      simp only [eq_comm]
  rw [B.laplacian_eq_sum_dualBasis_right b hf, hdual]

/-- **The Laplacian commutes with inversion** of `C²` functions: `Δ (f (·⁻¹)) = (Δ f) (·⁻¹)`. -/
theorem laplacian_comp_inv (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    B.laplacian (fun x ↦ f x⁻¹) = fun x ↦ B.laplacian f x⁻¹ := by
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hinv : ContMDiff I 𝓘(ℝ, F) 2 fun x ↦ f x⁻¹ := hf.comp ((contMDiff_inv I ∞).of_le (by simp))
  have hright (Y : GroupLieAlgebra I G) :
      MDifferentiable I 𝓘(ℝ, F) (frameDeriv I mulRightInvariantVectorField Y f) :=
    (hf.frameDeriv_of_add_one_le (m := 1)
      ((contMDiff_mulRightInvariantVectorField_infty Y).of_le (by simp))
      (by norm_num)).mdifferentiable one_ne_zero
  rw [B.laplacian_eq_sum_dualBasis b hinv, B.laplacian_eq_sum_dualBasis_right b hf]
  funext x
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frameDeriv_mulInvariantVectorField_comp_inv (hf.mdifferentiable two_ne_zero),
    ← Pi.neg_def, ← neg_one_smul ℝ, frameDeriv_const_smul_field,
    frameDeriv_mulInvariantVectorField_comp_inv (hright _), Pi.smul_apply, neg_one_smul, neg_neg]

end AdInvariantInner

end TauCeti
