/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Weitzenbock
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic

/-!
# Kähler identities for the codifferential on an almost-Kähler four-manifold

Let `(M, g, o)` be an oriented Riemannian four-manifold with a smooth almost complex structure `J`
compatible with the metric and the orientation
(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation`), with Kähler form
`ω(u, w) = ⟪J u, w⟫` (`TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm`), and let `J₁` act on
one-forms by `(J₁ a)(v) = -a(J v)`
(`TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure`). This file proves the Kähler
identities for the codifferential of one-forms and of multiples of `ω`: when `ω` is closed,

`d*a = -⟨ω, d(J₁ a)⟩`  and  `d*(f ω) = -J₁ df`

(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`codifferential_eq_neg_innerZeroForm` and
`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`codifferential_funSMulₗ_kahlerTwoForm`), where `⟨·, ·⟩` is the pointwise inner product of
two-forms (`TauCeti.SmoothForm.innerZeroForm`). No integrability of `J` is used, only `dω = 0`.

**One-forms.** The Hodge star of a one-form is computed through `ω`,

`⋆a = ω ∧ J₁ a`

(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.hodgeStar_eq_wedge_kahlerTwoForm`),
which needs neither `dω = 0` nor integrability. Then `d⋆a = dω ∧ J₁ a + ω ∧ d(J₁ a)` by the Leibniz
rule, the first term vanishes, and the star of the four-form `ω ∧ β` is `⟨ω, β⟩` because `ω` is
self-dual (`TauCeti.AlmostComplexStructure.`
`formHodgeStar_wedge_alternatingFormEquiv_kahlerForm_apply_zero`). In particular a one-form `a`
with `d(J₁ a) = 0` is coclosed. So, on an almost-Kähler four-manifold, a closed one-form whose
rotation `J₁ a` is also closed is closed and coclosed, as is `J₁ a`: the pair `(a, J₁ a)` spans a
complex line of closed and coclosed one-forms.

**Multiples of the Kähler form.** The Kähler form is self-dual, `⋆ω = ω`, so a closed `ω` is
coclosed. The Leibniz rule `d*(f ω) = f d*ω - ι_(grad f) ω` then leaves
`d*(f ω) = -ι_(grad f) ω = -J₁ df`. Differentiating once more through the Levi-Civita connection
`∇`, the metric dual of `J₁ df` is `J grad f`, and `∇_u (J grad f) = (∇_u J) grad f + J ∇_u grad f`.
Along the complex line of a vector `v` this gives

`(d d*(f ω))(v, J v) = -(∇²f(v, v) + ∇²f(J v, J v)) - ⟪(∇_v J) grad f, J v⟫ + ⟪(∇_{J v} J) grad f, v⟫`

(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`mextDerivₗ_codifferential_funSMulₗ_kahlerTwoForm_apply_self`), with `∇²f` the Hessian. When `J`
is parallel, as on a Kähler surface, only the Hessian terms remain; on flat space this is
`TauCeti.AlmostComplexStructure.extDeriv_codifferential_smul_kahlerForm_apply_self`.

**The curvature equation.** In Taubes's analysis of the Seiberg–Witten equations on a symplectic
four-manifold, the curvature `F` of a connection on a line bundle is closed and satisfies a
curvature equation `F + ⋆F = f ω + η`, where `f ω` collects the components along `ω` of the
large-parameter perturbation and of the quadratic term in the spinor. Since `⋆F` is coclosed
(`TauCeti.SmoothForm.codifferential_eq_of_add_hodgeStar_eq`), the equation determines
`d*F = -J₁ df + d*η`
(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`codifferential_eq_of_add_hodgeStar_eq_funSMulₗ_kahlerTwoForm_add`). Combined with the Weitzenböck
formula for closed two-forms
(`TauCeti.SmoothForm.mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub`), the identity above
expresses the rough Laplacian of `F` along the complex line of `v` through the Hessian of `f`, the
derivative `∇J`, the term `(d d*η)(v, J v)` and curvature terms of the metric evaluated on `F`:

`(∇*∇F)(v, J v) = -(∇²f(v, v) + ∇²f(J v, J v)) - ⟪(∇_v J) grad f, J v⟫ + ⟪(∇_{J v} J) grad f, v⟫`
`  + (d d*η)(v, J v) + 𝓡_F(v, J v)`,

where `𝓡_F(v, J v)` is the Weitzenböck sum
`∑ᵢ (F(R(eᵢ, v) eᵢ, J v) + F(eᵢ, R(eᵢ, v) J v) - F(R(eᵢ, J v) eᵢ, v) - F(eᵢ, R(eᵢ, J v) v))` over an
orthonormal basis (`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`roughLaplacian_apply_self_eq_of_add_hodgeStar_eq`). The terms other than the Hessian of `f` and
the forcing are of order zero in `F` and in `grad f`: if `|R| ≤ C_R`, `|∇J| ≤ C_J` and
`|F| ≤ C_F` at a point, they are at most `(2 C_J |grad f| + 16 C_R C_F) |v|²`
(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq`). On flat space with a constant `J`
these terms vanish, and the identity is the one behind the Hermitian barrier of the flat model
(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_extDeriv_codifferential`). In
Taubes's proof of the Hermitian curvature theorem, `B(v, v) = F(v, J v)` is the Hermitian part of
the curvature. If `K` is the skew endomorphism of `F`, `F(u, w) = ⟪K u, w⟫`, Hamilton's maximum
principle for `B` (`CovariantDerivative.IsMetricCompatible.`
`forall_le_neg_inner_comp_add_comp_apply_self_div_two`) asks for a lower bound on
`⟪(∇*∇K) v, J v⟫`, which is `(∇*∇F)(v, J v)` because identifying two-forms with skew
endomorphisms through the metric commutes with the Levi-Civita connection.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.hodgeStar_eq_wedge_kahlerTwoForm`:
  `⋆a = ω ∧ J₁ a` for a one-form `a`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `codifferential_eq_neg_innerZeroForm`: `d*a = -⟨ω, d(J₁ a)⟩` when `dω = 0`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `codifferential_eq_zero_of_mextDeriv_covectorComplexStructure_eq_zero`: `d*a = 0` when
  `dω = 0` and `d(J₁ a) = 0`.
* `TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure_mextDerivₗ_ofFunction_apply_vec`:
  `(J₁ df)(w) = ⟪J grad f, w⟫` when `J` is fibrewise orthogonal.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.hodgeStar_kahlerTwoForm`:
  `⋆ω = ω`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.codifferential_kahlerTwoForm`:
  `d*ω = 0` when `dω = 0`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `codifferential_funSMulₗ_kahlerTwoForm`: `d*(f ω) = -J₁ df` when `dω = 0`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `mextDerivₗ_codifferential_funSMulₗ_kahlerTwoForm_apply_self`: `(d d*(f ω))(v, J v)` through the
  Hessian of `f` and `∇J`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `codifferential_eq_of_add_hodgeStar_eq_funSMulₗ_kahlerTwoForm_add`: `d*F = -J₁ df + d*η` for a
  closed `F` with `F + ⋆F = f ω + η`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `roughLaplacian_apply_self_eq_of_add_hodgeStar_eq`: `(∇*∇F)(v, J v)` for such an `F`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq`: its terms of order zero are bounded
  by the curvature of the metric, `∇J` and `F`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 3.1
  (the Kähler identities).
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1 and Proposition 3.4.
* P. Petersen, *Riemannian Geometry*, third edition, GTM 171, Springer, 2016 (the Weitzenböck
  formula for forms).
-/

public section

noncomputable section

open Bundle Module ContinuousAlternatingMap CovariantDerivative
open ModelWithCorners (hessian_eq_inner_leviCivitaConnection_mgradient)
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {J : SmoothAlmostComplexStructure I M}

/-- **The rotated differential is dual to the rotated gradient**: when `J` is fibrewise
orthogonal, `(J₁ df)(w) = ⟪J grad f, w⟫` for every smooth function `f`, where
`(J₁ a)(v) = -a(J v)`. -/
theorem covectorComplexStructure_mextDerivₗ_ofFunction_apply_vec
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (w : TangentSpace I x) :
    (J.covectorComplexStructure (mextDerivₗ I 0 (SmoothForm.ofFunction f))).val x ![w] =
      ⟪J x (Manifold.mgradient I f x), w⟫ := by
  -- The Riesz dual of `J₁ df` is `J` applied to the Riesz dual `grad f` of `df`.
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, ← Riemannian.Tensor.inner_rieszDual,
    rieszDual_covectorComplexStructure hJ, SmoothForm.degreeOneEquiv_mextDerivₗ,
    SmoothForm.ofFunction_apply_zero, Manifold.mgradient_def]

namespace IsCompatibleOrientation

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {o : Manifold.Orientation I M (Fin (2 + 2))}

/-- **The Hodge star of a one-form through the Kähler form**: on an oriented Riemannian
four-manifold with a compatible almost complex structure `J`, `⋆a = ω ∧ J₁ a` for every smooth
one-form `a`, where `ω` is the Kähler form and `(J₁ a)(v) = -a(J v)`. -/
theorem hodgeStar_eq_wedge_kahlerTwoForm (hJo : J.IsCompatibleOrientation o)
    (a : SmoothForm I M ℝ 1) :
    SmoothForm.hodgeStar o (show 0 + 1 + 3 = 2 + 2 from rfl) a =
      SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) (J.covectorComplexStructure a) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  -- At `x` the covector `a_x` is `⟪u, ·⟫` for the vector `u` dual to it, and `(J₁ a)_x` is
  -- `⟪J u, ·⟫`.
  set u := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
    ((ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm (a.val x)) with hu
  have ha : a.val x = ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) (innerSL ℝ u) := by
    rw [hu, ← Equiv.apply_symm_apply (ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)) (a.val x)]
    congr 1
    ext v
    simp
  have hJa : (J.covectorComplexStructure a).val x =
      ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        (innerSL ℝ (J.almostComplexStructureAt x u)) := by
    ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, covectorComplexStructure_apply_vec, ha, ← almostComplexStructureAt_apply]
    simpa [almostComplexStructureAt_apply] using
      (AlmostComplexStructure.inner_apply_left
        (inner_almostComplexStructureAt_almostComplexStructureAt hJo.inner_apply_apply x)
        u (v 0)).symm
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, SmoothForm.coe_wedge_apply, ha, hJa,
    kahlerTwoForm_apply]
  exact AlmostComplexStructure.formHodgeStar_ofSubsingleton_innerSL h₀ h₂ he _ u

/-- **The Kähler identity for the codifferential of one-forms**: on an oriented Riemannian
four-manifold with a compatible almost complex structure `J` whose Kähler form `ω` is closed,
`d*a = -⟨ω, d(J₁ a)⟩` for every smooth one-form `a`, where `(J₁ a)(v) = -a(J v)`. -/
theorem codifferential_eq_neg_innerZeroForm (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) (a : SmoothForm I M ℝ 1) :
    SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl) a =
      -SmoothForm.innerZeroForm o (J.kahlerTwoForm hJo.inner_apply_apply)
        (mextDerivₗ I 1 (J.covectorComplexStructure a)) := by
  set Ω := J.kahlerTwoForm hJo.inner_apply_apply with hΩ
  refine Subtype.ext (funext fun x ↦ ?_)
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  -- `d⋆a = d(ω ∧ J₁ a) = ω ∧ d(J₁ a)` at `x`, since `dω = 0`.
  have hd : (mextDerivₗ I 3 (SmoothForm.hodgeStar o (show 0 + 1 + 3 = 2 + 2 from rfl) a)).val x =
      (Ω.val x).wedge ((mextDerivₗ I 1 (J.covectorComplexStructure a)).val x) := by
    have h0 : mextDeriv Ω.val = 0 := by
      rw [← mextDerivₗ_apply, hω, ZeroMemClass.coe_zero]
    ext v
    rw [hodgeStar_eq_wedge_kahlerTwoForm hJo, mextDerivₗ_apply, SmoothForm.coe_wedge, ← hΩ,
      SmoothForm.mextDeriv_wedge_apply, h0, RoughForm.wedge_zero_left, ← mextDerivₗ_apply,
      ← SmoothForm.coe_wedge, SmoothForm.coe_wedge_apply]
    simp
  -- `⋆(ω ∧ β) = ⟨ω, β⟩`, read in the degree `3 + 1` in which the codifferential produces it.
  have hstar : (o.orientationAt x).formHodgeStar (k := 3 + 1) (l := 0)
      (o.fact_finrank_tangentSpace x).out.symm
        ((Ω.val x).wedge ((mextDerivₗ I 1 (J.covectorComplexStructure a)).val x)) 0 =
      alternatingFormInner _ 2 (Ω.val x)
        ((mextDerivₗ I 1 (J.covectorComplexStructure a)).val x) := by
    rw [hΩ, kahlerTwoForm_apply,
      ← AlmostComplexStructure.formHodgeStar_wedge_alternatingFormEquiv_kahlerForm_apply_zero
        h₀ h₂ he (o.fact_finrank_tangentSpace x).out.symm]
  rw [SmoothForm.codifferential_apply o _ (show 3 + 1 + 0 = 2 + 2 from rfl)]
  ext u
  rw [Subsingleton.elim u 0]
  simp only [SetLike.val_smul, Pi.smul_apply, SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply,
    hd, _root_.smul_apply, hstar]
  norm_num [SmoothForm.innerZeroForm_apply]

/-- **A one-form with closed `J`-rotation is coclosed**: on an oriented Riemannian four-manifold
with a compatible almost complex structure `J` whose Kähler form is closed, `d*a = 0` for every
smooth one-form `a` with `d(J₁ a) = 0`. -/
theorem codifferential_eq_zero_of_mextDeriv_covectorComplexStructure_eq_zero
    (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) {a : SmoothForm I M ℝ 1}
    (ha : mextDerivₗ I 1 (J.covectorComplexStructure a) = 0) :
    SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl) a = 0 := by
  rw [hJo.codifferential_eq_neg_innerZeroForm hω, ha, _root_.map_zero, neg_zero]

/-! ### The codifferential of multiples of the Kähler form -/

/-- **The Kähler form is self-dual**: on an oriented Riemannian four-manifold with a compatible
almost complex structure `J`, the Kähler form satisfies `⋆ω = ω`. -/
theorem hodgeStar_kahlerTwoForm (hJo : J.IsCompatibleOrientation o) :
    SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) (J.kahlerTwoForm hJo.inner_apply_apply) =
      J.kahlerTwoForm hJo.inner_apply_apply := by
  refine Subtype.ext (funext fun x ↦ ?_)
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, kahlerTwoForm_apply,
    Orientation.formHodgeStar_alternatingFormEquiv,
    AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ _ he]

/-- **A closed Kähler form is coclosed**: on an oriented Riemannian four-manifold with a
compatible almost complex structure `J` whose Kähler form `ω` is closed, `d*ω = 0`, since `ω` is
self-dual. -/
theorem codifferential_kahlerTwoForm (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) :
    SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl)
      (J.kahlerTwoForm hJo.inner_apply_apply) = 0 := by
  exact (SmoothForm.codifferential_eq_zero_iff_mextDeriv_eq_zero_of_mem_selfDualForms o
    (SmoothForm.mem_selfDualForms.2 hJo.hodgeStar_kahlerTwoForm)).2 hω

/-- **The Kähler identity for the codifferential of multiples of `ω`**: on an oriented Riemannian
four-manifold with a compatible almost complex structure `J` whose Kähler form `ω` is closed,
`d*(f ω) = -J₁ df` for every smooth function `f`, where `(J₁ a)(v) = -a(J v)`; that is,
`d*(f ω)(v) = df(J v)`. -/
theorem codifferential_funSMulₗ_kahlerTwoForm (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) (f : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl)
        (SmoothForm.funSMulₗ f (J.kahlerTwoForm hJo.inner_apply_apply)) =
      -J.covectorComplexStructure (mextDerivₗ I 0 (SmoothForm.ofFunction f)) := by
  rw [SmoothForm.codifferential_funSMulₗ, hJo.codifferential_kahlerTwoForm hω, _root_.map_zero,
    zero_sub]
  congr 1
  refine Subtype.ext (funext fun x ↦ ?_)
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  -- Both sides are `⟪J grad f, v⟫`.
  rw [hv, SmoothForm.coe_gradInteriorₗ, RoughForm.interior_apply, kahlerTwoForm_apply_two,
    covectorComplexStructure_mextDerivₗ_ofFunction_apply_vec hJo.inner_apply_apply]

/-- **The almost-Kähler identity for `d d*(f ω)` along `J`**: on an oriented Riemannian
four-manifold with a compatible almost complex structure `J` whose Kähler form `ω` is closed, for
every smooth function `f` and every tangent vector `v`,

`(d d*(f ω))(v, J v) = -(∇²f(v, v) + ∇²f(J v, J v)) - ⟪(∇_v J) grad f, J v⟫ + ⟪(∇_{J v} J) grad f, v⟫`,

where `∇²f` is the Hessian of `f` and `∇J` the Levi-Civita derivative of `J`. When `J` is parallel,
as on a Kähler surface, the last two terms vanish and the right side is minus the Hessian of `f`
summed over the complex line spanned by `v` and `J v`. -/
theorem mextDerivₗ_codifferential_funSMulₗ_kahlerTwoForm_apply_self
    (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (v : TangentSpace I x) :
    (mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl)
        (SmoothForm.funSMulₗ f (J.kahlerTwoForm hJo.inner_apply_apply)))).val x ![v, J x v] =
      -(Manifold.hessian I f x v v + Manifold.hessian I f x (J x v) (J x v)) -
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x v
          (Manifold.mgradient I f x), J x v⟫ +
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (J x v)
          (Manifold.mgradient I f x), v⟫ := by
  set σ := J.covectorComplexStructure (mextDerivₗ I 0 (SmoothForm.ofFunction f)) with hσ
  have hJ := inner_almostComplexStructureAt_almostComplexStructureAt hJo.inner_apply_apply x
  -- The metric dual of `J₁ df` is `J grad f`: `(J₁ df)(w) = -df(J w) = ⟪J grad f, w⟫`.
  have hdual : RoughForm.metricDual σ.val =
      fun y ↦ J.toEndomorphism y (Manifold.mgradient I f y) := by
    funext y
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [RoughForm.inner_metricDual, hσ,
      covectorComplexStructure_mextDerivₗ_ofFunction_apply_vec hJo.inner_apply_apply]
  -- `∇_u (J grad f) = (∇_u J) grad f + J ∇_u grad f`.
  have hD (u : TangentSpace I x) :
      leviCivitaConnection I M (RoughForm.metricDual σ.val) x u =
        (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u
            (Manifold.mgradient I f x) +
          J.almostComplexStructureAt x (leviCivitaConnection I M (Manifold.mgradient I f) x u) := by
    rw [hdual, CovariantDerivative.covariantDerivative_clm_apply _ _
      (J.mdifferentiableAt_toEndomorphism x)
      ((Manifold.contMDiff_mgradient_infty f.contMDiff x).mdifferentiableAt (by simp)) u,
      almostComplexStructureAt_apply]
  -- `d d*(f ω) = -dσ`, and `dσ(v, J v) = ⟪∇_v σ♯, J v⟫ - ⟪∇_{J v} σ♯, v⟫`.
  rw [hJo.codifferential_funSMulₗ_kahlerTwoForm hω, ← hσ, _root_.map_neg, Submodule.coe_neg,
    Pi.neg_apply, _root_.neg_apply, SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection]
  -- Expand `∇ σ♯ = ∇ (J grad f)` by `hD`.
  rw [hD, hD, inner_add_left, inner_add_left]
  -- Move `J` across the inner products: `⟪J a, J v⟫ = ⟪a, v⟫` and `⟪J a, v⟫ = -⟪a, J v⟫`.
  rw [← almostComplexStructureAt_apply, hJ, AlmostComplexStructure.inner_apply_left hJ,
    almostComplexStructureAt_apply]
  -- `⟪∇_u grad f, w⟫ = ∇²f(u, w)`.
  rw [← hessian_eq_inner_leviCivitaConnection_mgradient,
    ← hessian_eq_inner_leviCivitaConnection_mgradient]
  ring

/-- **The codifferential of the curvature from the curvature equation**: on an oriented
Riemannian four-manifold with a compatible almost complex structure `J` whose Kähler form `ω` is
closed, a closed two-form `F` with `F + ⋆F = f ω + η`, for a smooth function `f` and a two-form
`η`, has `d*F = -J₁ df + d*η`. This is the form of Taubes's curvature equation
`F + ⋆F = (r / 4) ω - q(ψ) - η` once `q(ψ)` is split into its component along `ω` and the rest. -/
theorem codifferential_eq_of_add_hodgeStar_eq_funSMulₗ_kahlerTwoForm_add
    (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) (f : C^∞⟮I, M; ℝ⟯)
    {F η : SmoothForm I M ℝ 2} (hF : mextDerivₗ I 2 F = 0)
    (hFη : F + SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) F =
      SmoothForm.funSMulₗ f (J.kahlerTwoForm hJo.inner_apply_apply) + η) :
    SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) F =
      -J.covectorComplexStructure (mextDerivₗ I 0 (SmoothForm.ofFunction f)) +
        SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η := by
  rw [SmoothForm.codifferential_eq_of_add_hodgeStar_eq o (show 1 + 1 + (1 + 1) = 2 + 2 from rfl)
    hF hFη, _root_.map_add, hJo.codifferential_funSMulₗ_kahlerTwoForm hω]

/-- **The rough Laplacian of the curvature along `J`**: on an oriented Riemannian four-manifold
with a compatible almost complex structure `J` whose Kähler form `ω` is closed, let `F` be a closed
two-form with `F + ⋆F = f ω + η`, for a smooth function `f` and a two-form `η`. Then for every
tangent vector `v` and every orthonormal basis `(eᵢ)` of the tangent space,

`(∇*∇F)(v, J v) = -(∇²f(v, v) + ∇²f(J v, J v)) - ⟪(∇_v J) grad f, J v⟫ + ⟪(∇_{J v} J) grad f, v⟫`
`  + (d d*η)(v, J v)`
`  + ∑ᵢ (F(R(eᵢ, v) eᵢ, J v) + F(eᵢ, R(eᵢ, v) J v) - F(R(eᵢ, J v) eᵢ, v) - F(eᵢ, R(eᵢ, J v) v))`,

where `∇*∇` is the rough Laplacian of the Levi-Civita connection on two-forms, `∇²f` the Hessian
of `f` and `R` the curvature of the metric. This is the Weitzenböck formula for the closed form `F`
(`TauCeti.SmoothForm.mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub`) with `d*F` computed
from the curvature equation. In Taubes's curvature equation `F + ⋆F = (r / 4) ω - q(Ψ) - η` the
function `f` is the coefficient of `ω` in `(r / 4) ω - q(Ψ)`. -/
theorem roughLaplacian_apply_self_eq_of_add_hodgeStar_eq [T2Space M]
    (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) (f : C^∞⟮I, M; ℝ⟯)
    {F η : SmoothForm I M ℝ 2} (hF : mextDerivₗ I 2 F = 0)
    (hFη : F + SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) F =
      SmoothForm.funSMulₗ f (J.kahlerTwoForm hJo.inner_apply_apply) + η)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    ((leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian
        (leviCivitaConnection I M) F.val x ![v, J x v] =
      -(Manifold.hessian I f x v v + Manifold.hessian I f x (J x v) (J x v)) -
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x v
          (Manifold.mgradient I f x), J x v⟫ +
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (J x v)
          (Manifold.mgradient I f x), v⟫ +
        (mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![v, J x v] +
        ∑ i, (F.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) v (b i), J x v] +
          F.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) v (J x v)] -
          F.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) (J x v) (b i), v] -
          F.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) (J x v) v]) := by
  have hW := SmoothForm.mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub o
    (show 1 + 1 + 2 = 2 + 2 from rfl) F hF x b v (J x v)
  -- `d*F = d*(f ω) + d*η`, since `d*(f ω) = -J₁ df`.
  have hd : SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) F =
      SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl)
          (SmoothForm.funSMulₗ f (J.kahlerTwoForm hJo.inner_apply_apply)) +
        SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η := by
    rw [hJo.codifferential_eq_of_add_hodgeStar_eq_funSMulₗ_kahlerTwoForm_add hω f hF hFη,
      hJo.codifferential_funSMulₗ_kahlerTwoForm hω]
  simp only [hd, map_add, Submodule.coe_add, Pi.add_apply, _root_.add_apply] at hW
  rw [hJo.mextDerivₗ_codifferential_funSMulₗ_kahlerTwoForm_apply_self hω f x v] at hW
  linarith

/-- **The rough Laplacian of the curvature along `J`, up to bounded terms**: under the hypotheses of
`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`roughLaplacian_apply_self_eq_of_add_hodgeStar_eq`, suppose that at the point `x` the curvature
`R` of the metric, the derivative `∇J` and the form `F` are bounded by `C_R`, `C_J` and `C_F`:
`|R(u, w) z| ≤ C_R |u| |w| |z|`, `|(∇_u J) w| ≤ C_J |u| |w|` and `|F(a, c)| ≤ C_F |a| |c|`. Then
the rough Laplacian `(∇*∇F)(v, J v)` differs from `-(∇²f(v, v) + ∇²f(J v, J v)) + (d d*η)(v, J v)`
by at most `(2 C_J |grad f| + 16 C_R C_F) |v|²`. The first term bounds the derivatives of `J`,
which vanish on a Kähler surface; the second bounds the Weitzenböck curvature term, four terms for
each of the four vectors of an orthonormal basis. On a compact set the constant `C_R` exists
(`CovariantDerivative.exists_norm_curvatureTensor_le_of_isCompact`), and `C_J` and `C_F` exist
because `∇J` and `F` are continuous. -/
theorem abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq [T2Space M]
    (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) (f : C^∞⟮I, M; ℝ⟯)
    {F η : SmoothForm I M ℝ 2} (hF : mextDerivₗ I 2 F = 0)
    (hFη : F + SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) F =
      SmoothForm.funSMulₗ f (J.kahlerTwoForm hJo.inner_apply_apply) + η)
    (x : M) {C_R C_J C_F : ℝ}
    (hR : ∀ u w z : TangentSpace I x,
      ‖(leviCivitaConnection I M).curvatureTensor x u w z‖ ≤ C_R * ‖u‖ * ‖w‖ * ‖z‖)
    (hDJ : ∀ u w : TangentSpace I x,
      ‖(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u w‖ ≤
        C_J * ‖u‖ * ‖w‖)
    (hFC : ∀ a c : TangentSpace I x, |F.val x ![a, c]| ≤ C_F * ‖a‖ * ‖c‖)
    (v : TangentSpace I x) :
    |((leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian
        (leviCivitaConnection I M) F.val x ![v, J x v] -
      (-(Manifold.hessian I f x v v + Manifold.hessian I f x (J x v) (J x v)) +
        (mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![v, J x v])| ≤
      (2 * C_J * ‖Manifold.mgradient I f x‖ + 16 * C_R * C_F) * ‖v‖ ^ 2 := by
  let _ := o.fact_finrank_tangentSpace x
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set g := Manifold.mgradient I f x
  rw [hJo.roughLaplacian_apply_self_eq_of_add_hodgeStar_eq hω f hF hFη x b v]
  have hJv : ‖J x v‖ = ‖v‖ := by
    simpa only [almostComplexStructureAt_apply] using AlmostComplexStructure.norm_apply
      (inner_almostComplexStructureAt_almostComplexStructureAt hJo.inner_apply_apply x) v
  -- The two terms with derivatives of `J`.
  have hD (u w : TangentSpace I x) (hu : ‖u‖ = ‖v‖) (hw : ‖w‖ = ‖v‖) :
      |⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u g, w⟫| ≤
        C_J * ‖g‖ * ‖v‖ ^ 2 := by
    calc _ ≤ ‖(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u g‖ *
          ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ C_J * ‖u‖ * ‖g‖ * ‖w‖ := by gcongr; exact hDJ u g
      _ = C_J * ‖g‖ * ‖v‖ ^ 2 := by rw [hu, hw]; ring
  have hA := hD v (J x v) rfl hJv
  have hB := hD (J x v) v hJv rfl
  -- The Weitzenböck curvature term, over the four vectors of `b`.
  have hS := SmoothForm.abs_sum_apply_curvatureTensor_le F x b hR hFC v (J x v)
  have hcard : Fintype.card (Fin (finrank ℝ (TangentSpace I x))) = 4 := by
    rw [Fintype.card_fin, (Fact.out : finrank ℝ (TangentSpace I x) = 2 + 2)]
  rw [hcard, hJv] at hS
  set A := ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x v g,
    J x v⟫
  set B := ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (J x v) g,
    v⟫
  set S := ∑ i, (F.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) v (b i), J x v] +
    F.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) v (J x v)] -
    F.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) (J x v) (b i), v] -
    F.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) (J x v) v])
  -- What remains after cancelling the Hessian and forcing terms is `-A + B + S`.
  push_cast at hS
  calc _ = |-A + B + S| := by congr 1; ring
    _ ≤ |A| + |B| + |S| := by
      rw [← abs_neg A]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by rw [sq] at hA hB ⊢; linarith

end IsCompatibleOrientation

end TauCeti.SmoothAlmostComplexStructure
