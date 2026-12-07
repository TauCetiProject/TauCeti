/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# The codifferential of one-forms on an almost-Kähler four-manifold

Let `(M, g, o)` be an oriented Riemannian four-manifold with a smooth almost complex structure `J`
compatible with the metric and the orientation
(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation`), with Kähler form
`ω(u, w) = ⟪J u, w⟫` (`TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm`), and let `J₁` act on
one-forms by `(J₁ a)(v) = -a(J v)`
(`TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure`). This file proves the Kähler
identity for the codifferential of one-forms: when `ω` is closed,

`d*a = -⟨ω, d(J₁ a)⟩`

(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`codifferential_eq_neg_innerZeroForm`), where `⟨·, ·⟩` is the pointwise inner product of two-forms
(`TauCeti.SmoothForm.innerZeroForm`). No integrability of `J` is used, only `dω = 0`.

The proof computes the Hodge star of a one-form through `ω`,

`⋆a = ω ∧ J₁ a`

(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.hodgeStar_eq_wedge_kahlerTwoForm`),
which needs neither `dω = 0` nor integrability. Then `d⋆a = dω ∧ J₁ a + ω ∧ d(J₁ a)` by the Leibniz
rule, the first term vanishes, and the star of the four-form `ω ∧ β` is `⟨ω, β⟩` because `ω` is
self-dual (`TauCeti.AlmostComplexStructure.`
`formHodgeStar_wedge_alternatingFormEquiv_kahlerForm_apply_zero`).

In particular a one-form `a` with `d(J₁ a) = 0` is coclosed. So, on an almost-Kähler four-manifold,
a closed one-form whose rotation `J₁ a` is also closed is closed and coclosed, as is `J₁ a`: the
pair `(a, J₁ a)` spans a complex line of closed and coclosed one-forms.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.hodgeStar_eq_wedge_kahlerTwoForm`:
  `⋆a = ω ∧ J₁ a` for a one-form `a`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `codifferential_eq_neg_innerZeroForm`: `d*a = -⟨ω, d(J₁ a)⟩` when `dω = 0`.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.codifferential_eq_zero`:
  `d*a = 0` when `dω = 0` and `d(J₁ a) = 0`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 3.1
  (the Kähler identities).
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1.
-/

public section

noncomputable section

open Bundle Module ContinuousAlternatingMap
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {o : Manifold.Orientation I M (Fin (2 + 2))} {J : SmoothAlmostComplexStructure I M}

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
  have hJ (u w : TangentSpace I x) :
      ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x w⟫ = ⟪u, w⟫ := by
    simpa only [almostComplexStructureAt_apply] using hJo.inner_apply_apply x u w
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
      (AlmostComplexStructure.inner_apply_left hJ u (v 0)).symm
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
      SmoothForm.mextDeriv_wedge_apply, h0]
    simp [RoughForm.wedge_def, RoughForm.wedgeWith_apply', mextDerivₗ_apply,
      ContinuousAlternatingMap.wedge_def]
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
  rw [Subsingleton.elim u 0, SetLike.val_smul, Pi.smul_apply, SmoothForm.coe_hodgeStar,
    RoughForm.hodgeStar_apply, hd, _root_.smul_apply, hstar, Submodule.coe_neg, Pi.neg_apply,
    _root_.neg_apply, SmoothForm.innerZeroForm_apply,
    show (-1 : ℝ) ^ ((2 + 2) * (0 + 2) + 1) = -1 by norm_num, neg_one_smul]

/-- **A one-form with closed `J`-rotation is coclosed**: on an oriented Riemannian four-manifold
with a compatible almost complex structure `J` whose Kähler form is closed, `d*a = 0` for every
smooth one-form `a` with `d(J₁ a) = 0`. -/
theorem codifferential_eq_zero (hJo : J.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0) {a : SmoothForm I M ℝ 1}
    (ha : mextDerivₗ I 1 (J.covectorComplexStructure a) = 0) :
    SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl) a = 0 := by
  rw [hJo.codifferential_eq_neg_innerZeroForm hω, ha, _root_.map_zero, neg_zero]

end TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation
