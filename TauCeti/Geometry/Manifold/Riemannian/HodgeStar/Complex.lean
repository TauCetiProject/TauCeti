/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Analysis.InnerProductSpace.HodgeStar.HermitianValued

/-!
# The complex-linear and conjugate Hodge stars of complex-valued forms

Let `M` be an oriented Riemannian manifold of dimension `m = k + l` with a smooth metric. The Hodge
star of real-valued smooth forms (`TauCeti.SmoothForm.hodgeStar`) has two extensions to
complex-valued smooth forms, the manifold counterparts of `Orientation.complexHodgeStar` and
`Orientation.barHodgeStar` on a single complexified exterior power:

* the **complex-linear Hodge star** `⋆(α + i β) = ⋆α + i ⋆β`, for real-valued forms `α` and `β`
  (`TauCeti.SmoothForm.complexHodgeStar`), the complexification of the real star
  (`TauCeti.SmoothForm.complexifyLinearMap`);
* the **conjugate Hodge star** `barStar β = ⋆(conj β)`, conjugate-linear in `β`
  (`TauCeti.SmoothForm.barHodgeStar`).

Both agree with the real star on real-valued forms and square to `(-1) ^ (k l)`, like the real
star (`TauCeti.SmoothForm.hodgeStar_hodgeStar`). The complex-linear star commutes with
conjugation of the coefficients, and on real and imaginary parts the conjugate star is `⋆` and
`-⋆`. On a Hermitian manifold the formal adjoint of `∂bar` is `-⋆ ∂ ⋆` for the complex-linear
star (Demailly, Chapter VI, (5.2)–(5.3)), while the conjugate star gives the **Hermitian pairing**
`α ∧ barStar β = h(β, α) vol` (`TauCeti.SmoothForm.wedgeWith_barHodgeStar_val_apply`), for the
wedge of complex-valued forms with the multiplication of `ℂ`, the pointwise Hermitian Gram product
`h = TauCeti.complexAlternatingFormInner`, conjugate-linear in its first argument, and the
Riemannian volume form `vol`. Its fibre is
`Orientation.pairedWedge_complexFormHodgeStar_conj_apply`. In particular `α ∧ barStar α` vanishes
exactly where `α` does, and, for an almost complex structure that is skew-adjoint for the metric,
forms of distinct types are orthogonal for the pairing.

At each point the complex-linear star is the complex Hodge star of complex-valued alternating forms
on the tangent space (`TauCeti.SmoothForm.complexHodgeStar_val_apply`). Through it the pointwise
type law becomes the **type law** of the two stars for a smooth almost complex structure `J` that
is skew-adjoint for the metric at every point, as an orthogonal one is: on a manifold of real
dimension `2 n`, `⋆` maps the forms of type `(p,q)` to forms of type `(n - q, n - p)`, and
`barStar` maps them to forms of type `(n - p, n - q)`.

## Main definitions

* `TauCeti.SmoothForm.complexHodgeStar o hkl`: the complex-linear Hodge star of complex-valued
  smooth `k`-forms.
* `TauCeti.SmoothForm.barHodgeStar o hkl`: the conjugate Hodge star `β ↦ ⋆(conj β)`.
* `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv`: the conjugate Hodge star, a
  conjugate-linear isomorphism from the forms of type `(p, q)` onto those of type `(n - p, n - q)`.

## Main results

* `TauCeti.SmoothForm.complexHodgeStar_mapCoeff_ofRealCLM`,
  `TauCeti.SmoothForm.barHodgeStar_mapCoeff_ofRealCLM`: both stars extend the real star.
* `TauCeti.SmoothForm.mapCoeff_reCLM_complexHodgeStar`,
  `TauCeti.SmoothForm.mapCoeff_imCLM_complexHodgeStar`,
  `TauCeti.SmoothForm.mapCoeff_reCLM_barHodgeStar`,
  `TauCeti.SmoothForm.mapCoeff_imCLM_barHodgeStar`: their real and imaginary parts.
* `TauCeti.SmoothForm.complexHodgeStar_complexHodgeStar`,
  `TauCeti.SmoothForm.barHodgeStar_barHodgeStar`: `⋆⋆ = (-1) ^ (k l)` and
  `barStar barStar = (-1) ^ (k l)`.
* `TauCeti.SmoothForm.complexHodgeStar_val_apply`: the complex-linear star at a point.
* `TauCeti.SmoothForm.complexHodgeStar_funSMulₗ`, `TauCeti.SmoothForm.barHodgeStar_funSMulₗ`: both
  stars are linear over real smooth functions.
* `TauCeti.SmoothForm.isOfType_complexHodgeStar_iff`,
  `TauCeti.SmoothForm.isOfType_barHodgeStar_iff`: the type laws of the two stars, and their forms
  `TauCeti.SmoothForm.IsOfType.complexHodgeStar` and `TauCeti.SmoothForm.IsOfType.barHodgeStar` in
  real dimension `2 n`.
* `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv_symm_apply`,
  `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv_typeFormsBarHodgeStarEquiv`:
  the inverse of the conjugate star on forms of a type, and its square `(-1) ^ (k l)`.
* `ContMDiffSection.alternatingDerivation_complexHodgeStar`: the derivation induced by a
  skew-adjoint endomorphism field commutes with the complex-linear star.
* `TauCeti.SmoothForm.typeProjection_complexHodgeStar`: the complex-linear star intertwines the
  type projections of `(p,q)` and `(p',q')` whenever `p' - q' = p - q`.
* `TauCeti.SmoothForm.wedgeWith_barHodgeStar_val_apply`: the Hermitian pairing identity
  `α ∧ barStar β = h(β, α) vol` at a point, and its smooth-form version
  `complexAlternatingFormInner_smul_riemannianVolumeForm_eq_wedgeWith_barHodgeStar`.
* `TauCeti.SmoothForm.isSmoothForm_complexAlternatingFormInner_smul_riemannianVolumeForm`: the top
  form `h(β, α) vol` is smooth.
* `TauCeti.SmoothForm.wedgeWith_barHodgeStar_self_val_eq_zero_iff`: `α ∧ barStar α` vanishes at a
  point exactly where `α` does.
* `TauCeti.SmoothForm.IsOfType.wedgeWith_barHodgeStar_eq_zero`: `α ∧ barStar β = 0` for forms of
  distinct types of an almost complex structure `J` that is skew-adjoint for the metric.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5, (5.2)–(5.3) (the
  complex-linear star and the conjugate star `#` of a Hermitian manifold).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ComplexConjugate ContDiff RealInnerProductSpace

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-! ### The complex-linear Hodge star -/

/-- The **complex-linear Hodge star** of complex-valued smooth `k`-forms on an oriented Riemannian
manifold of dimension `m = k + l`: the complexification `⋆(α + i β) = ⋆α + i ⋆β` of the Hodge star
of real-valued forms. -/
def complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℂ k →ₗ[ℂ] SmoothForm I M ℂ l :=
  complexifyLinearMap (hodgeStar o hkl)

/-- The complex-linear Hodge star is the complexification of the real Hodge star. -/
theorem complexHodgeStar_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    complexHodgeStar o hkl = complexifyLinearMap (hodgeStar o hkl) :=
  (rfl)

/-- The complex-linear Hodge star extends the Hodge star of real-valued forms. -/
@[simp]
theorem complexHodgeStar_mapCoeff_ofRealCLM (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    complexHodgeStar o hkl (mapCoeff Complex.ofRealCLM α) =
      mapCoeff Complex.ofRealCLM (hodgeStar o hkl α) :=
  complexifyLinearMap_mapCoeff_ofRealCLM _ α

/-- The real part of `⋆β` is the Hodge star of the real part of `β`. -/
@[simp]
theorem mapCoeff_reCLM_complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff Complex.reCLM (complexHodgeStar o hkl β) =
      hodgeStar o hkl (mapCoeff Complex.reCLM β) :=
  mapCoeff_reCLM_complexifyLinearMap _ β

/-- The imaginary part of `⋆β` is the Hodge star of the imaginary part of `β`. -/
@[simp]
theorem mapCoeff_imCLM_complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM (complexHodgeStar o hkl β) =
      hodgeStar o hkl (mapCoeff Complex.imCLM β) :=
  mapCoeff_imCLM_complexifyLinearMap _ β

/-- The complex-linear Hodge star commutes with conjugation of the coefficients. -/
theorem mapCoeff_conj_complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (complexHodgeStar o hkl β) =
      complexHodgeStar o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) :=
  mapCoeff_conj_complexifyLinearMap _ β

/-- **The square of the complex-linear Hodge star**: `⋆⋆β = (-1) ^ (k l) β` for a complex-valued
`k`-form `β`. -/
theorem complexHodgeStar_complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (β : SmoothForm I M ℂ k) :
    complexHodgeStar o hlk (complexHodgeStar o hkl β) = (-1 : ℝ) ^ (k * l) • β :=
  ext_mapCoeff_reCLM_imCLM (by simp [hodgeStar_hodgeStar]) (by simp [hodgeStar_hodgeStar])

/-- Reversing the orientation negates the complex-linear Hodge star. -/
@[simp]
theorem complexHodgeStar_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) : complexHodgeStar (-o) hkl β = -complexHodgeStar o hkl β :=
  ext_mapCoeff_reCLM_imCLM (by simp) (by simp)

/-! ### The conjugate Hodge star -/

/-- The **conjugate Hodge star** `barStar β = ⋆(conj β)` of complex-valued smooth `k`-forms on an
oriented Riemannian manifold of dimension `m = k + l`, conjugate-linear in `β`. -/
def barHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℂ k →ₗ⋆[ℂ] SmoothForm I M ℂ l where
  toFun β := complexHodgeStar o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β)
  map_add' β γ := by simp
  map_smul' c β := by simp [mapCoeff_conj_smul]

/-- The conjugate Hodge star is the complex-linear Hodge star of the conjugate form. -/
theorem barHodgeStar_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    barHodgeStar o hkl β =
      complexHodgeStar o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) :=
  (rfl)

/-- The real part of `barStar β` is the Hodge star of the real part of `β`. -/
@[simp]
theorem mapCoeff_reCLM_barHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff Complex.reCLM (barHodgeStar o hkl β) = hodgeStar o hkl (mapCoeff Complex.reCLM β) := by
  rw [barHodgeStar_apply, mapCoeff_reCLM_complexHodgeStar, mapCoeff_reCLM_mapCoeff_conj]

/-- The imaginary part of `barStar β` is minus the Hodge star of the imaginary part of `β`. -/
@[simp]
theorem mapCoeff_imCLM_barHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM (barHodgeStar o hkl β) =
      -hodgeStar o hkl (mapCoeff Complex.imCLM β) := by
  rw [barHodgeStar_apply, mapCoeff_imCLM_complexHodgeStar, mapCoeff_imCLM_mapCoeff_conj, map_neg]

/-- The conjugate Hodge star extends the Hodge star of real-valued forms. -/
@[simp]
theorem barHodgeStar_mapCoeff_ofRealCLM (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    barHodgeStar o hkl (mapCoeff Complex.ofRealCLM α) =
      mapCoeff Complex.ofRealCLM (hodgeStar o hkl α) :=
  by rw [barHodgeStar_apply, mapCoeff_conj_mapCoeff_ofRealCLM, complexHodgeStar_mapCoeff_ofRealCLM]

/-- **The square of the conjugate Hodge star**: `barStar barStar β = (-1) ^ (k l) β` for a
complex-valued `k`-form `β`. -/
theorem barHodgeStar_barHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (β : SmoothForm I M ℂ k) :
    barHodgeStar o hlk (barHodgeStar o hkl β) = (-1 : ℝ) ^ (k * l) • β :=
  ext_mapCoeff_reCLM_imCLM (by simp [hodgeStar_hodgeStar]) (by simp [hodgeStar_hodgeStar])

/-- Reversing the orientation negates the conjugate Hodge star. -/
@[simp]
theorem barHodgeStar_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) : barHodgeStar (-o) hkl β = -barHodgeStar o hkl β := by
  simp [barHodgeStar_apply]

/-! ### Values at a point and the type law -/

/-- At each point, the complex-linear Hodge star of a complex-valued form is the complex Hodge star
`Orientation.complexFormHodgeStar` of the tangent space, applied to the value of the form. -/
@[simp]
theorem complexHodgeStar_val_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) (x : M) :
    (complexHodgeStar o hkl β).val x =
      (letI := o.fact_finrank_tangentSpace x
       (o.orientationAt x).complexFormHodgeStar
         (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (β.val x)) := by
  have := o.fact_finrank_tangentSpace x
  -- Both sides have the same real and imaginary parts: the Hodge stars of those of `β`.
  refine ContinuousAlternatingMap.ext_reCLM_imCLM ?_ ?_ <;>
    rw [Orientation.compContinuousAlternatingMap_complexFormHodgeStar, ← mapCoeff_val_apply,
      ← mapCoeff_val_apply] <;>
    simp

/-- The complex-linear Hodge star is linear over real smooth functions: `⋆(f β) = f ⋆β`. -/
@[simp]
theorem complexHodgeStar_funSMulₗ (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℂ k) :
    complexHodgeStar o hkl (funSMulₗ f β) = funSMulₗ f (complexHodgeStar o hkl β) :=
  Subtype.ext <| funext fun x ↦ by
    simp only [complexHodgeStar_val_apply, coe_funSMulₗ, ← Complex.coe_smul, map_smul]

/-- The conjugate Hodge star is linear over real smooth functions: `barStar (f β) = f barStar β`. -/
@[simp]
theorem barHodgeStar_funSMulₗ (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℂ k) :
    barHodgeStar o hkl (funSMulₗ f β) = funSMulₗ f (barHodgeStar o hkl β) := by
  simp [barHodgeStar_apply]

/-- **The type law for the complex-linear Hodge star of complex-valued forms.** Let `J` be a smooth
almost complex structure that is skew-adjoint for the metric at every point, such as an orthogonal
one (`⟪J u, J v⟫ = ⟪u, v⟫`). Then `⋆` maps the `k`-forms of type `(p,q)` onto the `l`-forms of
type `(p',q')` whenever `p' - q' = p - q`; in real dimension `2 n`, with `p, q ≤ n`, this is
`(p', q') = (n - q, n - p)` (`TauCeti.SmoothForm.IsOfType.complexHodgeStar`). -/
theorem isOfType_complexHodgeStar_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) {p q p' q' : ℕ}
    (hpq : p + q = k) (hpq' : p' + q' = l) (h : p + q' = p' + q) {β : SmoothForm I M ℂ k} :
    (complexHodgeStar o hkl β).IsOfType J p' q' ↔ β.IsOfType J p q := by
  rw [isOfType_iff_forall, isOfType_iff_forall, and_iff_right hpq', and_iff_right hpq]
  refine forall_congr' fun x ↦ ?_
  have := o.fact_finrank_tangentSpace x
  rw [complexHodgeStar_val_apply]
  exact (o.orientationAt x).isOfType_complexFormHodgeStar_iff _ (hJ x) hpq hpq' h

/-- For a smooth endomorphism field `A` of the tangent bundle that is skew-adjoint for the metric
at every point, the derivation induced by `A` on complex-valued forms commutes with the
complex-linear Hodge star. -/
theorem _root_.ContMDiffSection.alternatingDerivation_complexHodgeStar
    (A : ContMDiffSection I (E →L[ℝ] E) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hA : ∀ x (u v : TangentSpace I x), ⟪A x u, v⟫ = -⟪u, A x v⟫) (β : SmoothForm I M ℂ k) :
    A.alternatingDerivation (complexHodgeStar o hkl β) =
      complexHodgeStar o hkl (A.alternatingDerivation β) := by
  refine Subtype.ext <| funext fun x ↦ ?_
  have := o.fact_finrank_tangentSpace x
  simp only [ContMDiffSection.coe_alternatingDerivation, complexHodgeStar_val_apply]
  exact (o.orientationAt x).alternatingDerivation_complexFormHodgeStar _ (hA x) _

/-- **The complex-linear Hodge star intertwines the type projections.** For a smooth almost complex
structure `J` that is skew-adjoint for the metric at every point, the type-`(p',q')` component of
`⋆β` is the star of the type-`(p,q)` component of `β`, whenever `p' - q' = p - q`. -/
theorem typeProjection_complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) {p q p' q' : ℕ}
    (hpq : p + q = k) (hpq' : p' + q' = l) (h : p + q' = p' + q) (β : SmoothForm I M ℂ k) :
    J.typeProjection p' q' (complexHodgeStar o hkl β) =
      complexHodgeStar o hkl (J.typeProjection p q β) := by
  conv_lhs => rw [← J.sum_typeProjection β]
  rw [map_sum, map_sum, Finset.sum_eq_single (p, q)]
  · exact ((isOfType_complexHodgeStar_iff o hkl hJ hpq hpq' h).2
      (J.isOfType_typeProjection hpq β)).typeProjection_self
  · -- The star of a component of another type `(a,b)` is an eigenform of the derivation of `J`
    -- for the eigenvalue `(a - b) * I ≠ (p' - q') * I`.
    rintro ⟨a, b⟩ hab hne
    have hab' : a + b = k := Finset.mem_antidiagonal.1 hab
    refine J.typeProjection_eq_zero_of_alternatingDerivation_eq_smul
      (c := ((a : ℂ) - b) * Complex.I) ?_ fun hc ↦ hne ?_
    · rw [J.toEndomorphism.alternatingDerivation_complexHodgeStar o hkl hJ,
        (isOfType_iff.1 (J.isOfType_typeProjection hab' β)).2, map_smul]
    · have h' : (a : ℤ) - b = p' - q' := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc
      ext <;> simp only <;> omega
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.2 hpq) h

/-- **The type law for the conjugate Hodge star of complex-valued forms.** For a smooth almost
complex structure `J` that is skew-adjoint for the metric at every point, `barStar` maps the
`k`-forms of type `(p,q)` onto the `l`-forms of type `(p',q')` whenever `p' - q' = q - p`; in real
dimension `2 n`, with `p, q ≤ n`, this is `(p', q') = (n - p, n - q)`
(`TauCeti.SmoothForm.IsOfType.barHodgeStar`). -/
theorem isOfType_barHodgeStar_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) {p q p' q' : ℕ}
    (hpq : p + q = k) (hpq' : p' + q' = l) (h : q + q' = p' + p) {β : SmoothForm I M ℂ k} :
    (barHodgeStar o hkl β).IsOfType J p' q' ↔ β.IsOfType J p q := by
  -- `barStar β = ⋆(conj β)`, and conjugation exchanges the types `(p,q)` and `(q,p)`.
  have hconj (c : ℂ) (z : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) =
      conj c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by
    simp
  rw [barHodgeStar_apply, isOfType_complexHodgeStar_iff o hkl hJ (by omega) hpq' h]
  refine ⟨fun hβ ↦ ?_, fun hβ ↦ hβ.mapCoeff_of_map_smul_conj hconj⟩
  simpa only [mapCoeff_conj_mapCoeff_conj] using hβ.mapCoeff_of_map_smul_conj hconj

/-- The complex-linear Hodge star maps the complex-valued forms of type `(p,q)` on a manifold of
real dimension `2 n` to forms of type `(n - q, n - p)`, for a smooth almost complex structure `J`
skew-adjoint for the metric at every point. -/
theorem IsOfType.complexHodgeStar {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + l = 2 * n) {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) {p q : ℕ} (hp : p ≤ n)
    (hq : q ≤ n) {β : SmoothForm I M ℂ k} (hβ : β.IsOfType J p q) :
    (complexHodgeStar o hkl β).IsOfType J (n - q) (n - p) :=
  (isOfType_complexHodgeStar_iff o hkl hJ hβ.add_eq (by have := hβ.add_eq; omega)
    (by omega)).2 hβ

/-- The conjugate Hodge star maps the complex-valued forms of type `(p,q)` on a manifold of real
dimension `2 n` to forms of type `(n - p, n - q)`, for a smooth almost complex structure `J`
skew-adjoint for the metric at every point. -/
theorem IsOfType.barHodgeStar {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + l = 2 * n) {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) {p q : ℕ} (hp : p ≤ n)
    (hq : q ≤ n) {β : SmoothForm I M ℂ k} (hβ : β.IsOfType J p q) :
    (barHodgeStar o hkl β).IsOfType J (n - p) (n - q) :=
  (isOfType_barHodgeStar_iff o hkl hJ hβ.add_eq (by have := hβ.add_eq; omega)
    (by omega)).2 hβ

/-! ### The Hermitian pairing -/

/-- At each point, the conjugate Hodge star of a complex-valued form is the complex Hodge star
`Orientation.complexFormHodgeStar` of the tangent space, applied to the conjugate of the value of
the form. -/
@[simp]
theorem barHodgeStar_val_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) (x : M) :
    (barHodgeStar o hkl β).val x =
      (letI := o.fact_finrank_tangentSpace x
       (o.orientationAt x).complexFormHodgeStar
         (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
         ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (β.val x))) := by
  rw [barHodgeStar_apply, complexHodgeStar_val_apply, mapCoeff_val_apply]

/-- **The Hermitian pairing identity**: `α ∧ barStar β = h(β, α) vol` at every point, for the
wedge of complex-valued forms with the multiplication of `ℂ`, where `h` is the pointwise Hermitian
Gram product `TauCeti.complexAlternatingFormInner`, conjugate-linear in its first argument, and
`vol` is the Riemannian volume form, read in degree `k + l = m`. -/
theorem wedgeWith_barHodgeStar_val_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : SmoothForm I M ℂ k) (x : M) (v : Fin (k + l) → TangentSpace I x) :
    (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (barHodgeStar o hkl β)).val x v =
      complexAlternatingFormInner (TangentSpace I x) k (β.val x) (α.val x) *
        riemannianVolumeForm o x (v ∘ finCongr hkl.symm) := by
  let := o.fact_finrank_tangentSpace x
  rw [coe_wedgeWith, RoughForm.wedgeWith_apply', barHodgeStar_val_apply,
    (o.orientationAt x).pairedWedge_complexFormHodgeStar_conj_apply, riemannianVolumeForm_apply]

/-- **The Hermitian pairing identity for smooth forms**: the complex-valued top form
`h(β, α) vol` is the degree transport of the smooth form `α ∧ barStar β`. -/
theorem complexAlternatingFormInner_smul_riemannianVolumeForm_eq_wedgeWith_barHodgeStar
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α β : SmoothForm I M ℂ k) :
    (fun x ↦ complexAlternatingFormInner (TangentSpace I x) k (β.val x) (α.val x) •
        Complex.ofRealCLM.compContinuousAlternatingMap (riemannianVolumeForm o x)) =
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℂ q) hkl
        (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (barHodgeStar o hkl β)) :
          RoughForm I M ℂ m) := by
  subst m
  funext x
  ext v
  rw [LinearEquiv.cast_refl, LinearEquiv.refl_apply, wedgeWith_barHodgeStar_val_apply]
  simp

/-- The complex-valued top form `h(β, α) vol` of two smooth complex-valued forms is smooth. -/
theorem isSmoothForm_complexAlternatingFormInner_smul_riemannianVolumeForm
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α β : SmoothForm I M ℂ k) :
    IsSmoothForm I ∞ (fun x ↦ complexAlternatingFormInner (TangentSpace I x) k (β.val x)
      (α.val x) • Complex.ofRealCLM.compContinuousAlternatingMap (riemannianVolumeForm o x)) := by
  rw [complexAlternatingFormInner_smul_riemannianVolumeForm_eq_wedgeWith_barHodgeStar o hkl]
  exact SmoothForm.isSmoothForm _

/-- **The Hermitian pairing is definite**: the top form `α ∧ barStar α = h(α, α) vol` vanishes at
a point exactly where `α` does. -/
theorem wedgeWith_barHodgeStar_self_val_eq_zero_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : SmoothForm I M ℂ k) (x : M) :
    (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (barHodgeStar o hkl α)).val x = 0 ↔
      α.val x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- Evaluate on a tuple where the nowhere-vanishing volume form is nonzero.
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (riemannianVolumeForm_apply_ne_zero o x)
    have hw' : (w ∘ finCongr hkl) ∘ finCongr hkl.symm = w := by
      ext i
      simp
    have h0 := congr($h (w ∘ finCongr hkl))
    rw [wedgeWith_barHodgeStar_val_apply, hw', FunLike.coe_zero,
      Pi.zero_apply] at h0
    exact complexAlternatingFormInner_self_eq_zero.1
      ((mul_eq_zero.1 h0).resolve_right (Complex.ofReal_ne_zero.2 (by simpa using hw)))
  · ext v
    rw [wedgeWith_barHodgeStar_val_apply, h, map_zero, zero_mul,
      FunLike.coe_zero, Pi.zero_apply]

/-- **Forms of distinct types are orthogonal for the Hermitian pairing.** For a smooth almost
complex structure `J` that is skew-adjoint for the metric at every point, such as an orthogonal
one, `α ∧ barStar β = 0` when `α` and `β` have distinct types `(p,q) ≠ (r,s)`. -/
theorem IsOfType.wedgeWith_barHodgeStar_eq_zero (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) {α β : SmoothForm I M ℂ k}
    {p q r s : ℕ} (hα : α.IsOfType J p q) (hβ : β.IsOfType J r s) (hne : (p, q) ≠ (r, s)) :
    SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (SmoothForm.barHodgeStar o hkl β) = 0 := by
  ext x v
  rw [wedgeWith_barHodgeStar_val_apply,
    ((isOfType_iff_forall.1 hβ).2 x).complexAlternatingFormInner_eq_zero (hJ x)
      ((isOfType_iff_forall.1 hα).2 x) hne.symm, zero_mul, SmoothBundleForm.val_zero_apply]

end TauCeti.SmoothForm

/-! ### The conjugate Hodge star of forms of a type -/

namespace TauCeti.SmoothAlmostComplexStructure

open SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (J : SmoothAlmostComplexStructure I M) {n p q p' q' : ℕ}

/-- The conjugate Hodge star of a form of type `(p, q)` in real dimension `2 n` is a form of type
`(p', q')`, where `p + p' = n` and `q + q' = n`. -/
private def typeFormsBarHodgeStar (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) : J.typeForms (F := ℂ) p q →ₗ⋆[ℂ] J.typeForms (F := ℂ) p' q' :=
  ((barHodgeStar o (by omega : p + q + (p' + q') = 2 * n)).comp
      (J.typeForms (F := ℂ) p q).subtype).codRestrict (J.typeForms (F := ℂ) p' q') fun β ↦
    (J.mem_typeForms _ _ _).2 ((isOfType_barHodgeStar_iff o _ hJ rfl rfl (by omega)).2
      ((J.mem_typeForms _ _ _).1 β.property))

/-- The underlying form of `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStar`. -/
private theorem coe_typeFormsBarHodgeStar_apply (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (β : J.typeForms (F := ℂ) p q) :
    (J.typeFormsBarHodgeStar o hJ hp hq β : SmoothForm I M ℂ (p' + q')) =
      barHodgeStar o (by omega) (β : SmoothForm I M ℂ (p + q)) :=
  (rfl)

/-- **The conjugate Hodge star on forms of a type.** For a smooth almost complex structure `J`
skew-adjoint for the metric at every point, on an oriented manifold of real dimension `2 n`, the
conjugate Hodge star `barStar β = ⋆(conj β)` is a conjugate-linear isomorphism from the forms of
type `(p, q)` onto the forms of type `(p', q')`, where `p' = n - p` and `q' = n - q`
(`TauCeti.SmoothForm.isOfType_barHodgeStar_iff`). Its inverse is `(-1) ^ (k l)` times the
conjugate Hodge star, in degrees `k = p + q` and `l = p' + q'`
(`TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv_symm_apply`). -/
def typeFormsBarHodgeStarEquiv (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) : J.typeForms (F := ℂ) p q ≃ₗ⋆[ℂ] J.typeForms (F := ℂ) p' q' where
  toFun := J.typeFormsBarHodgeStar o hJ hp hq
  map_add' := map_add _
  map_smul' := map_smulₛₗ _
  invFun γ := ((-1 : ℂ) ^ ((p + q) * (p' + q'))) •
    J.typeFormsBarHodgeStar o hJ (by omega) (by omega) γ
  left_inv β := Subtype.ext <| by
    rw [Submodule.coe_smul, coe_typeFormsBarHodgeStar_apply, coe_typeFormsBarHodgeStar_apply,
      barHodgeStar_barHodgeStar, neg_one_pow_smul_eq_neg_one_pow_smul ℝ (S := ℂ),
      neg_one_pow_smul_neg_one_pow_smul]
  right_inv γ := Subtype.ext <| by
    rw [coe_typeFormsBarHodgeStar_apply, Submodule.coe_smul, map_smulₛₗ, map_pow, map_neg, map_one,
      coe_typeFormsBarHodgeStar_apply, barHodgeStar_barHodgeStar,
      neg_one_pow_smul_eq_neg_one_pow_smul ℝ (S := ℂ), Nat.mul_comm (p + q),
      neg_one_pow_smul_neg_one_pow_smul]

/-- The conjugate-linear isomorphism
`TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv` is the conjugate Hodge star on
the underlying forms. -/
@[simp]
theorem coe_typeFormsBarHodgeStarEquiv_apply (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (β : J.typeForms (F := ℂ) p q) :
    (J.typeFormsBarHodgeStarEquiv o hJ hp hq β : SmoothForm I M ℂ (p' + q')) =
      barHodgeStar o (by omega) (β : SmoothForm I M ℂ (p + q)) :=
  J.coe_typeFormsBarHodgeStar_apply o hJ hp hq β

/-- **The inverse of the conjugate Hodge star on forms of a type** is `(-1) ^ (k l)` times the
conjugate Hodge star in the other direction, in degrees `k = p + q` and `l = p' + q'`. -/
@[simp]
theorem typeFormsBarHodgeStarEquiv_symm_apply (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (γ : J.typeForms (F := ℂ) p' q') :
    (J.typeFormsBarHodgeStarEquiv o hJ hp hq).symm γ =
      ((-1 : ℂ) ^ ((p + q) * (p' + q'))) •
        J.typeFormsBarHodgeStarEquiv o hJ (by omega) (by omega) γ :=
  -- The inverse field of the structure, with its map unfolded to the conjugate star.
  (rfl)

/-- **The square of the conjugate Hodge star on forms of a type**: going from type `(p, q)` to type
`(p', q')` and back multiplies a form by `(-1) ^ (k l)`, in degrees `k = p + q` and
`l = p' + q'`. -/
@[simp]
theorem typeFormsBarHodgeStarEquiv_typeFormsBarHodgeStarEquiv
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (β : J.typeForms (F := ℂ) p q) :
    J.typeFormsBarHodgeStarEquiv o hJ (by omega) (by omega)
        (J.typeFormsBarHodgeStarEquiv o hJ hp hq β) =
      ((-1 : ℂ) ^ ((p + q) * (p' + q'))) • β := by
  refine Subtype.ext ?_
  rw [coe_typeFormsBarHodgeStarEquiv_apply, coe_typeFormsBarHodgeStarEquiv_apply,
    barHodgeStar_barHodgeStar, Submodule.coe_smul, neg_one_pow_smul_eq_neg_one_pow_smul ℝ (S := ℂ)]

end TauCeti.SmoothAlmostComplexStructure
