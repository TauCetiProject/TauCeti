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
star (Demailly, Chapter VI, (5.2)–(5.3)), while the conjugate star gives the Hermitian pairing,
pointwise `α ∧ barStar β = h(β, α) vol` (`Orientation.complexWedgePairing_barHodgeStar`).

**Types.** At each point the complex-linear star is the star `Orientation.complexFormHodgeStar` of
complex-valued forms on the tangent space (`TauCeti.SmoothForm.coe_complexHodgeStar_apply`). Let
`J` be an almost complex structure orthogonal for the metric, so that `J` is skew-adjoint on every
tangent space. Then `⋆` commutes with the derivation action of `J`, and on a manifold of real
dimension `2 n` it maps the forms of type `(p,q)` onto those of type `(n - q, n - p)`, while
`barStar` maps them onto those of type `(n - p, n - q)`; both intertwine the type projections
accordingly. By this type law, `-⋆ ∂ ⋆` lowers the type `(p,q)` to `(p,q-1)`, as the formal
adjoint of `∂bar` must.

## Main definitions

* `TauCeti.SmoothForm.complexHodgeStar o hkl`: the complex-linear Hodge star of complex-valued
  smooth `k`-forms.
* `TauCeti.SmoothForm.barHodgeStar o hkl`: the conjugate Hodge star `β ↦ ⋆(conj β)`.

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
* `TauCeti.SmoothForm.coe_complexHodgeStar_apply`: the complex-linear star at a point.
* `TauCeti.SmoothForm.alternatingDerivation_complexHodgeStar`: for orthogonal `J`, the star
  commutes with the derivation action of `J`.
* `TauCeti.SmoothForm.isOfType_complexHodgeStar_iff`,
  `TauCeti.SmoothForm.isOfType_barHodgeStar_iff`: the type laws `⋆ : Ω^(p,q) → Ω^(n-q,n-p)` and
  `barStar : Ω^(p,q) → Ω^(n-p,n-q)`.
* `TauCeti.SmoothForm.complexHodgeStar_typeProjection`,
  `TauCeti.SmoothForm.barHodgeStar_typeProjection`: both stars intertwine the type projections.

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

/-! ### Values and types -/

/-- At every point, the complex-linear Hodge star of a complex-valued form is the complex-linear
Hodge star `Orientation.complexFormHodgeStar` of the tangent space. -/
theorem coe_complexHodgeStar_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℂ k) (x : M) :
    (complexHodgeStar o hkl α).val x =
      (letI := o.fact_finrank_tangentSpace x
       (o.orientationAt x).complexFormHodgeStar
         (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (α.val x)) := by
  let := o.fact_finrank_tangentSpace x
  have hmap (L : ℂ →L[ℝ] ℝ) :
      RoughForm.mapCoeff L α.val x = L.compContinuousAlternatingMap (α.val x) := by
    ext v
    simp
  rw [Orientation.complexFormHodgeStar_apply, complexHodgeStar, complexifyLinearMap_apply]
  ext v
  simp [RoughForm.hodgeStar_apply, hmap]

variable {J : SmoothAlmostComplexStructure I M}

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- An orthogonal almost complex structure is skew-adjoint on every tangent space. -/
private theorem inner_apply_left_of_orthogonal
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (x : M)
    (u w : TangentSpace I x) : ⟪J x u, w⟫ = -⟪u, J x w⟫ := by
  simpa using (J.almostComplexStructureAt x).bilinForm_apply_left_eq_neg_apply_right
    (g := innerₗ (TangentSpace I x)) (fun a b ↦ by simpa using hJ x a b) u w

/-- For an almost complex structure `J` orthogonal for the metric, the derivation action of `J`
commutes with the complex-linear Hodge star of complex-valued forms. -/
theorem alternatingDerivation_complexHodgeStar (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (α : SmoothForm I M ℂ k) :
    J.toEndomorphism.alternatingDerivation (complexHodgeStar o hkl α) =
      complexHodgeStar o hkl (J.toEndomorphism.alternatingDerivation α) :=
  Subtype.ext <| funext fun x ↦ by
    let := o.fact_finrank_tangentSpace x
    simp only [ContMDiffSection.coe_alternatingDerivation, coe_complexHodgeStar_apply]
    exact (o.orientationAt x).alternatingDerivation_complexFormHodgeStar _
      (inner_apply_left_of_orthogonal hJ x) _

/-- **The type law for the complex-linear Hodge star.** For an almost complex structure `J`
orthogonal for the metric, `⋆` maps the complex-valued `k`-forms of type `(p,q)` onto the
`l`-forms of type `(p',q')` whenever `p' - q' = p - q`. On a manifold of real dimension `2 n` and
for `p, q ≤ n`, this is `⋆ : Ω^(p,q) → Ω^(n-q,n-p)`. -/
theorem isOfType_complexHodgeStar_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) {p q p' q' : ℕ}
    (hpq : p + q = k) (hpq' : p' + q' = l) (h : p + q' = p' + q) {α : SmoothForm I M ℂ k} :
    (complexHodgeStar o hkl α).IsOfType J p' q' ↔ α.IsOfType J p q := by
  simp only [isOfType_iff_forall, hpq, hpq', true_and]
  refine forall_congr' fun x ↦ ?_
  let := o.fact_finrank_tangentSpace x
  rw [coe_complexHodgeStar_apply]
  exact (o.orientationAt x).isOfType_complexFormHodgeStar_iff _
    (inner_apply_left_of_orthogonal hJ x) hpq hpq' h

/-- **The type law for the conjugate Hodge star.** For an almost complex structure `J` orthogonal
for the metric, `barStar` maps the complex-valued `k`-forms of type `(p,q)` onto the `l`-forms of
type `(p',q')` whenever `p' - q' = q - p`. On a manifold of real dimension `2 n` and for
`p, q ≤ n`, this is `barStar : Ω^(p,q) → Ω^(n-p,n-q)`. -/
theorem isOfType_barHodgeStar_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) {p q p' q' : ℕ}
    (hpq : p + q = k) (hpq' : p' + q' = l) (h : q + q' = p' + p) {β : SmoothForm I M ℂ k} :
    (barHodgeStar o hkl β).IsOfType J p' q' ↔ β.IsOfType J p q := by
  have hconj : ∀ (c : ℂ) (z : ℂ), (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) =
      conj c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := fun c z ↦ by simp
  rw [barHodgeStar_apply, isOfType_complexHodgeStar_iff o hkl hJ (p := q) (q := p) (by omega)
    hpq' h]
  refine ⟨fun hβ ↦ ?_, fun hβ ↦ hβ.mapCoeff_of_map_smul_conj hconj⟩
  have hinv : mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) = β :=
    Subtype.ext (by ext x v; simp)
  simpa only [hinv] using hβ.mapCoeff_of_map_smul_conj hconj

/-- **The complex-linear Hodge star intertwines the type projections.** For an almost complex
structure `J` orthogonal for the metric, `⋆` sends the type-`(p,q)` component of a complex-valued
`k`-form to the type-`(p',q')` component of its star whenever `p' - q' = p - q`. On a manifold of
real dimension `2 n` and for `p, q ≤ n`, this is `⋆(α^(p,q)) = (⋆α)^(n-q,n-p)`. -/
theorem complexHodgeStar_typeProjection (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) {p q p' q' : ℕ}
    (hpq : p + q = k) (hpq' : p' + q' = l) (h : p + q' = p' + q) (α : SmoothForm I M ℂ k) :
    complexHodgeStar o hkl (J.typeProjection p q α) =
      J.typeProjection p' q' (complexHodgeStar o hkl α) := by
  -- Expand `α` into its type components: only the type-`(p,q)` component contributes.
  conv_rhs => rw [← J.sum_typeProjection α]
  rw [map_sum, map_sum, Finset.sum_eq_single (p, q)]
  · exact (((isOfType_complexHodgeStar_iff o hkl hJ hpq hpq' h).2
      (J.isOfType_typeProjection hpq α)).typeProjection_self).symm
  · rintro ⟨r, s⟩ hrs hne
    have hrs' : r + s = k := Finset.mem_antidiagonal.1 hrs
    -- The star `β` of the type-`(r,s)` component is an eigenvector of the derivation of `J` for
    -- the eigenvalue `(r - s) i`, while that derivation acts on the type-`(p',q')` component of
    -- `β` by the different eigenvalue `(p' - q') i`; so that component vanishes.
    have hβ : J.toEndomorphism.alternatingDerivation
        (complexHodgeStar o hkl (J.typeProjection r s α)) =
          (((r : ℂ) - s) * Complex.I) • complexHodgeStar o hkl (J.typeProjection r s α) := by
      rw [alternatingDerivation_complexHodgeStar o hkl hJ,
        (isOfType_iff.1 (J.isOfType_typeProjection hrs' α)).2, map_smul]
    have hne' : ((p' : ℂ) - q') * Complex.I - ((r : ℂ) - s) * Complex.I ≠ 0 := by
      rw [← sub_mul]
      refine mul_ne_zero (fun heq ↦ hne ?_) Complex.I_ne_zero
      have hint : ((p' : ℤ) - q') - (r - s) = 0 := by exact_mod_cast heq
      ext <;> simp only <;> omega
    refine Subtype.ext <| funext fun x ↦ ?_
    have hx := congrArg (fun φ : SmoothForm I M ℂ l ↦
      (J.toEndomorphism x).typeProjection p' q' (φ.val x)) hβ
    have hsmul (c : ℂ) (φ : SmoothForm I M ℂ l) : (c • φ).val x = c • φ.val x := (rfl)
    simp only [ContMDiffSection.coe_alternatingDerivation, hsmul, map_smul,
      ContinuousLinearMap.typeProjection_alternatingDerivation (fun v ↦ J.apply_apply x v)] at hx
    have h0 : (((p' : ℂ) - q') * Complex.I - ((r : ℂ) - s) * Complex.I) •
        (J.toEndomorphism x).typeProjection p' q'
          ((complexHodgeStar o hkl (J.typeProjection r s α)).val x) = 0 := by
      rw [sub_smul, hx, sub_self]
    simpa [SmoothAlmostComplexStructure.coe_typeProjection] using
      (smul_eq_zero.1 h0).resolve_left hne'
  · exact fun hn ↦ absurd (Finset.mem_antidiagonal.2 hpq) hn

/-- **The conjugate Hodge star intertwines the type projections.** For an almost complex structure
`J` orthogonal for the metric, `barStar` sends the type-`(p,q)` component of a complex-valued
`k`-form to the type-`(p',q')` component of its conjugate star whenever `p' - q' = q - p`. On a
manifold of real dimension `2 n` and for `p, q ≤ n`, this is
`barStar(β^(p,q)) = (barStar β)^(n-p,n-q)`. -/
theorem barHodgeStar_typeProjection (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) {p q p' q' : ℕ}
    (hpq : p + q = k) (hpq' : p' + q' = l) (h : q + q' = p' + p) (β : SmoothForm I M ℂ k) :
    barHodgeStar o hkl (J.typeProjection p q β) =
      J.typeProjection p' q' (barHodgeStar o hkl β) := by
  rw [barHodgeStar_apply, barHodgeStar_apply,
    J.mapCoeff_typeProjection_of_map_smul_conj (fun c z ↦ by simp),
    complexHodgeStar_typeProjection o hkl hJ (by omega) hpq' h]

end TauCeti.SmoothForm
