/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Complex.Basic

/-!
# The complex-linear Hodge star of complex-valued forms

Let `V` be an oriented finite-dimensional real inner product space. The identification
`TauCeti.complexAlternatingFormEquiv` of `ℂ ⊗[ℝ] ⋀ᵏ V` with the complex-valued `k`-forms
`V [⋀^Fin k]→L[ℝ] ℂ` transports the complex-linear Hodge star `Orientation.complexHodgeStar` to
complex-valued forms (`Orientation.complexFormHodgeStar`), just as
`Orientation.formHodgeStar` transports the real star to real-valued forms. It is
`⋆(α + i β) = ⋆α + i ⋆β` for the Hodge star of real-valued forms, has square `(-1) ^ (k l)` and
preserves the Hermitian Gram product `TauCeti.complexAlternatingFormInner`.

For a skew-adjoint `J` the star commutes with the derivation action of `J`, so it obeys the
**type law**: it sends the forms of type `(p,q)` onto the forms of type `(p',q')` with
`p' - q' = p - q`, that is onto type `(m - q, m - p)` when `V` has real dimension `2 m`. For
`J² = -1` it accordingly intertwines the type projections. This is the pointwise form of the type
law of the Hodge star of complex-valued differential forms on a Hermitian manifold.

## Main definitions

* `Orientation.complexFormHodgeStar`: the complex-linear Hodge star of complex-valued forms.

## Main results

* `Orientation.complexFormHodgeStar_apply`: `⋆(α + i β) = ⋆α + i ⋆β`.
* `Orientation.complexFormHodgeStar_complexFormHodgeStar`,
  `Orientation.complexAlternatingFormInner_complexFormHodgeStar`: `⋆⋆ = (-1) ^ (k l)`, and `⋆`
  preserves the Hermitian Gram product.
* `Orientation.alternatingDerivation_complexFormHodgeStar`: for skew-adjoint `J`, the complex
  Hodge star commutes with the derivation action of `J`.
* `Orientation.isOfType_complexFormHodgeStar_iff`: the type law, `⋆` sends the forms of type
  `(p,q)` onto those of type `(p',q')` with `p' - q' = p - q`.
* `Orientation.complexFormHodgeStar_typeProjection`: for an orthogonal complex structure, `⋆`
  intertwines the type projections.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 1.2.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5.
-/

public section

noncomputable section

open Complex Module TauCeti
open scoped TensorProduct RealInnerProductSpace

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) {k l : ℕ}

/-- The **complex-linear Hodge star of complex-valued forms**, `k`-forms to `l`-forms for
`k + l = finrank ℝ V`: the complex-linear Hodge star of `ℂ ⊗[ℝ] ⋀ᵏ V`
(`Orientation.complexHodgeStar`) transported along `TauCeti.complexAlternatingFormEquiv`. It is the
complex-linear extension of the Hodge star of real-valued forms, `⋆(α + i β) = ⋆α + i ⋆β`
(`Orientation.complexFormHodgeStar_apply`). -/
def complexFormHodgeStar (hkl : k + l = finrank ℝ V) :
    (V [⋀^Fin k]→L[ℝ] ℂ) ≃ₗ[ℂ] V [⋀^Fin l]→L[ℝ] ℂ :=
  ((complexAlternatingFormEquiv V k).symm.trans (o.complexHodgeStar hkl)).trans
    (complexAlternatingFormEquiv V l)

/-- The complex Hodge star of the form of a complexified `k`-vector `x` is the form of `⋆x`. -/
@[simp]
theorem complexFormHodgeStar_complexAlternatingFormEquiv (hkl : k + l = finrank ℝ V)
    (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    o.complexFormHodgeStar hkl (complexAlternatingFormEquiv V k x) =
      complexAlternatingFormEquiv V l (o.complexHodgeStar hkl x) := by
  simp [complexFormHodgeStar]

/-- The complex-linear Hodge star of a complex-valued form `α` is `⋆(Re α) + i ⋆(Im α)`, for the
Hodge star `Orientation.formHodgeStar` of real-valued forms. -/
theorem complexFormHodgeStar_apply (hkl : k + l = finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    o.complexFormHodgeStar hkl α =
      ofRealCLM.compContinuousAlternatingMap
          (o.formHodgeStar hkl (reCLM.compContinuousAlternatingMap α)) +
        I • ofRealCLM.compContinuousAlternatingMap
          (o.formHodgeStar hkl (imCLM.compContinuousAlternatingMap α)) := by
  simp only [complexFormHodgeStar, LinearEquiv.trans_apply, complexAlternatingFormEquiv_symm_apply,
    map_add, complexHodgeStar_tmul, TensorProduct.tmul_eq_smul_one_tmul I, map_smul,
    complexAlternatingFormEquiv_one_tmul, ← formHodgeStar_alternatingFormEquiv,
    LinearEquiv.apply_symm_apply]

/-- **The square of the complex Hodge star of forms**: `⋆⋆α = (-1) ^ (k l) α` for a complex-valued
`k`-form `α`. -/
theorem complexFormHodgeStar_complexFormHodgeStar (hkl : k + l = finrank ℝ V)
    (hlk : l + k = finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    o.complexFormHodgeStar hlk (o.complexFormHodgeStar hkl α) = (-1 : ℂ) ^ (k * l) • α := by
  obtain ⟨x, rfl⟩ := (complexAlternatingFormEquiv V k).surjective α
  simp [complexHodgeStar_complexHodgeStar]

/-- The complex Hodge star of forms preserves the Hermitian Gram product. -/
@[simp]
theorem complexAlternatingFormInner_complexFormHodgeStar (hkl : k + l = finrank ℝ V)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V l (o.complexFormHodgeStar hkl α) (o.complexFormHodgeStar hkl β) =
      complexAlternatingFormInner V k α β := by
  obtain ⟨x, rfl⟩ := (complexAlternatingFormEquiv V k).surjective α
  obtain ⟨y, rfl⟩ := (complexAlternatingFormEquiv V k).surjective β
  simp [complexAlternatingFormInner_complexAlternatingFormEquiv,
    sesqComplexification_complexHodgeStar]

/-- The complex-linear Hodge star of a real-valued form is the Hodge star of real-valued forms. -/
@[simp]
theorem complexFormHodgeStar_ofRealCLM (hkl : k + l = finrank ℝ V) (a : V [⋀^Fin k]→L[ℝ] ℝ) :
    o.complexFormHodgeStar hkl (ofRealCLM.compContinuousAlternatingMap a) =
      ofRealCLM.compContinuousAlternatingMap (o.formHodgeStar hkl a) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective a
  simp [← complexAlternatingFormEquiv_one_tmul, complexHodgeStar_tmul,
    formHodgeStar_alternatingFormEquiv]

/-- The derivation action of a skew-adjoint endomorphism `J`, such as an orthogonal complex
structure, commutes with the complex Hodge star of complex-valued forms. -/
theorem alternatingDerivation_complexFormHodgeStar (hkl : k + l = finrank ℝ V) {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    J.alternatingDerivation (o.complexFormHodgeStar hkl α) =
      o.complexFormHodgeStar hkl (J.alternatingDerivation α) := by
  obtain ⟨x, rfl⟩ := (complexAlternatingFormEquiv V k).surjective α
  simp [alternatingDerivation_complexAlternatingFormEquiv hJ,
    o.complexHodgeStar_lieMap hkl (fun u w ↦ hJ u w)]

/-- **The type law for the complex Hodge star of forms.** For a skew-adjoint endomorphism `J`,
such as an orthogonal complex structure, `⋆` maps the complex-valued `k`-forms of type `(p,q)`
onto the `l`-forms of type `(p',q')` whenever `p' - q' = p - q`. If `finrank ℝ V = 2 * m` and
`p, q ≤ m`, this is `(p', q') = (m - q, m - p)`. -/
theorem isOfType_complexFormHodgeStar_iff (hkl : k + l = finrank ℝ V) {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) {p q p' q' : ℕ} (hpq : p + q = k) (hpq' : p' + q' = l)
    (h : p + q' = p' + q) {α : V [⋀^Fin k]→L[ℝ] ℂ} :
    (o.complexFormHodgeStar hkl α).IsOfType J p' q' ↔ α.IsOfType J p q := by
  obtain ⟨x, rfl⟩ := (complexAlternatingFormEquiv V k).surjective α
  rw [complexFormHodgeStar_complexAlternatingFormEquiv,
    isOfType_complexAlternatingFormEquiv_iff hJ hpq',
    isOfType_complexAlternatingFormEquiv_iff hJ hpq,
    o.complexHodgeStar_mem_typeSubmodule_iff hkl (fun u w ↦ hJ u w) (p := q) (q := p) (p' := q')
      (q' := p') (by omega) (by omega) (by omega)]

/-- **The complex Hodge star of forms intertwines the type projections.** For an orthogonal
complex structure `J`, `⋆` sends the type-`(p,q)` component of a complex-valued `k`-form to the
type-`(p',q')` component of its star whenever `p' - q' = p - q`. If `finrank ℝ V = 2 * m` and
`p, q ≤ m`, this is `⋆(α^(p,q)) = (⋆α)^(m-q,m-p)`. -/
theorem complexFormHodgeStar_typeProjection (hkl : k + l = finrank ℝ V) {J : V →L[ℝ] V}
    (hJJ : ∀ v, J (J v) = -v) (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) {p q p' q' : ℕ}
    (hpq : p + q = k) (hpq' : p' + q' = l) (h : p + q' = p' + q) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    o.complexFormHodgeStar hkl (J.typeProjection p q α) =
      J.typeProjection p' q' (o.complexFormHodgeStar hkl α) := by
  -- Expand `α` into its type components: only the type-`(p,q)` component contributes.
  conv_rhs => rw [← J.sum_typeProjection α]
  rw [map_sum, map_sum, Finset.sum_eq_single (p, q)]
  · exact (((o.isOfType_complexFormHodgeStar_iff hkl hJ hpq hpq' h).2
      (ContinuousLinearMap.isOfType_typeProjection hJJ hpq α)).typeProjection_self).symm
  · -- The star of the type-`(r,s)` component is an eigenvector of the derivation of `J` for the
    -- eigenvalue `(r - s) i ≠ (p' - q') i`, so it has no type-`(p',q')` component.
    rintro ⟨r, s⟩ hrs hne
    refine ContinuousLinearMap.typeProjection_eq_zero_of_alternatingDerivation_eq_smul hJJ
      (c := ((r : ℂ) - s) * I) (fun heq ↦ hne ?_) ?_
    · have hint : ((r : ℤ) - s) = p' - q' := by
        exact_mod_cast mul_right_cancel₀ I_ne_zero heq
      have := Finset.mem_antidiagonal.1 hrs
      ext <;> simp only <;> omega
    · rw [o.alternatingDerivation_complexFormHodgeStar hkl hJ,
        (ContinuousLinearMap.isOfType_typeProjection hJJ (Finset.mem_antidiagonal.1 hrs)
          α).alternatingDerivation_eq,
        map_smul]
  · exact fun hn ↦ absurd (Finset.mem_antidiagonal.2 hpq) hn

end Orientation
