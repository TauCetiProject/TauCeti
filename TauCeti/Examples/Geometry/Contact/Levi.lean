/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Standard
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Examples: the sign and the nondegeneracy of the Levi form on `ℝ³`

The Levi form of a `C¹` distribution `D` is `L_D(U, V) = -[U, V] mod D`
(`TauCeti.distributionLeviForm`). Its sign is the one for which a one-form `α` with kernel `D`
carries `L_D` to the restriction of `dα` to `D`
(`TauCeti.SmoothForm.liftQ_distributionLeviForm_kerDistribution`), and a hyperplane field is a
contact structure when `L_D` is nondegenerate (`TauCeti.IsContactDistribution`). This file tests
both conventions on two plane fields of `ℝ³ = ℝ × ℝ × ℝ`, with coordinates `(x, y, z)`.

* **The standard contact structure.** Let `α = dz - x dy` (`TauCeti.standardContactForm`), with
  kernel `ξ` (`TauCeti.standardContactDistribution`). The frame `U = ∂_x`, `V = ∂_y + x ∂_z` of
  `ξ` has `[U, V] = ∂_z` (`TauCeti.lieBracket_standardContactFrame`), so
  `L_ξ(U, V) = -∂_z mod ξ` (`TauCeti.distributionLeviForm_standardContactDistribution_apply`).
  The form `α` takes the value `α(-∂_z) = -1` on this class, and `dα = -dx ∧ dy` gives
  `dα(U, V) = -1` (`mextDeriv_standardContactForm_apply_frame`), so the two sides of the
  general comparison agree here (`standardContactForm_apply_eq_mextDeriv_apply_frame`). With the
  opposite sign convention `+[U, V] mod ξ`, the form `α` would see `α([U, V]) = 1 = -dα(U, V)`
  (`standardContactForm_apply_mlieBracket_frame`), that is, the restriction of `-dα` to `ξ`.
* **An involutive plane field.** The coordinate planes `D = span(∂_x, ∂_y)` (`coordinatePlane`)
  form a smooth distribution of rank `2 = dim ℝ³ - 1` whose planes are proper subspaces
  (`isContMDiffDistribution_coordinatePlane`, `coordinatePlane_ne_top`), so `D` is a hyperplane
  field, exactly as `ξ` is. But `D` is involutive, so its Levi form vanishes
  (`distributionLeviForm_coordinatePlane`), and `u ↦ L_D(u, ·)` is the zero map on a plane, not an
  isomorphism (`not_bijective_distributionLeviForm_coordinatePlane`). Hence `D` is not a contact
  structure (`not_isContactDistribution_coordinatePlane`): having rank `dim M - 1` does not make a
  hyperplane field contact.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.1 (contact structures as maximally non-integrable hyperplane fields) and
  Example 2.1.3 (the standard contact structure on `ℝ³`).
-/

public section

noncomputable section

open Function Module VectorField
open scoped Manifold ContDiff

namespace TauCeti.Examples.ContactLevi

/-! ### The standard contact structure -/

/-- **The exterior derivative of `dz - x dy` on the contact frame.** At `p = (x, y, z)`,
`dα = -dx ∧ dy` takes the value `dα_p(∂_x, ∂_y + x ∂_z) = -1`. -/
theorem mextDeriv_standardContactForm_apply_frame (p : ℝ × ℝ × ℝ) :
    mextDeriv standardContactForm.val p ![((1, 0, 0) : ℝ × ℝ × ℝ), ((0, 1, p.1) : ℝ × ℝ × ℝ)] =
      -1 :=
  -- The tangent spaces of `ℝ³` are `ℝ³` itself, by definition, so the general formula for `dα`
  -- applies to these vectors of `ℝ³`.
  (mextDeriv_standardContactForm_apply p _ _).trans (by norm_num)

/-- **The form `dz - x dy` on its Levi form.** The Levi form of `ξ = ker α`, `α = dz - x dy`,
sends the frame `∂_x`, `∂_y + x ∂_z` of `ξ` to the class of `-∂_z = (0, 0, -1)`
(`TauCeti.distributionLeviForm_standardContactDistribution_apply`), and `α(-∂_z) = -1` is the value
`dα(∂_x, ∂_y + x ∂_z)`, computed from `dα = -dx ∧ dy`. -/
theorem standardContactForm_apply_eq_mextDeriv_apply_frame (p : ℝ × ℝ × ℝ) :
    standardContactForm.val p ![((0, 0, -1) : ℝ × ℝ × ℝ)] =
      mextDeriv standardContactForm.val p
        ![((1, 0, 0) : ℝ × ℝ × ℝ), ((0, 1, p.1) : ℝ × ℝ × ℝ)] := by
  rw [mextDeriv_standardContactForm_apply_frame]
  -- As above, `(0, 0, -1)` is a tangent vector of `ℝ³` by definition.
  exact (standardContactForm_apply p _).trans (by norm_num)

/-- **The opposite sign convention.** The Lie bracket of the frame fields `∂_x` and
`∂_y + x ∂_z` of `ker (dz - x dy)` is `∂_z`, the Reeb field of `α = dz - x dy`, so
`α([∂_x, ∂_y + x ∂_z]) = 1 = -dα(∂_x, ∂_y + x ∂_z)`. A Levi form defined as `+[U, V] mod ξ` would
therefore be carried by `α` to the restriction of `-dα` to `ξ`, not of `dα`. -/
theorem standardContactForm_apply_mlieBracket_frame (p : ℝ × ℝ × ℝ) :
    standardContactForm.val p ![mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun _ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ)) (fun q ↦ ((0, 1, q.1) : ℝ × ℝ × ℝ)) p] =
      -mextDeriv standardContactForm.val p
        ![((1, 0, 0) : ℝ × ℝ × ℝ), ((0, 1, p.1) : ℝ × ℝ × ℝ)] := by
  have hbracket : mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun _ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ)) (fun q ↦ ((0, 1, q.1) : ℝ × ℝ × ℝ)) p =
        standardReebField p :=
    ((congrFun mlieBracket_eq_lieBracket p).trans (lieBracket_standardContactFrame p)).trans
      (standardReebField_apply p).symm
  rw [hbracket, standardContactForm_apply_standardReebField,
    mextDeriv_standardContactForm_apply_frame, neg_neg]

/-! ### The involutive plane field `span(∂_x, ∂_y)` -/

/-- The coordinate plane `span(∂_x, ∂_y)` of `ℝ³`, the kernel of `dz`. Taken at every point, it is
an involutive plane field (`distributionLeviForm_coordinatePlane`). -/
def coordinatePlane : Submodule ℝ (ℝ × ℝ × ℝ) :=
  Submodule.span ℝ {(1, 0, 0), (0, 1, 0)}

/-- A vector `(a, b, c)` lies in the coordinate plane `span(∂_x, ∂_y)` exactly when `c = 0`. -/
@[simp]
theorem mem_coordinatePlane {v : ℝ × ℝ × ℝ} : v ∈ coordinatePlane ↔ v.2.2 = 0 := by
  refine Submodule.mem_span_pair.trans ⟨?_, fun hv ↦ ⟨v.1, v.2.1, ?_⟩⟩
  · rintro ⟨a, b, rfl⟩
    simp
  · ext <;> simp [hv]

/-- The coordinate plane `span(∂_x, ∂_y)` is a proper subspace of `ℝ³`. -/
theorem coordinatePlane_ne_top : coordinatePlane ≠ ⊤ := fun h ↦ by
  simpa using (h ▸ Submodule.mem_top : ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ coordinatePlane)

/-- The coordinate plane `span(∂_x, ∂_y)` has dimension `2 = dim ℝ³ - 1`. -/
theorem finrank_coordinatePlane :
    finrank ℝ coordinatePlane = finrank ℝ (ℝ × ℝ × ℝ) - 1 := by
  have hli : LinearIndependent ℝ ![((1, 0, 0) : ℝ × ℝ × ℝ), (0, 1, 0)] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add, Prod.mk_eq_zero] at hst
    exact ⟨hst.1, hst.2.1⟩
  rw [coordinatePlane, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli]
  simp

variable (n : ℕ∞ω)

/-- The coordinate planes `span(∂_x, ∂_y)` form a `C^n` distribution on `ℝ³` of rank
`2 = dim ℝ³ - 1`, the rank of a contact structure. -/
theorem isContMDiffDistribution_coordinatePlane :
    IsContMDiffDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) n (finrank ℝ (ℝ × ℝ × ℝ) - 1)
      (fun _ : ℝ × ℝ × ℝ ↦ coordinatePlane) :=
  finrank_coordinatePlane ▸ isContMDiffDistribution_const coordinatePlane

/-- The Levi form of the involutive plane field `span(∂_x, ∂_y)` on `ℝ³` vanishes at every
point. -/
theorem distributionLeviForm_coordinatePlane (p : ℝ × ℝ × ℝ) :
    distributionLeviForm (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (fun _ : ℝ × ℝ × ℝ ↦ coordinatePlane) p = 0 :=
  (isInvolutiveDistribution_const
    coordinatePlane.isClosed_of_finiteDimensional).distributionLeviForm_eq_zero p

/-- The Levi form of the plane field `span(∂_x, ∂_y)` on `ℝ³` is degenerate at every point: the
map `u ↦ L_D(u, ·)` is zero on the plane `D`, so it is not an isomorphism onto
`Hom(D, T ℝ³ ⧸ D)`. -/
theorem not_bijective_distributionLeviForm_coordinatePlane (p : ℝ × ℝ × ℝ) :
    ¬Bijective
      (distributionLeviForm (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (fun _ : ℝ × ℝ × ℝ ↦ coordinatePlane) p) := by
  intro h
  rw [distributionLeviForm_coordinatePlane] at h
  -- The zero map sends `∂_x` and `0` to the same bilinear map, the zero map.
  have hx := h.injective (a₁ := ⟨((1, 0, 0) : ℝ × ℝ × ℝ), mem_coordinatePlane.mpr rfl⟩)
    (a₂ := ⟨((0, 0, 0) : ℝ × ℝ × ℝ), mem_coordinatePlane.mpr rfl⟩) rfl
  exact one_ne_zero (congrArg Prod.fst (congrArg Subtype.val hx))

/-- **Rank does not make a hyperplane field contact.** The plane field `span(∂_x, ∂_y)` on `ℝ³`
is a smooth distribution of rank `dim ℝ³ - 1` by proper subspaces, but it is not a contact
structure, since its Levi form is degenerate. -/
theorem not_isContactDistribution_coordinatePlane :
    ¬IsContactDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) n (fun _ : ℝ × ℝ × ℝ ↦ coordinatePlane) :=
  fun h ↦ not_bijective_distributionLeviForm_coordinatePlane 0 (h.bijective_distributionLeviForm 0)

end TauCeti.Examples.ContactLevi
