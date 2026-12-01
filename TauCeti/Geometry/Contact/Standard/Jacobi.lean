/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Jacobi
public import TauCeti.Geometry.Contact.Standard
import TauCeti.Geometry.Contact.Rescale
import TauCeti.Geometry.Contact.Standard.Hamiltonian
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Prod

/-!
# The Jacobi bracket of the standard contact form

On `ℝ³ = ℝ × ℝ × ℝ` with coordinates `p = (x, y, z)`, let `α = dz - x dy` be the standard contact
form (`TauCeti.standardContactForm`), with Reeb vector field `R_α = ∂_z` and contact Hamiltonian
vector fields `X_f = (x f_z + f_y) ∂_x - f_x ∂_y + (f - x f_x) ∂_z`
(`TauCeti.contactHamiltonianVectorField_standardContactForm`). This file computes its Jacobi bracket
`{f, g}_α = dα(X_f, X_g) + f R_α(g) - g R_α(f)` (`TauCeti.SmoothForm.jacobiBracket`) in
coordinates. Writing `f_x`, `f_y`, `f_z` for the partial derivatives of `f`,

`{f, g}_α = (x f_z + f_y) g_x - f_x g_y + (f - x f_x) g_z - g f_z`

(`TauCeti.jacobiBracket_standardContactForm`), the derivative `X_f(g)` of `g` along `X_f`
corrected by `-g R_α(f)`. As for the contact Hamiltonian vector fields, the formula holds for all
functions, with the Fréchet derivative of a function read as zero where it is not differentiable.

For the coordinate functions it gives

`{x, y}_α = -1`,  `{y, z}_α = y`,  `{z, x}_α = 0`

(`TauCeti.jacobiBracket_standardContactForm_x_y`, `TauCeti.jacobiBracket_standardContactForm_y_z`,
`TauCeti.jacobiBracket_standardContactForm_z_x`). The bracket `{x, y}_α` is entirely the term
`dα(X_x, X_y) = -1`, since `R_α x = R_α y = 0`. By
`TauCeti.SmoothForm.IsContactForm.contactHamiltonianVectorField_jacobiBracket`, the Lie bracket of
`X_x = -∂_y` and `X_y = ∂_x + y ∂_z` is therefore the contact Hamiltonian vector field of the
constant `-1`, which is `-R_α = -∂_z`
(`TauCeti.mlieBracket_contactHamiltonianVectorField_standardContactForm_x_y`). This fixes the
sign of the `dα` term in the bracket: with `-dα(X_f, X_g)` in its place, `{x, y}` would be `+1`,
whose contact Hamiltonian vector field `∂_z` is not `[X_x, X_y]`.

The three coordinate brackets are stated as equalities of functions, so they rewrite iterated
brackets of coordinates. For instance the three terms of the Jacobi identity
`{x, {y, z}} + {y, {z, x}} + {z, {x, y}} = 0` become `{x, y} = -1`, `{y, 0} = 0` and
`{z, -1} = R_α z = 1`, the last two by `TauCeti.SmoothForm.IsContactForm.jacobiBracket_const_right`.

The same computations fix the transition law between trivializations of the contact line. For the
contact form `α' = 2α`, which has the same kernel and coorientation, the field `X_x = -∂_y` takes
the value `α'(X_x) = 2x`
(`TauCeti.two_smul_standardContactForm_apply_contactHamiltonianVectorField_x`), and it is the
`α'`-Hamiltonian field of `2x`
(`TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_two_mul_x`): the section of
the contact line represented by `x` for `α` is represented by `2x` for `α'`. Accordingly
`{2x, 2y}_(α') = -2 = 2 {x, y}_α`
(`TauCeti.jacobiBracket_two_smul_standardContactForm_two_mul_x_two_mul_y`), an instance of
`{h f, h g}_(h α) = h {f, g}_α` (`TauCeti.SmoothForm.IsContactForm.jacobiBracket_of_eq_smul`). The
rule `f ↦ f / h` would represent the section by `x / 2`, whose `α'`-Hamiltonian field is
`-¼ ∂_y ≠ X_x` (`TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two`,
`TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two_ne`).

## Main results

* `TauCeti.jacobiBracket_standardContactForm`: the Jacobi bracket of `dz - x dy` in coordinates.
* `TauCeti.jacobiBracket_standardContactForm_x_y`, `TauCeti.jacobiBracket_standardContactForm_y_z`,
  `TauCeti.jacobiBracket_standardContactForm_z_x`: the brackets of the coordinate functions.
* `TauCeti.mlieBracket_contactHamiltonianVectorField_standardContactForm_x_y`:
  `[X_x, X_y] = X_(-1) = -∂_z`.
* `TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_two_mul_x`,
  `TauCeti.jacobiBracket_two_smul_standardContactForm_two_mul_x_two_mul_y`: for `α' = 2α`, the
  `α'`-Hamiltonian field of `2x` is `X_x`, and `{2x, 2y}_(α') = -2`.
* `TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two_ne`: the
  `α'`-Hamiltonian field of `x / 2` is not `X_x`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Section 2.3 (contact Hamiltonians and the Jacobi bracket).
-/

public section

noncomputable section

open VectorField
open scoped Manifold

namespace TauCeti

/-- **The Jacobi bracket of `dz - x dy`.** For all functions `f` and `g` on `ℝ³`, the Jacobi bracket
for the standard contact form is
`{f, g}_α = (x f_z + f_y) g_x - f_x g_y + (f - x f_x) g_z - g f_z`, where `f_x = df(∂_x)`,
`f_y = df(∂_y)`, `f_z = df(∂_z)`, and similarly for `g`. -/
theorem jacobiBracket_standardContactForm (f g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    standardContactForm.jacobiBracket f g p =
      (p.1 * fderiv ℝ f p (0, 0, 1) + fderiv ℝ f p (0, 1, 0)) * fderiv ℝ g p (1, 0, 0) -
          fderiv ℝ f p (1, 0, 0) * fderiv ℝ g p (0, 1, 0) +
        (f p - p.1 * fderiv ℝ f p (1, 0, 0)) * fderiv ℝ g p (0, 0, 1) -
          g p * fderiv ℝ f p (0, 0, 1) := by
  -- `{f, g}_α = X_f(g) - g R_α(f)`, with `X_f(g)` expanded in the coordinates of `X_f`.
  rw [isContactForm_standardContactForm.jacobiBracket_eq_mvfderiv, mvfderiv_eq_fderiv_apply,
    mvfderiv_eq_fderiv_apply, reebVectorField_standardContactForm, standardReebField_apply,
    ← ContinuousLinearMap.coe_coe (fderiv ℝ g p), LinearMap.apply_eq_smul_add_smul_add_smul _
      (standardContactForm.contactHamiltonianVectorField f p),
    contactHamiltonianVectorField_standardContactForm]
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul]
  ring

/-- The Jacobi bracket of the coordinates `x` and `y` for `dz - x dy` is `{x, y}_α = -1`. -/
@[simp]
theorem jacobiBracket_standardContactForm_x_y :
    standardContactForm.jacobiBracket (fun q ↦ q.1) (fun q ↦ q.2.1) = fun _ ↦ -1 := by
  funext p
  rw [jacobiBracket_standardContactForm, fderiv_fst, hasFDerivAt_snd.fst.fderiv]
  simp

/-- The Jacobi bracket of the coordinates `y` and `z` for `dz - x dy` is `{y, z}_α = y`. -/
@[simp]
theorem jacobiBracket_standardContactForm_y_z :
    standardContactForm.jacobiBracket (fun q ↦ q.2.1) (fun q ↦ q.2.2) = fun q ↦ q.2.1 := by
  funext p
  rw [jacobiBracket_standardContactForm, hasFDerivAt_snd.fst.fderiv, hasFDerivAt_snd.snd.fderiv]
  simp

/-- The Jacobi bracket of the coordinates `z` and `x` for `dz - x dy` is `{z, x}_α = 0`. -/
@[simp]
theorem jacobiBracket_standardContactForm_z_x :
    standardContactForm.jacobiBracket (fun q ↦ q.2.2) (fun q ↦ q.1) = fun _ ↦ 0 := by
  funext p
  rw [jacobiBracket_standardContactForm, hasFDerivAt_snd.snd.fderiv, fderiv_fst]
  simp

/-- **The Lie bracket of `X_x` and `X_y`.** For `dz - x dy`, the Lie bracket of the contact
Hamiltonian vector fields `X_x = -∂_y` and `X_y = ∂_x + y ∂_z` is minus the Reeb vector field,
`[X_x, X_y] = -∂_z`. This is the contact Hamiltonian vector field `X_(-1) = -R_α` of the constant
`-1 = {x, y}_α`. -/
theorem mlieBracket_contactHamiltonianVectorField_standardContactForm_x_y :
    mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (standardContactForm.contactHamiltonianVectorField fun q ↦ q.1)
        (standardContactForm.contactHamiltonianVectorField fun q ↦ q.2.1) =
      -standardReebField := by
  rw [← isContactForm_standardContactForm.contactHamiltonianVectorField_jacobiBracket
      contDiff_fst.contMDiff contDiff_snd.fst.contMDiff, jacobiBracket_standardContactForm_x_y,
    isContactForm_standardContactForm.contactHamiltonianVectorField_const,
    funext reebVectorField_standardContactForm, neg_one_smul]

/-! ### Changing the contact form to `2α` -/

/-- The contact form `α' = 2α` is `2` times `dz - x dy` at every point, the hypothesis of the
transition laws of `TauCeti.Geometry.Contact.Rescale` for the constant multiplier `2`. -/
private theorem two_smul_standardContactForm_val (p : ℝ × ℝ × ℝ) :
    ((2 : ℝ) • standardContactForm).val p = (fun _ ↦ (2 : ℝ)) p • standardContactForm.val p := by
  rw [Submodule.coe_smul, Pi.smul_apply]

/-- The Hamiltonian `2x` is the product of the multiplier `2` with the coordinate `x`. -/
private theorem two_mul_fst_eq_mul :
    (fun q : ℝ × ℝ × ℝ ↦ 2 * q.1) = (fun _ ↦ (2 : ℝ)) * fun q ↦ q.1 := by
  funext q
  rw [Pi.mul_apply]

/-- **`X_x` in the trivialization `α' = 2α`.** The contact Hamiltonian vector field of `2x` for
`α' = 2 (dz - x dy)` is `X_x = -∂_y`, the field of `x` for `dz - x dy`
(`TauCeti.contactHamiltonianVectorField_standardContactForm_x`). So the section of the contact
line represented by `x` for `α` is represented by `2x`, not by `x / 2`, for `α'`. -/
theorem contactHamiltonianVectorField_two_smul_standardContactForm_two_mul_x :
    ((2 : ℝ) • standardContactForm).contactHamiltonianVectorField (fun q ↦ 2 * q.1) =
      standardContactForm.contactHamiltonianVectorField fun q ↦ q.1 := by
  rw [two_mul_fst_eq_mul]
  exact isContactForm_standardContactForm.contactHamiltonianVectorField_of_eq_smul
    contMDiff_const (fun _ ↦ two_ne_zero) two_smul_standardContactForm_val
    (contDiff_fst.contMDiff.mdifferentiable one_ne_zero)

/-- The form `α' = 2α` takes the value `2x` on `X_x = -∂_y`. -/
theorem two_smul_standardContactForm_apply_contactHamiltonianVectorField_x (p : ℝ × ℝ × ℝ) :
    ((2 : ℝ) • standardContactForm).val p
        ![standardContactForm.contactHamiltonianVectorField (fun q ↦ q.1) p] = 2 * p.1 := by
  rw [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    standardContactForm_apply]
  simp

/-- **The Jacobi bracket in the trivialization `α' = 2α`.** For `α' = 2 (dz - x dy)`,
`{2x, 2y}_(α') = -2 = 2 {x, y}_α`, as the transition law `{h f, h g}_(h α) = h {f, g}_α` requires
for `h = 2`. -/
theorem jacobiBracket_two_smul_standardContactForm_two_mul_x_two_mul_y :
    ((2 : ℝ) • standardContactForm).jacobiBracket (fun q ↦ 2 * q.1) (fun q ↦ 2 * q.2.1) =
      fun _ ↦ -2 := by
  funext p
  have h := isContactForm_standardContactForm.jacobiBracket_of_eq_smul
    contMDiff_const (fun _ ↦ two_ne_zero) two_smul_standardContactForm_val
    (contDiff_fst.contMDiff.mdifferentiable one_ne_zero)
    (contDiff_snd.fst.contMDiff.mdifferentiable one_ne_zero) p
  rw [jacobiBracket_standardContactForm_x_y] at h
  have hy : (fun q : ℝ × ℝ × ℝ ↦ 2 * q.2.1) = (fun _ ↦ (2 : ℝ)) * fun q ↦ q.2.1 := by
    funext q
    rw [Pi.mul_apply]
  rw [two_mul_fst_eq_mul, hy, h]
  norm_num

/-- **The rule `f ↦ f / h` is wrong.** For `α' = 2 (dz - x dy)`, the contact Hamiltonian vector
field of `x / 2` is `-¼ ∂_y`, not `X_x = -∂_y`. -/
theorem contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two (p : ℝ × ℝ × ℝ) :
    (((2 : ℝ) • standardContactForm).contactHamiltonianVectorField (fun q ↦ q.1 / 2) p :
        ℝ × ℝ × ℝ) = (0, -1 / 4, 0) := by
  have hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ((1 / 4 : ℝ) • fun q : ℝ × ℝ × ℝ ↦ q.1) :=
    (contDiff_fst.const_smul (1 / 4 : ℝ)).contMDiff.mdifferentiable one_ne_zero
  have h := isContactForm_standardContactForm.contactHamiltonianVectorField_of_eq_smul
    contMDiff_const (fun _ ↦ two_ne_zero) two_smul_standardContactForm_val hf
  have hx : (fun q : ℝ × ℝ × ℝ ↦ q.1 / 2) =
      (fun _ ↦ (2 : ℝ)) * (1 / 4 : ℝ) • fun q : ℝ × ℝ × ℝ ↦ q.1 := by
    funext q
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hx, h, SmoothForm.contactHamiltonianVectorField_const_smul,
    contactHamiltonianVectorField_standardContactForm_x]
  exact (Prod.smul_mk _ _ _).trans (by norm_num)

/-- The field `-¼ ∂_y` of `x / 2` for `α' = 2α` differs from `X_x = -∂_y`, so `x / 2` does not
represent the section of the contact line represented by `x` for `α`. -/
theorem contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two_ne :
    ((2 : ℝ) • standardContactForm).contactHamiltonianVectorField (fun q ↦ q.1 / 2) ≠
      standardContactForm.contactHamiltonianVectorField fun q ↦ q.1 := by
  intro h
  have h0 := congrArg (fun X ↦ (X 0 : ℝ × ℝ × ℝ).2.1) h
  simp only [contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two,
    contactHamiltonianVectorField_standardContactForm_x] at h0
  norm_num at h0

end TauCeti
