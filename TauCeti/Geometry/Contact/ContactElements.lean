/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Coorientation
public import TauCeti.Geometry.Contact.Transition
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Cover
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight

/-!
# The space of contact elements of the plane

A *contact element* of the plane at a point `q ∈ ℝ²` is a line through the origin of the tangent
plane `T_q ℝ² = ℝ²`. These lines are parametrized by `ℝ / πℤ`, a model of the real projective line:
the class `θ` of `τ ∈ ℝ` gives the line `ℓ_θ` perpendicular to `(cos τ, sin τ)`
(`TauCeti.contactElementLine`), which does not change when `τ` is replaced by `τ + π`, and distinct
classes give distinct lines (`TauCeti.contactElementLine_injective`). A nonzero covector of `ℝ²`
vanishing on a contact element has that line as its kernel
(`TauCeti.contactElementLine_eq_ker_of_le`). The space of contact elements
is the three-manifold `ℝ² × ℝP¹ = ℝ² × AddCircle π`, and it carries the hyperplane field `ξ` of
tangent vectors whose `ℝ²`-component lies in the contact element at their base point
(`TauCeti.contactElementDistribution`):

`ξ_(q, θ) = {(u, w) ∈ ℝ² × ℝ : u ∈ ℓ_θ}`.

On the cover `ℝ² × ℝ`, with coordinates `(x, y, τ)`, this hyperplane field is the kernel of the
one-form `α = cos τ dx + sin τ dy` (`TauCeti.contactElementForm`,
`TauCeti.comap_mfderiv_contactElementDistribution`), whose exterior derivative is
`dα = dτ ∧ (cos τ dy - sin τ dx)` (`TauCeti.mextDeriv_contactElementForm_apply`). It is a contact
form (`TauCeti.isContactForm_contactElementForm`): on its kernel, spanned by
`(-sin τ, cos τ, 0)` and `(0, 0, 1)`, `dα` takes the value `-1`. The quotient map
`ℝ² × ℝ → ℝ² × AddCircle π` is a surjective local diffeomorphism, so `ξ` is a contact structure
(`TauCeti.isContactDistribution_contactElementDistribution`), by descent of contact structures
along surjective local diffeomorphisms
(`TauCeti.IsContactDistribution.of_comap_mfderiv_of_isLocalDiffeomorph`).

The deck transformation `τ ↦ τ + π` sends `α` to `-α`, so `α` itself does not descend. In fact,
over each point `q ∈ ℝ²`, the annihilator line `ξ⁰` has no continuous section vanishing nowhere
along the circle `θ ↦ (q, θ)` of contact elements at `q`
(`TauCeti.not_exists_continuous_annihilatorSpace_contactElementDistribution_prodMk`). Along the
line `τ ↦ (q, τ)` such a section would take nonzero values `f τ` on the normal
`((cos τ, sin τ), 0)` of the contact elements, which is reversed from `τ` to `τ + π`, so
`f (τ + π) = -f τ` and `f` would change sign. So the contact line is nontrivial along each of these
circles, and `ξ` is the kernel of no global one-form vanishing nowhere
(`TauCeti.not_exists_smoothForm_ker_eq_contactElementDistribution`). Hence the contact structure `ξ`
has no global contact form
(`TauCeti.not_exists_isContactForm_kerDistribution_eq_contactElementDistribution`) and no
coorientation (`TauCeti.not_exists_isCoorientation_contactElementDistribution`), and its
contact line `TM ⧸ ξ` is not trivial
(`TauCeti.not_exists_trivialization_quotient_contactElementDistribution`). A definition of contact
structures as kernels of global contact forms would miss this example.

## Main definitions

* `TauCeti.contactElementForm`: the contact form `cos τ dx + sin τ dy` on `ℝ² × ℝ`.
* `TauCeti.contactElementLine`: the line of `ℝ²` with angle class `θ ∈ ℝ / πℤ`.
* `TauCeti.contactElementDistribution`: the contact structure of the space of contact elements
  `ℝ² × AddCircle π`.

## Main results

* `TauCeti.isContactForm_contactElementForm`: `cos τ dx + sin τ dy` is a contact form.
* `TauCeti.isContactDistribution_contactElementDistribution`: the space of contact elements is a
  contact manifold.
* `TauCeti.not_exists_continuous_annihilatorSpace_contactElementDistribution_prodMk`: the contact
  line is nontrivial along the circle of contact elements at each point of the plane.
* `TauCeti.not_exists_smoothForm_ker_eq_contactElementDistribution`,
  `TauCeti.not_exists_isContactForm_kerDistribution_eq_contactElementDistribution`,
  `TauCeti.not_exists_isCoorientation_contactElementDistribution`: its contact structure is not
  coorientable.
* `TauCeti.not_exists_trivialization_quotient_contactElementDistribution`: its contact line is not
  trivial.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.2 (the space of contact elements) and Section 2.1 (coorientability).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer GTM 60 (1989),
  Appendix 4 (contact elements and the contact structure of their space).
-/

public section

noncomputable section

open Function Real
open scoped Manifold ContDiff

namespace TauCeti

local instance : Fact (0 < π) := ⟨pi_pos⟩

/-! ### The contact form on the cover -/

/-- The coordinate one-form `dx` on `ℝ² × ℝ`. -/
private def coverDx : ((ℝ × ℝ) × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ((ℝ × ℝ) × ℝ) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))

/-- The coordinate one-form `dy` on `ℝ² × ℝ`. -/
private def coverDy : ((ℝ × ℝ) × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ((ℝ × ℝ) × ℝ) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))

private theorem coverDx_apply {p : (ℝ × ℝ) × ℝ} (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p) :
    coverDx ![v] = v.1.1 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ..

private theorem coverDy_apply {p : (ℝ × ℝ) × ℝ} (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p) :
    coverDy ![v] = v.1.2 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ..

/-- A smooth function `g` of the angle `τ`, as a smooth function on `ℝ² × ℝ`. -/
private def angleFun (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : C^∞⟮𝓘(ℝ, (ℝ × ℝ) × ℝ), (ℝ × ℝ) × ℝ; ℝ⟯ :=
  ⟨fun p ↦ g p.2, (hg.comp contDiff_snd).contMDiff⟩

private theorem coe_angleFun (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ⇑(angleFun g hg) = fun p ↦ g p.2 :=
  (rfl)

/-- The derivative of a function of the angle `τ` alone. -/
private theorem mvfderiv_comp_snd {g : ℝ → ℝ} {g' : ℝ → ℝ} (hg : ∀ τ, HasDerivAt g (g' τ) τ)
    (p : (ℝ × ℝ) × ℝ) (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p) :
    mvfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun q : (ℝ × ℝ) × ℝ ↦ g q.2) p v = g' p.2 * v.2 := by
  have h : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ g q.2)
      (g' p.2 • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) p :=
    (hg p.2).comp_hasFDerivAt p hasFDerivAt_snd
  simp [mvfderiv_eq_fderiv, h.fderiv, NormedSpace.fromTangentSpace_apply]

/-- The exterior derivative of `g(τ) A` for a constant one-form `A`: `d(g A) = g'(τ) dτ ∧ A`. -/
private theorem mextDeriv_funSMulₗ_angleFun_apply {g g' : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ τ, HasDerivAt g (g' τ) τ) (A : ((ℝ × ℝ) × ℝ) [⋀^Fin 1]→L[ℝ] ℝ)
    (p : (ℝ × ℝ) × ℝ) (v w : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p) :
    mextDeriv (SmoothForm.funSMulₗ (angleFun g hg) (SmoothForm.const A)).val p ![v, w] =
      g' p.2 * (v.2 * A ![w] - w.2 * A ![v]) := by
  have hA := (SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_const A)
  rw [SmoothForm.coe_funSMulₗ, mextDeriv_fun_smul_apply
    ((angleFun g hg).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((SmoothForm.const A).mdifferentiableAt p), hA, coe_angleFun, mvfderiv_comp_snd hg',
    mvfderiv_comp_snd hg']
  simp only [SmoothForm.const_apply_one, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
    mul_zero, add_zero]
  ring

/-- The contact form `cos τ dx + sin τ dy` on `ℝ² × ℝ`, with coordinates `p = ((x, y), τ)`. Its
kernel at `p` consists of the tangent vectors whose `ℝ²`-component is perpendicular to
`(cos τ, sin τ)`. -/
def contactElementForm : SmoothForm 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) ℝ 1 :=
  SmoothForm.funSMulₗ (angleFun cos contDiff_cos) (SmoothForm.const coverDx) +
    SmoothForm.funSMulₗ (angleFun sin contDiff_sin) (SmoothForm.const coverDy)

/-- The form `cos τ dx + sin τ dy` evaluates a tangent vector `v = ((a, b), c)` at `((x, y), τ)`
as `cos τ a + sin τ b`. -/
@[simp]
theorem contactElementForm_apply (p : (ℝ × ℝ) × ℝ) (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p) :
    contactElementForm.val p ![v] = cos p.2 * v.1.1 + sin p.2 * v.1.2 := by
  simp only [contactElementForm, SmoothForm.add_toRoughForm, SmoothForm.coe_funSMulₗ, coe_angleFun,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    SmoothForm.const_apply_one, coverDx_apply, coverDy_apply, smul_eq_mul]

/-- The exterior derivative of `cos τ dx + sin τ dy` is
`dτ ∧ (cos τ dy - sin τ dx)`. -/
theorem mextDeriv_contactElementForm_apply (p : (ℝ × ℝ) × ℝ)
    (v w : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p) :
    mextDeriv contactElementForm.val p ![v, w] =
      cos p.2 * (v.2 * w.1.2 - w.2 * v.1.2) - sin p.2 * (v.2 * w.1.1 - w.2 * v.1.1) := by
  have hsum : mextDeriv contactElementForm.val =
      mextDeriv (SmoothForm.funSMulₗ (angleFun cos contDiff_cos) (.const coverDx)).val +
        mextDeriv (SmoothForm.funSMulₗ (angleFun sin contDiff_sin) (.const coverDy)).val := by
    rw [← mextDerivₗ_apply, contactElementForm, map_add, SmoothForm.add_toRoughForm,
      mextDerivₗ_apply, mextDerivₗ_apply]
  rw [hsum, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    mextDeriv_funSMulₗ_angleFun_apply contDiff_cos hasDerivAt_cos,
    mextDeriv_funSMulₗ_angleFun_apply contDiff_sin hasDerivAt_sin]
  rw [coverDx_apply, coverDx_apply, coverDy_apply, coverDy_apply]
  ring

/-- The form `cos τ dx + sin τ dy` takes the value `1` on the unit normal `(cos τ, sin τ, 0)`. -/
private theorem exists_contactElementForm_apply_eq_one (p : (ℝ × ℝ) × ℝ) :
    ∃ e : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p, contactElementForm.val p ![e] = 1 := by
  obtain ⟨e, he⟩ : ∃ e : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p, e = ((cos p.2, sin p.2), 0) :=
    ⟨_, rfl⟩
  refine ⟨e, ?_⟩
  rw [contactElementForm_apply, he]
  nlinarith [sin_sq_add_cos_sq p.2]

/-- The form `cos τ dx + sin τ dy` vanishes nowhere. -/
theorem contactElementForm_apply_ne_zero (p : (ℝ × ℝ) × ℝ) : contactElementForm.val p ≠ 0 := by
  obtain ⟨e, he⟩ := exists_contactElementForm_apply_eq_one p
  intro h
  rw [h, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at he
  exact zero_ne_one he

/-- **The form `cos τ dx + sin τ dy` is a contact form** on `ℝ² × ℝ`. -/
theorem isContactForm_contactElementForm : contactElementForm.IsContactForm := by
  refine SmoothForm.isContactForm_iff.2 fun p ↦ ⟨?_, fun v hv hvw ↦ ?_⟩
  · obtain ⟨e, he⟩ := exists_contactElementForm_apply_eq_one p
    exact ⟨e, he ▸ one_ne_zero⟩
  rw [contactElementForm_apply] at hv
  -- Test against the frame `(-sin τ, cos τ, 0)`, `(0, 0, 1)` of the kernel.
  obtain ⟨e₁, he₁⟩ : ∃ e : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p, e = ((-sin p.2, cos p.2), 0) :=
    ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p, e = ((0, 0), 1) := ⟨_, rfl⟩
  have h₁ := hvw e₁ (by rw [contactElementForm_apply, he₁]; ring)
  have h₂ := hvw e₂ (by rw [contactElementForm_apply, he₂]; ring)
  rw [mextDeriv_contactElementForm_apply, he₁] at h₁
  rw [mextDeriv_contactElementForm_apply, he₂] at h₂
  simp only at h₁ h₂
  have hs := sin_sq_add_cos_sq p.2
  have h₁₁ : v.1.1 = 0 := by linear_combination cos p.2 * hv + sin p.2 * h₂ - v.1.1 * hs
  have h₁₂ : v.1.2 = 0 := by linear_combination sin p.2 * hv - cos p.2 * h₂ - v.1.2 * hs
  have h₂₂ : v.2 = 0 := by linear_combination h₁ - v.2 * hs
  -- The components of the zero tangent vector are by definition those of `0 : (ℝ × ℝ) × ℝ`.
  exact Prod.ext (Prod.ext h₁₁ h₁₂) h₂₂

/-- The deck transformation `τ ↦ τ + π` reverses the sign of `cos τ dx + sin τ dy`. -/
theorem contactElementForm_apply_add_pi (p : (ℝ × ℝ) × ℝ) (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p) :
    contactElementForm.val (p.1, p.2 + π) ![v] = -contactElementForm.val p ![v] := by
  rw [contactElementForm_apply (p.1, p.2 + π) v, contactElementForm_apply, cos_add_pi, sin_add_pi]
  ring

/-! ### The contact structure on the space of contact elements -/

/-- The linear form `u ↦ cos τ u₁ + sin τ u₂` on `ℝ²`. -/
private def angleCovector (τ : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ :=
  cos τ • LinearMap.fst ℝ ℝ ℝ + sin τ • LinearMap.snd ℝ ℝ ℝ

private theorem angleCovector_apply (τ : ℝ) (u : ℝ × ℝ) :
    angleCovector τ u = cos τ * u.1 + sin τ * u.2 :=
  (rfl)

private theorem periodic_ker_angleCovector :
    Periodic (fun τ ↦ LinearMap.ker (angleCovector τ)) π := fun τ ↦ by
  have h : angleCovector (τ + π) = -angleCovector τ := by
    ext <;> simp [angleCovector_apply, cos_add_pi, sin_add_pi]
  simp only [h, LinearMap.ker_neg]

/-- The **contact element** of angle class `θ ∈ ℝ / πℤ`: the line of `ℝ²` perpendicular to
`(cos τ, sin τ)` for any representative `τ` of `θ`. -/
def contactElementLine : AddCircle π → Submodule ℝ (ℝ × ℝ) :=
  periodic_ker_angleCovector.lift

/-- A vector `u` lies on the contact element of angle `τ` exactly when it is perpendicular to
`(cos τ, sin τ)`. -/
@[simp]
theorem mem_contactElementLine_coe {τ : ℝ} {u : ℝ × ℝ} :
    u ∈ contactElementLine τ ↔ cos τ * u.1 + sin τ * u.2 = 0 := by
  rw [contactElementLine, Periodic.lift_coe, LinearMap.mem_ker, angleCovector_apply]

/-- Distinct angle classes give distinct contact elements. -/
theorem contactElementLine_injective : Injective contactElementLine := by
  intro θ θ' h
  induction θ using QuotientAddGroup.induction_on with | H τ => ?_
  induction θ' using QuotientAddGroup.induction_on with | H τ' => ?_
  -- The direction `(-sin τ, cos τ)` of the first line lies on the second one.
  have hmem : ((-sin τ, cos τ) : ℝ × ℝ) ∈ contactElementLine τ' := by
    rw [← h, mem_contactElementLine_coe]
    ring
  rw [mem_contactElementLine_coe] at hmem
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 (show sin (τ' - τ) = 0 by
    rw [sin_sub]
    linear_combination hmem)
  refine (QuotientAddGroup.eq (s := AddSubgroup.zmultiples π)).2 ⟨k, ?_⟩
  simp only [zsmul_eq_mul, hk]
  ring

/-- A nonzero covector of `ℝ²` vanishing on the contact element of angle class `θ` has kernel
exactly that contact element. -/
theorem contactElementLine_eq_ker_of_le {θ : AddCircle π} {P : (ℝ × ℝ) →L[ℝ] ℝ}
    (hP : P ≠ 0) (h : contactElementLine θ ≤ LinearMap.ker (P : (ℝ × ℝ) →ₗ[ℝ] ℝ)) :
    contactElementLine θ = LinearMap.ker (P : (ℝ × ℝ) →ₗ[ℝ] ℝ) := by
  induction θ using QuotientAddGroup.induction_on with | H τ => ?_
  refine le_antisymm h fun ⟨a, b⟩ hu ↦ ?_
  rw [ContinuousLinearMap.mk_mem_ker_iff] at hu
  rw [mem_contactElementLine_coe]
  -- `P` vanishes on the direction `(-sin τ, cos τ)` of the line, so it is `k (cos τ, sin τ)`.
  have h₀ : -sin τ * P (1, 0) + cos τ * P (0, 1) = 0 := by
    have hmem : ((-sin τ, cos τ) : ℝ × ℝ) ∈ contactElementLine (τ : AddCircle π) := by
      rw [mem_contactElementLine_coe]
      ring
    exact ContinuousLinearMap.mk_mem_ker_iff.1 (h hmem)
  have hs := sin_sq_add_cos_sq τ
  set k := P (1, 0) * cos τ + P (0, 1) * sin τ
  have ha : P (1, 0) = k * cos τ := by linear_combination (-sin τ) * h₀ - P (1, 0) * hs
  have hb : P (0, 1) = k * sin τ := by linear_combination cos τ * h₀ - P (0, 1) * hs
  have hk₀ : k ≠ 0 := fun hk₀ ↦ hP <| P.eq_zero_of_apply_one_zero_of_apply_zero_one
    (by rw [ha, hk₀, zero_mul]) (by rw [hb, hk₀, zero_mul])
  have hku : k * (cos τ * a + sin τ * b) = 0 := by
    linear_combination hu - a * ha - b * hb
  exact (mul_eq_zero.1 hku).resolve_left hk₀

variable (z : (ℝ × ℝ) × AddCircle π)

/-- The **contact structure of the space of contact elements** `ℝ² × AddCircle π` of the plane: at
`(q, θ)`, the tangent vectors whose `ℝ²`-component lies on the contact element
`contactElementLine θ`. -/
def contactElementDistribution :
    Submodule ℝ (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z) :=
  (contactElementLine z.2).comap (LinearMap.fst ℝ (ℝ × ℝ) ℝ)

variable {z} in
@[simp]
theorem mem_contactElementDistribution {v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z} :
    v ∈ contactElementDistribution z ↔ v.1 ∈ contactElementLine z.2 :=
  Iff.rfl

/-- The quotient map `ℝ² × ℝ → ℝ² × AddCircle π` pulls the contact structure of the space of
contact elements back to the kernel of `cos τ dx + sin τ dy`. -/
theorem comap_mfderiv_contactElementDistribution :
    (fun p ↦ (contactElementDistribution (Prod.map id ((↑) : ℝ → AddCircle π) p)).comap
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
        (Prod.map id ((↑) : ℝ → AddCircle π)) p).toLinearMap) =
      contactElementForm.kerDistribution := by
  ext p v
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, AddCircle.mfderiv_prodMap_id_coe_apply,
    SmoothForm.mem_kerDistribution, contactElementForm_apply]
  exact mem_contactElementDistribution.trans mem_contactElementLine_coe

/-- **The space of contact elements of the plane is a contact manifold.** The hyperplane field of
tangent vectors whose `ℝ²`-component lies on the contact element at their base point is a contact
structure on `ℝ² × AddCircle π`, of every class `C^n` with `n ≤ ∞`. -/
theorem isContactDistribution_contactElementDistribution {n : ℕ∞ω} [ENat.LEInfty n] :
    IsContactDistribution (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) n contactElementDistribution := by
  have h : IsContactDistribution (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ contactElementDistribution := by
    refine IsContactDistribution.of_comap_mfderiv_of_isLocalDiffeomorph (m := ω) ?_ (by simp)
      (AddCircle.isLocalDiffeomorph_prodMap_id_coe π ω) (by simp)
      (surjective_id.prodMap QuotientAddGroup.mk_surjective)
    rw [comap_mfderiv_contactElementDistribution]
    exact isContactForm_contactElementForm.isContactDistribution_kerDistribution
  exact h.of_le ENat.LEInfty.out

/-! ### The contact structure is not coorientable -/

/-- The tangent vector `((cos τ, sin τ), 0)` of `ℝ² × AddCircle π` at `z`, normal to the contact
element of angle `τ`. -/
private noncomputable def angleNormal (z : (ℝ × ℝ) × AddCircle π) (τ : ℝ) :
    TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z :=
  (((cos τ, sin τ), 0) : (ℝ × ℝ) × ℝ)

/-- A covector at `(q, τ)` annihilating the contact element of angle `τ` and vanishing on its normal
`((cos τ, sin τ), 0)` is zero: the contact element and its normal span the tangent space. -/
private theorem eq_zero_of_mem_annihilatorSpace_of_apply_angleNormal (q : ℝ × ℝ) (τ : ℝ)
    {σ : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((q, (τ : AddCircle π)) : (ℝ × ℝ) × AddCircle π)
      →L[ℝ] ℝ}
    (hσ : σ ∈ CotangentBundle.annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution
      ((q, (τ : AddCircle π)) : (ℝ × ℝ) × AddCircle π))
    (h₀ : σ (angleNormal _ τ) = 0) : σ = 0 := by
  rw [CotangentBundle.mem_annihilatorSpace_iff] at hσ
  ext v
  -- `v` minus its component along the normal lies on the contact element.
  have hmem : v - (cos τ * v.1.1 + sin τ * v.1.2) • angleNormal _ τ ∈
      contactElementDistribution ((q, (τ : AddCircle π)) : (ℝ × ℝ) × AddCircle π) := by
    rw [mem_contactElementDistribution, mem_contactElementLine_coe]
    -- The components of `angleNormal` are by definition `cos τ`, `sin τ` and `0`.
    change cos τ * (v.1.1 - _ * cos τ) + sin τ * (v.1.2 - _ * sin τ) = 0
    linear_combination (-(cos τ * v.1.1 + sin τ * v.1.2)) * sin_sq_add_cos_sq τ
  have h := hσ _ hmem
  rw [map_sub, map_smul, h₀, smul_zero, sub_zero] at h
  simpa using h

/-- **The fibres of the space of contact elements have nontrivial contact line.** For every
`q ∈ ℝ²`, the annihilator line of the contact structure has no continuous section vanishing nowhere
along the circle `θ ↦ (q, θ)` of contact elements at `q`: the annihilator line, and with it the
contact line `TM ⧸ ξ`, is not trivial along this circle. A contact form defining `ξ` near the circle
would restrict to such a section. Going once around the circle, from `τ` to `τ + π`, reverses the
normal `(cos τ, sin τ)` of the contact elements, so the value of a section on it would change
sign. -/
theorem not_exists_continuous_annihilatorSpace_contactElementDistribution_prodMk (q : ℝ × ℝ) :
    ¬ ∃ σ : Π θ : AddCircle π,
        TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((q, θ) : (ℝ × ℝ) × AddCircle π) →L[ℝ] ℝ,
      (Continuous fun θ ↦ Bundle.TotalSpace.mk' (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)
        (E := fun z : (ℝ × ℝ) × AddCircle π ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z →L[ℝ] ℝ)
        (q, θ) (σ θ)) ∧
      ∀ θ, σ θ ≠ 0 ∧ σ θ ∈ CotangentBundle.annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
        contactElementDistribution (q, θ) := by
  rintro ⟨σ, hσc, hσ⟩
  have hcs : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞
      (Prod.map id ((↑) : ℝ → AddCircle π)) :=
    (AddCircle.isLocalDiffeomorph_prodMap_id_coe π ∞).contMDiff
  -- The value `g τ` of the section at `(q, τ)` on the normal `((cos τ, sin τ), 0)`.
  set g : ℝ → ℝ := fun τ ↦ σ τ (angleNormal _ τ) with hg
  have hgc : Continuous g := by
    -- The normal field along `τ ↦ (q, τ)` is the image of a constant-coefficient field on the
    -- cover under the differential of the covering map, which is the identity.
    have hv : Continuous fun τ : ℝ ↦ Bundle.TotalSpace.mk' ((ℝ × ℝ) × ℝ)
        (E := TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)))
        ((q, (τ : AddCircle π)) : (ℝ × ℝ) × AddCircle π) (angleNormal _ τ) := by
      refine ((hcs.continuous_tangentMap (by simp)).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, (ℝ × ℝ) × ℝ)).symm.continuous.comp
          (show Continuous fun τ : ℝ ↦ (((q, τ), ((cos τ, sin τ), 0)) :
            ModelProd ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ)) by fun_prop))).congr fun τ ↦ ?_
      simp only [comp_apply, tangentBundleModelSpaceHomeomorph_coe_symm]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (AddCircle.mfderiv_prodMap_id_coe_apply π _ _))
    exact contMDiff_zero_iff.1 fun τ ↦ ContMDiffAt.clm_bundle_apply_scalar (n := 0)
      (IM := 𝓘(ℝ)) (IB := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (F := (ℝ × ℝ) × ℝ)
      (V := TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)))
      (contMDiff_zero_iff.2 (hσc.comp (AddCircle.continuous_mk' π)) τ)
      (contMDiff_zero_iff.2 hv τ)
  have hg₀ (τ : ℝ) : g τ ≠ 0 := fun h ↦
    (hσ τ).1 (eq_zero_of_mem_annihilatorSpace_of_apply_angleNormal q τ (hσ τ).2 h)
  -- The points `τ` and `τ + π` agree on the circle, where the normal changes sign.
  have hdeck (τ : ℝ) : g (τ + π) = -g τ := by
    have h : ((τ + π : ℝ) : AddCircle π) = τ := AddCircle.coe_add_period π τ
    simp only [hg]
    rw [h, ← map_neg]
    congr 1
    simp only [angleNormal, cos_add_pi, sin_add_pi]
    exact Prod.ext (Prod.ext rfl rfl) neg_zero.symm
  -- A continuous function vanishing nowhere on `ℝ` cannot change sign.
  rcases (hg₀ 0).lt_or_gt with hneg | hpos
  · obtain ⟨τ, hτ⟩ := intermediate_value_univ 0 π hgc ⟨hneg.le, by
      rw [show π = 0 + π by ring, hdeck]; linarith⟩
    exact hg₀ τ hτ
  · obtain ⟨τ, hτ⟩ := intermediate_value_univ π 0 hgc ⟨by
      rw [show π = 0 + π by ring, hdeck]; linarith, hpos.le⟩
    exact hg₀ τ hτ

/-- **The space of contact elements is not coorientable.** Its contact structure is not the kernel
of any smooth one-form on `ℝ² × AddCircle π` vanishing nowhere. The restriction of such a form to
the circle of contact elements at a point would be a continuous section of the annihilator line
vanishing nowhere, which
`TauCeti.not_exists_continuous_annihilatorSpace_contactElementDistribution_prodMk` excludes. -/
theorem not_exists_smoothForm_ker_eq_contactElementDistribution :
    ¬ ∃ β : SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle π) ℝ 1,
      ∀ z, β.val z ≠ 0 ∧ RoughForm.ker β.val z = contactElementDistribution z := by
  rintro ⟨β, hβ⟩
  refine not_exists_continuous_annihilatorSpace_contactElementDistribution_prodMk 0
    ⟨fun θ ↦ SmoothForm.degreeOneEquiv β (0, θ),
      (SmoothForm.degreeOneEquiv β).contMDiff.continuous.comp (by fun_prop), fun θ ↦ ⟨?_, ?_⟩⟩
  · refine fun h ↦ (hβ (0, θ)).1 (ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
    rw [hv, ← SmoothForm.degreeOneEquiv_apply_apply,
      show SmoothForm.degreeOneEquiv β (0, θ) = 0 from h]
    simp
  · rw [CotangentBundle.mem_annihilatorSpace_iff]
    intro v hv
    rw [← (hβ (0, θ)).2, RoughForm.mem_ker] at hv
    rw [SmoothForm.degreeOneEquiv_apply_apply, ← hv]
    exact congrArg _ (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)

/-- The contact structure of the space of contact elements of the plane has no global contact
form. -/
theorem not_exists_isContactForm_kerDistribution_eq_contactElementDistribution :
    ¬ ∃ β : SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle π) ℝ 1,
      β.IsContactForm ∧ β.kerDistribution = contactElementDistribution := fun ⟨β, hβ, hβD⟩ ↦
  not_exists_smoothForm_ker_eq_contactElementDistribution
    ⟨β, fun z ↦ ⟨hβ.apply_ne_zero z, by rw [← SmoothForm.kerDistribution_eq_ker, hβD]⟩⟩

/-- The contact structure of the space of contact elements of the plane has no coorientation. -/
theorem not_exists_isCoorientation_contactElementDistribution :
    ¬ ∃ o, IsCoorientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution o := fun h ↦
  not_exists_isContactForm_kerDistribution_eq_contactElementDistribution <|
    (IsContactDistribution.exists_isContactForm_kerDistribution_eq_iff_exists_isCoorientation
      isContactDistribution_contactElementDistribution).2 h

/-- **The contact line of the space of contact elements of the plane is not trivial.** The line
bundle `TM ⧸ ξ` of the contact structure `ξ` of `ℝ² × AddCircle π`
(`TauCeti.IsContMDiffDistribution.quotientPrebundle`) has no smooth linear trivialization over the
whole space. -/
theorem not_exists_trivialization_quotient_contactElementDistribution :
    letI hξ := (isContactDistribution_contactElementDistribution (n := ∞)).isContMDiffDistribution
    letI hk := (isContactDistribution_contactElementDistribution (n := ∞)).finrank_sub_one_add_one
    letI := (hξ.quotientPrebundle hk).totalSpaceTopology
    letI := (hξ.quotientPrebundle hk).toFiberBundle
    letI := (hξ.quotientPrebundle hk).toVectorBundle
    ¬ ∃ (e : Bundle.Trivialization (Fin 1 → ℝ) (@Bundle.TotalSpace.proj _ (Fin 1 → ℝ)
          fun z ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z ⧸ contactElementDistribution z))
        (_ : e.IsLinear ℝ),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear ((ℝ × ℝ) × AddCircle π)
          (Fin 1 → ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞).maximalAtlas
          (Bundle.TotalSpace (Fin 1 → ℝ) fun z ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z ⧸
            contactElementDistribution z) ∧
        e.baseSet = Set.univ := fun h ↦ by
  have hξ := isContactDistribution_contactElementDistribution (n := ∞)
  exact not_exists_isContactForm_kerDistribution_eq_contactElementDistribution
    (hξ.exists_isContactForm_kerDistribution_eq_iff_exists_trivialization_quotient.2 h)

end TauCeti
