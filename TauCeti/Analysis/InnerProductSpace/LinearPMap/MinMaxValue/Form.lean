/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.MinMaxValue.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation

/-!
# The min-max values of a semibounded form

The min-max values of a semibounded form `q` are

`μ_n(q) = ⨆ φ : Fin n → H, ⨅ ψ, re (q ψ ψ)`,

where `ψ` runs over the unit vectors of the form domain orthogonal to `φ 0, …, φ (n - 1)`
(`TauCeti.SemiboundedForm.minMaxValue`). For a closed form on a dense subspace of an inner product
space, complete or not, they are the min-max values of the operator represented by `q`, whose domain
is contained in the form domain (`TauCeti.SemiboundedForm.minMaxValue_operator`). If the ambient
space is complete, this operator is self-adjoint.

The min-max values are monotone in the form order: if the form domain of `q'` is contained in that
of `q` and `q ≤ q'` there, then `μ_n(q) ≤ μ_n(q')`. If moreover `q` is closed, the same holds for
the operators represented by the forms
(`TauCeti.SemiboundedForm.minMaxValue_operator_le_minMaxValue_operator`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS (2009), §4.3, Theorem 4.10 and Corollary 4.11.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Academic Press (1978), §XIII.1.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace SemiboundedForm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {q q' : SemiboundedForm 𝕜 H}

/-- The `n`-th **min-max value** of a semibounded form `q`: the supremum over all families `φ` of
`n` vectors of `H` of the infimum of `re (q ψ ψ)` over the unit vectors `ψ` of the form domain
orthogonal to `φ`. -/
noncomputable def minMaxValue (q : SemiboundedForm 𝕜 H) (n : ℕ) : EReal :=
  q.form.minMaxValue n

/-- The min-max values of a semibounded form are those of its underlying sesquilinear form. -/
theorem minMaxValue_eq_minMaxValue_form (q : SemiboundedForm 𝕜 H) (n : ℕ) :
    q.minMaxValue n = q.form.minMaxValue n :=
  (rfl)

/-- The min-max value of a semibounded form as a supremum of infima. -/
theorem minMaxValue_def (q : SemiboundedForm 𝕜 H) (n : ℕ) :
    q.minMaxValue n =
      ⨆ φ : Fin n → H, ⨅ (ψ : q.domain) (_ : ‖(ψ : H)‖ = 1) (_ : ∀ i, ⟪φ i, (ψ : H)⟫_𝕜 = 0),
        ((re (q.form ψ ψ) : ℝ) : EReal) :=
  LinearMap.minMaxValue_def _ n

/-- The min-max values of a semibounded form increase with the index. -/
theorem monotone_minMaxValue (q : SemiboundedForm 𝕜 H) : Monotone q.minMaxValue :=
  LinearMap.monotone_minMaxValue _

/-- The min-max values of a semibounded form are at least each of its lower bounds. -/
theorem IsLowerBound.le_minMaxValue {γ : ℝ} (hγ : q.IsLowerBound γ) (n : ℕ) :
    (γ : EReal) ≤ q.minMaxValue n :=
  LinearMap.le_minMaxValue (q.isLowerBound_iff.1 hγ) n

/-- **Monotonicity in the form order.** If the form domain of `q'` is contained in that of `q` and
`q ≤ q'` there, then every min-max value of `q` is at most that of `q'`. -/
theorem minMaxValue_le_minMaxValue (hD : q'.domain ≤ q.domain)
    (h : ∀ x : q'.domain,
      re (q.form (Submodule.inclusion hD x) (Submodule.inclusion hD x)) ≤ re (q'.form x x))
    (n : ℕ) : q.minMaxValue n ≤ q'.minMaxValue n :=
  LinearMap.minMaxValue_le_minMaxValue hD h n

/-- **The min-max values can be computed on the form domain.** The operator represented by a closed
semibounded form `q` on a dense subspace has the same min-max values as `q`. -/
theorem minMaxValue_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) (n : ℕ) :
    (q.operator hd).minMaxValue n = q.minMaxValue n := by
  rw [LinearPMap.minMaxValue_eq_minMaxValue_form]
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have hform (x : (q.operator hd).domain) :
      q.form (Submodule.inclusion (q.domain_operator_le hd) x)
        (Submodule.inclusion (q.domain_operator_le hd) x) = ⟪q.operator hd x, (x : H)⟫_𝕜 :=
    q.form_eq_inner_operator hd x _
  -- The domain of the operator is dense in the form space.
  exact LinearMap.minMaxValue_eq_of_denseRange (q.domain_operator_le hd)
    (fun x ↦ (congrArg re (hform x)).symm)
    (j := (q.toFormSpace hα).toLinearMap) (denseRange_toFormSpace_domain_operator hq hd hα)
    (p := q.inclusion hα) (fun x ↦ q.inclusion_toFormSpace hα x)
    (Q := fun z ↦ re (q.formCLM hα z z))
    (RCLike.continuous_re.comp ((q.formCLM hα).continuous.clm_apply continuous_id))
    (fun x ↦ congrArg re (q.formCLM_toFormSpace hα x x)) n

/-- **Monotonicity in the form order, for operators.** Let `q` and `q'` be semibounded forms on
dense subspaces, with the form domain of `q'` contained in that of `q` and `q ≤ q'` there. If `q` is
closed, then every min-max value of the operator represented by `q` is at most that of the operator
represented by `q'`. -/
theorem minMaxValue_operator_le_minMaxValue_operator (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) (hd' : Dense (q'.domain : Set H)) (hD : q'.domain ≤ q.domain)
    (h : ∀ x : q'.domain,
      re (q.form (Submodule.inclusion hD x) (Submodule.inclusion hD x)) ≤ re (q'.form x x))
    (n : ℕ) : (q.operator hd).minMaxValue n ≤ (q'.operator hd').minMaxValue n := by
  rw [minMaxValue_operator hq hd, LinearPMap.minMaxValue_eq_minMaxValue_form]
  -- The form of the second operator is a restriction of `q'`.
  exact (minMaxValue_le_minMaxValue hD h n).trans
    (LinearMap.minMaxValue_le_minMaxValue (q'.domain_operator_le hd')
      (fun x ↦ (congrArg re (q'.form_eq_inner_operator hd' x _)).le) n)

end SemiboundedForm

end TauCeti
