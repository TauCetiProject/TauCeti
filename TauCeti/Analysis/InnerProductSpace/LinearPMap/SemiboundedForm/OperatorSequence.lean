/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation

/-!
# A closed form through sequences of the operator domain

Let `q` be a closed semibounded form on a dense subspace of an inner product space `H` over `ℝ` or
`ℂ`, and let `A = q.operator hd` be the operator it represents. The form is recovered from the
operator: its domain consists of the limits in `H` of the sequences `xₙ` of `dom A` that are Cauchy
for the form of `A`,

`re ⟪A (xₙ - xₘ), xₙ - xₘ⟫ + α * ‖xₙ - xₘ‖ ^ 2 → 0`,

and along such sequences `⟪A xₙ, yₙ⟫` tends to `q x y`. As the sequences converge in `H`, the
condition does not depend on the real number `α`; for an admissible shift `α` it says that the
sequence is Cauchy for the form norm. This is the sequence form of the statement that `dom A` is a
form core (`TauCeti.SemiboundedForm.denseRange_toFormSpace_domain_operator`).

## Main results

* `TauCeti.SemiboundedForm.mem_domain_iff_exists_tendsto_operator`: the form domain through
  sequences of `dom A`.
* `TauCeti.SemiboundedForm.tendsto_inner_operator`: the values of the form along such sequences.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §1.4 and §2.1.
-/

public section

open RCLike Filter Topology
open scoped InnerProductSpace

namespace TauCeti

namespace SemiboundedForm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {q : SemiboundedForm 𝕜 H}

/-- `TauCeti.SemiboundedForm.form_eq_inner_operator`, with the vector of the operator domain
included in the form domain by `Submodule.inclusion`. -/
private theorem form_inclusion_eq_inner_operator (hd : Dense (q.domain : Set H))
    (x : (q.operator hd).domain) (v : q.domain) :
    q.form (Submodule.inclusion (q.domain_operator_le hd) x) v = ⟪q.operator hd x, (v : H)⟫_𝕜 := by
  rw [Submodule.inclusion_apply, form_eq_inner_operator]

/-- **The form domain through the operator.** Let a closed form `q` represent `A`, and let `α` be
real. A vector `x` lies in the domain of `q` exactly when it is the limit in `H` of a sequence `xₙ`
of the domain of `A` with `re ⟪A (xₙ - xₘ), xₙ - xₘ⟫ + α * ‖xₙ - xₘ‖ ^ 2 → 0` as `n, m → ∞`. -/
theorem mem_domain_iff_exists_tendsto_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (α : ℝ) {x : H} :
    x ∈ q.domain ↔ ∃ s : ℕ → (q.operator hd).domain, Tendsto (fun n ↦ (s n : H)) atTop (𝓝 x) ∧
      Tendsto (fun p : ℕ × ℕ ↦
        re ⟪q.operator hd (s p.1 - s p.2), ((s p.1 - s p.2 : (q.operator hd).domain) : H)⟫_𝕜 +
          α * ‖((s p.1 - s p.2 : (q.operator hd).domain) : H)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨β, hβ⟩ := q.exists_isAdmissibleShift
  rw [hq.mem_domain_iff_exists_tendsto hβ (q.domain_operator_le hd)
    (denseRange_toFormSpace_domain_operator hq hd hβ) α]
  simp only [form_inclusion_eq_inner_operator, Submodule.coe_inclusion]

/-- **The values of the form through the operator.** Let a closed form `q` represent `A`, and let
`α` be real. If sequences `sₙ` and `tₙ` of the domain of `A` converge in `H` to vectors `x` and `y`
of the domain of `q` and are Cauchy for the form of `A`, then `⟪A sₙ, tₙ⟫` tends to `q x y`. -/
theorem tendsto_inner_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) (α : ℝ)
    {s t : ℕ → (q.operator hd).domain} {x y : q.domain}
    (hsx : Tendsto (fun n ↦ (s n : H)) atTop (𝓝 x))
    (hs : Tendsto (fun p : ℕ × ℕ ↦
      re ⟪q.operator hd (s p.1 - s p.2), ((s p.1 - s p.2 : (q.operator hd).domain) : H)⟫_𝕜 +
        α * ‖((s p.1 - s p.2 : (q.operator hd).domain) : H)‖ ^ 2) atTop (𝓝 0))
    (hty : Tendsto (fun n ↦ (t n : H)) atTop (𝓝 y))
    (ht : Tendsto (fun p : ℕ × ℕ ↦
      re ⟪q.operator hd (t p.1 - t p.2), ((t p.1 - t p.2 : (q.operator hd).domain) : H)⟫_𝕜 +
        α * ‖((t p.1 - t p.2 : (q.operator hd).domain) : H)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⟪q.operator hd (s n), (t n : H)⟫_𝕜) atTop (𝓝 (q.form x y)) := by
  have h := hq.tendsto_form α (f := fun n ↦ Submodule.inclusion (q.domain_operator_le hd) (s n))
    (g := fun n ↦ Submodule.inclusion (q.domain_operator_le hd) (t n)) (x := x) (y := y)
  simp only [← map_sub, form_inclusion_eq_inner_operator, Submodule.coe_inclusion] at h
  exact h hsx hs hty ht

end SemiboundedForm

end TauCeti
