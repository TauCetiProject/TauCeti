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

/-- For a sequence of the operator domain that converges in `H`, the Cauchy condition for the form
of the operator, with any real shift, is the Cauchy condition in a form space. -/
private theorem tendsto_add_mul_iff_cauchySeq (hd : Dense (q.domain : Set H)) {β : ℝ}
    (hβ : q.IsAdmissibleShift β) {s : ℕ → (q.operator hd).domain} {x : H}
    (hsx : Tendsto (fun n ↦ (s n : H)) atTop (𝓝 x)) (α : ℝ) :
    Tendsto (fun p : ℕ × ℕ ↦
      re ⟪q.operator hd (s p.1 - s p.2), ((s p.1 - s p.2 : (q.operator hd).domain) : H)⟫_𝕜 +
        α * ‖((s p.1 - s p.2 : (q.operator hd).domain) : H)‖ ^ 2) atTop (𝓝 0) ↔
      CauchySeq fun n ↦ q.toFormSpace hβ ⟨s n, q.domain_operator_le hd (s n).property⟩ := by
  set u : ℕ → q.domain := fun n ↦ ⟨s n, q.domain_operator_le hd (s n).property⟩
  have hH (c : ℝ) : Tendsto (fun p : ℕ × ℕ ↦
      c * ‖((s p.1 - s p.2 : (q.operator hd).domain) : H)‖ ^ 2) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using
      ((cauchySeq_iff_tendsto_dist_atTop_0.1 hsx.cauchySeq).pow 2).const_mul c
  -- The squared distance in the form space is the condition with `β` in place of `α`.
  have hsq (p : ℕ × ℕ) : dist (q.toFormSpace hβ (u p.1)) (q.toFormSpace hβ (u p.2)) ^ 2 =
      re ⟪q.operator hd (s p.1 - s p.2), ((s p.1 - s p.2 : (q.operator hd).domain) : H)⟫_𝕜 +
        β * ‖((s p.1 - s p.2 : (q.operator hd).domain) : H)‖ ^ 2 := by
    rw [dist_eq_norm, ← map_sub, norm_toFormSpace_sq]
    exact congrArg (fun z ↦ re z + _) (q.form_eq_inner_operator hd (s p.1 - s p.2) _)
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (Real.continuous_sqrt.tendsto 0).comp
      (add_zero (0 : ℝ) ▸ h.add (hH (β - α)))
    rw [Real.sqrt_zero] at h'
    refine h'.congr fun p ↦ ?_
    rw [Function.comp_apply, ← Real.sqrt_sq dist_nonneg, hsq]
    congr 1
    ring
  · have h' := (h.pow 2).add (hH (α - β))
    rw [zero_pow two_ne_zero, add_zero] at h'
    refine h'.congr fun p ↦ ?_
    rw [hsq]
    ring

/-- Convergence in a form space implies convergence of the underlying vectors. -/
private theorem tendsto_coe_of_tendsto_toFormSpace {β : ℝ} (hβ : q.IsAdmissibleShift β)
    {f : ℕ → q.domain} {u : q.domain}
    (hf : Tendsto (fun n ↦ q.toFormSpace hβ (f n)) atTop (𝓝 (q.toFormSpace hβ u))) :
    Tendsto (fun n ↦ (f n : H)) atTop (𝓝 (u : H)) := by
  simpa [Function.comp_def] using ((q.inclusion hβ).continuous.tendsto _).comp hf

/-- In a closed form, a sequence that is Cauchy in a form space and converges in `H` converges in
the form space, to the same vector. -/
private theorem exists_tendsto_toFormSpace_of_cauchySeq (hq : q.IsClosed) {β : ℝ}
    (hβ : q.IsAdmissibleShift β) {f : ℕ → q.domain} {x : H}
    (hf : CauchySeq fun n ↦ q.toFormSpace hβ (f n))
    (hfx : Tendsto (fun n ↦ (f n : H)) atTop (𝓝 x)) :
    ∃ u : q.domain, (u : H) = x ∧
      Tendsto (fun n ↦ q.toFormSpace hβ (f n)) atTop (𝓝 (q.toFormSpace hβ u)) := by
  let : CompleteSpace (q.FormSpace β hβ) := (q.isClosed_iff_completeSpace hβ).1 hq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hf
  obtain ⟨u, rfl⟩ := (q.toFormSpace hβ).surjective w
  exact ⟨u, tendsto_nhds_unique (tendsto_coe_of_tendsto_toFormSpace hβ hw) hfx, hw⟩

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
  refine ⟨fun hx ↦ ?_, fun ⟨s, hsx, hs⟩ ↦ ?_⟩
  · -- The operator domain is dense in the form space.
    obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1
      (denseRange_toFormSpace_domain_operator hq hd hβ (q.toFormSpace hβ ⟨x, hx⟩))
    choose s hs using hy
    have hs' : Tendsto (fun n ↦ q.toFormSpace hβ ⟨s n, q.domain_operator_le hd (s n).property⟩)
        atTop (𝓝 (q.toFormSpace hβ ⟨x, hx⟩)) := hyx.congr fun n ↦ (hs n).symm
    have hsx : Tendsto (fun n ↦ (s n : H)) atTop (𝓝 x) :=
      tendsto_coe_of_tendsto_toFormSpace hβ hs'
    exact ⟨s, hsx, (tendsto_add_mul_iff_cauchySeq hd hβ hsx α).2 hs'.cauchySeq⟩
  · obtain ⟨u, rfl, -⟩ := exists_tendsto_toFormSpace_of_cauchySeq hq hβ
      ((tendsto_add_mul_iff_cauchySeq hd hβ hsx α).1 hs) hsx
    exact u.property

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
  obtain ⟨β, hβ⟩ := q.exists_isAdmissibleShift
  obtain ⟨x', hx', hs'⟩ := exists_tendsto_toFormSpace_of_cauchySeq hq hβ
    ((tendsto_add_mul_iff_cauchySeq hd hβ hsx α).1 hs) hsx
  obtain ⟨y', hy', ht'⟩ := exists_tendsto_toFormSpace_of_cauchySeq hq hβ
    ((tendsto_add_mul_iff_cauchySeq hd hβ hty α).1 ht) hty
  obtain rfl : x' = x := Subtype.ext hx'
  obtain rfl : y' = y := Subtype.ext hy'
  have hB : Continuous fun z : q.FormSpace β hβ × q.FormSpace β hβ ↦ q.formCLM hβ z.1 z.2 :=
    ((q.formCLM hβ).continuous.comp continuous_fst).clm_apply continuous_snd
  have h := (hB.tendsto (_, _)).comp (hs'.prodMk_nhds ht')
  simp only [Function.comp_def, formCLM_toFormSpace] at h
  exact h.congr fun n ↦ q.form_eq_inner_operator hd (s n) _

end SemiboundedForm

end TauCeti
