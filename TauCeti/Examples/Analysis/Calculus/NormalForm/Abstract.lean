/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.NormalForm.Abstract
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Checks of abstract normal forms

These examples test the definition `TauCeti.AbstractNormalForm` and its API on maps between
`ℝ` and `ℝ²`.

* **A square.** `x ↦ x²` on `ℝ` is an abstract normal form with linear part `0`, coimage `⊥`,
  cokernel `⊤` and singular part `x ↦ x²`. Its zero set is `{0}`.
* **A graph that is not a normal form.** `x ↦ (x, x²)` on `ℝ` is not an abstract normal form for
  any choice of complements. Its linear part would be its derivative `x ↦ (x, 0)` at `0`, whose
  kernel is `⊥`; so the coimage is `ℝ`, and the cokernel component `x²` would have to vanish on
  it.
* **The immersion equivalence of a line.** For the linear map `x ↦ (x, 0) : ℝ → ℝ²` with cokernel
  `{0} × ℝ`, the immersion equivalence is the identity of `ℝ × ℝ` up to the identification of
  `{0} × ℝ` with `ℝ`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Definition 3.1.
-/

public section

noncomputable section

open Filter Set Submodule Topology

namespace TauCeti.AbstractNormalFormExample

variable {n : WithTop ℕ∞}

/-! ### The square -/

variable (n) in
/-- `x ↦ x²` on `ℝ` as an abstract normal form with linear part `0`, coimage `⊥`, cokernel `⊤`
and singular part `x ↦ x²`. -/
def square : AbstractNormalForm ℝ ℝ ℝ n where
  linear := 0
  coimage := ⊥
  cokernel := ⊤
  isTopCompl_ker_coimage := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero]
    exact isTopCompl_top_bot
  isTopCompl_cokernel_range := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
    exact isTopCompl_top_bot
  source := univ
  isOpen_source := isOpen_univ
  zero_mem_source := mem_univ 0
  singular x := x ^ 2
  singular_mem_cokernel_of_mem_source _ _ := mem_top
  singular_eq_zero_of_mem_source_of_mem_coimage x _ hx := by
    rw [(Submodule.mem_bot ℝ).1 hx, zero_pow two_ne_zero]
  singular_eq_zero_of_notMem_source x hx := absurd (mem_univ x) hx
  contDiffOn_singular := (contDiff_id.pow 2).contDiffOn
  hasFDerivAt_singular_zero := by simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt

/-- The abstract normal form `square` is `x ↦ x²`. -/
theorem square_apply (x : ℝ) : square n x = x ^ 2 := by
  simp [AbstractNormalForm.apply_def, square]

/-- The zero set of the abstract normal form `x ↦ x²` is `{0}`. -/
theorem setOf_square_eq_zero : {x | square n x = 0} = {0} := by
  ext x
  rw [mem_ofPred_eq, mem_singleton_iff, (square n).apply_eq_zero_iff x]
  exact ⟨fun h ↦ pow_eq_zero_iff two_ne_zero |>.1 h.2,
    fun h ↦ ⟨by simp [square], by simp [square, h]⟩⟩

/-! ### The graph of the square -/

/-- `x ↦ (x, x²)` on `ℝ` is not an abstract normal form, for any choice of complements and of
source. -/
theorem not_exists_eqOn_graph_square :
    ¬ ∃ A : AbstractNormalForm ℝ ℝ (ℝ × ℝ) n, EqOn A (fun x ↦ (x, x ^ 2)) A.source := by
  rintro ⟨A, hA⟩
  have hsource : A.source ∈ 𝓝 0 := A.isOpen_source.mem_nhds A.zero_mem_source
  -- The linear part is the derivative of `x ↦ (x, x²)` at `0`.
  have hlin : A.linear = (ContinuousLinearMap.id ℝ ℝ).prod
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * 0 ^ 1 : ℝ)) :=
    A.hasFDerivAt_zero.unique <|
      ((hasFDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt).congr_of_eventuallyEq
        (eventuallyEq_of_mem hsource hA)
  have hker : A.linear.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
    simpa [hlin] using congrArg Prod.fst hv
  obtain ⟨x, hxs, hx0⟩ : ∃ x ∈ A.source, x ≠ 0 :=
    nonempty_of_mem <| inter_mem (nhdsWithin_le_nhds (s := {0}ᶜ) hsource) self_mem_nhdsWithin
  have hx := hA hxs
  rw [AbstractNormalForm.apply_def, A.singular_eq_zero_of_ker_eq_bot hker, Pi.zero_apply,
    add_zero, hlin] at hx
  simp [eq_comm, hx0] at hx

/-! ### The immersion equivalence of a line -/

variable (n) in
/-- The linear map `x ↦ (x, 0) : ℝ → ℝ²` as an abstract normal form, with coimage `ℝ`, cokernel
`{0} × ℝ` and singular part `0`. -/
def line : AbstractNormalForm ℝ ℝ (ℝ × ℝ) n where
  linear := ContinuousLinearMap.inl ℝ ℝ ℝ
  coimage := ⊤
  cokernel := (ContinuousLinearMap.inr ℝ ℝ ℝ).range
  isTopCompl_ker_coimage := by
    rw [ContinuousLinearMap.coe_inl, Submodule.ker_inl]
    exact isTopCompl_bot_top
  isTopCompl_cokernel_range := by
    have := (ContinuousLinearMap.inr ℝ ℝ ℝ).isTopCompl_range_ker_of_leftInverse
      (ContinuousLinearMap.snd ℝ ℝ ℝ) fun _ ↦ rfl
    rwa [ContinuousLinearMap.coe_snd, LinearMap.ker_snd, ← LinearMap.range_inl,
      ← ContinuousLinearMap.coe_inl] at this
  source := univ
  isOpen_source := isOpen_univ
  zero_mem_source := mem_univ 0
  singular := 0
  singular_mem_cokernel_of_mem_source _ _ := zero_mem _
  singular_eq_zero_of_mem_source_of_mem_coimage _ _ _ := rfl
  singular_eq_zero_of_notMem_source _ _ := rfl
  contDiffOn_singular := contDiffOn_const
  hasFDerivAt_singular_zero := hasFDerivAt_const 0 0

theorem ker_linear_line : (line n).linear.ker = ⊥ := by
  rw [line, ContinuousLinearMap.coe_inl, Submodule.ker_inl]

theorem mem_cokernel_line (t : ℝ) : ((0 : ℝ), t) ∈ (line n).cokernel :=
  LinearMap.mem_range_self _ t

/-- Up to the identification `t ↦ (0, t)` of `ℝ` with the cokernel `{0} × ℝ`, the immersion
equivalence of `x ↦ (x, 0)` is the identity of `ℝ × ℝ`. -/
theorem line_immersionEquiv_apply (u t : ℝ) :
    (line n).immersionEquiv ker_linear_line (u, ⟨(0, t), mem_cokernel_line t⟩) =
      (u, t) := by
  rw [AbstractNormalForm.immersionEquiv_apply]
  simp [line]

end TauCeti.AbstractNormalFormExample
