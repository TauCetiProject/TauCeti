/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Holomorphy and the conjugate Wirtinger derivative

For a real-differentiable map between complex normed spaces, vanishing of the conjugate
Wirtinger derivative characterizes complex differentiability. The real-differentiability
hypothesis is essential because the totalized real derivative vanishes at nondifferentiable
points. In one variable the real differential has coefficients `wirtingerDeriv f x 1` and
`conjWirtingerDeriv f x 1` in the basis `dz`, `dbar z`; testing the latter coefficient alone
detects its vanishing.

On the coordinate space `ι → ℂ` the conjugate Wirtinger derivative is conjugate-linear, so it
vanishes as soon as it vanishes on the coordinate vectors: a real-differentiable map is holomorphic
exactly when all its partial derivatives `∂g/∂(conj z_j)` vanish
(`TauCeti.differentiableAt_iff_forall_conjWirtingerDeriv_apply_single_eq_zero`).

Adding a holomorphic function does not change the conjugate Wirtinger derivative, so a function
that is locally a `Cⁿ` function plus a holomorphic one is `Cⁿ` with the same conjugate Wirtinger
derivatives (`TauCeti.contDiffOn_and_conjWirtingerDeriv_eq_of_locally_eq_add`). This glues the
local solutions in exhaustion proofs of the `\bar∂`-lemma.

These statements connect the real differential and its type decomposition with holomorphy. Two
real-differentiable functions on an open subset of `ℂ` with the same conjugate Wirtinger derivative
differ by a holomorphic function (`TauCeti.differentiableOn_sub_of_conjWirtingerDeriv_eq`); if
they are also continuous on the closure, so is their difference
(`TauCeti.diffContOnCl_sub_of_conjWirtingerDeriv_eq`).

A field `θ : ℂ → StrongDual ℝ W` of real covectors satisfying the Cauchy–Riemann equation
`∂θ/∂x + (∂θ/∂y) ∘ i = 0` has holomorphic complex-linear extensions: for every vector `v`, the map
`w ↦ θ(w) v - i θ(w) (i v)` given by `StrongDual.extendRCLike` is holomorphic
(`TauCeti.differentiableAt_extendRCLike_apply`).

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Chapter II.
-/

public noncomputable section

open Complex Set
open scoped ComplexConjugate

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A real-differentiable map between complex normed spaces is complex differentiable
exactly when its conjugate Wirtinger derivative vanishes. -/
theorem differentiableAt_iff_conjWirtingerDeriv_eq_zero {g : V → W} {x : V}
    (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℂ g x ↔ conjWirtingerDeriv g x = 0 := by
  constructor
  · exact fun h ↦ h.conjWirtingerDeriv_eq_zero
  · intro h
    apply (differentiableAt_iff_restrictScalars ℝ hg).mpr
    refine ⟨wirtingerDeriv g x, ?_⟩
    ext v
    simpa only [ContinuousLinearMap.coe_restrictScalars', h, zero_apply, add_zero] using
      wirtingerDeriv_add_conjWirtingerDeriv g x v

/-- For a real-differentiable function of one complex variable, the single equation
`conjWirtingerDeriv f x 1 = 0` characterizes complex differentiability. -/
theorem differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero {f : ℂ → W} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℂ f x ↔ conjWirtingerDeriv f x 1 = 0 := by
  rw [differentiableAt_iff_conjWirtingerDeriv_eq_zero hf,
    conjWirtingerDeriv_eq_zero_iff_apply_one_eq_zero]

/-- On `ι → ℂ`, a real-differentiable map is complex differentiable exactly when its conjugate
Wirtinger derivatives `∂g/∂(conj z_j)` in the coordinate directions all vanish. -/
theorem differentiableAt_iff_forall_conjWirtingerDeriv_apply_single_eq_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] {g : (ι → ℂ) → W} {x : ι → ℂ} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℂ g x ↔ ∀ j, conjWirtingerDeriv g x (Pi.single j 1) = 0 := by
  rw [differentiableAt_iff_conjWirtingerDeriv_eq_zero hg]
  refine ⟨fun h j ↦ by simp [h], fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hv : v = ∑ j, v j • Pi.single j (1 : ℂ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    simp [← Pi.single_smul]
  rw [hv, map_sum]
  simp [h]

/-- **Gluing modulo holomorphic functions.** If near each point of `U` the function `G` is a
`Cⁿ` function `a`, `n ≥ 1`, plus a holomorphic `Cⁿ` function, and the conjugate Wirtinger
derivatives of `a` in the directions `v j` are `f j`, then `G` is `Cⁿ` on `U` with the same
conjugate Wirtinger derivatives. -/
theorem contDiffOn_and_conjWirtingerDeriv_eq_of_locally_eq_add {ι : Type*} {n : WithTop ℕ∞}
    {G : V → W} {v : ι → V} {f : ι → V → W} {U : Set V} (hn : 1 ≤ n)
    (hG : ∀ z ∈ U, ∃ O : Set V, IsOpen O ∧ z ∈ O ∧ ∃ a K : V → W, ContDiffOn ℝ n a O ∧
      (∀ w ∈ O, ∀ j, conjWirtingerDeriv a w (v j) = f j w) ∧ ContDiffOn ℂ n K O ∧
        EqOn G (a + K) O) :
    ContDiffOn ℝ n G U ∧ ∀ z ∈ U, ∀ j, conjWirtingerDeriv G z (v j) = f j z := by
  refine ⟨contDiffOn_of_locally_contDiffOn fun z hz ↦ ?_, fun z hz j ↦ ?_⟩
  · obtain ⟨O, hO, hzO, a, K, ha, -, hK, hGK⟩ := hG z hz
    exact ⟨O, hO, hzO, ((ha.add (hK.restrict_scalars ℝ)).congr hGK).mono inter_subset_right⟩
  · obtain ⟨O, hO, hzO, a, K, ha, haf, hK, hGK⟩ := hG z hz
    have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    have hKz := (hK.contDiffAt (hO.mem_nhds hzO)).differentiableAt hn0
    rw [(hGK.eventuallyEq_of_mem (hO.mem_nhds hzO)).conjWirtingerDeriv_eq,
      conjWirtingerDeriv_add ((ha.contDiffAt (hO.mem_nhds hzO)).differentiableAt hn0)
        (hKz.restrictScalars ℝ), add_apply, hKz.conjWirtingerDeriv_eq_zero, zero_apply,
      add_zero, haf z hzO j]

/-- Two real-differentiable functions on an open set `U ⊆ ℂ` with the same `∂/∂(conj z)` on `U`
differ by a function holomorphic on `U`. -/
theorem differentiableOn_sub_of_conjWirtingerDeriv_eq {U : Set ℂ} {u₁ u₂ : ℂ → W} (hU : IsOpen U)
    (hd₁ : DifferentiableOn ℝ u₁ U) (hd₂ : DifferentiableOn ℝ u₂ U)
    (heq : ∀ z ∈ U, conjWirtingerDeriv u₁ z 1 = conjWirtingerDeriv u₂ z 1) :
    DifferentiableOn ℂ (u₁ - u₂) U := fun z hz ↦ by
  have h₁ := (hd₁ z hz).differentiableAt (hU.mem_nhds hz)
  have h₂ := (hd₂ z hz).differentiableAt (hU.mem_nhds hz)
  refine ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (h₁.sub h₂)).mpr
    ?_).differentiableWithinAt
  rw [conjWirtingerDeriv_sub h₁ h₂, sub_apply, heq z hz, sub_self]

/-- Two functions, continuous on the closure of an open set `U ⊆ ℂ` and real differentiable on
`U`, with the same `∂/∂(conj z)` on `U`, differ by a function holomorphic on `U` and continuous on
its closure. -/
theorem diffContOnCl_sub_of_conjWirtingerDeriv_eq {U : Set ℂ} {u₁ u₂ : ℂ → W} (hU : IsOpen U)
    (hc₁ : ContinuousOn u₁ (closure U)) (hc₂ : ContinuousOn u₂ (closure U))
    (hd₁ : DifferentiableOn ℝ u₁ U) (hd₂ : DifferentiableOn ℝ u₂ U)
    (heq : ∀ z ∈ U, conjWirtingerDeriv u₁ z 1 = conjWirtingerDeriv u₂ z 1) :
    DiffContOnCl ℂ (u₁ - u₂) U :=
  ⟨differentiableOn_sub_of_conjWirtingerDeriv_eq hU hd₁ hd₂ heq, hc₁.sub hc₂⟩

/-- **Complex-linear extensions of a Cauchy–Riemann covector field are holomorphic.** Let
`θ : ℂ → StrongDual ℝ W` be a field of real covectors on a complex normed space `W`, real
differentiable at `w`, satisfying `∂θ/∂x + (∂θ/∂y) ∘ i = 0` at `w`. Then for every vector `v`, the
value at `v` of the complex-linear extension of `θ` (`StrongDual.extendRCLike`),
`θ(w) v - i θ(w) (i v)`, is complex differentiable at `w`. -/
theorem differentiableAt_extendRCLike_apply {θ : ℂ → StrongDual ℝ W} {w : ℂ}
    (hθ : DifferentiableAt ℝ θ w)
    (hcr : ∀ u, fderiv ℝ θ w 1 u + fderiv ℝ θ w I (I • u) = 0) (v : W) :
    DifferentiableAt ℂ (fun w ↦ (θ w).extendRCLike (𝕜 := ℂ) v) w := by
  simp only [StrongDual.extendRCLike_apply]
  have hev (u : W) : HasFDerivAt (fun w : ℂ ↦ ((θ w u : ℝ) : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ θ w))) w :=
    ofRealCLM.hasFDerivAt.comp w
      ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp w hθ.hasFDerivAt)
  have hφ := (hev v).sub ((hev (I • v)).const_mul I)
  refine (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hφ.differentiableAt).2 ?_
  rw [conjWirtingerDeriv_apply, hφ.fderiv]
  -- The real and imaginary parts are the Cauchy–Riemann equation at `v` and at `i v`.
  have h₁ := hcr v
  have h₂ := hcr (I • v)
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg] at h₂
  simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, mul_one, ContinuousLinearMap.apply_apply, ofRealCLM_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> linarith

end TauCeti
