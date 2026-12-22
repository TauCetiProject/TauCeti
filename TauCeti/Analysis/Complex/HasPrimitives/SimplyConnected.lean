/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.Analysis.Calculus.DifferentialForm.SimplyConnected

/-!
# Holomorphic functions on simply connected domains have primitives

Mathlib's `DifferentiableOn.isExactOn_ball` gives a holomorphic function on a disc, with values in
a complete complex normed space, a primitive there. This file extends it to every simply connected
open set `Ω ⊆ ℂ` (`DifferentiableOn.isExactOn_of_isSimplyConnected`).

A holomorphic `f` is smooth, so its real covector field `L z = (v ↦ v • f z)` is smooth on `Ω`,
and its derivative `(v, w) ↦ w • v • f' z` is symmetric because multiplication in `ℂ` is
commutative. On the simply connected open set `Ω`, such a field is the real gradient of a function
`S` (`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`). The real
derivative `L z` of `S` is complex linear, so `S` has complex derivative `f z` at every `z ∈ Ω`.

## Main results

* `DifferentiableOn.isExactOn_of_isSimplyConnected`: a holomorphic function on a simply connected
  open subset of `ℂ`, with values in a complete complex normed space, has a primitive there.

## References

* Walter Rudin, *Real and Complex Analysis*, 3rd ed., Theorem 13.11 (a holomorphic function on a
  simply connected plane region has a primitive).
-/

public section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Holomorphic functions on simply connected domains have primitives.** A holomorphic function
on a simply connected open set `Ω ⊆ ℂ`, with values in a complete complex normed space, has a
primitive on `Ω`. This extends `DifferentiableOn.isExactOn_ball` from discs to simply connected
domains. -/
theorem DifferentiableOn.isExactOn_of_isSimplyConnected [CompleteSpace F] {f : ℂ → F}
    {Ω : Set ℂ} (hf : DifferentiableOn ℂ f Ω) (hΩ : IsOpen Ω) (hΩc : IsSimplyConnected Ω) :
    Complex.IsExactOn f Ω := by
  -- The real covector field `L z = (v ↦ v • f z)` of `f` is `T ∘ f`.
  let T : F →L[ℝ] ℂ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℂ).flip
  have hL : ContDiffOn ℝ 1 (fun z ↦ T (f z)) Ω :=
    T.contDiff.comp_contDiffOn ((hf.contDiffOn hΩ).restrict_scalars ℝ)
  -- Its derivative `(v, w) ↦ w • v • f' z` is symmetric, so it is a real gradient on `Ω`.
  obtain ⟨S, -, hS⟩ := hΩc.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric hΩ le_rfl hL
    fun z hz v w ↦ by
      have hd : HasFDerivAt (fun z ↦ T (f z)) _ z := T.hasFDerivAt.comp z
        ((hf.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      rw [hd.fderiv]
      simp [T, smul_smul, mul_comm]
  -- The real derivative `L z` of `S` is complex linear.
  refine ⟨S, fun z hz ↦ ?_⟩
  simpa using (hasFDerivAt_of_restrictScalars ℝ (hS z hz)
    (f' := ContinuousLinearMap.toSpanSingleton ℂ (f z)) (by ext; simp [T])).hasDerivAt
