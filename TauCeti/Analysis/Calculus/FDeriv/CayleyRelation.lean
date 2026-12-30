/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Differentiating the Cayley relation

Let `j`, `j'` and `a` be functions into a normed algebra such that near `c` the function `a`
anticommutes with `j` and `(1 + a) j' = j (1 + a)`. This is the relation between an element `j`,
a Cayley coordinate `a`, and the conjugate `j' = (1 + a)⁻¹ j (1 + a)`, written without inverses.
If `a` vanishes at `c`, differentiating both relations there gives `dj' - dj = 2 j(c) da`
(`HasFDerivAt.sub_eq_two_smul_of_one_add_mul_eq`).
-/

public section

open scoped Topology

/-- Let `j` and `j'` be functions into a normed algebra, and `a` a function vanishing at `c` which
near `c` anticommutes with `j` and satisfies `(1 + a) j' = j (1 + a)`. Then `dj' - dj = 2 j(c) da`
at `c`. -/
theorem HasFDerivAt.sub_eq_two_smul_of_one_add_mul_eq {𝕜 V A : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedRing A] [NormedAlgebra 𝕜 A]
    {j j' a : V → A} {dj dj' da : V →L[𝕜] A} {c : V} (hj : HasFDerivAt j dj c)
    (hj' : HasFDerivAt j' dj' c) (hda : HasFDerivAt a da c) (h0 : a c = 0)
    (ha : ∀ᶠ z in 𝓝 c, a z * j z = -(j z * a z))
    (h : ∀ᶠ z in 𝓝 c, (1 + a z) * j' z = j z * (1 + a z)) (w : V) :
    dj' w - dj w = (2 : 𝕜) • (j c * da w) := by
  have hc : j' c = j c := by simpa [h0] using h.self_of_nhds
  have h₁ := congrArg (fun L : V →L[𝕜] A ↦ L w) ((((hda.const_add 1).mul' hj').congr_of_eventuallyEq
    (h.mono fun z hz ↦ hz.symm)).unique (hj.mul' (hda.const_add 1)))
  have h₂ := congrArg (fun L : V →L[𝕜] A ↦ L w) (((hda.mul' hj).congr_of_eventuallyEq
    (ha.mono fun z hz ↦ hz.symm)).unique (hj.mul' hda).neg)
  simp only [add_apply, smul_apply, neg_apply, h0, hc, add_zero, one_smul, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one, zero_mul,
    MulOpposite.op_zero, zero_smul, zero_add] at h₁ h₂
  rw [h₂, ← sub_eq_add_neg, sub_eq_iff_eq_add] at h₁
  rw [h₁, two_smul]
  abel
