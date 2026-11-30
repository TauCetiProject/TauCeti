/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Uniform ellipticity under small perturbations

A coefficient field whose bilinear forms are within `δ` of those of a field that is uniformly
elliptic with constants `λ, Λ`, in operator norm, is uniformly elliptic with the constants
`λ - δ` and `Λ + δ` as soon as `δ < λ`
(`TauCeti.PDE.UniformlyEllipticOn.of_norm_matrixBilinearForm_sub_le`). Coefficients that are only
known to be close to a frozen elliptic matrix, as in perturbative regularity estimates, are thereby
elliptic themselves.
-/

public section

namespace TauCeti

namespace PDE

open Matrix

variable {X n : Type*} [Fintype n] [DecidableEq n] {Ω : Set X} {a b : X → Matrix n n ℝ}
  {lam Lam : ℝ}

/-- A coefficient field whose bilinear forms are within `δ < λ` of those of a uniformly elliptic
field, in operator norm, is uniformly elliptic with the constants `λ - δ` and `Λ + δ`. -/
lemma UniformlyEllipticOn.of_norm_matrixBilinearForm_sub_le (h : UniformlyEllipticOn Ω a lam Lam)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδlam : δ < lam)
    (hb : ∀ x ∈ Ω, ‖matrixBilinearForm (b x) - matrixBilinearForm (a x)‖ ≤ δ) :
    UniformlyEllipticOn Ω b (lam - δ) (Lam + δ) := by
  refine (h.add_bounded (b := fun x => b x - a x) hδ hδlam fun {x} hx η ξ => ?_).congr
    fun x _ => (add_sub_cancel (a x) (b x)).symm
  have hle := (matrixBilinearForm (b x) - matrixBilinearForm (a x)).le_opNorm₂ η ξ
  rw [← matrixBilinearForm_sub, matrixBilinearForm_apply, Real.norm_eq_abs] at hle
  refine hle.trans ?_
  rw [matrixBilinearForm_sub]
  gcongr
  exact hb x hx

end PDE

end TauCeti
