/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Uniform ellipticity under a scalar weight

Multiplying a uniformly elliptic coefficient field `a` by a scalar weight `s` with values in
`[m, M]`, `0 < m ≤ M`, gives a uniformly elliptic field `s a` with constants `m λ` and `M Λ`
(`TauCeti.PDE.UniformlyEllipticOn.smul`). Such weights arise from a change of unknown
`v = e^H u`, which turns the principal part `aⁱʲ` into `e^{-H} aⁱʲ`.
-/

public section

namespace TauCeti

namespace PDE

open Matrix

variable {X n : Type*} [Fintype n] [DecidableEq n] {Ω : Set X} {a : X → Matrix n n ℝ}
  {lam Lam : ℝ}

/-- **A scalar weight.** A coefficient field uniformly elliptic on `Ω` with constants `λ, Λ`,
multiplied by a scalar weight with values in `[m, M]` on `Ω`, `0 < m ≤ M`, is uniformly elliptic
on `Ω` with constants `m λ` and `M Λ`. -/
lemma UniformlyEllipticOn.smul (ha : UniformlyEllipticOn Ω a lam Lam) {s : X → ℝ} {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hs : ∀ x ∈ Ω, m ≤ s x ∧ s x ≤ M) :
    UniformlyEllipticOn Ω (fun x => s x • a x) (m * lam) (M * Lam) := by
  refine .of_bounds (mul_pos hm ha.pos) (mul_le_mul hmM ha.le ha.pos.le (hm.le.trans hmM))
    (fun {x} hx ξ => ?_) (fun {x} hx η ξ => ?_)
  · rw [toQuadraticForm'_smul, _root_.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul (hs x hx).1 (ha.lower_bound hx ξ) (mul_nonneg ha.pos.le (sq_nonneg _))
      (hm.le.trans (hs x hx).1)
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (hm.trans_le (hs x hx).1)]
    calc s x * |η ⬝ᵥ (a x *ᵥ ξ)| ≤ M * (Lam * ‖η‖ * ‖ξ‖) :=
          mul_le_mul (hs x hx).2 (ha.upper_bound hx η ξ) (abs_nonneg _) (hm.le.trans hmM)
      _ = M * Lam * ‖η‖ * ‖ξ‖ := by ring

end PDE

end TauCeti
