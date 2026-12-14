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

The weights `t` and `1 - t`, `t ∈ [0, 1]`, interpolate between a field `a` uniformly elliptic on
the whole space and the identity: `t a + (1 - t) I` is uniformly elliptic with the constants
`min λ 1` and `max Λ 1` (`TauCeti.PDE.UniformlyEllipticOn.smul_add_one_sub_smul_one`). This is the
segment along which the method of continuity deforms `Δ` into `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ`.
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

/-- **The segment to the identity.** If `a` is uniformly elliptic on the whole space with constants
`λ, Λ`, then for `t ∈ [0, 1]` the coefficients `t a + (1 - t) I` are uniformly elliptic on the whole
space with the constants `min λ 1` and `max Λ 1`. -/
lemma UniformlyEllipticOn.smul_add_one_sub_smul_one (ha : UniformlyEllipticOn Set.univ a lam Lam)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    UniformlyEllipticOn Set.univ (fun x => t • a x + (1 - t) • (1 : Matrix n n ℝ)) (min lam 1)
      (max Lam 1) :=
  UniformlyEllipticOn.smul_add_one_sub_smul
    (ha.mono_constants (lt_min ha.pos one_pos) (min_le_left _ _) (le_max_left _ _))
    (uniformlyEllipticOn_const_one Set.univ (lt_min ha.pos one_pos) (min_le_right _ _)
      (le_max_right _ _)) (χ := fun _ => t) (fun _ => ht) fun x hx => absurd (Set.mem_univ x) hx

end PDE

end TauCeti
