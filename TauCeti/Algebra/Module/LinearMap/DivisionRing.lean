/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Semilinear maps and scalars of division semirings

A nonzero linear functional with values in a division semiring is surjective. Consequently,
composing it, after restriction of scalars, with any nonzero semilinear map gives a nonzero map.
This applies in particular to compositions of transfer functionals in a tower of field extensions.
Likewise, precomposing a nonzero map with multiplication by a nonzero element of a division
semiring gives a nonzero map; this rescales a transfer functional `s` to `x ↦ s (a * x)`.

Over a semifield, a `σ`-semilinear map `Φ` multiplies `(ϖ ^ n)⁻¹ • Φ x` by `σ ϖ / ϖ` when `n` rises
by one and `x` is replaced by `ϖ • x` (`LinearMap.inv_pow_succ_smul_map_smul`).
-/

public section

namespace LinearMap

variable {K K' L E M : Type*} [Semiring K] [Semiring K'] [DivisionSemiring L]
  [AddCommMonoid E] [AddCommMonoid M] [Module K L] [Module K E] [Module L E]
  [Module K' M] [CompatibleSMul E L K L] {σ : K →+* K'}

/-- Composing a nonzero semilinear map with a nonzero linear functional on a division semiring,
after restricting scalars, gives a nonzero map. -/
theorem comp_restrictScalars_ne_zero (s : L →ₛₗ[σ] M) (t : E →ₗ[L] L)
    (hs : s ≠ 0) (ht : t ≠ 0) : s.comp (t.restrictScalars K) ≠ 0 := by
  simpa using (Function.Surjective.injective_linearMapComp_right (g := t.restrictScalars K)
    (t.surjective ht)).ne hs

/-- Precomposing a nonzero semilinear map with multiplication by a nonzero element gives a nonzero
map. -/
theorem comp_mul_ne_zero {R : Type*} [CommSemiring R] [Algebra R L]
    {τ : R →+* K'} {s : L →ₛₗ[τ] M} (hs : s ≠ 0) {a : L} (ha : a ≠ 0) :
    s.comp (LinearMap.mul R L a) ≠ 0 := fun h ↦ hs <| LinearMap.ext fun x ↦ by
  simpa [mul_inv_cancel_left₀ ha] using LinearMap.congr_fun h (a⁻¹ * x)

/-- For a `σ`-semilinear map `Φ`, `ϖ^(-(n+1)) Φ(ϖ x)` is `σ(ϖ) / ϖ` times `ϖ^(-n) Φ(x)`. -/
theorem inv_pow_succ_smul_map_smul {k V W : Type*} [Semifield k] [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] {τ : k →+* k} (Φ : V →ₛₗ[τ] W) (ϖ : k) (n : ℕ) (x : V) :
    (ϖ ^ (n + 1))⁻¹ • Φ (ϖ • x) = (τ ϖ / ϖ) • ((ϖ ^ n)⁻¹ • Φ x) := by
  rcases eq_or_ne ϖ 0 with rfl | hϖ
  · simp
  rw [map_smulₛₗ, smul_smul, smul_smul]
  congr 1
  field_simp
  ring

end LinearMap
