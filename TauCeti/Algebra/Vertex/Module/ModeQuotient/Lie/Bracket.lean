/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Derivative.Right
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The bilinear bracket on the derivative quotient

The raw mode bracket descends through the translation-plus-loop derivative
relation in both arguments. Its value on generators is the finite OPE sum.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The bilinear Borcherds bracket on the existing derivative quotient. -/
def bracket (A : FormalVertexAxioms 𝕜 V) :
    ModeQuotient A →ₗ[𝕜] ModeQuotient A →ₗ[𝕜] ModeQuotient A :=
  LinearMap.liftQ₂ (LinearMap.range A.modeDerivation)
    (LinearMap.range A.modeDerivation)
    ((rawBracket A).compr₂ (LinearMap.range A.modeDerivation).mkQ) (by
      rintro x ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro z
      simp [LinearMap.compr₂_apply, rawBracket_modeDerivation_left_eq_zero]) (by
      rintro y ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.zero_apply]
      rw [rawBracket_modeDerivation_right, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨rawBracket A x z, rfl⟩)

/-- The descended bracket on projected mode vectors is the projection of the raw bracket. -/
@[simp]
theorem bracket_mk (A : FormalVertexAxioms 𝕜 V) (x y : ℤ →₀ V) :
    bracket A (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (rawBracket A x y) := by
  simp only [bracket, LinearMap.liftQ₂_mk, LinearMap.compr₂_apply, Submodule.mkQ_apply]

/-- Under a cutoff `N` on the state products `a_(i) b`, the bracket of the generators
`a_m` and `b_k` is the finite sum `Σ_{i<N} choose(m,i) • (a_(i) b)_{m+k-i}`
with integer binomial coefficients. -/
theorem bracket_generator_eq_sum (A : FormalVertexAxioms 𝕜 V)
    (a b : V) (m k : ℤ) {N : ℕ}
    (hN : ∀ i : ℕ, N ≤ i → ((A.field a)[[(i : ℤ)]]) b = 0) :
    bracket A (generator A a m) (generator A b k) =
      ∑ i ∈ Finset.range N, Ring.choose (R := ℤ) m i •
        generator A (((A.field a)[[(i : ℤ)]]) b) (m + k - i) := by
  rw [← mk_single A a m, ← mk_single A b k, bracket_mk,
    rawBracket_single_eq_sum_intCast A m k a b hN, ← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, Submodule.mkQ_apply, mk_single, Int.cast_smul_eq_zsmul]

end TauCeti.FormalVertexAxioms.ModeQuotient
