/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Lie.Derivation.NormedExp.Basic
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential.BilinForm

/-!
# The inner automorphisms `exp (s ad X)` of a real Lie algebra

Let `L` be a finite-dimensional real Lie algebra with an invariant bilinear form `B`, and `X ∈ L`.
For every `s ∈ ℝ` there is a Lie algebra automorphism `θ` of `L` preserving `B` whose matrix in
every basis of `L` is the matrix exponential `exp (s M)` of the matrix `M` of `ad X`
(`LinearMap.BilinForm.exists_lieEquiv_apply_eq_cos_smul_add_sin_smul`): it is the automorphism
`exp (s ad X)`, identified without choosing a norm on `L`. It fixes every element commuting with
`X`, and it rotates every pair `p, q` with `⁅X, p⁆ = q` and `⁅X, q⁆ = -p` by the angle `s`:
`θ p = cos s • p + sin s • q`.

The automorphism is the exponential `LieDerivation.normedExp` of the derivation `s ad X`. For an
auxiliary norm on `L` it is the operator exponential of `s ad X`
(`LieDerivation.linearEquiv_normedExp_apply`). That it preserves `B` then comes from
`LinearMap.IsSkewAdjoint.apply_exp_apply_exp`, since `ad X` is skew for `B` by invariance.

For an element `X` of the rank-one subalgebra of a root of a compact Lie algebra, the angle `s = π`
gives the inner automorphisms realizing the root reflections, in
`TauCeti.Algebra.Lie.InvariantForm.Reflection`.

## Main results

* `LinearMap.BilinForm.exists_lieEquiv_apply_eq_cos_smul_add_sin_smul`: `exp (s ad X)`, identified
  through matrices in any basis, is a Lie algebra automorphism preserving `B`, fixing the
  centralizer of `X` and rotating the `ad X`-rotation pairs by the angle `s`.
-/

public section

open Module NormedSpace

namespace LinearMap.BilinForm

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- **The inner automorphism `exp (s ad X)`.** For an element `X` of a finite-dimensional real Lie
algebra `L`, an invariant bilinear form `B` and `s ∈ ℝ`, there is a Lie algebra automorphism `θ`
of `L` whose matrix in every basis `b`, indexed by a finite type in `Type`, is the matrix
exponential of `s` times the matrix of `ad X`. It preserves `B`, fixes every element commuting with
`X`, and sends `p` to `cos s • p + sin s • q` whenever `⁅X, p⁆ = q` and `⁅X, q⁆ = -p`. -/
theorem exists_lieEquiv_apply_eq_cos_smul_add_sin_smul (B : LinearMap.BilinForm ℝ L)
    (hB : B.lieInvariant L) (X : L) (s : ℝ) :
    ∃ θ : L ≃ₗ⁅ℝ⁆ L,
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ L),
        LinearMap.toMatrix b b θ.toLinearEquiv =
          exp (s • LinearMap.toMatrix b b (LieAlgebra.ad ℝ L X))) ∧
      (∀ v w, B (θ v) (θ w) = B v w) ∧ (∀ v, ⁅X, v⁆ = 0 → θ v = v) ∧
      ∀ p q : L, ⁅X, p⁆ = q → ⁅X, q⁆ = -p → θ p = Real.cos s • p + Real.sin s • q := by
  let θ := (s • LieDerivation.ad ℝ L X).normedExp
  -- For an auxiliary norm on `L`, transported from coordinates, `θ` is the operator exponential of
  -- `s ad X`.
  let e := (Module.finBasis ℝ L).equivFun
  let _ : NormedAddCommGroup L := NormedAddCommGroup.induced L _ e e.injective
  let _ : NormedSpace ℝ L := NormedSpace.induced ℝ L _ e
  have : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  let D : L →L[ℝ] L := s • LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ L X)
  have hD (v : L) : D v = s • ⁅X, v⁆ := by simp [D]
  have hθ (v : L) : θ v = exp D v :=
    (s • LieDerivation.ad ℝ L X).linearEquiv_normedExp_apply (.refl ℝ L) (by simp [hD]) v
  refine ⟨θ, fun b ↦ by simpa using (s • LieDerivation.ad ℝ L X).toMatrix_normedExp b,
    fun v w ↦ ?_, fun v hv ↦ ?_, fun p q hp hq ↦ ?_⟩
  · -- `ad X` is skew for the invariant form, so `exp D` preserves it.
    rw [hθ, hθ]
    exact LinearMap.IsSkewAdjoint.apply_exp_apply_exp (fun a b ↦ by simp [hD, hB X a b]) v w
  · exact LieDerivation.normedExp_apply_of_apply_eq_zero _ (by simp [hv])
  · -- `D` rotates the pair `p, q` at the speed `s`.
    rw [hθ]
    exact D.exp_apply_eq_cos_smul_add_sin_smul (by rw [hD, hp]) (by rw [hD, hq, smul_neg])

end LinearMap.BilinForm

namespace LieEquiv

/-- An automorphism fixing the centralizer of `X` and negating `p` sends `v` to
`v - (2 * c) • p` whenever `⁅X, v⁆ = c • ⁅X, p⁆`. In particular, this computes the action of a
half-turn on a vector modulo the centralizer of its rotation axis. -/
theorem apply_eq_sub_two_smul_of_lie_eq_smul
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (θ : L ≃ₗ⁅R⁆ L) {X p v : L} {c : R}
    (hfix : ∀ w, ⁅X, w⁆ = 0 → θ w = w) (hp : θ p = -p)
    (hv : ⁅X, v⁆ = c • ⁅X, p⁆) : θ v = v - (2 * c) • p := by
  have hker : ⁅X, v - c • p⁆ = 0 := by rw [lie_sub, lie_smul, hv, sub_self]
  calc θ v = θ ((v - c • p) + c • p) := by rw [sub_add_cancel]
    _ = v - (2 * c) • p := by rw [map_add, hfix _ hker, map_smul, hp]; module

end LieEquiv
