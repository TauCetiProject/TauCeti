/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Dual bases for a form and its twist by a Cartan involution

Let `θ` be an involution of a Lie algebra `L` and `B` a nondegenerate `θ`-invariant bilinear form,
with twisted form `B_θ(x, y) = -B(x, θ y)` (`LieEquiv.twistedForm`). For a basis `x` of `L`, let `y`
and `z` be the dual bases for `B` and `B_θ`. Then `y = -θ z`, and the two canonical contractions
differ by a term in the fixed subalgebra `𝔨`:

`2 ∑ᵢ xᵢ ⊗ zᵢ = 2 ∑ᵢ xᵢ ⊗ yᵢ + ∑ᵢ (xᵢ + θ xᵢ) ⊗ (zᵢ + θ zᵢ)`.

If `B_θ` is an inner product and `B` is invariant, this is the classical identity `Δ = Ω - 2 Ω_𝔨`
comparing the sum of squares `Δ` of an orthonormal basis, which acts by an elliptic operator, with
the Casimir element `Ω` of `B`, which is central. Here `Ω_𝔨` is the Casimir element of the
restriction of `B` to `𝔨`, on which `B = -B_θ`. No basis adapted to the Cartan decomposition is
needed.

## Main results

* `LieEquiv.dualBasis_eq_neg_apply_dualBasis_twistedForm`: the comparison of the dual bases.
* `LieEquiv.two_smul_sum_apply_dualBasis_twistedForm`: the comparison of the contractions.

## References

* A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton University Press, 1986,
  Chapter VIII, §3.
-/

public section

open Finset Module

namespace LieEquiv

variable {K L W ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup W] [Module K W]
  [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm K L} {θ : L ≃ₗ⁅K⁆ L}

omit [Fintype ι] in
/-- For a `θ`-invariant form `B`, the dual basis of `b` under `B` is the image under `-θ` of the
dual basis under the twisted form `B_θ`. -/
theorem dualBasis_eq_neg_apply_dualBasis_twistedForm [Finite ι] (hθ : Function.Involutive θ)
    (hBθ : ∀ x y, B (θ x) (θ y) = B x y) (hB : B.Nondegenerate) (b : Basis ι K L) (i : ι) :
    B.dualBasis hB b i =
      -θ ((θ.twistedForm B).dualBasis (nondegenerate_twistedForm_iff.2 hB) b i) := by
  have hQ := nondegenerate_twistedForm_iff (θ := θ).2 hB
  refine congrFun ((LinearMap.BilinForm.dualBasis_eq_iff hB b
    fun i ↦ -θ ((θ.twistedForm B).dualBasis hQ b i)).2 fun i j ↦ ?_) i
  rw [← LinearMap.BilinForm.apply_dualBasis_left hQ, twistedForm_apply, map_neg,
    LinearMap.neg_apply, ← hBθ _ (b j), hθ]

/-- Twice the contraction of a bilinear map `f` against a basis and its dual under the twisted form
`B_θ` is twice the contraction for `B`, plus a sum of values of `f` on the fixed subalgebra of
`θ`. -/
theorem two_smul_sum_apply_dualBasis_twistedForm (hθ : Function.Involutive θ)
    (hBθ : ∀ x y, B (θ x) (θ y) = B x y) (hB : B.Nondegenerate) (f : L →ₗ[K] L →ₗ[K] W)
    (b : Basis ι K L) :
    let z := (θ.twistedForm B).dualBasis (nondegenerate_twistedForm_iff.2 hB) b
    2 • ∑ i, f (b i) (z i) =
      2 • ∑ i, f (b i) (B.dualBasis hB b i) + ∑ i, f (b i + θ (b i)) (z i + θ (z i)) := by
  intro z
  have hQ := nondegenerate_twistedForm_iff (θ := θ).2 hB
  have hdual (i : ι) : (θ.twistedForm B).dualBasis hQ (b.map θ.toLinearEquiv) i =
      θ (z i) := by
    refine congrFun ((LinearMap.BilinForm.dualBasis_eq_iff hQ (b.map θ.toLinearEquiv)
      fun i ↦ θ (z i)).2 fun i j ↦ ?_) i
    rw [Basis.map_apply, LieEquiv.coe_toLinearEquiv, twistedForm_map_map hBθ,
      LinearMap.BilinForm.apply_dualBasis_left]
  have h₁ := f.sum_apply_dualBasis_eq hQ b (b.map θ.toLinearEquiv)
  have h₂ := (f.compl₂ (θ : L →ₗ[K] L)).sum_apply_dualBasis_eq hQ b (b.map θ.toLinearEquiv)
  simp only [hdual, Basis.map_apply, LinearMap.compl₂_apply] at h₁ h₂
  simp only [dualBasis_eq_neg_apply_dualBasis_twistedForm hθ hBθ hB, map_add, map_neg,
    LinearMap.add_apply, sum_add_distrib, sum_neg_distrib, two_smul]
  simp only [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv, hθ _] at h₁ h₂
  rw [← h₁, ← h₂]
  abel

end LieEquiv
