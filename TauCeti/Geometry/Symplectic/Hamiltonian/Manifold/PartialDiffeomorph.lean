/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.TwoForm.Pullback
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# Poisson brackets along a symplectic partial diffeomorphism

Let `Φ` be a partial diffeomorphism from `M` to `M₂` whose differential at a point `x` of its source
pulls a two-form `σ₂` back to `σ`. Then `Φ` carries Poisson brackets at `x` to Poisson brackets at
`Φ x`: the bracket of `f₁` and `f₂` for `σ` at `x` is the bracket of their coordinate expressions
`f₁ ∘ Φ⁻¹` and `f₂ ∘ Φ⁻¹` for `σ₂` at `Φ x`
(`TauCeti.SmoothTwoForm.poissonBracket_eq_poissonBracket_comp_symm`). Since the differential of `Φ`
at `x` is bijective, `σ` is nondegenerate at `x` exactly when `σ₂` is nondegenerate at `Φ x`
(`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq`); otherwise both brackets
vanish, as they also do when one of the functions is not differentiable at the point.

This is the pointwise form, along a partial diffeomorphism, of the naturality statements in
`TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality`; neither form needs to be
nondegenerate away from the point considered, and `Φ` need only preserve the forms at `x`.

## Main declarations

* `TauCeti.SmoothTwoForm.poissonBracket_eq_poissonBracket_comp_symm`: pointwise naturality of the
  Poisson bracket along a partial diffeomorphism pulling one two-form back to another.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂]
  {σ : SmoothTwoForm I M} {σ₂ : SmoothTwoForm I₂ M₂} {n : WithTop ℕ∞}
  {Φ : PartialDiffeomorph I I₂ M M₂ n} {x : M}

/-- **Poisson brackets along a symplectic partial diffeomorphism.** Let `Φ` be a partial
diffeomorphism, of nonzero regularity, whose differential at a point `x` of its source pulls `σ₂`
at `Φ x` back to `σ` at `x`. Then the Poisson bracket of `f₁` and `f₂` for `σ` at `x` is the
Poisson bracket for `σ₂` at `Φ x` of `f₁ ∘ Φ⁻¹` and `f₂ ∘ Φ⁻¹`. -/
theorem poissonBracket_eq_poissonBracket_comp_symm (hn : n ≠ 0) (hx : x ∈ Φ.source)
    (hΦσ : ∀ a b : TangentSpace I x,
      σ₂.eval₂ (Φ x) (mfderiv I I₂ Φ x a) (mfderiv I I₂ Φ x b) = σ.eval₂ x a b)
    (f₁ f₂ : M → ℝ) :
    σ.poissonBracket f₁ f₂ x = σ₂.poissonBracket (f₁ ∘ Φ.symm) (f₂ ∘ Φ.symm) (Φ x) := by
  have hΦ := Φ.isInvertible_mfderiv hn hx
  have hnd := nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq ⟨hΦ.injective, hΦ.surjective⟩ hΦσ
  by_cases hσ : (σ.bilinFormAt x).Nondegenerate
  swap
  · -- Both forms are degenerate, so both brackets vanish.
    rw [poissonBracket_eq_zero_of_not_isInvertible_flat (mt isInvertible_flat_iff.1 hσ),
      poissonBracket_eq_zero_of_not_isInvertible_flat (mt isInvertible_flat_iff.1 (mt hnd.2 hσ))]
  -- `f ∘ Φ⁻¹` pulls back to `f` near `x`, so `d(f ∘ Φ⁻¹)_{Φ x} ∘ dΦ_x = df_x`; both sides vanish
  -- when `f` is not differentiable at `x`.
  have hfg (f : M → ℝ) (u : TangentSpace I x) :
      mvfderiv I₂ (f ∘ Φ.symm) (Φ x) (mfderiv I I₂ Φ x u) = mvfderiv I f x u := by
    by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x
    · have hev : f =ᶠ[𝓝 x] (f ∘ Φ.symm) ∘ Φ :=
        Φ.toOpenPartialHomeomorph.eventuallyEq_comp_symm_comp hx
      rw [← mvfderiv_comp_apply x (Φ.mdifferentiableAt_comp_symm hn hx hf)
        (Φ.mdifferentiableAt hn hx), hev.mvfderiv_eq]
    · rw [mvfderiv_zero_of_not_mdifferentiableAt hf, mvfderiv_zero_of_not_mdifferentiableAt
        (mt (Φ.mdifferentiableAt_comp_symm_iff hn hx).1 hf)]
      rfl
  rw [poissonBracket_eq_mvfderiv, poissonBracket_eq_mvfderiv,
    ← map_hamiltonianVectorField_of_eval₂_of_isInvertible (isInvertible_flat_iff.2 hσ)
      (isInvertible_flat_iff.2 (hnd.1 hσ)) (LinearMap.mem_range.2 (hΦ.surjective _)) hΦσ
      (hfg f₂), hfg f₁]

end SmoothTwoForm

end TauCeti
