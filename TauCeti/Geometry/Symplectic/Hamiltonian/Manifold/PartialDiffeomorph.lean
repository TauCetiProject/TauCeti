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

/-!
# Poisson brackets along a symplectic partial diffeomorphism

Let `Φ` be a partial diffeomorphism from `M` to `M₂` whose differential at a point `x` of its source
pulls a two-form `σ₂` back to `σ`, and let `σ` be nondegenerate at `x`. Then `Φ` carries Poisson
brackets at `x` to Poisson brackets at `Φ x`: the bracket of `f₁` and `f₂` for `σ` at `x` is the
bracket of their coordinate expressions `f₁ ∘ Φ⁻¹` and `f₂ ∘ Φ⁻¹` for `σ₂` at `Φ x`
(`TauCeti.SmoothTwoForm.poissonBracket_eq_poissonBracket_comp_symm`). The form `σ₂` is then
nondegenerate at `Φ x` by `TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq`,
since the differential of `Φ` at `x` is bijective.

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
at `Φ x` back to `σ` at `x`, where `σ` is nondegenerate. If `f₁` and `f₂` are differentiable at `x`,
then the Poisson bracket of `f₁` and `f₂` for `σ` at `x` is the Poisson bracket for `σ₂` at `Φ x`
of `f₁ ∘ Φ⁻¹` and `f₂ ∘ Φ⁻¹`. -/
theorem poissonBracket_eq_poissonBracket_comp_symm (hn : n ≠ 0) (hx : x ∈ Φ.source)
    (hΦσ : ∀ a b : TangentSpace I x,
      σ₂.eval₂ (Φ x) (mfderiv I I₂ Φ x a) (mfderiv I I₂ Φ x b) = σ.eval₂ x a b)
    (hnd : (σ.bilinFormAt x).Nondegenerate) {f₁ f₂ : M → ℝ}
    (hf₁ : MDifferentiableAt I 𝓘(ℝ) f₁ x) (hf₂ : MDifferentiableAt I 𝓘(ℝ) f₂ x) :
    σ.poissonBracket f₁ f₂ x = σ₂.poissonBracket (f₁ ∘ Φ.symm) (f₂ ∘ Φ.symm) (Φ x) := by
  have hΦ := Φ.isInvertible_mfderiv hn hx
  have hnd₂ : (σ₂.bilinFormAt (Φ x)).Nondegenerate :=
    (nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq ⟨hΦ.injective, hΦ.surjective⟩ hΦσ).1 hnd
  obtain ⟨e, he⟩ := hΦ
  -- `f ∘ Φ⁻¹` pulls back to `f` near `x`, so `d(f ∘ Φ⁻¹)_{Φ x} ∘ dΦ_x = df_x`.
  have hfg {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x) (u : TangentSpace I x) :
      mvfderiv I₂ (f ∘ Φ.symm) (Φ x) (mfderiv I I₂ Φ x u) = mvfderiv I f x u := by
    have hd : MDifferentiableAt I₂ 𝓘(ℝ) (f ∘ Φ.symm) (Φ x) :=
      ((Φ.left_inv hx).symm ▸ hf : MDifferentiableAt I 𝓘(ℝ) f (Φ.symm (Φ x))).comp _
        (Φ.symm.mdifferentiableAt hn (Φ.map_source hx))
    have hΦf : (f ∘ Φ.symm) ∘ Φ =ᶠ[𝓝 x] f :=
      eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) fun x' hx' ↦ by
        simp [Φ.left_inv hx']
    rw [← mvfderiv_comp_apply x hd (Φ.mdifferentiableAt hn hx), hΦf.mvfderiv_eq]
  rw [poissonBracket_eq_mvfderiv, poissonBracket_eq_mvfderiv,
    ← map_hamiltonianVectorField_of_eval₂_of_isInvertible (isInvertible_flat_iff.2 hnd)
      (isInvertible_flat_iff.2 hnd₂)
      (by rw [← he]; exact ⟨e.symm _, e.apply_symm_apply _⟩) hΦσ (hfg hf₂), hfg hf₁]

end SmoothTwoForm

end TauCeti
