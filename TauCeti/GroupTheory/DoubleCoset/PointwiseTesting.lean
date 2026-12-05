/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Testing class-sum pairings with delta forms

Pointwise information about a level form can be read from its weighted class-sum pairings.
Vectors representing the coordinate functionals give delta tests that recover the coefficients
in any chosen basis, even at a nonfree level. An orthonormal basis gives a Parseval formula
for the squared norm of the value using just the finitely many basis-vector tests.

The point tests are the delta-form step in `New.Data.exists_span_short_lifts_eq_top` in
[`New/Determinant/AuxiliaryForms/SpanningForms.lean`][short-proof] of lsernau/grh-lean.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean
-/

public section

open ComplexConjugate Module
open scoped InnerProductSpace

namespace TauCeti

variable {G 𝕜 V : Type*} [Group G] [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {Γ K : Subgroup G} [SMul Γ V] {χ : K →* 𝕜} {x : G} {f : G → V}

/-- Recover a coordinate of the value at `x` by testing against the delta form of the vector
representing that coordinate functional. The basis need not be orthonormal. This equality
allows a local bound on the pairing (possibly after clearing a denominator) to be read as
a bound on the coordinate, also after applying a field embedding. -/
theorem doubleCosetClassSum_inner_deltaForm_eq_repr [Finite (mackeySubgroup x K Γ)]
    [FiniteDimensional 𝕜 V]
    (hΓ : ∀ (γ : Γ) (v w : V), ⟪γ • v, γ • w⟫_𝕜 = ⟪v, w⟫_𝕜)
    (hχ : ∀ k, ‖χ k‖ = 1)
    (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x)
    {ι : Type*} (b : Basis ι 𝕜 V) (i : ι) :
    letI := FiniteDimensional.completeSpace 𝕜 V
    doubleCosetClassSum Γ K (fun g ↦
      ⟪deltaForm Γ χ x ((InnerProductSpace.toDual 𝕜 V).symm
        (b.coord i).toContinuousLinearMap) g, f g⟫_𝕜) = b.repr (f x) i := by
  let := FiniteDimensional.completeSpace 𝕜 V
  let v := (InnerProductSpace.toDual 𝕜 V).symm (b.coord i).toContinuousLinearMap
  let L (g : G) : V →+ 𝕜 := ((innerₛₗ 𝕜).flip (f g)).toAddMonoidHom
  have hL (g : G) (w : V) : L g w = ⟪w, f g⟫_𝕜 := by simp [L]
  have hcoord : L x v = b.repr (f x) i := by
    simp only [hL, v, InnerProductSpace.toDual_symm_apply,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
  rw [← hcoord]
  simp only [← hL]
  refine doubleCosetClassSum_deltaForm x v L fun γ k ↦ ?_
  have hunit : χ k * conj (χ k) = 1 := by simp [RCLike.mul_conj, hχ k]
  simp only [hL, hf, inner_smul_left, inner_smul_right, ← mul_assoc, hunit, one_mul, hΓ]

/-- Parseval for the weighted class-sum tests at `x`: the squared norm of the value is the sum
of squared norms of the pairings against delta forms of an orthonormal basis. -/
theorem sum_norm_sq_doubleCosetClassSum_inner_deltaForm [Finite (mackeySubgroup x K Γ)]
    (hΓ : ∀ (γ : Γ) (v w : V), ⟪γ • v, γ • w⟫_𝕜 = ⟪v, w⟫_𝕜)
    (hχ : ∀ k, ‖χ k‖ = 1)
    (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 V) :
    ∑ i, ‖doubleCosetClassSum Γ K (fun g ↦ ⟪deltaForm Γ χ x (b i) g, f g⟫_𝕜)‖ ^ 2 =
      ‖f x‖ ^ 2 := by
  let := Module.Finite.of_basis b.toBasis
  let := FiniteDimensional.completeSpace 𝕜 V
  rw [← b.sum_sq_norm_inner_right (f x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprobe : (InnerProductSpace.toDual 𝕜 V).symm (b.toBasis.coord i).toContinuousLinearMap =
      b i := by
    apply (InnerProductSpace.toDual 𝕜 V).injective
    ext w
    simp only [LinearIsometryEquiv.apply_symm_apply, LinearMap.coe_toContinuousLinearMap',
      Basis.coord_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
      InnerProductSpace.toDual_apply_apply]
  simpa only [hprobe, b.coe_toBasis_repr_apply, b.repr_apply_apply] using
    congrArg (fun z : 𝕜 ↦ ‖z‖ ^ 2)
      (doubleCosetClassSum_inner_deltaForm_eq_repr hΓ hχ hf b.toBasis i)

end TauCeti
