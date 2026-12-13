/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# Changing the connection in the minimal coupling form of a vector bundle

Let `V → M` be a smooth real vector bundle of finite rank over a finite-dimensional manifold, let
`Ω` be a smooth field of skew-symmetric nondegenerate bilinear forms on its fibres, and let `σ` be
a closed nondegenerate two-form on `M`. Every smooth connection `∇` on `V` gives a minimal coupling
form `ω_∇ = π^* σ + dλ_∇` on the total space (`CovariantDerivative.minimalCouplingForm`), closed and
nondegenerate near the zero section. This file shows that, up to a diffeomorphism fixing the zero
section to first order, its germ along the zero section does not depend on the connection when `M`
is compact.

At the zero vector over `x`, the connector of every connection is the vertical projection of the
canonical splitting `T_(0_x) V ≅ T_x M × V_x` (`IsCovariantDerivativeOn.connector_zeroSection`), so
the value of `ω_∇` there is `σ` on the base components plus `Ω` on the fibre components, whatever
`∇` is. Hence the minimal coupling forms of two connections agree, as bilinear forms on the whole
tangent space of the total space, at every point of the zero section
(`CovariantDerivative.minimalCouplingForm_zeroSection_eq`). Both are closed, and nondegenerate
along the zero section, which is a compact embedded submanifold when `M` is compact. The relative
Moser theorem (`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq`)
then gives a compactly supported diffeomorphism `Φ` of the total space which fixes the zero section
pointwise, has the identity as differential there, and pulls `ω_∇₁` back to `ω_∇₀` on a
neighbourhood of the zero section
(`CovariantDerivative.exists_diffeomorph_fix_eventually_minimalCouplingForm_eq`). Neither
connection needs to preserve `Ω`.

This is the statement that the model of a symplectic manifold near a compact symplectic
submanifold with symplectic normal bundle `(V, Ω)` is well defined up to such a diffeomorphism.
For the trivial bundle `E × V` and connection forms, over a compact subset of the base, the same
statement is `TauCeti.exists_diffeomorph_fix_eventually_minimalCouplingForm_eq`.

## Main results

* `CovariantDerivative.minimalCouplingForm_zeroSection_eq`: along the zero section the minimal
  coupling form does not depend on the connection.
* `CovariantDerivative.exists_diffeomorph_fix_eventually_minimalCouplingForm_eq`: over a compact
  base, the minimal coupling forms of two connections are related near the zero section by a
  diffeomorphism fixing it to first order.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (the symplectic neighbourhood theorem and the minimal
  coupling form).
* V. Guillemin, E. Lerman and S. Sternberg, *Symplectic fibrations and multiplicity diagrams*,
  Cambridge University Press, 1996, Section 1.4 (minimal coupling).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace CovariantDerivative

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov₀ cov₁ : CovariantDerivative I F V)

variable [FiniteDimensional ℝ E] [T2Space M]
  [ContMDiffCovariantDerivative cov₀ ∞] [ContMDiffCovariantDerivative cov₁ ∞]
  {Ω : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ}
  (hΩ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x)))

/-- **Along the zero section the minimal coupling form does not depend on the connection.** At the
zero vector over `x`, the minimal coupling forms of two connections agree on the whole tangent
space of the total space: both are `σ` on the base components plus the skew part of `Ω` on the
fibre components, since the connector of every connection is the canonical vertical projection
there (`IsCovariantDerivativeOn.connector_zeroSection`). -/
theorem minimalCouplingForm_zeroSection_eq (σ : SmoothTwoForm I M) (x : M) :
    (cov₁.minimalCouplingForm Ω hΩ σ).val (zeroSection F V x) =
      (cov₀.minimalCouplingForm Ω hΩ σ).val (zeroSection F V x) := by
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, minimalCouplingForm_zeroSection_apply, minimalCouplingForm_zeroSection_apply]
  simp only [IsCovariantDerivativeOn.connector_zeroSection]

/-- **The minimal coupling form does not depend on the connection near the zero section.** Let `M`
be a compact boundaryless manifold with a closed nondegenerate two-form `σ`, and let `Ω` be a
smooth field of skew-symmetric nondegenerate bilinear forms on the fibres of `V`. For two smooth
connections `∇₀` and `∇₁` on `V`, some diffeomorphism `Φ` of the total space fixes every point of
the zero section, moves only the points of a compact set, pulls `ω_∇₁` back to `ω_∇₀` on a
neighbourhood of the zero section, and has the identity as differential at every point of the zero
section. Neither connection needs to preserve `Ω`. -/
theorem exists_diffeomorph_fix_eventually_minimalCouplingForm_eq [CompactSpace M] [I.Boundaryless]
    {σ : SmoothTwoForm I M} (hσc : SmoothForm.IsClosed σ) (hσ : σ.IsNondegenerate)
    (hskew : ∀ x a b, Ω x a b = -Ω x b a) (hsep : ∀ x a, (∀ b, Ω x a b = 0) → a = 0) :
    ∃ Φ : TotalSpace F V ≃ₘ⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F V,
      (∀ x, Φ (zeroSection F V x) = zeroSection F V x) ∧
      (∃ C, IsCompact C ∧ ∀ w ∉ C, Φ w = w) ∧
      (∀ᶠ w in 𝓝ˢ (range (zeroSection F V)),
        (SmoothForm.mpullback Φ Φ.contMDiff (cov₁.minimalCouplingForm Ω hΩ σ)).val w =
          (cov₀.minimalCouplingForm Ω hΩ σ).val w) ∧
      ∀ x, mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) Φ (zeroSection F V x) =
        ContinuousLinearMap.id ℝ (TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F V x)) := by
  -- A compact manifold modelled on a finite-dimensional space is second countable, and so is the
  -- total space of a vector bundle over it.
  have : SecondCountableTopology H := I.isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  -- Both forms are closed, nondegenerate along the zero section and agree there, so the relative
  -- Moser theorem applies to the zero section, a compact embedded submanifold.
  set f := Bundle.zeroSectionSmoothEmbedding (I := I) (F := F) V (n := ∞) (by simp)
  have hf (x : M) : f x = zeroSection F V x := by simp [f]
  obtain ⟨Φ, hΦf, hΦC, hΦ, hΦ1⟩ :=
    SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq f
    (cov₀.isClosed_minimalCouplingForm hΩ hσc) (cov₁.isClosed_minimalCouplingForm hΩ hσc)
    (fun x ↦ hf x ▸ cov₀.nondegenerate_bilinFormAt_minimalCouplingForm_zeroSection hΩ
      (hσ.nondegenerate_bilinFormAt x) (hskew x) (hsep x))
    (fun x ↦ hf x ▸ minimalCouplingForm_zeroSection_eq cov₀ cov₁ hΩ σ x)
  have hrange : range f = range (zeroSection F V) := congrArg range (funext hf)
  refine ⟨Φ, fun x ↦ hf x ▸ hΦf x, hΦC, hrange ▸ hΦ, fun x ↦ ?_⟩
  rw [← hf x]
  exact hΦ1 x

end CovariantDerivative
