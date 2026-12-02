/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.RepresentationTheory.Continuous.GraphSpace

/-!
# The functional calculus of an equivariant self-adjoint operator

Let a monoid `G` act on a complex Hilbert space `H` by a continuous representation `π`, and let
`A` be an unbounded operator on `H` commuting with `π` (`LinearPMap.IsEquivariant`): every `π g`
preserves the domain of `A` and `A (π g x) = π g (A x)` there. This file shows that every operator
built from `A` by its functional calculus commutes with `π` as well.

* **Resolvents.** At a resolvent point `z`, the resolvent `(z - A)⁻¹` commutes with every `π g`,
  and conversely (`LinearPMap.isEquivariant_iff_forall_commute_resolvent`, in
  `TauCeti.RepresentationTheory.Continuous.GraphSpace`).
* **Spectral projections.** For self-adjoint `A`, the operator `A` is equivariant exactly when every
  spectral projection of `A` commutes with every `π g`
  (`LinearPMap.isEquivariant_iff_forall_commute_spectralPVM_proj`). Then so does every bounded
  Borel function of `A` (`LinearPMap.IsEquivariant.commute_spectralPVM_integral`), and the
  spectral subspaces of `A` are invariant under `π`
  (`LinearPMap.IsEquivariant.apply_mem_range_spectralPVM_proj`), as are its eigenspaces
  (`LinearPMap.IsEquivariant.map_apply_of_apply_eq_smul`).
* **Powers.** For self-adjoint `A` with compact resolvent and trivial kernel, the negative powers
  `A^{-s}` (`LinearPMap.negPow`) commute with every `π g`
  (`LinearPMap.IsEquivariant.commute_negPow`), and if `A` is moreover nonnegative, the positive
  powers `A^s` (`LinearPMap.posPow`) are equivariant: `π g` preserves the domain of `A^s` and
  commutes with `A^s` there (`LinearPMap.IsEquivariant.posPow`).

For an invariant elliptic operator on a compact manifold, realized in `L²` with its Sobolev domain,
these are the statements that its spectral powers, used to change the order of an elliptic
operator, are again invariant.

## Main results

* `LinearPMap.isEquivariant_iff_forall_commute_spectralPVM_proj`: a self-adjoint operator is
  equivariant exactly when its spectral projections commute with the representation.
* `LinearPMap.IsEquivariant.commute_spectralPVM_integral`: bounded Borel functions of an
  equivariant self-adjoint operator commute with the representation.
* `LinearPMap.IsEquivariant.apply_mem_range_spectralPVM_proj`: spectral subspaces of an
  equivariant self-adjoint operator are invariant.
* `LinearPMap.IsEquivariant.commute_negPow`, `LinearPMap.IsEquivariant.posPow`: the spectral
  powers of an equivariant strictly positive operator with compact resolvent are equivariant.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Graduate Texts in
  Mathematics 265, Springer (2012), Proposition 5.15 (the bounded operators commuting with a
  self-adjoint operator are those commuting with its spectral measure).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

open TauCeti
open scoped NNReal InnerProductSpace

namespace LinearPMap

variable {G H : Type*} [Monoid G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {π : ContRepresentation ℂ G H}

/-! ### Spectral projections -/

section SpectralMeasure

variable (hA : IsSelfAdjoint A)
include hA

/-- **Equivariance through the spectral measure.** A self-adjoint operator `A` is equivariant for
`π` exactly when every spectral projection of `A` commutes with every `π g`. -/
theorem isEquivariant_iff_forall_commute_spectralPVM_proj :
    A.IsEquivariant π π ↔ ∀ g B hB, Commute ((A.spectralPVM hA).proj B hB) (π g) := by
  simp only [isEquivariant_iff_forall_intertwines,
    hA.intertwines_iff_forall_commute_spectralPVM_proj]

/-- The spectral projections of an equivariant self-adjoint operator commute with the
representation. -/
theorem IsEquivariant.commute_spectralPVM_proj (hπ : A.IsEquivariant π π) (B : Set ℝ)
    (hB : MeasurableSet B) (g : G) : Commute ((A.spectralPVM hA).proj B hB) (π g) :=
  (isEquivariant_iff_forall_commute_spectralPVM_proj hA).1 hπ g B hB

/-- **Bounded functions of an equivariant operator are equivariant.** Every bounded Borel function
`f(A)` of an equivariant self-adjoint operator `A`, the integral of `f` against the spectral
measure of `A`, commutes with the representation. -/
theorem IsEquivariant.commute_spectralPVM_integral (hπ : A.IsEquivariant π π)
    (f : BoundedBorelFunction ℝ) (g : G) : Commute ((A.spectralPVM hA).integral f) (π g) :=
  (((A.spectralPVM hA).forall_commute_integral_iff (π g)).2
    (fun B hB ↦ (hπ.commute_spectralPVM_proj hA B hB g).symm) f).symm

/-- **Spectral subspaces are invariant.** The range of every spectral projection of an equivariant
self-adjoint operator is invariant under the representation. -/
theorem IsEquivariant.apply_mem_range_spectralPVM_proj (hπ : A.IsEquivariant π π) {B : Set ℝ}
    (hB : MeasurableSet B) (g : G) {x : H} (hx : x ∈ ((A.spectralPVM hA).proj B hB).range) :
    π g x ∈ ((A.spectralPVM hA).proj B hB).range := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨π g y, ?_⟩
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe] using
    DFunLike.congr_fun (hπ.commute_spectralPVM_proj hA B hB g).eq y

end SpectralMeasure

/-! ### Spectral powers -/

section Power

variable {hA : IsSelfAdjoint A} {h : A.HasCompactResolvent}

/-- **The negative powers of an equivariant operator are equivariant.** For a self-adjoint
operator `A` with compact resolvent and trivial kernel which commutes with `π`, every negative
power `A^{-s}` commutes with every `π g`. -/
theorem IsEquivariant.commute_negPow (hπ : A.IsEquivariant π π) (hker : A.ker = ⊥) (s : ℝ≥0)
    (g : G) : Commute (A.negPow hA h s) (π g) :=
  A.commute_negPow (fun u hu ↦ hπ.apply_mem_domain g ⟨u, hu⟩) (fun u ↦ hπ.map_apply g u) hker s

/-- **The positive powers of an equivariant operator are equivariant.** For a nonnegative
self-adjoint operator `A` with compact resolvent and trivial kernel which commutes with `π`, every
`π g` preserves the domain of every positive power `A^s` and commutes with `A^s` there. -/
theorem IsEquivariant.posPow (hπ : A.IsEquivariant π π)
    (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) (hker : A.ker = ⊥) (s : ℝ≥0) :
    (A.posPow hA h s).IsEquivariant π π := by
  have key (g : G) := posPow_apply_of_commute (hA := hA) (h := h)
    (fun u hu ↦ hπ.apply_mem_domain g ⟨u, hu⟩) (fun u ↦ hπ.map_apply g u) hpos hker s
  exact .of_map_apply (fun g u ↦ (key g u).1) fun g u ↦ (key g u).2

end Power

end LinearPMap
