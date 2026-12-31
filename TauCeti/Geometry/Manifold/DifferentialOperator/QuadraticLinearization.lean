/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# The linearization of a quadratic equation on sections

Let `V` and `W` be smooth real vector bundles over a manifold `M`, let `L : Γ(V) → Γ(W)` be a linear
operator on smooth sections and let `Q : V × V → W` be a smooth fibrewise bilinear map. The
linearization at `u` of the equation `L u = Q (u, u) + f` is the operator

`v ↦ L v - Q (u, v) - Q (v, u)`

(`TauCeti.quadraticLinearization`). It differs from `L` by an operator of order zero. So if `L` is a
differential operator, the linearization has the order of `L`, and it is elliptic if `L` is elliptic
of positive order.

The extension of the linearization to Sobolev spaces is in
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Quadratic`.

## Main definitions

* `TauCeti.quadraticLinearization`: the operator `v ↦ L v - Q (u, v) - Q (v, u)`.

## Main results

* `TauCeti.quadraticLinearization_mem_differentialOperators`: the linearization has the order of
  `L`.
* `TauCeti.IsSectionElliptic.quadraticLinearization`: the linearizations are elliptic.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.3 (transversality for nonlinear elliptic equations).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

section Linearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

/-- **The linearization of a quadratic equation.** The operator `v ↦ L v - Q (u, v) - Q (v, u)` on
smooth sections, the derivative at `u` of `u ↦ L u - Q (u, u)`. -/
def quadraticLinearization (L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (Q : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯) (u : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯ :=
  L - ((Q.clmApply u).clmApplyLinearMap + (Q.flip.clmApply u).clmApplyLinearMap).restrictScalars ℝ

variable {L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯}
  {Q : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯}

/-- The linearization on sections. -/
theorem quadraticLinearization_apply (u v : Cₛ^∞⟮I; F, V⟯) :
    quadraticLinearization L Q u v =
      L v - ((Q.clmApply u).clmApply v + (Q.clmApply v).clmApply u) := by
  ext x
  simp [quadraticLinearization]

/-- The value of the linearization at a point. -/
@[simp]
theorem quadraticLinearization_apply_apply (u v : Cₛ^∞⟮I; F, V⟯) (x : M) :
    quadraticLinearization L Q u v x = L v x - (Q x (u x) (v x) + Q x (v x) (u x)) := by
  simp [quadraticLinearization_apply]

/-- The linearization of a quadratic equation has the order of its linear part `L`. -/
theorem quadraticLinearization_mem_differentialOperators
    (Q : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯) (u : Cₛ^∞⟮I; F, V⟯)
    {m : ℕ} (hL : L ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m) :
    quadraticLinearization L Q u ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m := by
  rw [quadraticLinearization]
  exact sub_mem hL (differentialOperators_mono (Nat.zero_le m)
    (LinearMap.restrictScalars_mem_differentialOperators_zero _))

end Linearization

section Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

/-- **The linearizations are elliptic**: the operator `v ↦ L v - Q (u, v) - Q (v, u)` differs from
the elliptic operator `L` of positive order by an operator of order zero. -/
theorem IsSectionElliptic.quadraticLinearization
    {L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {m : ℕ}
    {hL : L ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ (m + 1)}
    (Q : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯)
    (u : Cₛ^∞⟮I; F, V⟯) (hLe : IsSectionElliptic ⟨L, hL⟩) :
    IsSectionElliptic ⟨TauCeti.quadraticLinearization L Q u,
      quadraticLinearization_mem_differentialOperators Q u hL⟩ := by
  have h₀ := neg_mem (LinearMap.restrictScalars_mem_differentialOperators_zero (R := ℝ)
    ((Q.clmApply u).clmApplyLinearMap + (Q.flip.clmApply u).clmApplyLinearMap))
  convert hLe.add (Q := ⟨_, differentialOperators_mono (Nat.zero_le _) h₀⟩)
    (differentialOperators_mono (Nat.zero_le m) h₀) using 1
  rw [Subtype.ext_iff, Submodule.coe_add]
  simp only [TauCeti.quadraticLinearization]
  exact sub_eq_add_neg _ _

end Elliptic

end TauCeti
