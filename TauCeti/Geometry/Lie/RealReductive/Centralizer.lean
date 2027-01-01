/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Centralizer
public import TauCeti.Geometry.Lie.RealReductive.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.LieMap
import TauCeti.Geometry.Lie.RealReductive.Polar

/-!
# The centralizer of a subset of `𝔭` in a real reductive group

Let `θ` be a Cartan involution of a real Lie group `G`, with fixed subgroup `K`, and let `𝔭` be the
`-1`-eigenspace of `dθ` in the Lie algebra. For a subset `S` of `𝔭`, the centralizer
`Z_G(S) = {g ∈ G | Ad_g Y = Y for all Y ∈ S}` is stable under `θ`, and the global Cartan
decomposition of `G` restricts to it: for `k ∈ K` and `X ∈ 𝔭`, the element `k * exp X` centralizes
`S` exactly when `k` centralizes `S` and `X` commutes with `S`.

## Main results

* `TauCeti.Lie.CartanInvolution.θ_mem_adjointCentralizer_iff`: `Z_G(S)` is stable under `θ`.
* `TauCeti.Lie.CartanInvolution.mul_lieExp_mem_adjointCentralizer_iff`: the Cartan decomposition of
  `Z_G(S)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §2.
-/

public section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie.CartanInvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (D : CartanInvolution I G) {S : Set (LeftInvariantDerivation I G)}

/-- **The centralizer of a subset of `𝔭` is stable under the Cartan involution.** -/
theorem θ_mem_adjointCentralizer_iff (hS : ∀ Y ∈ S, Y ∈ D.differential.cartanP) {g : G} :
    D.θ g ∈ adjointCentralizer S ↔ g ∈ adjointCentralizer S := by
  simp only [mem_adjointCentralizer]
  refine forall₂_congr fun Y hY ↦ ?_
  have h := D.θ.lieEquiv_Ad (I := I) (I' := I) g Y
  rw [LieEquiv.mem_cartanP.1 (hS Y hY), map_neg] at h
  rw [← neg_inj, ← h, ← LieEquiv.mem_cartanP.1 (hS Y hY), EmbeddingLike.apply_eq_iff_eq]

variable [T2Space G]

/-- **The Cartan decomposition of the centralizer of a subset `S` of `𝔭`**: for `k ∈ K` and
`X ∈ 𝔭`, the element `k * exp X` centralizes `S` if and only if `k` centralizes `S` and `X` commutes
with every element of `S`. -/
theorem mul_lieExp_mem_adjointCentralizer_iff (hS : ∀ Y ∈ S, Y ∈ D.differential.cartanP) {k : G}
    (hk : k ∈ D.fixedSubgroup) {X : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.cartanP) :
    k * lieExp X ∈ adjointCentralizer S ↔ k ∈ adjointCentralizer S ∧ ∀ Y ∈ S, ⁅X, Y⁆ = 0 := by
  have hexp (h : ∀ Y ∈ S, ⁅X, Y⁆ = 0) : lieExp X ∈ adjointCentralizer S :=
    mem_adjointCentralizer.2 fun Y hY ↦ Ad_lieExp_apply_eq_self_of_lie_eq_zero (h Y hY)
  refine ⟨fun hg ↦ ?_, fun h ↦ mul_mem h.1 (hexp h.2)⟩
  -- `(θ g)⁻¹ g = exp (2 X)` centralizes `S`, for `g = k * exp X`.
  have h2 := mul_mem (inv_mem ((D.θ_mem_adjointCentralizer_iff hS).2 hg)) hg
  rw [map_mul, D.mem_fixedSubgroup.1 hk, D.θ_lieExp_of_mem_cartanP hX,
    show (k * (lieExp X)⁻¹)⁻¹ * (k * lieExp X) = lieExp X * lieExp X by group,
    ← lieExp_add_of_lie_eq_zero (lie_self _)] at h2
  have hc (Y) (hY : Y ∈ S) : ⁅X, Y⁆ = 0 := by
    have h := D.lie_eq_zero_of_commute_lieExp (add_mem hX hX) (hS Y hY)
      (commute_lieExp_of_Ad_apply_eq_self (mem_adjointCentralizer.1 h2 Y hY))
    rwa [add_lie, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h
  exact ⟨(Subgroup.mul_mem_cancel_right _ (hexp hc)).1 hg, hc⟩

end TauCeti.Lie.CartanInvolution
