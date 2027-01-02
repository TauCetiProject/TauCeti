/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.WeylGroup
import TauCeti.Algebra.Lie.CartanInvolution.Hyperbolic
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Conjugacy
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Normalizer

/-!
# Hyperbolic elements and the closed chamber

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, let `𝔞` be a maximal abelian subspace of
its `-1`-eigenspace `𝔭`, let `Σ` be the set of the restricted roots of `𝔞`, and let `Int(𝔤₀)` be the
adjoint group. An element `X` of `𝔤₀` is *hyperbolic* if `ad X` is diagonalizable over `ℝ`, written
`⨆ c : ℝ, (ad ℝ L X).eigenspace c = ⊤`. A point `H₀ ∈ 𝔞` on which no restricted root vanishes
determines a closed chamber of `𝔞`: the points on which every restricted root positive at `H₀` is
nonnegative.

This file proves that every hyperbolic element is conjugate under `Int(𝔤₀)` to exactly one element
of the closed chamber, so the closed chamber parametrizes the conjugacy classes of hyperbolic
elements.

## Main results

* `LieEquiv.IsCartanInvolution.existsUnique_nonneg_exists_mem_adjointGroup_apply_eq`: a hyperbolic
  element is conjugate to exactly one element of the closed chamber of `H₀`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_apply_eq_iff_exists_mem_closure`: two
  elements of `𝔞` are conjugate under `Int(𝔤₀)` exactly when they are conjugate under `W(Σ)`.

## Proof outline

Conjugacy into `𝔭` (`LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_apply_mem_cartanP`)
followed by conjugacy into `𝔞` gives a conjugate of a hyperbolic element in `𝔞`. If `H, H' ∈ 𝔞` are
conjugate under `Int(𝔤₀)`, they are conjugate by some `k ∈ K_θ`, the group of the elements of
`Int(𝔤₀)` commuting with `θ`. Then `𝔞` and `k 𝔞` both commute with `H'`, and some `c ∈ K_θ` fixing
`H'` carries `k 𝔞` onto `𝔞`. So `c k` preserves `𝔞` and carries `H` to `H'`, and it acts on `𝔞` by
an element of `W(Σ)`. The version of this step for a reductive Lie group is
`TauCeti.Lie.CartanInvolution.exists_mem_normalizerK_Ad_eq`. Every `W(Σ)`-orbit in `𝔞` meets the
closed chamber exactly once
(`LieEquiv.IsCartanInvolution.existsUnique_nonneg_exists_mem_closure_apply_eq`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §5, and Chapter VII, §2.
* B. Kostant, *On convexity, the Weyl group and the Iwasawa decomposition*, Ann. Sci. École Norm.
  Sup. 6 (1973), §2, for hyperbolic elements.
-/

public section

open LieAlgebra Module

namespace LieEquiv.IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}
  [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞)

/-- **Conjugate elements of `𝔞` are conjugate under the Weyl group.** Two elements of `𝔞` are
conjugate under the adjoint group exactly when they are conjugate under the group `W(Σ)` generated
by the coreflections of the restricted roots. -/
theorem exists_mem_adjointGroup_apply_eq_iff_exists_mem_closure {H H' : 𝔞} :
    (∃ φ ∈ adjointGroup ℝ L, φ H = H') ↔
      ∃ w ∈ Subgroup.closure (Set.range (hθ.restrictedRootPairing h𝔞).coreflection), w H = H' := by
  refine ⟨fun ⟨φ, hφ, h⟩ ↦ ?_, fun ⟨w, hw, h⟩ ↦ ?_⟩
  · obtain ⟨k, hk, hkφ⟩ := hθ.exists_mem_adjointFixedSubgroup_forall_apply_eq hφ
    have hkH : k H = H' :=
      (hkφ H (h𝔞.le_cartanP H.property) (h ▸ h𝔞.le_cartanP H'.property)).trans h
    -- Correct `k` by some `c ∈ K_θ` fixing `H'` so that it preserves `𝔞`.
    obtain ⟨H₀, hH₀, hreg⟩ := hθ.isReductiveCartanInvolution.exists_ker_ad_inf_cartanP_eq h𝔞
    have hkH₀ := apply_mem_cartanP_of_mem_centralizer (adjointFixedSubgroup_le_centralizer hk)
      (h𝔞.le_cartanP hH₀)
    obtain ⟨c, hc, hcH', hcomm⟩ :=
      hθ.exists_mem_adjointFixedSubgroup_apply_eq_self_and_lie_eq_zero hkH₀
        (h𝔞.le_cartanP hH₀) (Z := H')
        (by rw [← hkH, ← map_lie, h𝔞.lie_eq_zero hH₀ H.property, map_zero])
        (h𝔞.lie_eq_zero hH₀ H'.property)
    have hck := mul_mem hc hk
    have hmem : (c * k) H₀ ∈ 𝔞 := by
      refine hreg.le <| Submodule.mem_inf.mpr ⟨?_, apply_mem_cartanP_of_mem_centralizer
        (adjointFixedSubgroup_le_centralizer hck) (h𝔞.le_cartanP hH₀)⟩
      rw [LinearMap.mem_ker, ad_apply, ← lie_skew, neg_eq_zero]
      rwa [mul_apply_eq_comp]
    have hmap := h𝔞.map_eq_of_apply_mem hreg.le (c * k)
      (by rwa [conj_eq_of_mem_centralizer (adjointFixedSubgroup_le_centralizer hck)]) hmem
    refine ⟨(c * k).toLinearEquiv.ofSubmodules 𝔞 𝔞 hmap,
      hθ.mem_closure_of_mem_adjointFixedSubgroup h𝔞 hck fun _ ↦ by simp, Subtype.ext ?_⟩
    simp [hkH, hcH']
  · obtain ⟨k, hk, hkw⟩ := hθ.exists_mem_adjointFixedSubgroup_apply_eq_of_mem_closure h𝔞 hw
    exact ⟨k, adjointFixedSubgroup_le hk, by rw [hkw, h]⟩

/-- **A hyperbolic element is conjugate to exactly one element of the closed chamber.** Let `θ` be a
Cartan involution, `𝔞` a maximal abelian subspace of its `-1`-eigenspace, and `H₀ ∈ 𝔞` a point on
which no restricted root vanishes. If `ad X` is diagonalizable over `ℝ`, then `X` is conjugate under
the adjoint group to exactly one `Y ∈ 𝔞` on which every restricted root positive at `H₀` is
nonnegative. -/
theorem existsUnique_nonneg_exists_mem_adjointGroup_apply_eq
    (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) {H₀ : 𝔞}
    (hH₀ : ∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) {X : L}
    (hX : ⨆ c : ℝ, (ad ℝ L X).eigenspace c = ⊤) :
    ∃! Y : 𝔞, (∀ μ ∈ 𝔞.restrictedRoots, 0 < μ H₀ → 0 ≤ μ Y) ∧
      ∃ φ ∈ adjointGroup ℝ L, φ X = Y := by
  obtain ⟨φ, hφ, hφX⟩ := hθ.exists_mem_adjointGroup_apply_mem_cartanP hX
  obtain ⟨k, hk, hkX⟩ := h𝔞.exists_mem_adjointFixedSubgroup_apply_mem hθ hφX
  have hψ := mul_mem (adjointFixedSubgroup_le hk) hφ
  refine (existsUnique_congr fun Y ↦ and_congr_right fun _ ↦ ?_).mp
    (hθ.existsUnique_nonneg_exists_mem_closure_apply_eq h𝔞 hH₀ ⟨k (φ X), hkX⟩)
  rw [← hθ.exists_mem_adjointGroup_apply_eq_iff_exists_mem_closure h𝔞]
  exact ⟨fun ⟨ψ, h, hY⟩ ↦ ⟨ψ * (k * φ), mul_mem h hψ, by simpa using hY⟩,
    fun ⟨ψ, h, hY⟩ ↦ ⟨ψ * (k * φ)⁻¹, mul_mem h (inv_mem hψ), by simpa using hY⟩⟩

end LieEquiv.IsCartanInvolution
