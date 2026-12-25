/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Geometry.Lie.Adjoint.LieMap
public import TauCeti.Geometry.Lie.Exponential.Basic
import TauCeti.Algebra.Lie.CartanInvolution.Conjugacy
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-!
# Cartan involutions and the adjoint action of a Lie group

Let `G` be a finite-dimensional real Lie group with Lie algebra `𝔤`, the left-invariant derivations.
The adjoint-exponential formula `Ad (lieExp X) = exp (ad X)`
(`LeftInvariantDerivation.Ad_lieExp`) identifies `Ad (lieExp X)` with the inner automorphism
`e^{ad X}` of the Lie algebra `𝔤`, in the norm-free form `(LieDerivation.ad ℝ 𝔤 X).normedExp`
(`LeftInvariantDerivation.Ad_lieExp_eq_normedExp`). So the conjugacy of Cartan involutions
(`LieEquiv.IsCartanInvolution.exists_conj_normedExp_ad_eq`) says that two Cartan involutions `θ`
and `θ'` of `𝔤` are conjugate under the adjoint action of `G`:
`θ' = Ad (lieExp Z) θ Ad (lieExp Z)⁻¹` for some `Z` in the `-1`-eigenspace `𝔭` of `θ`.

For an automorphism `σ` of `G`, the `-1`-eigenspace `𝔭 = ker (dσ + 1)` of its differential is stable
under `Ad k` for every `k` with `σ k = k`.

## Main results

* `LieEquiv.IsCartanInvolution.exists_conj_Ad_lieExp_eq`: conjugacy of Cartan involutions under the
  adjoint action.
* `ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv`: `Ad k` preserves `ker (dσ + 1)` when `σ k = k`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, Corollary 6.19.
-/

public section

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [BoundarylessManifold I G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Conjugacy of Cartan involutions under the adjoint action.** Any two Cartan involutions `θ` and
`θ'` of the Lie algebra of a Lie group are conjugate by `Ad (lieExp Z)` for some `Z` in the
`-1`-eigenspace `𝔭` of `θ`. -/
theorem LieEquiv.IsCartanInvolution.exists_conj_Ad_lieExp_eq
    {θ θ' : LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I G}
    (hθ : θ.IsCartanInvolution) (hθ' : θ'.IsCartanInvolution) :
    ∃ Z ∈ θ.cartanP, (TauCeti.Lie.Ad (I := I) (lieExp Z)).conj θ = θ' := by
  obtain ⟨Z, hZ, h⟩ := hθ.exists_conj_normedExp_ad_eq hθ'
  exact ⟨Z, hZ, by rw [Z.Ad_lieExp_eq_normedExp, h]⟩

omit [BoundarylessManifold I G] [T2Space G] in
/-- If `σ k = k`, then `Ad k` preserves the `-1`-eigenspace `𝔭 = ker (dσ + 1)`. -/
theorem ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv {σ : G ≃ₜ* G} {k : G} (hk : σ k = k)
    {X : LeftInvariantDerivation I G} (hX : X ∈ (σ.lieEquiv I I).cartanP) :
    TauCeti.Lie.Ad (I := I) k X ∈ (σ.lieEquiv I I).cartanP := by
  rw [LieEquiv.mem_cartanP] at hX ⊢
  rw [ContinuousMulEquiv.lieEquiv_Ad, hk, hX, map_neg]
