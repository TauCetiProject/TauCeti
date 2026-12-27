/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Representation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Comparison

/-!
# A flat bundle is the flat bundle of its holonomy representation

Assume the base is Hausdorff and σ-compact and the group model is finite-dimensional and
boundaryless.

Let `X` be a connected finite-dimensional manifold without boundary, with base point `x₀`, and let
`ρ : π₁(X, x₀) →* G` be a homomorphism into a Lie group. The flat bundle `P_ρ` of `ρ`, the quotient
of `E × G` by the diagonal action of `π₁(X, x₀)`, where `E` is the universal cover of `X`, carries
a flat connection `A_ρ` whose holonomy representation, based at the point `[e₀, 1]` over the
constant-path point `e₀` of `E`, is `ρ` (`MonoidHom.holonomy_flatConnection`). This file proves
that `(P_ρ, A_ρ)` is the only principal bundle with flat connection of holonomy `ρ`, up to
isomorphism.

Let `A` be a flat connection on a principal `G`-bundle `P → X` and `y₀` a point over `x₀`. If the
holonomy representation of `A` based at `y₀` is `γ ↦ g⁻¹ ρ(γ) g`, there is a diffeomorphism
`Φ : P → P_ρ` over the identity of `X`, commuting with the right actions, with
`Φ(y₀) = [e₀, 1] · g` and `Φ^* A_ρ = A`
(`MonoidHom.exists_diffeomorph_mpullback_flatConnection_eq`). The holonomies of `A` and of `A_ρ`
along `C²` loops are the values of the two holonomy representations at the loop classes of these
loops (`TauCeti.PrincipalBundle.flatHolonomy_ofCurve`,
`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_ofCurve`), so they are conjugate by
`g`, and connections with conjugate holonomies on two bundles are related by such a diffeomorphism
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_diffeomorph_mpullback_eq_of_holonomy_eq`).

In terms of the moduli spaces of flat connections on `P`: if `ρ` is the holonomy of a point of the
framed moduli space at `y₀`, then `P` is isomorphic to `P_ρ` by an isomorphism sending `y₀` to
`[e₀, 1]` (`MonoidHom.exists_diffeomorph_of_mem_range_framedFlatModuliHolonomy`), and if the
conjugacy class of `ρ` is the holonomy of a point of the moduli space, then `P` is isomorphic to
`P_ρ` (`MonoidHom.exists_diffeomorph_of_conjugacyClass_mem_range_flatModuliHolonomy`). So only the
representations whose flat bundle is isomorphic to `P` occur as holonomies of flat connections
on `P`.

The declarations are in the namespace `MonoidHom`, for dot notation on `ρ`.

## Main results

* `MonoidHom.exists_diffeomorph_mpullback_flatConnection_eq`: a bundle with a flat connection
  whose holonomy is conjugate to `ρ` is isomorphic to the flat bundle of `ρ` with its flat
  connection.
* `MonoidHom.exists_diffeomorph_of_mem_range_framedFlatModuliHolonomy`: if `ρ` is in the image of
  the holonomy map of the framed moduli space of flat connections on `P` at `y₀`, then `P` is
  isomorphic to the flat bundle of `ρ`, by an isomorphism sending `y₀` to `[e₀, 1]`.
* `MonoidHom.exists_diffeomorph_of_conjugacyClass_mem_range_flatModuliHolonomy`: if the conjugacy
  class of `ρ` is in the image of the holonomy map of the moduli space of flat connections on `P`,
  then `P` is isomorphic to the flat bundle of `ρ`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, Proposition 9.3 (flat bundles and representations of the fundamental group).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 (the flat
  connections on a fixed bundle and the representations of the fundamental group).
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff

namespace MonoidHom

open TauCeti TauCeti.UniversalCover TauCeti.PrincipalBundle

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X]
  [PathConnectedSpace X] {x₀ : X} (ρ : FundamentalGroup X x₀ →* G)
  [IsManifold IB ∞ X] [LieGroup IG ∞ G] [FiniteDimensional ℝ EB] [T2Space X] [SigmaCompactSpace X]
  [IB.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG}
  {P : X → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- **A flat bundle with holonomy conjugate to `ρ` is the flat bundle of `ρ`.** Let `A` be a flat
connection on a principal `G`-bundle `P` over `X` and `y₀` a point over `x₀`, and suppose that the
holonomy representation of `A` based at `y₀` is `γ ↦ g⁻¹ ρ(γ) g`. Then there is a diffeomorphism
`Φ` from `P` to the flat bundle of `ρ`, over the identity of `X` and commuting with the right
actions, which sends `y₀` to `[e₀, 1] · g` and pulls the flat connection of `ρ` back to `A`. -/
theorem exists_diffeomorph_mpullback_flatConnection_eq
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (A : flatConnectionForms G P IB IG hβ)
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) (g : G)
    (hA : ∀ γ, flatHolonomy hβ y₀ hy₀ A γ = g⁻¹ * ρ γ * g) :
    haveI : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
    ∃ Φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯
        ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber,
      (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G P y) ∧
      (∀ (h : G) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y) ∧
      Φ y₀ = MulOpposite.op g • ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀) ∧
      SmoothForm.mpullback Φ Φ.contMDiff (ρ.flatConnection isQuotientCoveringMap IB IG) =
        (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
  have hq := ρ.isQuotientCoveringMap_flatConnection isQuotientCoveringMap (IB := IB) (IG := IG)
  have he₀ : ManifoldTotalSpace.proj G _
      (ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀)) = x₀ :=
    (ρ.proj_flatBundleLift _ _).trans (proj_basepointLift x₀)
  refine IsConnectionForm.exists_diffeomorph_mpullback_eq_of_holonomy_eq
    (ρ.isConnectionForm_flatConnection isQuotientCoveringMap)
    ((mem_flatConnectionForms_iff hβ).1 A.property).1 (he₀.trans hy₀.symm)
    fun γ s t hγ hs hts ↦ ?_
  -- Both holonomies along the `C²` loop `γ` are values of the holonomy representations at the loop
  -- class of `γ`.
  have hs' := hs.trans hy₀
  rw [← flatHolonomy_ofCurve hβ hy₀ A (hγ.mdifferentiable two_ne_zero) hs' (hts.trans hs'), hA,
    ← WithHorizontalLeafTopology.holonomy_ofCurve
      (ρ.isConnectionForm_flatConnection isQuotientCoveringMap) hq he₀
      (hγ.mdifferentiable two_ne_zero) hs' (hts.trans hs'),
    ρ.holonomy_flatConnection hq]

/-- **Bundles carrying a flat connection of holonomy `ρ` are the flat bundle of `ρ`, framed
version.** If `ρ` lies in the image of the holonomy map of the framed moduli space of flat
connections on `P` at a point `y₀` over `x₀`, then there is a diffeomorphism from `P` to the flat
bundle of `ρ`, over the identity of `X` and commuting with the right actions, which sends `y₀` to
the point `[e₀, 1]` over the constant-path point `e₀` of the universal cover. -/
theorem exists_diffeomorph_of_mem_range_framedFlatModuliHolonomy
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {y₀ : ManifoldTotalSpace G P}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀)
    (hρ : ρ ∈ Set.range (framedFlatModuliHolonomy IB IG hβ y₀ hy₀)) :
    haveI : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
    ∃ Φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯
        ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber,
      (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G P y) ∧
      (∀ (h : G) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y) ∧
      Φ y₀ = ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀) := by
  obtain ⟨c, hc⟩ := hρ
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  rw [framedFlatModuliHolonomy_mk] at hc
  obtain ⟨Φ, hproj, hΦg, hΦy₀, -⟩ :=
    ρ.exists_diffeomorph_mpullback_flatConnection_eq hβ A hy₀ 1 fun γ ↦ by simp [hc]
  exact ⟨Φ, hproj, hΦg, by rw [hΦy₀, MulOpposite.op_one, one_smul]⟩

/-- **Bundles carrying a flat connection of holonomy `ρ` are the flat bundle of `ρ`.** If the
conjugacy class of `ρ` lies in the image of the holonomy map of the moduli space of flat
connections on `P`, based at a point `y₀` over `x₀`, then there is a diffeomorphism from `P` to the
flat bundle of `ρ`, over the identity of `X` and commuting with the right actions. -/
theorem exists_diffeomorph_of_conjugacyClass_mem_range_flatModuliHolonomy
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {y₀ : ManifoldTotalSpace G P}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀)
    (hρ : ρ.conjugacyClass ∈ Set.range (flatModuliHolonomy IB IG hβ y₀ hy₀)) :
    haveI : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
    ∃ Φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯
        ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber,
      (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G P y) ∧
      ∀ (h : G) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y := by
  obtain ⟨c, hc⟩ := hρ
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  rw [flatModuliHolonomy_mk] at hc
  obtain ⟨k, hk⟩ := MonoidHom.conjugacyClass_eq_iff.1 hc
  obtain ⟨Φ, hproj, hΦg, -, -⟩ :=
    ρ.exists_diffeomorph_mpullback_flatConnection_eq hβ A hy₀ k⁻¹ fun γ ↦ by simp [hk]
  exact ⟨Φ, hproj, hΦg⟩

end MonoidHom
