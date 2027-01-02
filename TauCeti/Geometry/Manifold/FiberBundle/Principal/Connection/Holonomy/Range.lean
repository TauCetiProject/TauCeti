/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Representation

/-!
# Representations in the image of the holonomy maps of the flat moduli spaces

Let `P` be a principal `G`-bundle over a connected manifold `X` without boundary, and let
`ρ : π₁(X, x₀) →* G` be a homomorphism. The moduli spaces of flat connections on `P`, framed at a
point `y₀` over `x₀` or unbased, have holonomy maps to the homomorphisms `π₁(X, x₀) →* G` and to
their conjugacy classes (`TauCeti.PrincipalBundle.framedFlatModuliHolonomy`,
`TauCeti.PrincipalBundle.flatModuliHolonomy`). Suppose that `P` maps to the flat bundle of `ρ`
(`MonoidHom.flatBundleCore`, for the universal cover of `X`). This file shows that `ρ` then lies in
the image of the framed holonomy map at any `y₀` that the map sends to the class `[e₀, 1]` of the
identity over the constant path `e₀` of the universal cover, and that the
conjugacy class of `ρ` lies in the image of the unbased holonomy map.

Let `Ψ` be a smooth map from the total space of `P` to the flat bundle of `ρ`, equivariant for the
right actions and preserving the fibres. The pullback by `Ψ` of the flat connection of `ρ` is a flat
connection form on `P` (`TauCeti.PrincipalBundle.mpullback_mem_flatConnectionForms`), whose
holonomy based at a point `y₀` with `Ψ y₀ = [e₀, 1]` is `ρ`
(`MonoidHom.holonomy_mpullback_flatConnection`, and as a flat connection form
`MonoidHom.flatHolonomy_mpullback_flatConnection`). So `ρ` lies in the image of the holonomy map of
the framed moduli space at `y₀` (`MonoidHom.mem_range_framedFlatModuliHolonomy`). Since the
holonomy map of the unbased moduli space does not depend on the point of the fibre of `x₀`
(`TauCeti.PrincipalBundle.flatModuliHolonomy_op_smul`), the conjugacy class of `ρ` lies in its
image at every point `y₀` over `x₀`
(`MonoidHom.conjugacyClass_mem_range_flatModuliHolonomy`).

The converse, that a bundle carrying a flat connection with holonomy `ρ` is isomorphic to the flat
bundle of `ρ`, is `MonoidHom.exists_diffeomorph_of_mem_range_framedFlatModuliHolonomy`; together
they identify the images of the holonomy maps
(`TauCeti.PrincipalBundle.range_framedFlatModuliHolonomy`,
`TauCeti.PrincipalBundle.range_flatModuliHolonomy`).

The declarations are in the namespace `MonoidHom`, for dot notation on `ρ`.

## Main results

* `MonoidHom.exists_flatHolonomy_flatBundleCore_eq`: the flat bundle of `ρ` carries a flat
  connection with holonomy `ρ`.
* `MonoidHom.mem_range_framedFlatModuliHolonomy`: if `Ψ` sends `y₀` to `[e₀, 1]`, then `ρ` lies in
  the image of the holonomy map of the framed moduli space of flat connections on `P` at `y₀`.
* `MonoidHom.conjugacyClass_mem_range_flatModuliHolonomy`: if `P` maps to the flat bundle of `ρ`,
  then the conjugacy class of `ρ` lies in the image of the holonomy map of the moduli space of flat
  connections on `P`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 (the flat
  connections on a fixed bundle and the representations of the fundamental group).
-/

public section

noncomputable section

open Bundle Set Function MulOpposite Topology Filter
open scoped Manifold ContDiff

namespace MonoidHom

open TauCeti TauCeti.UniversalCover TauCeti.PrincipalBundle

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X]
  [PathConnectedSpace X] {x₀ : X} (ρ : FundamentalGroup X x₀ →* G)
  [IsManifold IB ∞ X] [LieGroup IG ∞ G] [FiniteDimensional ℝ EB] [T2Space X] [SigmaCompactSpace X]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
  {P : X → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {Ψ : ManifoldTotalSpace G P → ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber}

/-- **The holonomy of the pullback of the flat connection of `ρ` is `ρ`.** Let `Ψ` be a smooth map
from the total space of a principal `G`-bundle `P` over `X` to the flat bundle of `ρ`, equivariant
for the right actions and preserving the fibres, which sends a point `y₀` to the point `[e₀, 1]`
over the constant-path point `e₀` of the universal cover. Then the holonomy at `y₀` of the pullback
by `Ψ` of the flat connection of `ρ`, as a flat connection form on `P`, is `ρ`. -/
theorem flatHolonomy_mpullback_flatConnection (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΨ : ContMDiff (IB.prod IG) (IB.prod IG) ∞ Ψ)
    (hΨg : ∀ (g : G) (x : ManifoldTotalSpace G P),
      Ψ (MulOpposite.op g • x) = MulOpposite.op g • Ψ x)
    (hΨp : ∀ x, ManifoldTotalSpace.proj G _ (Ψ x) = ManifoldTotalSpace.proj G P x)
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀)
    (hΨy₀ : Ψ y₀ = ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀)) :
    flatHolonomy hβ y₀ hy₀
      ⟨SmoothForm.mpullback Ψ hΨ (ρ.flatConnection isQuotientCoveringMap IB IG),
        mpullback_mem_flatConnectionForms hβ
          (ρ.isConnectionForm_flatConnection isQuotientCoveringMap)
          (ρ.gaugeCurvature_flatConnection isQuotientCoveringMap hβ) hΨ hΨg⟩ = ρ := by
  have hA := (mem_flatConnectionForms_iff hβ).1 (mpullback_mem_flatConnectionForms hβ
    (ρ.isConnectionForm_flatConnection isQuotientCoveringMap)
    (ρ.gaugeCurvature_flatConnection isQuotientCoveringMap hβ) hΨ hΨg)
  rw [flatHolonomy_eq_holonomy hβ hy₀ _
    (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2)]
  exact ρ.holonomy_mpullback_flatConnection hβ hΨ hΨg hΨp hy₀ hΨy₀ _

variable (IB) in
/-- **Every representation is the holonomy of a flat connection on its flat bundle.** The flat
bundle of `ρ : π₁(X, x₀) →* G` has a point over `x₀` and a flat connection whose holonomy at that
point is `ρ`. -/
theorem exists_flatHolonomy_flatBundleCore_eq
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    ∃ (y₀ : ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber)
      (hy₀ : ManifoldTotalSpace.proj G _ y₀ = x₀)
      (A : flatConnectionForms G (ρ.flatBundleCore isQuotientCoveringMap).Fiber IB IG hβ),
      flatHolonomy hβ y₀ hy₀ A = ρ :=
  have hy₀ := (ρ.proj_flatBundleLift _ _).trans (proj_basepointLift x₀)
  ⟨_, hy₀, _, ρ.flatHolonomy_mpullback_flatConnection hβ (Ψ := _root_.id) contMDiff_id
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) hy₀ rfl⟩

/-- **`ρ` is the holonomy of a flat connection on `P`, framed version.** Let `Ψ` be a smooth map
from the total space of a principal `G`-bundle `P` over `X` to the flat bundle of `ρ`, equivariant
for the right actions and preserving the fibres, which sends a point `y₀` to the point `[e₀, 1]`
over the constant-path point `e₀` of the universal cover. Then `ρ` lies in the image of the holonomy
map of the framed moduli space of flat connections on `P` at `y₀`: it is the holonomy of the
pullback by `Ψ` of the flat connection of `ρ`. -/
theorem mem_range_framedFlatModuliHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΨ : ContMDiff (IB.prod IG) (IB.prod IG) ∞ Ψ)
    (hΨg : ∀ (g : G) (x : ManifoldTotalSpace G P),
      Ψ (MulOpposite.op g • x) = MulOpposite.op g • Ψ x)
    (hΨp : ∀ x, ManifoldTotalSpace.proj G _ (Ψ x) = ManifoldTotalSpace.proj G P x)
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀)
    (hΨy₀ : Ψ y₀ = ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀)) :
    ρ ∈ Set.range (framedFlatModuliHolonomy IB IG hβ y₀ hy₀) :=
  ⟨Quotient.mk'' _, (framedFlatModuliHolonomy_mk hβ hy₀ _).trans
    (ρ.flatHolonomy_mpullback_flatConnection hβ hΨ hΨg hΨp hy₀ hΨy₀)⟩

/-- **The conjugacy class of `ρ` is the holonomy of a flat connection on `P`.** If there is a
smooth map from the total space of a principal `G`-bundle `P` over `X` to the flat bundle of `ρ`,
equivariant for the right actions and preserving the fibres, then the conjugacy class of `ρ` lies
in the image of the holonomy map of the moduli space of flat connections on `P`, based at any point
`y₀` over `x₀`. -/
theorem conjugacyClass_mem_range_flatModuliHolonomy
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΨ : ContMDiff (IB.prod IG) (IB.prod IG) ∞ Ψ)
    (hΨg : ∀ (g : G) (x : ManifoldTotalSpace G P),
      Ψ (MulOpposite.op g • x) = MulOpposite.op g • Ψ x)
    (hΨp : ∀ x, ManifoldTotalSpace.proj G _ (Ψ x) = ManifoldTotalSpace.proj G P x)
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) :
    ρ.conjugacyClass ∈ Set.range (flatModuliHolonomy IB IG hβ y₀ hy₀) := by
  -- Move `y₀` within its fibre to the point `y₁` that `Ψ` sends to `[e₀, 1]`; the holonomy map of
  -- the moduli space does not depend on the point of the fibre.
  obtain ⟨g, hg⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G (x := Ψ y₀)
    (y := ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀))
    (by rw [hΨp, hy₀, proj_flatBundleLift, proj_basepointLift])
  set y₁ := MulOpposite.op g • y₀
  have hy₁ : ManifoldTotalSpace.proj G P y₁ = x₀ := (ManifoldTotalSpace.proj_smul _ y₀).trans hy₀
  obtain ⟨c, hc⟩ := ρ.mem_range_framedFlatModuliHolonomy hβ hΨ hΨg hΨp hy₁ ((hΨg g y₀).trans hg)
  refine ⟨framedFlatModuliQuotientEquiv IB IG hβ y₁ (Quotient.mk'' c), ?_⟩
  rw [← flatModuliHolonomy_op_smul hβ hy₀ g, flatModuliHolonomy_framedFlatModuliQuotientEquiv, hc]

end MonoidHom
