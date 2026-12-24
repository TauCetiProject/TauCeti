/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Representation
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Classification
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Range

/-!
# The images of the holonomy maps of the flat moduli spaces

Let `P` be a principal `G`-bundle over a connected finite-dimensional manifold `X` without
boundary, with base point `x₀`, and let `y₀` be a point of `P` over `x₀`. The moduli spaces of flat
connections on `P`, framed at `y₀` or unbased, have injective holonomy maps

`framedFlatModuli y₀ → Hom(π₁(X, x₀), G)`, `flatModuli → Hom(π₁(X, x₀), G) / G`

(`TauCeti.PrincipalBundle.framedFlatModuliHolonomy_injective`,
`TauCeti.PrincipalBundle.flatModuliHolonomy_injective`). This file identifies their images, and so
the two moduli spaces as sets, in terms of the flat bundles `P_ρ` of the representations
`ρ : π₁(X, x₀) →* G` (`MonoidHom.flatBundleCore`, for the universal cover of `X`).

* The **framed representation locus** of `P` at `y₀`
  (`TauCeti.PrincipalBundle.framedRepresentationLocus`) is the set of the `ρ` for which there is
  an isomorphism of principal bundles `P ≅ P_ρ` over the identity of `X`, a diffeomorphism of the
  total spaces commuting with the right actions, which sends `y₀` to the point `[e₀, 1]` over the
  constant-path point `e₀` of the universal cover.
* The **representation locus** of `P` (`TauCeti.PrincipalBundle.representationLocus`) is the set
  of the conjugacy classes of the `ρ` with `P ≅ P_ρ`. Membership does not depend on the
  representative: if `P ≅ P_σ` and `ρ` is conjugate to `σ`, then `P ≅ P_ρ`
  (`MonoidHom.conjugacyClass_mem_representationLocus_iff`).

The image of each holonomy map is the corresponding locus
(`TauCeti.PrincipalBundle.range_framedFlatModuliHolonomy`,
`TauCeti.PrincipalBundle.range_flatModuliHolonomy`). One inclusion is the pullback of the flat
connection of `ρ` along an isomorphism `P ≅ P_ρ`, which has holonomy `ρ`
(`MonoidHom.mem_range_framedFlatModuliHolonomy`); the other is the classification of flat
connections by their holonomy, which identifies a bundle carrying a flat connection of holonomy
`ρ` with `P_ρ` (`MonoidHom.exists_diffeomorph_of_mem_range_framedFlatModuliHolonomy`). With
injectivity, the holonomy maps are bijections of the moduli spaces onto the loci
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomyEquiv`,
`TauCeti.PrincipalBundle.flatModuliHolonomyEquiv`). These are bijections of sets; the
stabilizers on the two sides are compared by
`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizerRangeHolonomy`.

## Main definitions

* `TauCeti.PrincipalBundle.framedRepresentationLocus`: the representations whose flat bundle is
  isomorphic to `P` by an isomorphism sending `y₀` to `[e₀, 1]`.
* `TauCeti.PrincipalBundle.representationLocus`: the conjugacy classes of representations whose
  flat bundle is isomorphic to `P`.
* `TauCeti.PrincipalBundle.framedFlatModuliHolonomyEquiv`,
  `TauCeti.PrincipalBundle.flatModuliHolonomyEquiv`: the holonomy maps as bijections of the
  moduli spaces of flat connections onto these loci.

## Main results

* `TauCeti.PrincipalBundle.range_framedFlatModuliHolonomy`: the image of the holonomy map of the
  framed moduli space at `y₀` is the framed representation locus.
* `TauCeti.PrincipalBundle.range_flatModuliHolonomy`: the image of the holonomy map of the moduli
  space is the representation locus.
* `MonoidHom.conjugacyClass_mem_representationLocus_iff`: the conjugacy class of `ρ` lies in the
  representation locus exactly when `P` is isomorphic to the flat bundle of `ρ`.
* `TauCeti.PrincipalBundle.image_conjugacyClass_framedRepresentationLocus`: the representation
  locus is the set of conjugacy classes of the framed representation locus at any `y₀` over `x₀`;
  the two bijections onto the loci commute with forgetting the framing
  (`TauCeti.PrincipalBundle.coe_flatModuliHolonomyEquiv_framedFlatModuliQuotientEquiv`).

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

namespace TauCeti.PrincipalBundle

open TauCeti.UniversalCover

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {P : X → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X]
  [PathConnectedSpace X]

/-! ### The representation loci -/

variable (IB IG) in
/-- The **framed representation locus** of `P` at `y₀`: the homomorphisms `ρ : π₁(X, x₀) →* G` for
which there is a diffeomorphism from the total space of `P` to that of the flat bundle of `ρ`, over
the identity of `X` and commuting with the right actions, which sends `y₀` to the point `[e₀, 1]`
over the constant-path point `e₀` of the universal cover. It is the image of the holonomy map of the
framed moduli space of flat connections on `P` at `y₀`
(`TauCeti.PrincipalBundle.range_framedFlatModuliHolonomy`). -/
def framedRepresentationLocus (x₀ : X) (y₀ : ManifoldTotalSpace G P) :
    Set (FundamentalGroup X x₀ →* G) :=
  {ρ | ∃ Φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯
      ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber,
    (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G P y) ∧
    (∀ (h : G) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y) ∧
    Φ y₀ = ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀)}

theorem mem_framedRepresentationLocus_iff {x₀ : X} {y₀ : ManifoldTotalSpace G P}
    {ρ : FundamentalGroup X x₀ →* G} :
    ρ ∈ framedRepresentationLocus IB IG x₀ y₀ ↔
      ∃ Φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯
          ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber,
        (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G P y) ∧
        (∀ (h : G) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y) ∧
        Φ y₀ = ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀) :=
  Iff.rfl

variable (G P IB IG) in
/-- The **representation locus** of `P`: the conjugacy classes of homomorphisms
`ρ : π₁(X, x₀) →* G` for which there is a diffeomorphism from the total space of `P` to that of the
flat bundle of `ρ`, over the identity of `X` and commuting with the right actions. It is the image
of the holonomy map of the moduli space of flat connections on `P`
(`TauCeti.PrincipalBundle.range_flatModuliHolonomy`). Membership of the class of `ρ` does not
depend on the representative (`MonoidHom.conjugacyClass_mem_representationLocus_iff`). -/
def representationLocus (x₀ : X) : Set (MonoidHom.ConjugacyClass (FundamentalGroup X x₀) G) :=
  {c | ∃ ρ : FundamentalGroup X x₀ →* G, ρ.conjugacyClass = c ∧
    ∃ Φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯
        ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber,
      (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G P y) ∧
      ∀ (h : G) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y}

theorem mem_representationLocus_iff {x₀ : X}
    {c : MonoidHom.ConjugacyClass (FundamentalGroup X x₀) G} :
    c ∈ representationLocus G P IB IG x₀ ↔
      ∃ ρ : FundamentalGroup X x₀ →* G, ρ.conjugacyClass = c ∧
        ∃ Φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯
            ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber,
          (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G P y) ∧
          ∀ (h : G) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y :=
  Iff.rfl

/-! ### The images of the holonomy maps -/

variable [PrincipalBundle G P] [IsManifold IB ∞ X] [LieGroup IG ∞ G] [FiniteDimensional ℝ EB]
  [T2Space X] [SigmaCompactSpace X] [IB.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **The image of the framed holonomy map is the framed representation locus.** A homomorphism
`ρ : π₁(X, x₀) →* G` is the holonomy at `y₀` of a flat connection on `P` exactly when `P` is
isomorphic to the flat bundle of `ρ` by an isomorphism sending `y₀` to `[e₀, 1]`. -/
theorem range_framedFlatModuliHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {x₀ : X} {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) :
    Set.range (framedFlatModuliHolonomy IB IG hβ y₀ hy₀) =
      framedRepresentationLocus IB IG x₀ y₀ := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  ext ρ
  refine ⟨ρ.exists_diffeomorph_of_mem_range_framedFlatModuliHolonomy hβ hy₀, ?_⟩
  rintro ⟨Φ, hproj, hΦg, hΦy₀⟩
  exact ρ.mem_range_framedFlatModuliHolonomy hβ Φ.contMDiff hΦg hproj hy₀ hΦy₀

/-- **The image of the holonomy map is the representation locus.** A conjugacy class of
homomorphisms `π₁(X, x₀) →* G` is the holonomy of a flat connection on `P` exactly when `P` is
isomorphic to the flat bundle of one, equivalently every, representative. -/
theorem range_flatModuliHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {x₀ : X}
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) :
    Set.range (flatModuliHolonomy IB IG hβ y₀ hy₀) = representationLocus G P IB IG x₀ := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  ext c
  induction c using MonoidHom.ConjugacyClass.induction_on with | h ρ =>
  refine ⟨fun hρ ↦
    ⟨ρ, rfl, ρ.exists_diffeomorph_of_conjugacyClass_mem_range_flatModuliHolonomy hβ hy₀ hρ⟩, ?_⟩
  rintro ⟨σ, hσ, Φ, hproj, hΦg⟩
  rw [← hσ]
  exact σ.conjugacyClass_mem_range_flatModuliHolonomy hβ Φ.contMDiff hΦg hproj hy₀

/-! ### The moduli spaces as the representation loci -/

variable (IB IG) in
/-- **The framed moduli space of flat connections is the framed representation locus**: the
holonomy map at `y₀` is a bijection from the framed moduli space of flat connections on `P` at `y₀`
onto the representations `ρ` whose flat bundle is isomorphic to `P` by an isomorphism sending `y₀`
to `[e₀, 1]`. -/
def framedFlatModuliHolonomyEquiv (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {x₀ : X}
    (y₀ : ManifoldTotalSpace G P) (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) :
    framedFlatModuli IB IG hβ y₀ ≃ framedRepresentationLocus IB IG x₀ y₀ :=
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  (Equiv.ofInjective _ (framedFlatModuliHolonomy_injective hβ hy₀)).trans
    (Set.equivOfEq (range_framedFlatModuliHolonomy hβ hy₀))

@[simp]
theorem coe_framedFlatModuliHolonomyEquiv_apply
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {x₀ : X} {y₀ : ManifoldTotalSpace G P}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) (c : framedFlatModuli IB IG hβ y₀) :
    (framedFlatModuliHolonomyEquiv IB IG hβ y₀ hy₀ c : FundamentalGroup X x₀ →* G) =
      framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c := by
  simp [framedFlatModuliHolonomyEquiv]

/-- The class of framed flat connections corresponding to `ρ` in the framed representation locus has
holonomy `ρ`. -/
@[simp]
theorem framedFlatModuliHolonomy_framedFlatModuliHolonomyEquiv_symm
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {x₀ : X} {y₀ : ManifoldTotalSpace G P}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) (ρ : framedRepresentationLocus IB IG x₀ y₀) :
    framedFlatModuliHolonomy IB IG hβ y₀ hy₀
      ((framedFlatModuliHolonomyEquiv IB IG hβ y₀ hy₀).symm ρ) = ρ := by
  rw [← coe_framedFlatModuliHolonomyEquiv_apply, Equiv.apply_symm_apply]

variable (IB IG) in
/-- **The moduli space of flat connections is the representation locus**: the holonomy map, based
at a point `y₀` over `x₀`, is a bijection from the moduli space of flat connections on `P` onto the
conjugacy classes of the representations `ρ : π₁(X, x₀) →* G` whose flat bundle is isomorphic
to `P`. -/
def flatModuliHolonomyEquiv (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {x₀ : X}
    (y₀ : ManifoldTotalSpace G P) (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) :
    flatModuli G P IB IG hβ ≃ representationLocus G P IB IG x₀ :=
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  (Equiv.ofInjective _ (flatModuliHolonomy_injective hβ hy₀)).trans
    (Set.equivOfEq (range_flatModuliHolonomy hβ hy₀))

@[simp]
theorem coe_flatModuliHolonomyEquiv_apply (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {x₀ : X} {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀)
    (c : flatModuli G P IB IG hβ) :
    (flatModuliHolonomyEquiv IB IG hβ y₀ hy₀ c :
        MonoidHom.ConjugacyClass (FundamentalGroup X x₀) G) =
      flatModuliHolonomy IB IG hβ y₀ hy₀ c := by
  simp [flatModuliHolonomyEquiv]

/-- The class of flat connections corresponding to `c` in the representation locus has holonomy
`c`. -/
@[simp]
theorem flatModuliHolonomy_flatModuliHolonomyEquiv_symm
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {x₀ : X} {y₀ : ManifoldTotalSpace G P}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) (c : representationLocus G P IB IG x₀) :
    flatModuliHolonomy IB IG hβ y₀ hy₀ ((flatModuliHolonomyEquiv IB IG hβ y₀ hy₀).symm c) = c := by
  rw [← coe_flatModuliHolonomyEquiv_apply, Equiv.apply_symm_apply]

/-! ### The framed and the unbased representation loci -/

/-- **The two bijections commute with forgetting the framing**: the bijection of the moduli space
onto the representation locus, applied to the image of a framed class `c`, is the conjugacy class
of the representation that the framed bijection assigns to `c`. -/
theorem coe_flatModuliHolonomyEquiv_framedFlatModuliQuotientEquiv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {x₀ : X} {y₀ : ManifoldTotalSpace G P}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) (c : framedFlatModuli IB IG hβ y₀) :
    (flatModuliHolonomyEquiv IB IG hβ y₀ hy₀
        (framedFlatModuliQuotientEquiv IB IG hβ y₀ (Quotient.mk'' c)) :
        MonoidHom.ConjugacyClass (FundamentalGroup X x₀) G) =
      MonoidHom.conjugacyClass
        (framedFlatModuliHolonomyEquiv IB IG hβ y₀ hy₀ c : FundamentalGroup X x₀ →* G) := by
  rw [coe_flatModuliHolonomyEquiv_apply, coe_framedFlatModuliHolonomyEquiv_apply,
    flatModuliHolonomy_framedFlatModuliQuotientEquiv]

section

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The representation locus is the set of conjugacy classes of the framed representation
locus**, at any point `y₀` over `x₀`: the conjugacy classes of the representations `ρ` with
`P ≅ P_ρ` are those of the `ρ` with an isomorphism `P ≅ P_ρ` sending `y₀` to `[e₀, 1]`. -/
theorem image_conjugacyClass_framedRepresentationLocus {x₀ : X} {y₀ : ManifoldTotalSpace G P}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) :
    MonoidHom.conjugacyClass '' framedRepresentationLocus IB IG x₀ y₀ =
      representationLocus G P IB IG x₀ := by
  -- The two loci are the images of the holonomy maps for the canonical bracket.
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  rw [← range_framedFlatModuliHolonomy hβ hy₀, ← range_flatModuliHolonomy hβ hy₀, ← Set.range_comp]
  ext c
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨_, (flatModuliHolonomy_framedFlatModuliQuotientEquiv hβ hy₀ q).trans hq⟩,
    fun ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨q', rfl⟩ := (framedFlatModuliQuotientEquiv IB IG hβ y₀).surjective m
  obtain ⟨q, rfl⟩ := Quotient.mk''_surjective q'
  exact ⟨q, (flatModuliHolonomy_framedFlatModuliQuotientEquiv hβ hy₀ q).symm.trans hm⟩

end

end TauCeti.PrincipalBundle

namespace MonoidHom

open TauCeti TauCeti.UniversalCover TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X]
  [PathConnectedSpace X] {x₀ : X} (ρ : FundamentalGroup X x₀ →* G)
  [IsManifold IB ∞ X] [LieGroup IG ∞ G] [FiniteDimensional ℝ EB] [T2Space X] [SigmaCompactSpace X]
  [IB.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless]
  {P : X → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- **Conjugate representations have isomorphic flat bundles**, in the form: the conjugacy class of
`ρ` lies in the representation locus of `P` exactly when there is a diffeomorphism from the total
space of `P` to that of the flat bundle of `ρ` itself, over the identity of `X` and commuting with
the right actions. -/
theorem conjugacyClass_mem_representationLocus_iff :
    ρ.conjugacyClass ∈ representationLocus G P IB IG x₀ ↔
      ∃ Φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯
          ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber,
        (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G P y) ∧
        ∀ (h : G) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  refine ⟨fun ⟨σ, hσ, Φ, hproj, hΦg⟩ ↦ ?_, fun h ↦ ⟨ρ, rfl, h⟩⟩
  -- Flatness of the connections on `P` is defined through the bracket `GroupLieAlgebra.bracketCLM`.
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  -- A point of `P` over `x₀`: the preimage of `[e₀, 1]` in the flat bundle of `σ`.
  set y₀ := Φ.symm (σ.flatBundleLift isQuotientCoveringMap (basepointLift x₀))
  have hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀ := by
    rw [← hproj, Diffeomorph.apply_symm_apply, proj_flatBundleLift, proj_basepointLift]
  refine ρ.exists_diffeomorph_of_conjugacyClass_mem_range_flatModuliHolonomy hβ hy₀ ?_
  rw [range_flatModuliHolonomy hβ hy₀]
  exact ⟨σ, hσ, Φ, hproj, hΦg⟩

end MonoidHom
