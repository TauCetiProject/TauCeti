/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Representation
public import TauCeti.GroupTheory.SurfaceGroup.HolonomyTuple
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
  (`MonoidHom.conjugacyClass_mem_representationLocus_iff`), since the flat bundles of conjugate
  representations are isomorphic (`MonoidHom.exists_diffeomorph_flatBundleCore_conj`).

The image of each holonomy map is the corresponding locus
(`TauCeti.PrincipalBundle.range_framedFlatModuliHolonomy`,
`TauCeti.PrincipalBundle.range_flatModuliHolonomy`). One inclusion is the pullback of the flat
connection of `ρ` along an isomorphism `P ≅ P_ρ`, which has holonomy `ρ`
(`MonoidHom.mem_range_framedFlatModuliHolonomy`); the other is the classification of flat
connections by their holonomy, which identifies a bundle carrying a flat connection of holonomy
`ρ` with `P_ρ` (`MonoidHom.exists_diffeomorph_of_mem_range_framedFlatModuliHolonomy`). With
injectivity, the holonomy maps are bijections of the moduli spaces onto the loci
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomyEquiv`,
`TauCeti.PrincipalBundle.flatModuliHolonomyEquiv`). Over a compact base they are homeomorphisms
for the weak Whitney topology on connection forms
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomyHomeomorph`,
`TauCeti.PrincipalBundle.flatModuliHolonomyHomeomorph`). The stabilizers on the two sides are
compared by
`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizerRangeHolonomy`. When `X` is
a closed orientable surface, presented through an isomorphism `e : S⁺(g, 0) ≃* π₁(X, x₀)`, the
stabilizer of a flat connection is the stabilizer of its holonomy tuple under simultaneous
conjugation (`TauCeti.PrincipalBundle.gaugeStabilizerEquivStabilizerHolonomyTuple`).

## Main definitions

* `TauCeti.PrincipalBundle.framedRepresentationLocus`: the representations whose flat bundle is
  isomorphic to `P` by an isomorphism sending `y₀` to `[e₀, 1]`.
* `TauCeti.PrincipalBundle.representationLocus`: the conjugacy classes of representations whose
  flat bundle is isomorphic to `P`.
* `TauCeti.PrincipalBundle.framedFlatModuliHolonomyEquiv`,
  `TauCeti.PrincipalBundle.flatModuliHolonomyEquiv`: the holonomy maps as bijections of the
  moduli spaces of flat connections onto these loci.
* `TauCeti.PrincipalBundle.gaugeStabilizerEquivStabilizerHolonomyTuple`: over a closed orientable
  surface, the gauge stabilizer of a flat connection as the stabilizer of its holonomy tuple.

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

/-- **The representation locus is the set of conjugacy classes of the framed representation
locus**, at any point `y₀` over `x₀`: the conjugacy classes of the representations `ρ` with
`P ≅ P_ρ` are those of the `ρ` with an isomorphism `P ≅ P_ρ` sending `y₀` to `[e₀, 1]`. If
`Φ : P ≅ P_σ` sends `y₀` to `[e₀, 1] · k⁻¹`, its composite with the isomorphism
`P_σ ≅ P_{kσk⁻¹}` of `MonoidHom.exists_diffeomorph_flatBundleCore_conj` sends `y₀` to `[e₀, 1]`. -/
theorem image_conjugacyClass_framedRepresentationLocus [LieGroup IG ∞ G] {x₀ : X}
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) :
    MonoidHom.conjugacyClass '' framedRepresentationLocus IB IG x₀ y₀ =
      representationLocus G P IB IG x₀ := by
  refine Set.Subset.antisymm ?_ fun c ⟨σ, hσ, Φ, hproj, hΦg⟩ ↦ ?_
  · rintro _ ⟨ρ, ⟨Φ, hproj, hΦg, -⟩, rfl⟩
    exact ⟨ρ, rfl, Φ, hproj, hΦg⟩
  obtain ⟨k, hk⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G
    (x := Φ y₀) (y := σ.flatBundleLift isQuotientCoveringMap (basepointLift x₀))
    (by rw [hproj, hy₀, MonoidHom.proj_flatBundleLift, proj_basepointLift])
  obtain ⟨Ψ, hΨproj, hΨg, hΨ⟩ :=
    σ.exists_diffeomorph_flatBundleCore_conj isQuotientCoveringMap (IB := IB) (IG := IG)
      (n := ∞) k
  have hy₀k : Φ y₀ = MulOpposite.op k⁻¹ •
      σ.flatBundleLift isQuotientCoveringMap (basepointLift x₀) := by
    rw [← hk, smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
  refine ⟨(MulAut.conj k).toMonoidHom.comp σ,
    ⟨Φ.trans Ψ, fun y ↦ ?_, fun h y ↦ ?_, ?_⟩, hσ ▸ MonoidHom.conjugacyClass_eq_iff.2 ⟨k, rfl⟩⟩
  · rw [Diffeomorph.coe_trans, Function.comp_apply, hΨproj, hproj]
  · rw [Diffeomorph.coe_trans, Function.comp_apply, Function.comp_apply, hΦg, hΨg]
  · rw [Diffeomorph.coe_trans, Function.comp_apply, hy₀k, hΨg, hΨ, smul_smul,
      ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]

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

/-! ### Stabilizers over a closed orientable surface -/

section SurfaceGroup

open SurfaceGroup

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {x₀ : X} {g : ℕ}
  (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup X x₀) {y₀ : ManifoldTotalSpace G P}
  (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) (A : flatConnectionForms G P IB IG hβ)

/-- **The stabilizer of a flat connection over a surface is the stabilizer of its holonomy tuple.**
For a presentation `e : S⁺(g, 0) ≃* π₁(X, x₀)` of the fundamental group by the closed orientable
surface group, the gauge stabilizer of a flat connection is the stabilizer of its holonomy tuple
under simultaneous conjugation, by evaluation at `y₀`. -/
def gaugeStabilizerEquivStabilizerHolonomyTuple :
    gaugeStabilizer A.val ≃*
      MulAction.stabilizer (ConjAct G) (holonomyTuple e (flatHolonomy hβ y₀ hy₀ A)) :=
  have hA := (mem_flatConnectionForms_iff hβ).1 A.property
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2
  (hA.1.gaugeStabilizerEquivCentralizerRangeHolonomy hp hy₀).trans <|
    (MulEquiv.subgroupCongr (by rw [flatHolonomy_eq_holonomy hβ hy₀ A hp])).trans
      (centralizerEquivStabilizerHolonomyTuple e (flatHolonomy hβ y₀ hy₀ A))

omit [ContinuousMul G] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
  [T2Space X] [SigmaCompactSpace X] in
/-- The holonomy stabilizer element attached to a gauge transformation `u` fixing `A` is `u(y₀)`. -/
@[simp]
theorem coe_gaugeStabilizerEquivStabilizerHolonomyTuple_apply (u : gaugeStabilizer A.val) :
    (gaugeStabilizerEquivStabilizerHolonomyTuple hβ e hy₀ A u : ConjAct G) =
      ConjAct.toConjAct (((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) y₀) := by
  have hA := (mem_flatConnectionForms_iff hβ).1 A.property
  exact (coe_centralizerEquivStabilizerHolonomyTuple_apply e _ _).trans <|
    congrArg ConjAct.toConjAct <| hA.1.gaugeStabilizerEquivCentralizerRangeHolonomy_apply
      (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2) hy₀ u

end SurfaceGroup

end TauCeti.PrincipalBundle

namespace MonoidHom

open TauCeti TauCeti.UniversalCover TauCeti.PrincipalBundle

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X]
  [PathConnectedSpace X] {x₀ : X} (ρ : FundamentalGroup X x₀ →* G) [LieGroup IG ∞ G]
  {P : X → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- **Conjugate representations have isomorphic flat bundles**, in the form: the conjugacy class of
`ρ` lies in the representation locus of `P` exactly when there is a diffeomorphism from the total
space of `P` to that of the flat bundle of `ρ` itself, over the identity of `X` and commuting with
the right actions. An isomorphism `P ≅ P_σ` for a conjugate `σ` of `ρ` is composed with the
isomorphism `P_σ ≅ P_ρ` of `MonoidHom.exists_diffeomorph_flatBundleCore_conj`. -/
theorem conjugacyClass_mem_representationLocus_iff :
    ρ.conjugacyClass ∈ representationLocus G P IB IG x₀ ↔
      ∃ Φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯
          ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber,
        (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G P y) ∧
        ∀ (h : G) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y := by
  refine ⟨fun ⟨σ, hσ, Φ, hproj, hΦg⟩ ↦ ?_, fun h ↦ ⟨ρ, rfl, h⟩⟩
  obtain ⟨k, rfl⟩ := conjugacyClass_eq_iff.1 hσ.symm
  obtain ⟨Ψ, hΨproj, hΨg, -⟩ :=
    σ.exists_diffeomorph_flatBundleCore_conj isQuotientCoveringMap (IB := IB) (IG := IG)
      (n := ∞) k
  refine ⟨Φ.trans Ψ, fun y ↦ ?_, fun h y ↦ ?_⟩
  · rw [Diffeomorph.coe_trans, Function.comp_apply, hΨproj, hproj]
  · rw [Diffeomorph.coe_trans, Function.comp_apply, Function.comp_apply, hΦg, hΨg]

end MonoidHom
