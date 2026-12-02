/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.OrientationMappingClass
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Monodromy.MappingClassAction

/-!
# The outer action of the mapping class group of a punctured surface

A punctured surface `S = Σ ∖ P` is path-connected: `Σ` is connected and each puncture has
connected deleted neighbourhoods, so removing the finitely many punctures keeps it connected
(`TauCeti.HasConnectedPunctureBasis.isConnected_compl`), and a surface is locally path-connected.
So for every `x ∈ S` the outer action `Ψ_x` of ambient mapping classes on `π₁(S, x)` restricts to
the orientation-preserving mapping classes `Mod_{g,n}` of `S`
(`TauCeti.PuncturedSurface.outerAction`). A class with representative `f` acts by the outer
class of `f_δ` for any path `δ` from `x` to `f x`, and changing the basepoint along a path
carries `Ψ_x` to `Ψ_{x'}`.

This is the outer action through which `Mod_{g,n}` acts on representation classes, by
`[f] · [ρ] = [ρ ∘ Ψ_x[f]⁻¹]`, and on finite connected covers of `S` by postcomposition of the
covering projection: the monodromy class of `f ∘ p` is `Ψ_x[f] · [ρ_p]`
(`TauCeti.PuncturedSurface.monodromyClass_smul`).

## Main declarations

* `TauCeti.PuncturedSurface.isConnected_carrier`, `TauCeti.PuncturedSurface.pathConnectedSpace`:
  the punctured surface is connected and path-connected.
* `TauCeti.PuncturedSurface.outerAction`: `Ψ_x : Mod_{g,n} →* Out(π₁(S, x))`.
* `TauCeti.PuncturedSurface.outerAction_mk`: a representative acts by its induced outer
  automorphism along any path.
* `TauCeti.PuncturedSurface.outerAutMulEquivOfPath_outerAction`: compatibility with change of
  basepoint.
* `TauCeti.PuncturedSurface.smul_conjugacyClass` and
  `TauCeti.PuncturedSurface.monodromyClass_smul`: `Mod_{g,n}` acts on representation classes
  and, through monodromy, on finite connected covers by `Ψ_x`.
-/

public section

open Topology
open scoped Manifold

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- **A punctured surface is connected.** -/
theorem isConnected_carrier : IsConnected (S.carrier : Set X) :=
  have := S.connectedSpace
  S.hasConnectedPunctureBasis.isConnected_compl S.punctures.finite_toSet

/-- A punctured surface is locally path-connected, as an open subset of a surface. -/
instance locallyPathConnectedSpace : LocallyPathConnectedSpace S.carrier :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) X
  S.carrier.isOpen.locallyPathConnectedSpace

/-- A punctured surface is connected. -/
instance connectedSpace_carrier : ConnectedSpace S.carrier :=
  isConnected_iff_connectedSpace.1 S.isConnected_carrier

/-- **A punctured surface is path-connected.** -/
instance pathConnectedSpace : PathConnectedSpace S.carrier :=
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- **The outer action of `Mod_{g,n}`**, `Ψ_x : Mod_{g,n} →* Out(π₁(S, x))`: the outer action of
ambient mapping classes of the punctured surface, through ordinary isotopy classes, restricted
to the orientation-preserving classes. -/
noncomputable def outerAction (x : S.carrier) :
    S.orientationPreservingCarrierMappingClasses →* OuterAut (FundamentalGroup S.carrier x) :=
  (mappingClassOuterAction x).comp
    ((AmbientMappingClassGroup.toMappingClassGroupFull S.carrier).comp
      S.orientationPreservingCarrierMappingClasses.subtype)

/-- `Ψ_x` on `Mod_{g,n}` is the outer action of the underlying ambient mapping class. -/
theorem outerAction_apply (x : S.carrier) (a : S.orientationPreservingCarrierMappingClasses) :
    S.outerAction x a =
      mappingClassOuterAction x
        (AmbientMappingClassGroup.toMappingClassGroupFull S.carrier (a : _)) :=
  (rfl)

/-- A representative homeomorphism `f` acts by the outer class of `f_δ`, for any path `δ` from
the basepoint to its image. -/
theorem outerAction_mk (x : S.carrier) (f : S.carrier ≃ₜ S.carrier)
    (hf : (QuotientGroup.mk f : AmbientMappingClassGroup S.carrier) ∈
      S.orientationPreservingCarrierMappingClasses) (δ : Path x (f x)) :
    S.outerAction x ⟨QuotientGroup.mk f, hf⟩ = OuterAut.mk (f.homeomorphMulAutOfPath δ) := by
  rw [outerAction_apply, AmbientMappingClassGroup.toMappingClassGroupFull_mk,
    f.mappingClassOuterAction_mk δ]

/-- **Change of basepoint.** The path-independent isomorphism `Out(π₁(S, x)) ≃* Out(π₁(S, x'))`
induced by a path from `x` to `x'` carries `Ψ_x` to `Ψ_{x'}`. -/
theorem outerAutMulEquivOfPath_outerAction {x x' : S.carrier} (σ : Path x x')
    (a : S.orientationPreservingCarrierMappingClasses) :
    σ.outerAutMulEquivOfPath (S.outerAction x a) = S.outerAction x' a :=
  σ.outerAutMulEquivOfPath_mappingClassOuterAction _

/-- `Mod_{g,n}` acts on conjugacy classes of representations of `π₁(S, x)` through `Ψ_x`,
`[f] · [ρ] = [ρ ∘ Ψ_x[f]⁻¹]`. -/
theorem smul_conjugacyClass {x : S.carrier} {K : Type*} [Group K]
    (a : S.orientationPreservingCarrierMappingClasses)
    (c : MonoidHom.ConjugacyClass (FundamentalGroup S.carrier x) K) :
    (a : AmbientMappingClassGroup S.carrier) • c = S.outerAction x a • c := by
  rw [ambientMappingClassGroup_smul_def, mappingClassGroupFull_smul_def, outerAction_apply]

/-- **`Mod_{g,n}` acts on finite covers through `Ψ_x`.** The monodromy class of the cover
obtained by postcomposing the covering projection with a class of `Mod_{g,n}` is the image of the
monodromy class of the cover under `Ψ_x` of that class. -/
theorem monodromyClass_smul {x : S.carrier} {n : ℕ}
    (a : S.orientationPreservingCarrierMappingClasses)
    (C : ConnectedCoverClass (X := TopCat.of S.carrier) x n) :
    ((a : AmbientMappingClassGroup S.carrier) • C).monodromyClass =
      S.outerAction x a • C.monodromyClass :=
  ConnectedCoverClass.monodromyClass_ambientMappingClassGroup_smul _ C

end TauCeti.PuncturedSurface
