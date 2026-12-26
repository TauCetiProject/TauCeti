/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.RepresentationAction.CharacterVariety
public import TauCeti.LowDimTopology.Surface.Puncture.OuterAction

/-!
# The mapping class group of a punctured surface acts on its character variety

Let `S = Σ ∖ P` be a punctured surface, `x ∈ S`, and `G` a subgroup of the points of an affine
group over a topological field. All ambient mapping classes of `S` act by homeomorphisms on the
character variety of `π₁(S, x)`, compatibly with change of basepoint
(`TauCeti.instMulActionAmbientMappingClassGroupCharacterVariety`,
`Path.characterVarietyHomeomorphOfPath_ambientMappingClassGroup_smul`). This file records that the
orientation-preserving classes `Mod_{g,n}` act through
`Ψ_x : Mod_{g,n} →* Out(π₁(S, x))`, `TauCeti.PuncturedSurface.outerAction`.

## Main declarations

* `TauCeti.PuncturedSurface.characterVarietyAction`: the homomorphism from `Mod_{g,n}` to the
  homeomorphism group of the character variety.
* `TauCeti.PuncturedSurface.characterVarietyAction_mk`: a representative `f` sends `[ρ]` to
  `[ρ ∘ f_δ⁻¹]`, for any path `δ` from `x` to `f x`.
* `TauCeti.PuncturedSurface.characterVarietyHomeomorphOfPath_characterVarietyAction` and
  `TauCeti.PuncturedSurface.characterVarietyHomeomorphOfPathConnected_characterVarietyAction`:
  compatibility with the change of basepoint along a path and with the canonical one.

## References

* S. Bradlow, B. Collier, O. García-Prada, P. Gothen, A. Oliveira, *A general Cayley
  correspondence and higher Teichmüller spaces*, Ann. of Math. 200 (2024); arXiv:2101.09377v2,
  Definition 8.1.
* A. Landesman, D. Litt, *Canonical representations of surface groups*, Ann. of Math. 199 (2024),
  §1.1.
-/

public section

open scoped Manifold

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X) {x x' : S.carrier}
variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
variable {G : Subgroup (WithConv (A →ₐ[k] k))}

/-- `Mod_{g,n}` acts on the character variety through `Ψ_x`. -/
theorem coe_smul_characterVariety_eq_outerAction_smul
    (a : S.orientationPreservingCarrierMappingClasses)
    (c : CharacterVariety (FundamentalGroup S.carrier x) G) :
    (a : AmbientMappingClassGroup S.carrier) • c = S.outerAction x a • c := by
  rw [ambientMappingClassGroup_smul_characterVariety_def,
    mappingClassGroupFull_smul_characterVariety_def, outerAction_apply]

variable [TopologicalSpace k]

variable (x G) in
/-- **`Mod_{g,n}` acts by homeomorphisms on the character variety of `π₁(S, x)`**, through
`Ψ_x`. -/
noncomputable def characterVarietyAction :
    S.orientationPreservingCarrierMappingClasses →*
      (CharacterVariety (FundamentalGroup S.carrier x) G ≃ₜ
        CharacterVariety (FundamentalGroup S.carrier x) G) :=
  (CharacterVariety.outerAutHomeomorphHom _ G).comp (S.outerAction x)

/-- The homeomorphism given by a class of `Mod_{g,n}` is the action of the underlying ambient
mapping class. -/
@[simp]
theorem characterVarietyAction_apply (a : S.orientationPreservingCarrierMappingClasses)
    (c : CharacterVariety (FundamentalGroup S.carrier x) G) :
    S.characterVarietyAction x G a c = (a : AmbientMappingClassGroup S.carrier) • c := by
  rw [characterVarietyAction, MonoidHom.comp_apply, CharacterVariety.outerAutHomeomorphHom_apply,
    coe_smul_characterVariety_eq_outerAction_smul]

/-- A representative homeomorphism `f` sends `[ρ]` to `[ρ ∘ f_δ⁻¹]`, for any path `δ` from the
basepoint to its image. -/
theorem characterVarietyAction_mk (f : S.carrier ≃ₜ S.carrier)
    (hf : (QuotientGroup.mk f : AmbientMappingClassGroup S.carrier) ∈
      S.orientationPreservingCarrierMappingClasses) (δ : Path x (f x))
    (ρ : reductiveHoms (FundamentalGroup S.carrier x) G) :
    S.characterVarietyAction x G ⟨QuotientGroup.mk f, hf⟩ (.mk ρ) =
      .mk (f.homeomorphMulAutOfPath δ • ρ) := by
  rw [characterVarietyAction_apply]
  exact f.ambientMappingClassGroup_mk_smul_characterVariety_mk δ ρ

/-- **Change of basepoint** is equivariant for `Mod_{g,n}`. -/
theorem characterVarietyHomeomorphOfPath_characterVarietyAction (σ : Path x x')
    (a : S.orientationPreservingCarrierMappingClasses)
    (c : CharacterVariety (FundamentalGroup S.carrier x) G) :
    σ.characterVarietyHomeomorphOfPath G (S.characterVarietyAction x G a c) =
      S.characterVarietyAction x' G a (σ.characterVarietyHomeomorphOfPath G c) := by
  rw [characterVarietyAction_apply, characterVarietyAction_apply,
    σ.characterVarietyHomeomorphOfPath_ambientMappingClassGroup_smul]

/-- The canonical change of basepoint is equivariant for `Mod_{g,n}`. -/
theorem characterVarietyHomeomorphOfPathConnected_characterVarietyAction (x x' : S.carrier)
    (a : S.orientationPreservingCarrierMappingClasses)
    (c : CharacterVariety (FundamentalGroup S.carrier x) G) :
    characterVarietyHomeomorphOfPathConnected G x x' (S.characterVarietyAction x G a c) =
      S.characterVarietyAction x' G a (characterVarietyHomeomorphOfPathConnected G x x' c) := by
  rw [characterVarietyAction_apply, characterVarietyAction_apply,
    characterVarietyHomeomorphOfPathConnected_ambientMappingClassGroup_smul]

end TauCeti.PuncturedSurface
