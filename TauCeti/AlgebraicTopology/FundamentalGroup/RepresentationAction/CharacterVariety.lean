/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterVariety.OuterAction
public import TauCeti.AlgebraicTopology.FundamentalGroup.RepresentationAction

/-!
# The mapping class action on character varieties of fundamental groups

Let `X` be a topological space and `G` a subgroup of the points of an affine group over a
topological field. A path `σ` from `x` to `x'` induces a homeomorphism from the character variety
of `π₁(X, x)` to that of `π₁(X, x')` (`Path.characterVarietyHomeomorphOfPath`), which does not
depend on `σ` (`Path.characterVarietyHomeomorphOfPath_eq`). For path-connected `X` these are
canonical homeomorphisms `TauCeti.characterVarietyHomeomorphOfPathConnected G x x'`, compatible with
composition, so the character variety of `X` does not depend on the basepoint.

The mapping class groups of `X`, by isotopy and by ambient isotopy, act on the character variety
by homeomorphisms through their outer action on `π₁(X, x)`. The action is compatible with the
change of basepoint, and is the restriction of the action on all conjugacy classes of
representations.

## Main declarations

* `Path.characterVarietyHomeomorphOfPath`: change of basepoint along a path.
* `TauCeti.characterVarietyHomeomorphOfPathConnected`: the canonical change of basepoint.
* `TauCeti.instMulActionMappingClassGroupFullCharacterVariety` and
  `TauCeti.instMulActionAmbientMappingClassGroupCharacterVariety`: the mapping class actions.
* `Path.characterVarietyHomeomorphOfPath_mappingClassGroupFull_smul` and
  `Path.characterVarietyHomeomorphOfPath_ambientMappingClassGroup_smul`: compatibility with the
  change of basepoint along a path, and in the same way
  `TauCeti.characterVarietyHomeomorphOfPathConnected_mappingClassGroupFull_smul` and
  `TauCeti.characterVarietyHomeomorphOfPathConnected_ambientMappingClassGroup_smul` for the
  canonical change of basepoint.

## References

* S. Bradlow, B. Collier, O. García-Prada, P. Gothen, A. Oliveira, *A general Cayley
  correspondence and higher Teichmüller spaces*, Ann. of Math. 200 (2024); arXiv:2101.09377v2,
  Definition 8.1.
* A. Landesman, D. Litt, *Canonical representations of surface groups*, Ann. of Math. 199 (2024),
  §1.1.
-/

public noncomputable section

open FundamentalGroup TauCeti

namespace Path

variable {X : Type*} [TopologicalSpace X] {x x' x'' : X}
variable {k A : Type*} [Field k] [TopologicalSpace k] [CommRing A] [HopfAlgebra k A]
variable (G : Subgroup (WithConv (A →ₐ[k] k)))

/-- **Change of basepoint**: a path from `x` to `x'` induces a homeomorphism from the character
variety of `π₁(X, x)` to that of `π₁(X, x')`. -/
def characterVarietyHomeomorphOfPath (σ : Path x x') :
    CharacterVariety (FundamentalGroup X x) G ≃ₜ CharacterVariety (FundamentalGroup X x') G :=
  CharacterVariety.congr G (fundamentalGroupMulEquivOfPath σ)

/-- On representatives, change of basepoint is precomposition with the reverse transport. -/
@[simp]
theorem characterVarietyHomeomorphOfPath_mk (σ : Path x x')
    (ρ : reductiveHoms (FundamentalGroup X x) G) :
    σ.characterVarietyHomeomorphOfPath G (.mk ρ) =
      .mk (CharacterVariety.reductiveHomsPrecomp
        (fundamentalGroupMulEquivOfPath σ).symm.toMonoidHom
        (fundamentalGroupMulEquivOfPath σ).symm.surjective ρ) :=
  CharacterVariety.congr_mk _ ρ

/-- Change of basepoint is the restriction of the change of basepoint on conjugacy classes. -/
@[simp]
theorem toConjugacyClass_characterVarietyHomeomorphOfPath (σ : Path x x')
    (c : CharacterVariety (FundamentalGroup X x) G) :
    CharacterVariety.toConjugacyClass (σ.characterVarietyHomeomorphOfPath G c) =
      σ.conjugacyClassEquivOfPath G c.toConjugacyClass := by
  rw [characterVarietyHomeomorphOfPath, CharacterVariety.toConjugacyClass_congr]
  induction c with | _ ρ
  rw [CharacterVariety.toConjugacyClass_mk, MonoidHom.ConjugacyClass.congr_conjugacyClass,
    conjugacyClassEquivOfPath_conjugacyClass]

@[simp]
theorem characterVarietyHomeomorphOfPath_refl (x : X) :
    (Path.refl x).characterVarietyHomeomorphOfPath G = Homeomorph.refl _ := by
  rw [characterVarietyHomeomorphOfPath, fundamentalGroupMulEquivOfPath_refl,
    CharacterVariety.congr_refl]

@[simp]
theorem characterVarietyHomeomorphOfPath_trans (σ : Path x x') (τ : Path x' x'') :
    (σ.trans τ).characterVarietyHomeomorphOfPath G =
      (σ.characterVarietyHomeomorphOfPath G).trans (τ.characterVarietyHomeomorphOfPath G) := by
  simp only [characterVarietyHomeomorphOfPath, fundamentalGroupMulEquivOfPath_trans,
    CharacterVariety.congr_trans]

@[simp]
theorem characterVarietyHomeomorphOfPath_symm (σ : Path x x') :
    σ.symm.characterVarietyHomeomorphOfPath G = (σ.characterVarietyHomeomorphOfPath G).symm := by
  simp only [characterVarietyHomeomorphOfPath, fundamentalGroupMulEquivOfPath_symm,
    CharacterVariety.congr_symm]

/-- **Change of basepoint does not depend on the path.** -/
theorem characterVarietyHomeomorphOfPath_eq (σ τ : Path x x') :
    σ.characterVarietyHomeomorphOfPath G = τ.characterVarietyHomeomorphOfPath G :=
  Homeomorph.ext fun c ↦ CharacterVariety.toConjugacyClass_injective <| by
    rw [toConjugacyClass_characterVarietyHomeomorphOfPath,
      toConjugacyClass_characterVarietyHomeomorphOfPath, conjugacyClassEquivOfPath_eq _ σ τ]

end Path

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x x' : X}
variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
variable {G : Subgroup (WithConv (A →ₐ[k] k))}

/-! ### The canonical change of basepoint -/

section Basepoint

variable [TopologicalSpace k]

variable (G) in
/-- For path-connected `X`, the canonical homeomorphism between the character varieties of the
fundamental groups at two basepoints. -/
def characterVarietyHomeomorphOfPathConnected (x x' : X) :
    CharacterVariety (FundamentalGroup X x) G ≃ₜ CharacterVariety (FundamentalGroup X x') G :=
  (PathConnectedSpace.somePath x x').characterVarietyHomeomorphOfPath G

/-- The canonical change of basepoint is the one along any path. -/
theorem characterVarietyHomeomorphOfPathConnected_eq (σ : Path x x') :
    characterVarietyHomeomorphOfPathConnected G x x' = σ.characterVarietyHomeomorphOfPath G :=
  Path.characterVarietyHomeomorphOfPath_eq G _ σ

@[simp]
theorem characterVarietyHomeomorphOfPathConnected_self (x : X) :
    characterVarietyHomeomorphOfPathConnected G x x = Homeomorph.refl _ := by
  rw [characterVarietyHomeomorphOfPathConnected_eq (.refl x),
    Path.characterVarietyHomeomorphOfPath_refl]

@[simp]
theorem characterVarietyHomeomorphOfPathConnected_symm (x x' : X) :
    (characterVarietyHomeomorphOfPathConnected G x x').symm =
      characterVarietyHomeomorphOfPathConnected G x' x := by
  let σ := PathConnectedSpace.somePath x x'
  rw [characterVarietyHomeomorphOfPathConnected_eq σ,
    characterVarietyHomeomorphOfPathConnected_eq σ.symm, Path.characterVarietyHomeomorphOfPath_symm]

/-- The canonical changes of basepoint compose. -/
@[simp]
theorem characterVarietyHomeomorphOfPathConnected_trans (x x' x'' : X) :
    (characterVarietyHomeomorphOfPathConnected G x x').trans
        (characterVarietyHomeomorphOfPathConnected G x' x'') =
      characterVarietyHomeomorphOfPathConnected G x x'' := by
  let σ := PathConnectedSpace.somePath x x'
  let τ := PathConnectedSpace.somePath x' x''
  rw [characterVarietyHomeomorphOfPathConnected_eq σ,
    characterVarietyHomeomorphOfPathConnected_eq τ,
    characterVarietyHomeomorphOfPathConnected_eq (σ.trans τ),
    Path.characterVarietyHomeomorphOfPath_trans]

end Basepoint

/-! ### Mapping classes up to isotopy -/

/-- The mapping class group acts on the character variety of `π₁(X, x)` through its outer action
on `π₁(X, x)`. -/
instance instMulActionMappingClassGroupFullCharacterVariety :
    MulAction (MappingClassGroupFull X) (CharacterVariety (FundamentalGroup X x) G) :=
  MulAction.compHom _ (mappingClassOuterAction x)

theorem mappingClassGroupFull_smul_characterVariety_def (a : MappingClassGroupFull X)
    (c : CharacterVariety (FundamentalGroup X x) G) :
    a • c = mappingClassOuterAction x a • c :=
  (rfl)

/-- The action of a mapping class on the character variety is the restriction of its action on
conjugacy classes of representations. -/
@[simp]
theorem toConjugacyClass_mappingClassGroupFull_smul (a : MappingClassGroupFull X)
    (c : CharacterVariety (FundamentalGroup X x) G) :
    (a • c).toConjugacyClass = a • c.toConjugacyClass := by
  rw [mappingClassGroupFull_smul_characterVariety_def,
    CharacterVariety.toConjugacyClass_outerAut_smul, mappingClassGroupFull_smul_def]

/-- A homeomorphism acts by precomposition with the inverse of the automorphism of `π₁(X, x)` that
it induces along any path from the basepoint to its image. -/
theorem _root_.Homeomorph.mappingClassGroupFull_mk_smul_characterVariety_mk (f : X ≃ₜ X)
    (δ : Path x (f x)) (ρ : reductiveHoms (FundamentalGroup X x) G) :
    MappingClassGroupFull.mk X f • CharacterVariety.mk ρ =
      .mk (f.homeomorphMulAutOfPath δ • ρ) := by
  rw [mappingClassGroupFull_smul_characterVariety_def, f.mappingClassOuterAction_mk δ]
  exact (CharacterVariety.outerAut_coe_smul _ _).trans (CharacterVariety.mulAut_smul_mk _ _)

/-- Mapping classes act on the character variety by continuous maps. -/
instance instContinuousConstSMulMappingClassGroupFullCharacterVariety [TopologicalSpace k] :
    ContinuousConstSMul (MappingClassGroupFull X)
      (CharacterVariety (FundamentalGroup X x) G) where
  continuous_const_smul a :=
    (continuous_const_smul (mappingClassOuterAction x a)).congr fun c ↦
      (mappingClassGroupFull_smul_characterVariety_def a c).symm

/-- Change of basepoint is equivariant for mapping classes. -/
theorem _root_.Path.characterVarietyHomeomorphOfPath_mappingClassGroupFull_smul
    [TopologicalSpace k] (σ : Path x x') (a : MappingClassGroupFull X)
    (c : CharacterVariety (FundamentalGroup X x) G) :
    σ.characterVarietyHomeomorphOfPath G (a • c) = a • σ.characterVarietyHomeomorphOfPath G c :=
  CharacterVariety.toConjugacyClass_injective <| by
    rw [Path.toConjugacyClass_characterVarietyHomeomorphOfPath,
      toConjugacyClass_mappingClassGroupFull_smul, toConjugacyClass_mappingClassGroupFull_smul,
      Path.toConjugacyClass_characterVarietyHomeomorphOfPath,
      Path.conjugacyClassEquivOfPath_mappingClassGroupFull_smul]

/-- The canonical change of basepoint is equivariant for mapping classes. -/
theorem characterVarietyHomeomorphOfPathConnected_mappingClassGroupFull_smul
    [TopologicalSpace k] (x x' : X) (a : MappingClassGroupFull X)
    (c : CharacterVariety (FundamentalGroup X x) G) :
    characterVarietyHomeomorphOfPathConnected G x x' (a • c) =
      a • characterVarietyHomeomorphOfPathConnected G x x' c := by
  rw [characterVarietyHomeomorphOfPathConnected_eq (PathConnectedSpace.somePath x x'),
    Path.characterVarietyHomeomorphOfPath_mappingClassGroupFull_smul]

/-! ### Mapping classes up to ambient isotopy -/

/-- Ambient mapping classes act on the character variety through their isotopy classes. -/
instance instMulActionAmbientMappingClassGroupCharacterVariety :
    MulAction (AmbientMappingClassGroup X) (CharacterVariety (FundamentalGroup X x) G) :=
  MulAction.compHom _ (AmbientMappingClassGroup.toMappingClassGroupFull X)

theorem ambientMappingClassGroup_smul_characterVariety_def (a : AmbientMappingClassGroup X)
    (c : CharacterVariety (FundamentalGroup X x) G) :
    a • c = AmbientMappingClassGroup.toMappingClassGroupFull X a • c :=
  (rfl)

/-- The action of an ambient mapping class on the character variety is the restriction of its
action on conjugacy classes of representations. -/
@[simp]
theorem toConjugacyClass_ambientMappingClassGroup_smul (a : AmbientMappingClassGroup X)
    (c : CharacterVariety (FundamentalGroup X x) G) :
    (a • c).toConjugacyClass = a • c.toConjugacyClass := by
  rw [ambientMappingClassGroup_smul_characterVariety_def,
    toConjugacyClass_mappingClassGroupFull_smul, ambientMappingClassGroup_smul_def]

/-- The ambient mapping class of a homeomorphism acts by precomposition with the inverse of the
automorphism of `π₁(X, x)` that it induces along any path from the basepoint to its image. -/
theorem _root_.Homeomorph.ambientMappingClassGroup_mk_smul_characterVariety_mk (f : X ≃ₜ X)
    (δ : Path x (f x)) (ρ : reductiveHoms (FundamentalGroup X x) G) :
    (QuotientGroup.mk f : AmbientMappingClassGroup X) • CharacterVariety.mk ρ =
      .mk (f.homeomorphMulAutOfPath δ • ρ) := by
  rw [ambientMappingClassGroup_smul_characterVariety_def,
    AmbientMappingClassGroup.toMappingClassGroupFull_mk]
  exact f.mappingClassGroupFull_mk_smul_characterVariety_mk δ ρ

/-- Ambient mapping classes act on the character variety by continuous maps. -/
instance instContinuousConstSMulAmbientMappingClassGroupCharacterVariety [TopologicalSpace k] :
    ContinuousConstSMul (AmbientMappingClassGroup X)
      (CharacterVariety (FundamentalGroup X x) G) where
  continuous_const_smul a :=
    (continuous_const_smul (AmbientMappingClassGroup.toMappingClassGroupFull X a)).congr fun c ↦
      (ambientMappingClassGroup_smul_characterVariety_def a c).symm

/-- Change of basepoint is equivariant for ambient mapping classes. -/
theorem _root_.Path.characterVarietyHomeomorphOfPath_ambientMappingClassGroup_smul
    [TopologicalSpace k] (σ : Path x x') (a : AmbientMappingClassGroup X)
    (c : CharacterVariety (FundamentalGroup X x) G) :
    σ.characterVarietyHomeomorphOfPath G (a • c) =
      a • σ.characterVarietyHomeomorphOfPath G c := by
  simp only [ambientMappingClassGroup_smul_characterVariety_def,
    σ.characterVarietyHomeomorphOfPath_mappingClassGroupFull_smul]

/-- The canonical change of basepoint is equivariant for ambient mapping classes. -/
theorem characterVarietyHomeomorphOfPathConnected_ambientMappingClassGroup_smul
    [TopologicalSpace k] (x x' : X) (a : AmbientMappingClassGroup X)
    (c : CharacterVariety (FundamentalGroup X x) G) :
    characterVarietyHomeomorphOfPathConnected G x x' (a • c) =
      a • characterVarietyHomeomorphOfPathConnected G x x' c := by
  rw [characterVarietyHomeomorphOfPathConnected_eq (PathConnectedSpace.somePath x x'),
    Path.characterVarietyHomeomorphOfPath_ambientMappingClassGroup_smul]

end TauCeti
