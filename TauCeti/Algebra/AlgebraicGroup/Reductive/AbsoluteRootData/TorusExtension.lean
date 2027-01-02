/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.FundamentalGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.ZExtension
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Extension
public import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
public import TauCeti.LinearAlgebra.RootSystem.Sublattice
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Normal
import TauCeti.Algebra.AlgebraicGroup.Reductive.TorusQuotient
import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Exact
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# Absolute root data of the quotient by a central torus

Let `Gt → G` be a faithfully flat homomorphism of affine groups over a field `k` whose kernel `Z` is
a torus, with `Gt` reductive. For instance, this can be a z-extension. Then `Z` is central and `G`
is reductive. The maximal tori of `Gt` are the inverse images of those of `G`. Let `Tt` be the
inverse image of `T`. This file compares the absolute root data of the two groups.

* An absolute root datum `D` of `Gt` with torus `Tt` descends to one of `G` with torus `T`. The
  weights `X^*(T)` form a sublattice of `X^*(Tt)` which contains the roots, and the coroots are
  restricted to it. The base is the same.
* The sequence `0 → X_*(Z) → X_*(Tt) → X_*(T) → 0` is exact, its maps commute with the action of the
  absolute Galois group, and `X_*(Tt) → X_*(T)` maps the coroots of `Gt` bijectively onto those
  of `G`.
* Hence the sequence `0 → X_*(Z) → π₁(Gt) → π₁(G) → 0` of algebraic fundamental groups is exact, and
  its maps commute with the Galois actions. The map `X_*(Z) → π₁(Gt)` is injective because no
  nonzero combination of coroots is killed by all roots.

The comparison holds for all absolute root data of `Gt` and `G` with tori `Tt` and `T`, and not only
for the descended one. In Hopf coordinates arrows reverse: `Gt → G` is a morphism
`f : O(G) ⟶ O(Gt)`, and `Tt` is the inverse image of `T` if the Hopf ideal of `T` extends to that
of `Tt`.

## Main definitions

* `TauCeti.AbsoluteRootData.descend`: the absolute root datum of `G` given by one of `Gt`, with its
  morphism `TauCeti.AbsoluteRootData.descendHom` to that of `Gt`.
* `TauCeti.AbsoluteRootData.torusExtensionHom`: the morphism of root data given by `Tt → T`.
* `TauCeti.AbsoluteRootData.torusExtensionFundamentalGroupMap`: the map `π₁(Gt) → π₁(G)`.
* `TauCeti.AbsoluteRootData.extensionKernelToFundamentalGroup`: the map `X_*(Z) → π₁(Gt)`.

## Main results

* `TauCeti.AbsoluteRootData.cocharacterMap_shortExact`: the exact sequence of cocharacters.
* `TauCeti.AbsoluteRootData.bijOn_cocharacterMap_range_coroot`: the bijection between the coroots.
* `TauCeti.AbsoluteRootData.extensionKernelToFundamentalGroup_injective`,
  `TauCeti.AbsoluteRootData.exact_extensionKernelToFundamentalGroup` and
  `TauCeti.AbsoluteRootData.torusExtensionFundamentalGroupMap_surjective`: the exact sequence of
  algebraic fundamental groups.
* `TauCeti.AbsoluteRootData.extensionKernelToFundamentalGroup_cocharacterGaloisRepresentation` and
  `TauCeti.AbsoluteRootData.torusExtensionFundamentalGroupMap_fundamentalGroupRepresentation`: its
  maps commute with the Galois actions.
* `TauCeti.IsZExtension.exists_cocharacterMap_torusMap_eq`: for a z-extension, invariant
  cocharacters lift to invariant cocharacters.

## References

* R. E. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982),
  785–806, §1.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 17, 19 and 21.
-/

public section

open CategoryTheory RootPairing

namespace TauCeti

universe u

variable {k : Type u} [Field k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

namespace AbsoluteRootData

variable
  (hf : f.hom.hom.toAlgHom.toRingHom.FaithfullyFlat)
  (hker : torusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom)))
  (D : AbsoluteRootData K ι X Y) {J : HopfIdeal k H.obj} (hJ : J.map f.hom.hom = D.torus)

/-! ### Descent of an absolute root datum -/

section Descent

include hf hJ in
/-- The torus of `G` cut out by `J` splits over the splitting field of `D`, as a quotient of the
torus of `D`. -/
theorem split_of_map_eq : splitTorusCommHopfAlgProperty D.splittingField
    (FiniteTypeCommHopfAlgCat.baseChange (K := D.splittingField)
      (FiniteTypeCommHopfAlgCat.quotient H J)) :=
  D.split.of_injective (ObjectProperty.homMk (CommHopfAlgCat.baseChangeMap (K := D.splittingField)
      (CommHopfAlgCat.quotientMap J D.torus f.hom hJ.le)))
    (CommHopfAlgCat.baseChangeMap_injective _
      (CommHopfAlgCat.isShortExact_quotientMap_of_map_eq hf hJ).faithfullyFlat.injective)

include hf hker hJ in
/-- The closed subgroup of `G` whose inverse image is the torus of `D` is a torus which is maximal
over the algebraic closure. -/
theorem isMaximalTorus_baseChange_of_map_eq :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) J) :=
  (HopfIdeal.isMaximalTorus_baseChange_map_iff hf hker (AlgebraicClosure k)).mp
    (hJ ▸ D.isMaximalTorus_baseChange)

/-- **The pullback of characters** along `Tt → T`, with values in the weights of `D`. Here `T` is
the closed subgroup of `G` cut out by `J`, and `Tt` is the torus of `D`. -/
noncomputable def characterPullback (hJ : J.map f.hom.hom ≤ D.torus) :
    CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj J) →ₗ[ℤ] X :=
  D.characterEquiv.symm.toLinearMap ∘ₗ
    CommHopfAlgCat.additiveCharacterMap (CommHopfAlgCat.quotientMap J D.torus f.hom hJ)

/-- The character of the pullback of `χ` is the pullback of `χ` along `Tt → T`. -/
@[simp]
theorem characterEquiv_characterPullback (hJ : J.map f.hom.hom ≤ D.torus) (χ) :
    D.characterEquiv (D.characterPullback hJ χ) =
      CommHopfAlgCat.additiveCharacterMap (CommHopfAlgCat.quotientMap J D.torus f.hom hJ) χ := by
  simp [characterPullback]

include hf in
/-- The pullback of characters `X^*(T) → X` is injective, because `Tt → T` is surjective. -/
theorem characterPullback_injective : Function.Injective (D.characterPullback hJ.le) :=
  fun χ ψ h ↦ Additive.toMul.injective <|
    HopfIdeal.geometricCharacterMap_quotientMap_injective hf hJ <| by
      simpa using congrArg (fun x ↦ (D.characterEquiv x).toMul) h

include hf hker in
/-- **The absolute roots of `Tt` are the pullbacks of those of `T`**, as sets of characters. -/
theorem image_absoluteRoots_of_map_eq :
    CommHopfAlgCat.additiveCharacterMap (CommHopfAlgCat.quotientMap J D.torus f.hom hJ.le) ''
      J.absoluteRoots
        (D.isMaximalTorus_baseChange_of_map_eq hf hker hJ).of_baseChange_of_isAlgebraic.torus =
      D.torus.absoluteRoots D.isTorus := by
  have hsmooth : Algebra.Smooth k (CommHopfAlgCat.quotient K.obj
    (CommHopfAlgCat.kernelHopfIdeal f.hom)) := (smoothCommHopfAlgProperty_iff _).1 (hker.smooth k _)
  -- The kernel is central, as a normal torus in a connected smooth group.
  have := D.reductive.smooth
  exact HopfIdeal.image_absoluteRoots_of_isShortExact _ D.isTorus hJ.le
    (HopfIdeal.geometricCharacterMap_quotientMap_injective hf hJ)
    (CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f.hom hf)
    ((CommHopfAlgCat.isNormal_kernelHopfIdeal f.hom).isCentral_of_multiplicativeType
      D.reductive.geometricallyConnected (hker.multiplicativeType k _))

include hf hker in
/-- Every root of `D` is the pullback of a character of `T`. -/
theorem exists_characterPullback_eq_root (i : ι) :
    ∃ χ, D.characterPullback hJ.le χ = D.rootDatum.root i := by
  obtain ⟨χ, -, h⟩ := (D.image_absoluteRoots_of_map_eq hf hker hJ).ge
    (D.mem_absoluteRoots_iff.mpr ⟨i, rfl⟩)
  exact ⟨χ, D.characterEquiv.injective (by rw [characterEquiv_characterPullback, h])⟩

include hf hker in
/-- A character of `T` is an absolute root exactly when its pullback is a root of `D`. -/
theorem mem_absoluteRoots_iff_characterPullback
    {χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj J)} :
    χ ∈ J.absoluteRoots
        (D.isMaximalTorus_baseChange_of_map_eq hf hker hJ).of_baseChange_of_isAlgebraic.torus ↔
      ∃ i, D.rootDatum.root i = D.characterPullback hJ.le χ := by
  have hinj : Function.Injective (CommHopfAlgCat.additiveCharacterMap
      (CommHopfAlgCat.quotientMap J D.torus f.hom hJ.le)) := fun χ ψ h ↦
    D.characterPullback_injective hf hJ (D.characterEquiv.injective (by simpa using h))
  rw [← hinj.mem_set_image, D.image_absoluteRoots_of_map_eq hf hker hJ, D.mem_absoluteRoots_iff]
  simp only [← characterEquiv_characterPullback, D.characterEquiv.injective.eq_iff]

include hf hker in
/-- An automorphism of `X^*(T)` whose pullback is the reflection of `D` in a root belongs to the
absolute Weyl group of `T`. -/
theorem exists_mem_absoluteWeylGroup_of_characterPullback {i : ι}
    {r : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj J) ≃ₗ[ℤ]
      CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj J)}
    (hr : ∀ χ, D.characterPullback hJ.le (r χ) =
      D.rootDatum.reflection i (D.characterPullback hJ.le χ)) :
    ∃ w ∈ J.absoluteWeylGroup
        (D.isMaximalTorus_baseChange_of_map_eq hf hker hJ).of_baseChange_of_isAlgebraic.torus,
      ∀ χ, (r χ).toMul = w χ.toMul := by
  obtain ⟨w, hw, h⟩ := D.exists_reflection i
  refine ⟨MulEquiv.toAdditive.symm r.toAddEquiv,
    HopfIdeal.mem_absoluteWeylGroup_of_comp_eq _ D.isTorus hJ.le
      (HopfIdeal.geometricCharacterMap_quotientMap_injective hf hJ) hw fun χ ↦ ?_,
    fun χ ↦ by simp⟩
  have hχ := h (D.characterPullback hJ.le (.ofMul χ))
  rw [← hr] at hχ
  simpa using hχ

/-- **The absolute root datum of a quotient by a torus.** Let `Gt → G` be a faithfully flat
homomorphism with coordinate map `f` whose kernel is a torus, let `D` be an absolute root datum of
`Gt` with torus `Tt`, and let `J` cut out the closed subgroup `T` of `G` with inverse image `Tt`.
Such a `T` exists by `TauCeti.HopfIdeal.IsMaximalTorus.map_comap`. This is the absolute root datum
of `G` with torus `T`. Its weights are the characters of `T`, its roots pull back to the roots of
`D`, and its coroots are the restrictions of the coroots of `D`. The base and the splitting field
are those of `D`. The group `G` is reductive because `Gt` is. -/
@[expose]
noncomputable def descend : AbsoluteRootData H ι
    (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj J))
    (Module.Dual ℤ
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj J))) :=
  have hT := D.isMaximalTorus_baseChange_of_map_eq hf hker hJ
  have hinj := D.characterPullback_injective hf hJ
  have hroot := fun i ↦ (D.exists_characterPullback_eq_root hf hker hJ i).choose_spec
  have := D.finite_index
  have := hT.of_baseChange_of_isAlgebraic.torus.hasUniqueDiv_additiveCharacterGroup
  have := hT.of_baseChange_of_isAlgebraic.torus.isReflexive_additiveCharacterGroup
  { reductive := by
      exact .of_isShortExact_of_torus
        (N := FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom))
        (CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f.hom hf) D.reductive hker
    torus := J
    isMaximalTorus_baseChange := hT
    rootDatum := D.rootDatum.comapWeight _ hinj _ hroot
    isReduced := inferInstance
    base := D.base.mapOfPairingIn (.refl ι) (by simp)
    characterEquiv := .refl ℤ _
    image_range_root := Set.ext fun χ ↦ by
      refine Iff.trans ?_ (D.mem_absoluteRoots_iff_characterPullback hf hker hJ).symm
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by rw [LinearEquiv.refl_apply, comapWeight_root, hroot]⟩
      · rintro ⟨i, hi⟩
        exact ⟨_, ⟨i, rfl⟩, hinj (by rw [LinearEquiv.refl_apply, comapWeight_root, hroot, hi])⟩
    exists_reflection i := by
      simpa only [LinearEquiv.refl_apply] using
        D.exists_mem_absoluteWeylGroup_of_characterPullback hf hker hJ
          (by simpa only [comapWeightHom_weightMap, comapWeightHom_indexEquiv, Equiv.refl_apply]
            using (D.rootDatum.comapWeightHom _ hinj _ hroot).weightMap_reflection i)
    splittingField := D.splittingField
    split := D.split_of_map_eq hf hJ }

/-- The torus of the descended absolute root datum is the given one. -/
@[simp]
theorem torus_descend : (D.descend hf hker hJ).torus = J := (rfl)

/-- The descended absolute root datum has the same splitting field. -/
@[simp]
theorem splittingField_descend :
    (D.descend hf hker hJ).splittingField = D.splittingField := (rfl)

/-- The weights of the descended absolute root datum are the characters of its torus. -/
@[simp]
theorem characterEquiv_descend :
    (D.descend hf hker hJ).characterEquiv = .refl ℤ _ := (rfl)

/-- The descended absolute root datum has the same simple roots. -/
@[simp]
theorem support_base_descend :
    (D.descend hf hker hJ).base.support = D.base.support :=
  have := D.finite_index
  (Base.support_mapOfPairingIn ..).trans (by ext; simp)

/-- The morphism of root data from the descended absolute root datum to `D`. On weights it is the
pullback of characters along `Tt → T`. -/
noncomputable def descendHom : (D.descend hf hker hJ).rootDatum.Hom D.rootDatum :=
  have hT := (D.isMaximalTorus_baseChange_of_map_eq hf hker hJ).of_baseChange_of_isAlgebraic.torus
  have := hT.hasUniqueDiv_additiveCharacterGroup
  have := hT.isReflexive_additiveCharacterGroup
  have := D.finite_index
  -- The root datum of `descend` is `comapWeight` by definition.
  D.rootDatum.comapWeightHom _ (D.characterPullback_injective hf hJ) _
    fun i ↦ (D.exists_characterPullback_eq_root hf hker hJ i).choose_spec

/-- The components of `descendHom`, which are those of `RootPairing.comapWeightHom`. -/
private theorem descendHom_spec :
    (D.descendHom hf hker hJ).weightMap = D.characterPullback hJ.le ∧
      (D.descendHom hf hker hJ).coweightMap =
        (D.characterPullback hJ.le).dualMap ∘ₗ D.rootDatum.toLinearMap.flip ∧
      (D.descendHom hf hker hJ).indexEquiv = .refl ι :=
  have hT := (D.isMaximalTorus_baseChange_of_map_eq hf hker hJ).of_baseChange_of_isAlgebraic.torus
  have := hT.hasUniqueDiv_additiveCharacterGroup
  have := hT.isReflexive_additiveCharacterGroup
  have := D.finite_index
  ⟨comapWeightHom_weightMap .., comapWeightHom_coweightMap .., comapWeightHom_indexEquiv ..⟩

/-- The morphism from the descended root datum to `D` is the pullback of characters on weights. -/
@[simp]
theorem descendHom_weightMap :
    (D.descendHom hf hker hJ).weightMap = D.characterPullback hJ.le :=
  (D.descendHom_spec hf hker hJ).1

/-- The morphism from the descended root datum to `D` restricts coweights, as linear forms on the
characters of `Tt`, to the characters of `T`. -/
@[simp]
theorem descendHom_coweightMap : (D.descendHom hf hker hJ).coweightMap =
    (D.characterPullback hJ.le).dualMap ∘ₗ D.rootDatum.toLinearMap.flip :=
  (D.descendHom_spec hf hker hJ).2.1

/-- The descended root datum has the same index set as `D`. -/
@[simp]
theorem descendHom_indexEquiv : (D.descendHom hf hker hJ).indexEquiv = .refl ι :=
  (D.descendHom_spec hf hker hJ).2.2

/-- The roots of the descended absolute root datum pull back to those of `D`. -/
@[simp]
theorem characterPullback_root_descend (i : ι) :
    D.characterPullback hJ.le ((D.descend hf hker hJ).rootDatum.root i) =
      D.rootDatum.root i := by
  simpa using (D.descendHom hf hker hJ).root_weightMap_apply _ _ i

/-- The coroots of the descended absolute root datum are those of `D`, as linear forms on the
characters of `Tt`, restricted to the characters of `T`. -/
@[simp]
theorem coroot_descend (i : ι) :
    (D.descend hf hker hJ).rootDatum.coroot i =
      D.rootDatum.coroot' i ∘ₗ D.characterPullback hJ.le := by
  have h := (D.descendHom hf hker hJ).coroot_coweightMap_apply _ _ i
  rw [descendHom_indexEquiv, descendHom_coweightMap] at h
  exact h.symm

end Descent

/-! ### The morphism of root data, cocharacters and coroots -/

section Hom

variable {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] (D' : AbsoluteRootData H ι' X' Y')
  (h : D'.torus.map f.hom.hom = D.torus)

/-- The coordinate map of the homomorphism `Tt → T` between the tori of absolute root data of `Gt`
and `G` given by a homomorphism `Gt → G` which maps `Tt` to `T`. -/
noncomputable def torusMap (h : D'.torus.map f.hom.hom ≤ D.torus) : D'.torusObj ⟶ D.torusObj :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (CommHopfAlgCat.quotientMap D'.torus D.torus f.hom h))

/-- The Hopf algebra morphism underlying `Tt → T` is the one induced by `f` on the quotients. -/
@[simp]
theorem hom_hom_torusMap (h : D'.torus.map f.hom.hom ≤ D.torus) :
    (D.torusMap D' h).hom.hom = CommHopfAlgCat.quotientMap D'.torus D.torus f.hom h :=
  (rfl)

include hf hker in
/-- The pullback of characters is the weight map of a morphism of root data. -/
private theorem exists_hom_of_torus_map_eq :
    ∃ φ : D'.rootDatum.Hom D.rootDatum, ∀ x, D.characterEquiv (φ.weightMap x) =
      CommHopfAlgCat.additiveCharacterMap (CommHopfAlgCat.quotientMap D'.torus D.torus f.hom h.le)
        (D'.characterEquiv x) := by
  let E := D.descend hf hker h
  obtain ⟨g, hg⟩ := exists_characterMulEquiv_weightEquiv_eq (D := D') (D' := E) (e := .refl _)
    (u := .refl _) (HopfIdeal.isCharacterConjugation_self_iff.mpr (one_mem _))
  refine ⟨(D.descendHom hf hker h).comp g.toHom, fun x ↦ ?_⟩
  have hx : g.toHom.weightMap x = D'.characterEquiv x :=
    (LinearEquiv.congr_fun (D.characterEquiv_descend hf hker h) _).symm.trans <|
      Additive.toMul.injective ((D'.characterMulEquiv_eq_iff E).mp hg x)
  rw [← characterEquiv_characterPullback, ← hx]
  simp

/-- **The morphism of root data of a quotient by a torus.** Let `Gt → G` be a faithfully flat
homomorphism whose kernel is a torus, and let `D` and `D'` be absolute root data of `Gt` and `G`
such that the torus `Tt` of `D` is the inverse image of the torus `T` of `D'`. This is the morphism
from the root datum of `D'` to that of `D` whose weight map is the pullback of characters
`X^*(T) → X^*(Tt)`, and whose coweight map is `X_*(Tt) → X_*(T)`. -/
noncomputable def torusExtensionHom : D'.rootDatum.Hom D.rootDatum :=
  (D.exists_hom_of_torus_map_eq hf hker D' h).choose

/-- On weights, the morphism of root data is the pullback of characters along `Tt → T`. -/
@[simp]
theorem characterEquiv_torusExtensionHom_weightMap (x : X') :
    D.characterEquiv ((D.torusExtensionHom hf hker D' h).weightMap x) =
      CommHopfAlgCat.additiveCharacterMap (CommHopfAlgCat.quotientMap D'.torus D.torus f.hom h.le)
        (D'.characterEquiv x) :=
  (D.exists_hom_of_torus_map_eq hf hker D' h).choose_spec x

/-- **On coweights, the morphism of root data is the map `X_*(Tt) → X_*(T)`** given by `Tt → T`. -/
@[simp]
theorem cocharacterEquiv_torusExtensionHom_coweightMap (y : Y) :
    D'.cocharacterEquiv ((D.torusExtensionHom hf hker D' h).coweightMap y) =
      MultiplicativeTypeCommHopfAlgCat.cocharacterMap
        (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.torusMap D' h.le))
        (D.cocharacterEquiv y) := by
  refine MultiplicativeTypeCommHopfAlgCat.cocharacterLattice_ext fun χ ↦ ?_
  obtain ⟨x, rfl⟩ := D'.characterEquiv.surjective χ
  set φ := D.torusExtensionHom hf hker D' h
  -- The goal is about the characters of `D'.torusObj`, which are those of the quotient by
  -- `D'.torus` only after unfolding `torusObj`, so rewriting with these equations fails.
  calc _ = D'.rootDatum.toLinearMap x (φ.coweightMap y) :=
        D'.cocharacterLatticeLinearEquivDual_cocharacterEquiv x _
    _ = D.rootDatum.toLinearMap (φ.weightMap x) y :=
        (LinearMap.congr_fun (φ.weight_coweight_transpose_apply _ _ y) x).symm
    _ = _ := (D.cocharacterLatticeLinearEquivDual_cocharacterEquiv _ y).symm
    _ = _ := congrArg _ (D.characterEquiv_torusExtensionHom_weightMap hf hker D' h x)
    _ = _ := .symm <|
        MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual_cocharacterMap_apply
          (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.torusMap D' h.le)) _ _

/-- The morphism of root data commutes with the Galois actions on the weights. -/
theorem torusExtensionHom_weightMap_torusGaloisAction_smul (σ : Field.absoluteGaloisGroup k)
    (x : X') :
    (D.torusExtensionHom hf hker D' h).weightMap (D'.torusGaloisAction σ • x) =
      D.torusGaloisAction σ • (D.torusExtensionHom hf hker D' h).weightMap x := by
  refine D.characterEquiv.injective ?_
  rw [characterEquiv_torusExtensionHom_weightMap, characterEquiv_torusGaloisAction_smul,
    characterEquiv_torusGaloisAction_smul, CommHopfAlgCat.additiveCharacterMap_smul,
    characterEquiv_torusExtensionHom_weightMap]

/-- The coordinate map of the inclusion of the kernel `Z` of `Gt → G` into the torus `Tt` of `D`. -/
noncomputable def extensionKernelι : D.torusObj ⟶ .ofKernel hker :=
  ObjectProperty.homMk (ObjectProperty.homMk (CommHopfAlgCat.liftQuotient D.torus
    (CommHopfAlgCat.mkQuotient K.obj (CommHopfAlgCat.kernelHopfIdeal f.hom))
    (CommHopfAlgCat.le_ker_mkQuotient_kernelHopfIdeal_of_le_map
      (D.isMaximalTorus.map_comap hf hker).ge)))

/-- The Hopf algebra morphism underlying `Z → Tt` is the factorization of the coordinate map of
`Z → Gt` through the coordinate ring of `Tt`. -/
@[simp]
theorem hom_hom_extensionKernelι :
    (D.extensionKernelι hf hker).hom.hom = CommHopfAlgCat.liftQuotient D.torus
      (CommHopfAlgCat.mkQuotient K.obj (CommHopfAlgCat.kernelHopfIdeal f.hom))
      (CommHopfAlgCat.le_ker_mkQuotient_kernelHopfIdeal_of_le_map
        (D.isMaximalTorus.map_comap hf hker).ge) :=
  (rfl)

/-- **The maximal tori form a short exact sequence** `1 → Z → Tt → T → 1`. -/
theorem isShortExact_torusMap_extensionKernelι :
    CommHopfAlgCat.IsShortExact (D.torusMap D' h.le).hom.hom
      (D.extensionKernelι hf hker).hom.hom := by
  rw [hom_hom_torusMap, hom_hom_extensionKernelι]
  exact CommHopfAlgCat.isShortExact_quotientMap_of_map_eq hf h

include h in
/-- **The sequence `0 → X_*(Z) → X_*(Tt) → X_*(T) → 0` is exact.** Its maps commute with the Galois
actions by `TauCeti.MultiplicativeTypeCommHopfAlgCat.cocharacterMap_smul`; see
`TauCeti.TorusCommHopfAlgCat.cocharacterDiscreteShortExact` for the exact sequence of Galois
modules. -/
theorem cocharacterMap_shortExact :
    Function.Injective (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
        (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.extensionKernelι hf hker))) ∧
      Function.Exact (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
        (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.extensionKernelι hf hker)))
        (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
          (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.torusMap D' h.le))) ∧
      Function.Surjective (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
        (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.torusMap D' h.le))) :=
  (TorusCommHopfAlgCat.isShortExact_iff_cocharacterMap _ _).mp
    (D.isShortExact_torusMap_extensionKernelι hf hker D' h)

/-- The morphism of root data is surjective on coweights. -/
theorem torusExtensionHom_coweightMap_surjective :
    Function.Surjective (D.torusExtensionHom hf hker D' h).coweightMap := fun y ↦ by
  obtain ⟨z, hz⟩ := (D.cocharacterMap_shortExact hf hker D' h).2.2 (D'.cocharacterEquiv y)
  obtain ⟨z, rfl⟩ := D.cocharacterEquiv.surjective z
  exact ⟨z, D'.cocharacterEquiv.injective (by
    rw [cocharacterEquiv_torusExtensionHom_coweightMap, hz])⟩

include hf hker h in
/-- **The map `X_*(Tt) → X_*(T)` sends the coroots of `Gt` bijectively onto those of `G`.** -/
theorem bijOn_cocharacterMap_range_coroot :
    Set.BijOn (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
        (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.torusMap D' h.le)))
      (Set.range fun i ↦ D.cocharacterEquiv (D.rootDatum.coroot i))
      (Set.range fun i ↦ D'.cocharacterEquiv (D'.rootDatum.coroot i)) := by
  have hmap (i : ι) : MultiplicativeTypeCommHopfAlgCat.cocharacterMap
      (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.torusMap D' h.le))
        (D.cocharacterEquiv (D.rootDatum.coroot i)) = D'.cocharacterEquiv
          (D'.rootDatum.coroot ((D.torusExtensionHom hf hker D' h).indexEquiv.symm i)) := by
    rw [← cocharacterEquiv_torusExtensionHom_coweightMap hf hker, Hom.coroot_coweightMap_apply]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, (hmap i).symm⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    simp only [hmap, EmbeddingLike.apply_eq_iff_eq] at hij
    rw [hij]
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨(D.torusExtensionHom hf hker D' h).indexEquiv i, rfl⟩, by rw [hmap]; simp⟩

/-! ### The algebraic fundamental groups -/

/-- **The map `π₁(Gt) → π₁(G)`** of algebraic fundamental groups given by a quotient by a torus. -/
noncomputable def torusExtensionFundamentalGroupMap :
    D.fundamentalGroup →ₗ[ℤ] D'.fundamentalGroup :=
  (D.torusExtensionHom hf hker D' h).fundamentalGroupMap

/-- The map `π₁(Gt) → π₁(G)` is the one induced by the morphism of root data. -/
theorem torusExtensionFundamentalGroupMap_eq : D.torusExtensionFundamentalGroupMap hf hker D' h =
    (D.torusExtensionHom hf hker D' h).fundamentalGroupMap :=
  (rfl)

/-- The map `π₁(Gt) → π₁(G)` sends the class of a coweight to the class of its image. -/
@[simp]
theorem torusExtensionFundamentalGroupMap_mk (y : Y) :
    D.torusExtensionFundamentalGroupMap hf hker D' h (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((D.torusExtensionHom hf hker D' h).coweightMap y) := by
  rw [torusExtensionFundamentalGroupMap_eq, Hom.fundamentalGroupMap_mk]

/-- The map `π₁(Gt) → π₁(G)` is induced by the map `X_*(Tt) → X_*(T)`. -/
@[simp]
theorem torusExtensionFundamentalGroupMap_cocharacterToFundamentalGroup (y) :
    D.torusExtensionFundamentalGroupMap hf hker D' h (D.cocharacterToFundamentalGroup y) =
      D'.cocharacterToFundamentalGroup (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
        (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.torusMap D' h.le)) y) := by
  obtain ⟨y, rfl⟩ := D.cocharacterEquiv.surjective y
  rw [← cocharacterEquiv_torusExtensionHom_coweightMap hf hker,
    cocharacterToFundamentalGroup_cocharacterEquiv, cocharacterToFundamentalGroup_cocharacterEquiv,
    torusExtensionFundamentalGroupMap_mk]

/-- The map `π₁(Gt) → π₁(G)` is surjective. -/
theorem torusExtensionFundamentalGroupMap_surjective :
    Function.Surjective (D.torusExtensionFundamentalGroupMap hf hker D' h) :=
  (D.torusExtensionHom hf hker D' h).fundamentalGroupMap_surjective
    (D.torusExtensionHom_coweightMap_surjective hf hker D' h)

/-- **The map `π₁(Gt) → π₁(G)` commutes with the Galois actions.** -/
theorem torusExtensionFundamentalGroupMap_fundamentalGroupRepresentation
    (σ : Field.absoluteGaloisGroup k) (c : D.fundamentalGroup) :
    D.torusExtensionFundamentalGroupMap hf hker D' h (D.fundamentalGroupRepresentation σ c) =
      D'.fundamentalGroupRepresentation σ (D.torusExtensionFundamentalGroupMap hf hker D' h c) := by
  rw [fundamentalGroupRepresentation_def, fundamentalGroupRepresentation_def]
  exact (D.torusExtensionHom hf hker D' h).fundamentalGroupMap_fundamentalGroupRepresentation
    (D.torusExtensionHom_weightMap_torusGaloisAction_smul hf hker D' h σ) c

/-- **The map `X_*(Z) → π₁(Gt)`**, for the kernel `Z` of `Gt → G`: the class of a cocharacter of
`Z`, regarded as a cocharacter of `Tt`. -/
noncomputable def extensionKernelToFundamentalGroup :
    MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (TorusCommHopfAlgCat.ofKernel hker).toMultiplicativeTypeCommHopfAlgCat →ₗ[ℤ] D.fundamentalGroup :=
  D.cocharacterToFundamentalGroup ∘ₗ MultiplicativeTypeCommHopfAlgCat.cocharacterMap
    (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.extensionKernelι hf hker))

/-- The map `X_*(Z) → π₁(Gt)` is the map `X_*(Z) → X_*(Tt)` followed by the projection. -/
@[simp]
theorem extensionKernelToFundamentalGroup_apply (y) :
    D.extensionKernelToFundamentalGroup hf hker y =
      D.cocharacterToFundamentalGroup (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
        (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.extensionKernelι hf hker)) y) :=
  (rfl)

/-- The map `X_*(Z) → π₁(Gt)` in terms of the coweights of `D`. -/
private theorem extensionKernelToFundamentalGroup_eq : D.extensionKernelToFundamentalGroup hf hker =
    (D.rootDatum.corootSpan ℤ).mkQ ∘ₗ D.cocharacterEquiv.symm.toLinearMap ∘ₗ
      MultiplicativeTypeCommHopfAlgCat.cocharacterMap
        (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.extensionKernelι hf hker)) :=
  LinearMap.ext fun y ↦ by
    obtain ⟨z, hz⟩ := D.cocharacterEquiv.surjective (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
      (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.extensionKernelι hf hker)) y)
    simp [extensionKernelToFundamentalGroup_apply, ← hz]

/-- The cocharacters of `Z`, as coweights of `D`, are the kernel of the coweight map. -/
private theorem exact_coweightMap : Function.Exact
    (D.cocharacterEquiv.symm.toLinearMap ∘ₗ MultiplicativeTypeCommHopfAlgCat.cocharacterMap
      (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.extensionKernelι hf hker)))
    (D.torusExtensionHom hf hker D' h).coweightMap := fun y ↦ by
  have hex := (D.cocharacterMap_shortExact hf hker D' h).2.1 (D.cocharacterEquiv y)
  rw [← D.cocharacterEquiv_torusExtensionHom_coweightMap hf hker D' h,
    LinearEquiv.map_eq_zero_iff] at hex
  rw [hex]
  simp [LinearEquiv.symm_apply_eq]

/-- **The sequence `X_*(Z) → π₁(Gt) → π₁(G)` is exact.** -/
theorem exact_extensionKernelToFundamentalGroup :
    Function.Exact (D.extensionKernelToFundamentalGroup hf hker)
      (D.torusExtensionFundamentalGroupMap hf hker D' h) := by
  rw [extensionKernelToFundamentalGroup_eq]
  exact (D.torusExtensionHom hf hker D' h).exact_mkQ_comp_fundamentalGroupMap
    (D.exact_coweightMap hf hker D' h)

/-- **The map `X_*(Z) → π₁(Gt)` is injective**: every root vanishes on the cocharacters of the
central torus `Z`, and a combination of coroots on which every root vanishes is zero. -/
theorem extensionKernelToFundamentalGroup_injective :
    Function.Injective (D.extensionKernelToFundamentalGroup hf hker) := by
  have := D.finite_index
  have := D.module_free
  have : Module.IsReflexive ℤ Y := .of_isPerfPair D.rootDatum.flip.toLinearMap
  have : HasUniqueDiv Y := .of_isTorsionFree ℤ Y
  let D' := D.descend hf hker (D.isMaximalTorus.map_comap hf hker)
  have h : D'.torus.map f.hom.hom = D.torus := D.isMaximalTorus.map_comap hf hker
  rw [extensionKernelToFundamentalGroup_eq]
  exact (D.torusExtensionHom hf hker D' h).mkQ_comp_injective
    (D.cocharacterEquiv.symm.injective.comp (D.cocharacterMap_shortExact hf hker D' h).1)
    (D.exact_coweightMap hf hker D' h).apply_apply_eq_zero

/-- The map `X_*(Z) → π₁(Gt)` commutes with the Galois actions. -/
theorem extensionKernelToFundamentalGroup_cocharacterGaloisRepresentation
    (σ : Field.absoluteGaloisGroup k) (y) :
    D.extensionKernelToFundamentalGroup hf hker
        (MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation _ σ y) =
      D.fundamentalGroupRepresentation σ (D.extensionKernelToFundamentalGroup hf hker y) := by
  rw [extensionKernelToFundamentalGroup_apply, MultiplicativeTypeCommHopfAlgCat.cocharacterMap_smul,
    cocharacterToFundamentalGroup_cocharacterGaloisRepresentation,
    extensionKernelToFundamentalGroup_apply]

end Hom

end AbsoluteRootData

/-! ### z-extensions -/

namespace IsZExtension

/-- **Lifting invariant cocharacters along a z-extension.** Let `Gt → G` be a z-extension, and let
`D` and `D'` be absolute root data of `Gt` and `G` such that the torus `Tt` of `D` is the inverse
image of the torus `T` of `D'`. For every subgroup `S` of the absolute Galois group, every
`S`-invariant cocharacter of `T` is the image of an `S`-invariant cocharacter of `Tt`, because the
kernel is an induced torus. -/
theorem exists_cocharacterMap_torusMap_eq (hz : IsZExtension f) (D : AbsoluteRootData K ι X Y)
    {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] (D' : AbsoluteRootData H ι' X' Y')
    (h : D'.torus.map f.hom.hom = D.torus) (S : Subgroup (Field.absoluteGaloisGroup k))
    {y : MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      D'.torusObj.toMultiplicativeTypeCommHopfAlgCat} (hy : ∀ σ ∈ S, σ • y = y) :
    ∃ x : MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
        D.torusObj.toMultiplicativeTypeCommHopfAlgCat,
      (∀ σ ∈ S, σ • x = x) ∧ MultiplicativeTypeCommHopfAlgCat.cocharacterMap
        (TorusCommHopfAlgCat.toMultiplicativeTypeMap (D.torusMap D' h.le)) x = y :=
  have ⟨hker, hind⟩ := hz.exists_isInduced_kernel
  TorusCommHopfAlgCat.IsInduced.exists_cocharacterMap_eq
    (Z := TorusCommHopfAlgCat.ofKernel hker) hind
    (D.isShortExact_torusMap_extensionKernelι hz.faithfullyFlat hker D' h) S hy

end IsZExtension

end TauCeti
