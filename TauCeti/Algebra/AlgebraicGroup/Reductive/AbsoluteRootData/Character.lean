/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Rational
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Restriction
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.TorusCharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Character
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Characters of a reductive group in terms of its absolute root datum

Let `D` be an absolute root datum of a connected reductive group `G` over a field `k`, with maximal
torus `T` and character lattice `X`, and let `K` be the algebraic closure of `k`. A character
`G → 𝔾ₘ`, over `k` or over `K`, restricts to a character of `T` over `K`, hence has a weight in `X`,
and it is determined by this weight. The weight is killed by every coroot. If the character is
defined over `k`, the weight is also fixed by the Galois action on the based root datum.

In characteristic zero this file proves the converse. Every weight killed by every coroot is the
weight of a character of `G` over `K`, and such a character is defined over `k` exactly when the
Galois action fixes its weight. So the group of characters of `G` over `k` is the intersection of
the Galois invariants in `X` with the weights killed by every coroot. On the weights killed by every
coroot the based Galois action agrees with the action on the characters of `T`
(`TauCeti.AbsoluteRootData.galoisAction_smul_of_mem_corootKer`).

## Main definitions

* `TauCeti.AbsoluteRootData.geometricCharacterWeight`: the weight of a character of `G` over `K`.
* `TauCeti.AbsoluteRootData.characterWeight`: the weight of a character of `G` over `k`.
* `TauCeti.AbsoluteRootData.characterWeightEquiv`: in characteristic zero, the isomorphism between
  the characters of `G` over `k` and the Galois-fixed weights killed by every coroot.

## Main results

* `TauCeti.AbsoluteRootData.geometricCharacterWeight_injective` and
  `TauCeti.AbsoluteRootData.characterWeight_injective`: a character is determined by its weight.
* `TauCeti.AbsoluteRootData.range_geometricCharacterWeight`: in characteristic zero, the weights of
  the characters over `K` are the weights killed by every coroot.
* `TauCeti.AbsoluteRootData.range_characterWeight`: in characteristic zero, the weights of the
  characters over `k` are the Galois-fixed weights killed by every coroot.
* `TauCeti.AbsoluteRootData.characterWeight_ofSplit_eq_iff`: for the datum constructed from a split
  maximal torus, the weight is read off from the coordinate map of the torus.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §14.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 19 and 21.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)

/-! ### Characters over the algebraic closure -/

/-- **The weight of a character of the group over the algebraic closure**: the weight which
corresponds to the restriction of the character to the torus. -/
noncomputable def geometricCharacterWeight : CommHopfAlgCat.additiveCharacterGroup H.obj →ₗ[ℤ] X :=
  D.characterEquiv.symm.toLinearMap ∘ₗ
    CommHopfAlgCat.additiveCharacterMap (CommHopfAlgCat.mkQuotient H.obj D.torus)

/-- The character of the torus given by the weight of `χ` is the restriction of `χ`. -/
@[simp]
theorem characterEquiv_geometricCharacterWeight
    (χ : CommHopfAlgCat.additiveCharacterGroup H.obj) :
    D.characterEquiv (D.geometricCharacterWeight χ) =
      CommHopfAlgCat.additiveCharacterMap (CommHopfAlgCat.mkQuotient H.obj D.torus) χ := by
  simp [geometricCharacterWeight]

/-- The restriction of a character to the torus is the basis element of its weight. -/
theorem torusRestriction_val (χ : CommHopfAlgCat.additiveCharacterGroup H.obj) :
    D.torusRestriction χ.toMul.val =
      MonoidAlgebra.single (D.characterEquiv (D.geometricCharacterWeight χ)).toMul 1 := by
  rw [torusRestriction_def, BialgHom.characterRestriction_eq_iff,
    characterEquiv_geometricCharacterWeight,
    CommHopfAlgCat.toMul_additiveCharacterMap_eq_mapGroupLike]
  simp

/-- The weight of a character of the group over the algebraic closure determines the character. -/
theorem geometricCharacterWeight_injective : Function.Injective D.geometricCharacterWeight := by
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H
  have hG : reductiveCommHopfAlgProperty (AlgebraicClosure k) G := D.reductive.baseChange
  have := hG.smooth
  have : IsReduced G := isReduced_of_smooth (AlgebraicClosure k) G
  have : ConnectedSpace (PrimeSpectrum G) := hG.geometricallyConnected.connectedSpace
  refine (injective_iff_map_eq_zero _).mpr fun χ hχ ↦ Additive.toMul.injective ?_
  refine HopfIdeal.IsMaximalTorus.groupLike_eq_one_of_sub_one_mem (G := G)
    D.isMaximalTorus_baseChange (D.torusRestriction_eq_zero_iff.mp ?_)
  rw [map_sub, map_one, torusRestriction_val, hχ, map_zero, toMul_zero, MonoidAlgebra.one_def,
    sub_self]

/-- The weight of a character of the group over the algebraic closure is killed by every coroot. -/
theorem geometricCharacterWeight_mem_corootKer
    (χ : CommHopfAlgCat.additiveCharacterGroup H.obj) :
    D.geometricCharacterWeight χ ∈ D.rootDatum.corootKer := by
  refine RootPairing.mem_corootKer.mpr fun i ↦ ?_
  have hw := D.characterMulEquiv_reflection_mem_absoluteWeylGroup i
  rw [D.torus.absoluteWeylGroup_def D.isTorus] at hw
  have h := BialgHom.apply_eq_self_of_mem_weylGroup_of_map_eq_single _ _ hw χ.toMul
    (D.torusRestriction_def ▸ D.torusRestriction_val χ)
  rw [characterMulEquiv_apply, Additive.toMul.injective.eq_iff, D.characterEquiv.injective.eq_iff]
    at h
  exact D.rootDatum.reflection_apply_eq_self_iff.mp h

/-- The weight map on the characters over the algebraic closure is equivariant for the Galois
action. -/
@[simp]
theorem geometricCharacterWeight_smul (σ : Field.absoluteGaloisGroup k)
    (χ : CommHopfAlgCat.additiveCharacterGroup H.obj) :
    D.geometricCharacterWeight (σ • χ) = D.galoisAction σ • D.geometricCharacterWeight χ := by
  rw [D.galoisAction_smul_of_mem_corootKer σ (D.geometricCharacterWeight_mem_corootKer χ),
    ← D.characterEquiv.injective.eq_iff, characterEquiv_torusGaloisAction_smul,
    characterEquiv_geometricCharacterWeight, characterEquiv_geometricCharacterWeight,
    CommHopfAlgCat.additiveCharacterMap_smul]

/-- **The weights of the characters of a reductive group over the algebraic closure are the weights
killed by every coroot**, in characteristic zero. -/
@[simp]
theorem range_geometricCharacterWeight [CharZero k] :
    LinearMap.range D.geometricCharacterWeight = D.rootDatum.corootKer := by
  refine le_antisymm (LinearMap.range_le_iff_comap.mpr <| top_unique fun χ _ ↦
    D.geometricCharacterWeight_mem_corootKer χ) fun x hx ↦ ?_
  obtain ⟨χ, hχ⟩ := (D.reductive.baseChange.exists_groupLike_map_eq_single_iff
    D.torusRestriction_surjective D.isMaximalTorus_kerOfSurjective_torusRestriction
    (x := (D.characterEquiv x).toMul)).mpr fun w hw ↦ by
      -- The element `w` comes from the Weyl group of the root datum, which fixes `x`.
      obtain ⟨f, hf, rfl⟩ := D.mem_weylGroup_torusRestriction_iff.mp hw
      have h := RootPairing.weylGroup_smul_eq_self_of_mem_corootKer hx ⟨f, hf⟩
      rw [Subgroup.mk_smul, ← RootPairing.Equiv.weightHom_apply_eq_smul,
        RootPairing.Equiv.weightHom_apply] at h
      rw [characterMulEquiv_apply, h]
  refine ⟨.ofMul χ, D.characterEquiv.injective (Additive.toMul.injective ?_)⟩
  exact MonoidAlgebra.single_left_injective one_ne_zero
    ((D.torusRestriction_val (.ofMul χ)).symm.trans hχ)

/-! ### Characters over the ground field -/

/-- **The weight of a character of the group over the ground field**: the weight which corresponds
to the restriction of the character to the torus. -/
noncomputable def characterWeight : Additive (GroupLike k H.obj) →ₗ[ℤ] X :=
  D.geometricCharacterWeight ∘ₗ
    (groupLikeBaseChange (K := AlgebraicClosure k)).toAdditive.toIntLinearMap

/-- The weight of a character over the ground field is the weight of its scalar extension to the
algebraic closure. -/
theorem characterWeight_apply (χ : Additive (GroupLike k H.obj)) :
    D.characterWeight χ = D.geometricCharacterWeight (.ofMul (groupLikeBaseChange χ.toMul)) :=
  (rfl)

/-- The character of the torus given by the weight of `χ` is the scalar extension of the restriction
of `χ` to the torus. -/
@[simp]
theorem toMul_characterEquiv_characterWeight (χ : Additive (GroupLike k H.obj)) :
    (D.characterEquiv (D.characterWeight χ)).toMul = groupLikeBaseChange
      ((CommHopfAlgCat.mkQuotient H.obj D.torus).hom.mapGroupLike χ.toMul) := by
  rw [characterWeight_apply, characterEquiv_geometricCharacterWeight,
    CommHopfAlgCat.toMul_additiveCharacterMap, toMul_ofMul,
    CommHopfAlgCat.geometricCharacterMap_groupLikeBaseChange]

/-- **The weights of characters of a split group** are computed by the coordinate map of the torus:
for the absolute root datum constructed from a split maximal torus `T`, a character has weight `x`
exactly when its restriction to `T` is the monomial of `x`. -/
theorem characterWeight_ofSplit_eq_iff {r : ℕ} {T : SplitMaximalTorus k H.obj r}
    {Ψ : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {b : Ψ.Base} (hH hroot hrefl)
    {χ : Additive (GroupLike k H.obj)} {x : ULift.{u} (Fin r) →₀ ℤ} :
    (ofSplit hH T Ψ b hroot hrefl).characterWeight χ = x ↔
      T.coordinateMap.hom (χ.toMul : H.obj) =
        MonoidAlgebra.single (Multiplicative.ofAdd x) 1 := by
  rw [← T.toMul_characterEquiv_eq_groupLikeBaseChange_iff,
    ← (ofSplit hH T Ψ b hroot hrefl).characterEquiv.injective.eq_iff,
    ← Additive.toMul.injective.eq_iff, toMul_characterEquiv_characterWeight, eq_comm]
  -- The torus and the characters of `ofSplit` are those of `T` by definition.
  rfl

/-- A character of the group over the ground field is determined by its weight. -/
theorem characterWeight_injective : Function.Injective D.characterWeight := fun χ ψ h ↦ by
  rw [characterWeight_apply, characterWeight_apply] at h
  exact Additive.toMul.injective <| groupLikeBaseChange_injective <| Additive.ofMul.injective <|
    D.geometricCharacterWeight_injective h

/-- The weight of a character over the ground field is fixed by the Galois action. -/
@[simp]
theorem galoisAction_smul_characterWeight (σ : Field.absoluteGaloisGroup k)
    (χ : Additive (GroupLike k H.obj)) :
    D.galoisAction σ • D.characterWeight χ = D.characterWeight χ := by
  rw [characterWeight_apply, ← geometricCharacterWeight_smul]
  refine congrArg _ (Additive.toMul.injective ?_)
  rw [CommHopfAlgCat.toMul_smul, toMul_ofMul, CommHopfAlgCat.smul_groupLikeBaseChange]

/-- The weight of a character over the ground field is killed by every coroot. -/
theorem characterWeight_mem_corootKer (χ : Additive (GroupLike k H.obj)) :
    D.characterWeight χ ∈ D.rootDatum.corootKer := by
  rw [characterWeight_apply]
  exact D.geometricCharacterWeight_mem_corootKer _

/-- **The weight of a character over the ground field is fixed by the Galois action and killed by
every coroot**, in every characteristic. -/
theorem characterWeight_mem_invariants_inf_corootKer (χ : Additive (GroupLike k H.obj)) :
    D.characterWeight χ ∈
      (D.rootDatum.weightRepresentation D.galoisAction).invariants ⊓ D.rootDatum.corootKer :=
  ⟨fun σ ↦ (RootPairing.weightRepresentation_apply ..).trans
    (D.galoisAction_smul_characterWeight σ χ), D.characterWeight_mem_corootKer χ⟩

/-- **The characters of a reductive group over the ground field are the weights which are fixed by
the Galois action and killed by every coroot**, in characteristic zero. -/
@[simp]
theorem range_characterWeight [CharZero k] :
    LinearMap.range D.characterWeight =
      (D.rootDatum.weightRepresentation D.galoisAction).invariants ⊓ D.rootDatum.corootKer := by
  refine le_antisymm (LinearMap.range_le_iff_comap.mpr <| top_unique fun χ _ ↦
    D.characterWeight_mem_invariants_inf_corootKer χ) fun x ⟨hfix, hx⟩ ↦ ?_
  obtain ⟨χ, rfl⟩ := D.range_geometricCharacterWeight.ge hx
  obtain ⟨g, hg⟩ := (CommHopfAlgCat.exists_groupLikeBaseChange_eq_iff χ.toMul).mpr fun σ ↦ by
    have h := hfix σ
    rw [RootPairing.weightRepresentation_apply, ← geometricCharacterWeight_smul] at h
    rw [← CommHopfAlgCat.toMul_smul, D.geometricCharacterWeight_injective h]
  exact ⟨.ofMul g, by rw [characterWeight_apply, toMul_ofMul, hg, ofMul_toMul]⟩

/-- **The characters of a reductive group over the ground field**, identified by restriction to the
torus with the weights which are fixed by the Galois action and killed by every coroot, in
characteristic zero. -/
noncomputable def characterWeightEquiv [CharZero k] : Additive (GroupLike k H.obj) ≃ₗ[ℤ]
    ↥((D.rootDatum.weightRepresentation D.galoisAction).invariants ⊓ D.rootDatum.corootKer) :=
  (LinearEquiv.ofInjective _ D.characterWeight_injective).trans
    (LinearEquiv.ofEq _ _ D.range_characterWeight)

/-- The identification of the characters over the ground field with weights is given by
`TauCeti.AbsoluteRootData.characterWeight`. -/
@[simp]
theorem coe_characterWeightEquiv_apply [CharZero k] (χ : Additive (GroupLike k H.obj)) :
    (D.characterWeightEquiv χ : X) = D.characterWeight χ :=
  (rfl)

/-- The inverse of `TauCeti.AbsoluteRootData.characterWeightEquiv` sends a weight to the character
with this weight. -/
@[simp]
theorem characterWeight_characterWeightEquiv_symm [CharZero k]
    (x : ↥((D.rootDatum.weightRepresentation D.galoisAction).invariants ⊓
      D.rootDatum.corootKer)) :
    D.characterWeight (D.characterWeightEquiv.symm x) = x := by
  rw [← coe_characterWeightEquiv_apply, LinearEquiv.apply_symm_apply]

end TauCeti.AbsoluteRootData
