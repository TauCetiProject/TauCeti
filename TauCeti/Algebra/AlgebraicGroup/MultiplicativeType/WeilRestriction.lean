/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Cocharacter
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.Algebra.Bialgebra.GroupLike.WeilRestriction
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Weil restriction of groups of multiplicative type

Let `L/K` be a finite separable extension and let `T` be a group of multiplicative type over `L`.
This file shows that `Res_{L/K} T` is of multiplicative type over `K`, and computes its cocharacter
lattice with the Galois action. For the character group, which has this description for every affine
group scheme, see `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.WeilRestriction`.

Fix an embedding `σ` of `L` in a separable closure of `K`. It identifies the absolute Galois group
of `L` with an open subgroup `U` of the absolute Galois group `Γ_K` of `K`. Choose representatives
`s t` of the cosets `t` in `Γ_K ⧸ U`. We construct an isomorphism

```text
(Γ_K ⧸ U → X_*(T)) ≃ X_*(Res_{L/K} T).
```

An element `γ` of `Γ_K` moves the family of `y` to the family `t ↦ u_t • y (γ⁻¹ • t)`, where `u_t`
in `U` is given by `γ * s (γ⁻¹ • t) = s t * u_t`. So the cocharacter lattice of `Res_{L/K} T` is the
Galois module induced from that of `T`. The pairing of `Res_{L/K} T` is the sum over `t` of the
pairings of `T`.

## Main definitions

* `TauCeti.MultiplicativeTypeCommHopfAlgCat.weilRestriction`: the Weil restriction of a group of
  multiplicative type.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.weilRestrictionCocharacterEquiv`: the cocharacters of
  `Res_{L/K} T` as families.

## Main results

* `TauCeti.multiplicativeTypeCommHopfAlgProperty.weilRestriction`: the Weil restriction of a group
  of multiplicative type is of multiplicative type.
* `characterCocharacterPairing_weilRestrictionCocharacterEquiv`, in the namespace
  `TauCeti.MultiplicativeTypeCommHopfAlgCat`: the pairing with the characters.
* `weilRestrictionCocharacterEquiv_symm_cocharacterGaloisRepresentation`, in the namespace
  `TauCeti.MultiplicativeTypeCommHopfAlgCat`: the Galois action on the cocharacters.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12 and Lemma 14.39.
* A. Borel, *Automorphic L-functions*, §§4–5.
-/

public section

open scoped TensorProduct

namespace TauCeti

open _root_.Subgroup Algebra.WeilRestriction

universe u

section Property

variable (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

/-- **The Weil restriction of a group of multiplicative type is of multiplicative type**, for a
finite separable extension `L/K`. -/
theorem multiplicativeTypeCommHopfAlgProperty.weilRestriction
    {H : FiniteTypeCommHopfAlgCat.{u, u} L} (hH : multiplicativeTypeCommHopfAlgProperty L H) :
    multiplicativeTypeCommHopfAlgProperty K (.of K (Algebra.WeilRestriction K L H)) := by
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := .trans K L _
  have : IsAlgClosure K (AlgebraicClosure L) := ⟨inferInstance, inferInstance⟩
  have : Normal K (AlgebraicClosure L) := IsAlgClosure.normal K _
  let e : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equiv K _ _
  let _ : Algebra (AlgebraicClosure L) (AlgebraicClosure K) := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure L) (AlgebraicClosure K) :=
    .of_algebraMap_eq fun x ↦ (e.commutes x).symm
  rw [multiplicativeTypeCommHopfAlgProperty_iff, DiagonalizableGroup.groupLikeSpannedProperty_iff,
    Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top]
  -- the characters span over `Lᵃˡ`: its automorphisms are transitive on the maps `L →ₐ[K] Lᵃˡ`
  exact span_groupLike_eq_top_of_scalarTower (span_groupLike_eq_top
    (MulAction.exists_smul_eq (AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L) _)
    hH.span_groupLike_algebraicClosure_eq_top)

-- `implicit_reducible` lets `simp` identify the characters of `T.weilRestriction K` with those of
-- its coordinate ring, so that the results for affine group schemes apply to them
/-- The Weil restriction of a group of multiplicative type along a finite separable extension. -/
@[expose, implicit_reducible]
noncomputable def MultiplicativeTypeCommHopfAlgCat.weilRestriction
    (T : MultiplicativeTypeCommHopfAlgCat L) : MultiplicativeTypeCommHopfAlgCat K :=
  ⟨.of K (Algebra.WeilRestriction K L T.obj), T.property.weilRestriction K⟩

/-- The coordinate ring of `Res_{L/K} T` is the Weil restriction of the coordinate ring of `T`. -/
@[simp]
theorem MultiplicativeTypeCommHopfAlgCat.weilRestriction_obj
    (T : MultiplicativeTypeCommHopfAlgCat L) :
    (T.weilRestriction K).obj = .of K (Algebra.WeilRestriction K L T.obj) := (rfl)

end Property

section Lattice

namespace MultiplicativeTypeCommHopfAlgCat

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] (σ : L →ₐ[K] SeparableClosure K)
  {U : Subgroup (Field.absoluteGaloisGroup K)} (hU : (absoluteGaloisGroupExtend K L σ).range = U)
  (T : MultiplicativeTypeCommHopfAlgCat L) (s : U.LeftTransversal)

/-- **The cocharacter lattice of the Weil restriction of a group of multiplicative type.** The
cocharacters of `Res_{L/K} T` are the families of cocharacters of `T` indexed by the cosets of `U`.
The isomorphism is dual to `TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv`, see
`characterCocharacterPairing_weilRestrictionCocharacterEquiv`. -/
noncomputable def weilRestrictionCocharacterEquiv :
    (Field.absoluteGaloisGroup K ⧸ U → cocharacterLattice T) ≃ₗ[ℤ]
      cocharacterLattice (T.weilRestriction K) :=
  haveI : U.FiniteIndex := hU ▸ inferInstance
  letI := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  letI := Classical.decEq (Field.absoluteGaloisGroup K ⧸ U)
  (LinearEquiv.piCongrRight fun _ ↦ cocharacterLatticeLinearEquivDual T) ≪≫ₗ
    LinearMap.lsum ℤ (fun _ ↦ CommHopfAlgCat.additiveCharacterGroup T.obj.obj) ℤ ≪≫ₗ
      (CommHopfAlgCat.weilRestrictionCharacterEquiv σ hU T.obj.obj s).symm.dualMap ≪≫ₗ
        (cocharacterLatticeLinearEquivDual (T.weilRestriction K)).symm

/-- **The pairing of characters and cocharacters of `Res_{L/K} T`** is the sum over the cosets of
`U` of the pairings of the members of the families. -/
@[simp↓]
theorem characterCocharacterPairing_weilRestrictionCocharacterEquiv
    [Fintype (Field.absoluteGaloisGroup K ⧸ U)]
    (χ : CommHopfAlgCat.additiveCharacterGroup (T.weilRestriction K).obj.obj)
    (y : Field.absoluteGaloisGroup K ⧸ U → cocharacterLattice T) :
    characterCocharacterPairing (T.weilRestriction K) χ
        (weilRestrictionCocharacterEquiv σ hU T s y) =
      ∑ t, characterCocharacterPairing T
        ((CommHopfAlgCat.weilRestrictionCharacterEquiv σ hU T.obj.obj s).symm χ t) (y t) := by
  rw [characterCocharacterPairing_apply, weilRestrictionCocharacterEquiv]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply,
    characterCocharacterPairing_apply]
  simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.piCongrRight_apply]
  -- the two sums differ only in the `Fintype` instance
  exact Finset.sum_congr (Finset.ext (by simp)) fun _ _ ↦ rfl

/-- **The cocharacter lattice of `Res_{L/K} T` is the Galois module induced from that of `T`.** The
member at `t` of the family of `γ • y` is the member at `γ⁻¹ • t` of the family of `y`, moved by the
element `(s t)⁻¹ * γ * s (γ⁻¹ • t)` of `U`. -/
theorem weilRestrictionCocharacterEquiv_symm_cocharacterGaloisRepresentation
    (γ : Field.absoluteGaloisGroup K)
    (y : cocharacterLattice (T.weilRestriction K)) (t : Field.absoluteGaloisGroup K ⧸ U) :
    (weilRestrictionCocharacterEquiv σ hU T s).symm
        (cocharacterGaloisRepresentation (T.weilRestriction K) γ y) t =
      cocharacterGaloisRepresentation T
        ((absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t))
          ((weilRestrictionCocharacterEquiv σ hU T s).symm y (γ⁻¹ • t)) := by
  have : U.FiniteIndex := hU ▸ inferInstance
  let _ := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  obtain ⟨y, rfl⟩ := (weilRestrictionCocharacterEquiv σ hU T s).surjective y
  rw [LinearEquiv.symm_apply_apply]
  revert t
  rw [← funext_iff, LinearEquiv.symm_apply_eq]
  refine cocharacterLattice_ext fun χ ↦ ?_
  rw [cocharacterGaloisRepresentation_apply_apply, ← characterCocharacterPairing_apply,
    ← characterCocharacterPairing_apply,
    characterCocharacterPairing_weilRestrictionCocharacterEquiv,
    characterCocharacterPairing_weilRestrictionCocharacterEquiv,
    ← Equiv.sum_comp (MulAction.toPerm γ⁻¹)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← characterCocharacterPairing_galois_invariant T
    ((absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t)),
    MulAction.toPerm_apply, ← CommHopfAlgCat.weilRestrictionCharacterEquiv_symm_smul, smul_inv_smul]

end MultiplicativeTypeCommHopfAlgCat

end Lattice

end TauCeti
