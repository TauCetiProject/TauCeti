/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Exact
public import TauCeti.RepresentationTheory.IsPermutation
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Permutation

/-!
# Induced tori

A torus over a field `k` is *induced* (or quasi-trivial) if its geometric character lattice has a
basis permuted by the absolute Galois group `Γ`. These are the tori whose character lattice is that
of a finite product of Weil restrictions `Res_{k'/k} 𝔾ₘ` along finite separable extensions; the
comparison with Weil restrictions is not made here. It is equivalent to ask for a permuted basis of
the cocharacter lattice.

For an induced torus `Z` and a subgroup `J` of `Γ`, closed or not, the continuous cohomology group
`H¹(J, X_*(Z))` vanishes. So if `1 → Z → T' → T → 1` is a short exact sequence of tori with `Z`
induced, then `X_*(T')^J → X_*(T)^J` is surjective.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.IsInduced`: induced tori.

## Main results

* `TauCeti.TorusCommHopfAlgCat.isInduced_iff_isPermutation_cocharacterGaloisRepresentation`: the
  description by cocharacters.
* `TauCeti.TorusCommHopfAlgCat.isInduced_of_forall_smul_eq`: split tori are induced.
* `TauCeti.TorusCommHopfAlgCat.IsInduced.subsingleton_H1_cocharacterLattice`: `H¹(J, X_*(Z)) = 0`.
* `TauCeti.TorusCommHopfAlgCat.IsInduced.exists_cocharacterMap_eq`: lifting invariant cocharacters
  along a surjection of tori with induced kernel.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  proof of Lemma 2.2.
* J.-L. Colliot-Thélène, J.-J. Sansuc, *La R-équivalence sur les tores*, Ann. Sci. École Norm.
  Sup. (4) 10 (1977), 175–229, §2.
-/

public section

open CategoryTheory

namespace TauCeti.TorusCommHopfAlgCat

universe u

open MultiplicativeTypeCommHopfAlgCat

variable {k : Type u} [Field k] {S T T' Z : TorusCommHopfAlgCat k}

/-- A torus is **induced** if the absolute Galois group permutes a basis of its geometric character
lattice. -/
def IsInduced (T : TorusCommHopfAlgCat k) : Prop :=
  (Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
    (CommHopfAlgCat.geometricCharacterGroup T.obj.obj)).IsPermutation

/-- Unfolding lemma for `TauCeti.TorusCommHopfAlgCat.IsInduced`. -/
theorem isInduced_iff : T.IsInduced ↔
    (Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
      (CommHopfAlgCat.geometricCharacterGroup T.obj.obj)).IsPermutation :=
  .rfl

/-- A torus is induced exactly when the absolute Galois group permutes a basis of its geometric
cocharacter lattice. -/
theorem isInduced_iff_isPermutation_cocharacterGaloisRepresentation :
    T.IsInduced ↔
      (cocharacterGaloisRepresentation
        (toMultiplicativeTypeCommHopfAlgCat T)).IsPermutation := by
  have := cocharacterLattice_module_finite T
  have hB (σ : Field.absoluteGaloisGroup k)
      (x : CommHopfAlgCat.additiveCharacterGroup T.obj.obj)
      (y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) :
      characterCocharacterPairing (toMultiplicativeTypeCommHopfAlgCat T)
          (Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
            (CommHopfAlgCat.geometricCharacterGroup T.obj.obj) σ x)
          (cocharacterGaloisRepresentation (toMultiplicativeTypeCommHopfAlgCat T) σ y) =
        characterCocharacterPairing (toMultiplicativeTypeCommHopfAlgCat T) x y := by
    rw [CommHopfAlgCat.ofMulDistribMulAction_geometricCharacterGroup_apply_apply,
      characterCocharacterPairing_galois_invariant]
  exact ⟨fun h ↦ h.of_isPerfPair _ hB,
    fun h ↦ h.of_isPerfPair (characterCocharacterPairing _).flip fun σ y x ↦ hB σ x y⟩

/-- A torus on whose characters the absolute Galois group acts trivially, that is, a split torus, is
induced. -/
theorem isInduced_of_forall_smul_eq
    (h : ∀ (σ : Field.absoluteGaloisGroup k)
      (χ : CommHopfAlgCat.geometricCharacterGroup T.obj.obj), σ • χ = χ) : T.IsInduced := by
  refine Representation.isPermutation_of_forall_eq_one fun σ ↦ LinearMap.ext fun χ ↦ ?_
  rw [Representation.ofMulDistribMulAction_apply_apply, h, ofMul_toMul, one_apply_eq_self]

/-- An isomorphism of tori preserves being induced. -/
theorem IsInduced.of_iso (h : S.IsInduced) (e : S ≅ T) : T.IsInduced := by
  let e' := (finiteTypeCommHopfAlgProperty k).ι.mapIso ((torusCommHopfAlgProperty k).ι.mapIso e)
  refine Representation.IsPermutation.of_equiv h
    (.mk (CommHopfAlgCat.additiveCharacterLinearEquiv e') fun σ ↦ LinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    CommHopfAlgCat.ofMulDistribMulAction_geometricCharacterGroup_apply_apply,
    CommHopfAlgCat.additiveCharacterLinearEquiv_apply, CommHopfAlgCat.additiveCharacterMap_smul]

/-- If `Z` is an induced torus, then `H¹(J, X_*(Z)) = 0` in continuous cohomology for every subgroup
`J` of the absolute Galois group. -/
theorem IsInduced.subsingleton_H1_cocharacterLattice (h : Z.IsInduced)
    (J : Subgroup (Field.absoluteGaloisGroup k)) :
    Subsingleton (ContCohomology.H1 J
      (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat Z))) := by
  have hJ : Representation.ofDistribMulAction ℤ J
      (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat Z)) =
        (cocharacterGaloisRepresentation (toMultiplicativeTypeCommHopfAlgCat Z)).comp J.subtype :=
    MonoidHom.ext fun σ ↦ LinearMap.ext fun y ↦ by
      rw [Representation.ofDistribMulAction_apply_apply, Subgroup.smul_def,
        cocharacterLattice_smul_def, MonoidHom.comp_apply, Subgroup.subtype_apply]
  exact ContCohomology.subsingleton_H1_of_isPermutation ℤ
    Field.absoluteGaloisGroup.finiteIndex_of_isOpen
    (hJ ▸ (isInduced_iff_isPermutation_cocharacterGaloisRepresentation.1 h).comp J.subtype)

/-- Let `1 → Z → T' → T → 1` be a short exact sequence of tori with `Z` induced, and `J` a
subgroup of the absolute Galois group. Then every `J`-invariant cocharacter of `T` is the image of a
`J`-invariant cocharacter of `T'`. -/
theorem IsInduced.exists_cocharacterMap_eq (hZ : Z.IsInduced) {p : T ⟶ T'} {i : T' ⟶ Z}
    (h : CommHopfAlgCat.IsShortExact p.hom.hom i.hom.hom)
    (J : Subgroup (Field.absoluteGaloisGroup k))
    {y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)} (hy : ∀ σ ∈ J, σ • y = y) :
    ∃ x : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T'),
      (∀ σ ∈ J, σ • x = x) ∧ cocharacterMap (toMultiplicativeTypeMap p) x = y :=
  have := hZ.subsingleton_H1_cocharacterLattice J
  exists_cocharacterMap_eq_of_subsingleton_H1 h J hy

end TauCeti.TorusCommHopfAlgCat
