/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.UnramifiedCharacters
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.FixedCocharacter
public import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
public import TauCeti.NumberTheory.LocalField.CharacterValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.Topology.Algebra.Group.Generation.CompactSubgroups
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Topology
import TauCeti.NumberTheory.LocalField.MultiplicativeType
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.ValuativeRel.NormalizedValuation

/-!
# Unramified characters of an unramified torus

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `φ` the Frobenius of `Breve E` over `E`. Let `k` be a subfield of `E`, let `L` be a
domain over `k` with a map to `Breve E`, and suppose that `φ` restricts to an automorphism `σ` of
`L` over `k`. Let `T = Spec H` be an affine group over `k` which becomes diagonalizable over `L`,
and let `X` be the group of its characters over `L`. Let `Y = Hom(X, ℤ)^σ` be the group of
cocharacters fixed by `σ`.

There are two main cases. In the first, `k = E`, `L = Breve E` and `σ = φ`, and `T` is for instance
an unramified torus. In the second, `k` is a number field, `E` is its completion at a place `v`, and
`L` is a finite Galois extension of `k` which splits `T` and is unramified at `v`. Then `σ` is a
Frobenius element at a place above `v`, and the groups `X` and `Y` are defined without completions.

The valuation of a point `t` of `T(E)` is the cocharacter `χ ↦ v(χ(t))`, for the normalized
valuation `v` of `Breve E`. This file proves that the valuation is a surjective homomorphism from
`T(E)` to `Y`, split by `λ ↦ λ(π)` for every uniformizer `π` of `E`, and that its kernel is the
subgroup `T(E)⁰` of compact elements, which is itself compact, and open if `X` is finitely
generated. So `T(E) / T(E)⁰` is isomorphic to `Y`.

A character of `T(E)` is unramified if it is trivial on `T(E)⁰`
(`TauCeti.unramifiedCharacters`). The unramified characters with
values in the units of a commutative algebra `A` are therefore the homomorphisms from `Y` to `Aˣ`,
that is, the `A`-valued points of the diagonalizable group with character group `Y`. The point `s`
corresponds to the character `t ↦ s(v(t))`, and the unramified character `θ` to the point
`λ ↦ θ(λ(π))`.

If `T` is a torus, the diagonalizable group with character group `Y` is the group scheme of
coinvariants of `σ` of the dual torus: the quotient, as a group scheme, of the torus with
character group `Hom(X, ℤ)` by the image of `y ↦ y / σ(y)`. The `A`-valued points of this quotient
need not be the quotient of the `A`-valued points.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.torusValuation`: the valuation `T(E) → Y`.
* `TauCeti.MaxUnramifiedCompletion.torusQuotientGeneratedByCompactSubgroupsEquiv`: the isomorphism
  from `T(E) / T(E)⁰` to `Y`.
* `TauCeti.MaxUnramifiedCompletion.torusUnramifiedCharactersEquiv`: the isomorphism from the points
  of the diagonalizable group with character group `Y` to the group of unramified characters.

## Main results

* `TauCeti.MaxUnramifiedCompletion.isCompact_ker_torusValuation`: the kernel of the valuation is
  compact.
* `TauCeti.MaxUnramifiedCompletion.isOpen_ker_torusValuation`: the kernel of the valuation is open
  if `X` is finitely generated.
* `TauCeti.MaxUnramifiedCompletion.generatedByCompactSubgroups_eq_ker_torusValuation`: the kernel
  of the valuation is the group of compact elements.
* `TauCeti.MaxUnramifiedCompletion.torusValuation_mapDomain`,
  `TauCeti.MaxUnramifiedCompletion.torusUnramifiedCharactersEquiv_pointsMap`: naturality in `T`.
* `TauCeti.MaxUnramifiedCompletion.isOpen_generatedByCompactSubgroups_of_splitsOver`,
  `TauCeti.MaxUnramifiedCompletion.isSmoothCharacter_torusUnramifiedCharactersEquiv`: the group of
  compact elements is open and unramified characters are smooth if `X` is finitely generated.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Ann. of
  Math. 183 (2016), §2.9, (2.9.1)–(2.9.2), and §7.1.
* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §9.5.
-/

public section

open ValuativeRel WithConv
open TauCeti.MultiplicativeType
open scoped TensorProduct TauCeti.PointTopology

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {k L H : Type*} [Field k] [CommRing L] [NoZeroDivisors L]
  [Algebra k L] [CommRing H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)] [Algebra k E]
  [Algebra L (Breve E)] [IsScalarTower k L (Breve E)]
  (hsplit : SplitsOver k L H) {σ : L ≃ₐ[k] L}
  (hσ : ∀ x, frobenius E (algebraMap L (Breve E) x) = algebraMap L (Breve E) (σ x))

/-! ### The valuation of a rational point -/

/-- **The valuation of a rational point.** The valuation of a point `t` of `T(E)` is the
`σ`-fixed cocharacter `χ ↦ v(χ(t))`, for the normalized valuation `v` of `Breve E`. -/
noncomputable def torusValuation :
    WithConv (H →ₐ[k] E) →* fixedCocharacters H σ :=
  fixedCocharacterOfPoint hsplit hσ normalizedValuation_comp_frobenius

/-- The valuation of rational points is the homomorphism `fixedCocharacterOfPoint` given by the
normalized valuation of `Breve E`. -/
theorem torusValuation_def :
    torusValuation hsplit hσ = fixedCocharacterOfPoint hsplit hσ
      normalizedValuation_comp_frobenius := by
  rw [torusValuation]

/-- The pairing of the valuation of `t` with a character `χ` is the normalized valuation of
`χ(t)`. -/
@[simp]
theorem toAdd_torusValuation_apply_ofMul (t : WithConv (H →ₐ[k] E))
    (χ : CharacterGroup k L H) :
    (torusValuation hsplit hσ t : Multiplicative (CocharacterGroup k L H)).toAdd (.ofMul χ) =
      ((valuation (Breve E)).normalizedValuation (splitPointsMulEquiv (Breve E) hsplit
        (AlgHom.mapValue (IsScalarTower.toAlgHom k E (Breve E)) t) χ)).toAdd := by
  rw [torusValuation_def, coe_fixedCocharacterOfPoint, toAdd_cocharacterOfPoint_apply_ofMul]

/-- For a character `χ` defined over `E`, the pairing of the valuation of `t` with `χ` is the
normalized valuation in `E` of the value `χ(t)`, that is, `characterValuation k H E t χ`. -/
@[simp↓]
theorem toAdd_torusValuation_groupLikeBaseChange (t : WithConv (H →ₐ[k] E))
    (χ : GroupLike k H) :
    (torusValuation hsplit hσ t : Multiplicative (CocharacterGroup k L H)).toAdd
        (.ofMul (groupLikeBaseChange χ)) =
      (characterValuation k H E t χ).toAdd := by
  rw [toAdd_torusValuation_apply_ofMul, characterValuation_apply,
    ← Units.normalizedValuation_algebraMap_breve]
  congr 2
  ext
  simp

/-- A rational point has trivial valuation exactly when all characters have values of valuation `1`
at it. -/
theorem mem_ker_torusValuation_iff {t : WithConv (H →ₐ[k] E)} :
    t ∈ (torusValuation hsplit hσ).ker ↔ ∀ χ : CharacterGroup k L H,
      valuation (Breve E) (splitPointsMulEquiv (Breve E) hsplit
        (AlgHom.mapValue (IsScalarTower.toAlgHom k E (Breve E)) t) χ : Breve E) = 1 := by
  simp only [MonoidHom.mem_ker, torusValuation_def, fixedCocharacterOfPoint_eq_one_iff,
    Valuation.normalizedValuation_eq_one_iff]

/-- For a uniformizer `π` of `E`, the valuation of the rational point `λ(π)` is `λ`. -/
-- Not `@[simp]`: `isUniformizer_def` simplifies the hypothesis, so `simp` could not discharge it.
theorem torusValuation_pointOfFixedCocharacter {π : Eˣ} (hπ : IsUniformizer E π)
    (l : fixedCocharacters H σ) :
    torusValuation hsplit hσ (pointOfFixedCocharacter hsplit hσ
      (fixedPoints_frobenius E) π l) = l := by
  rw [torusValuation_def, fixedCocharacterOfPoint_pointOfFixedCocharacter hsplit hσ
    (fixedPoints_frobenius E) normalizedValuation_comp_frobenius
    (normalizedValuation_algebraMap_of_isUniformizer hπ)]

/-- Every `σ`-fixed cocharacter is the valuation of a rational point. -/
theorem torusValuation_surjective : Function.Surjective (torusValuation hsplit hσ) := fun l ↦
  let ⟨_, hπ⟩ := exists_isUniformizer E
  ⟨_, torusValuation_pointOfFixedCocharacter hsplit hσ hπ l⟩

/-- If `σ` acts on the characters by inversion, all rational points have trivial
valuation. -/
theorem torusValuation_eq_one_of_smul_eq_inv
    (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹)
    (t : WithConv (H →ₐ[k] E)) : torusValuation hsplit hσ t = 1 :=
  Subtype.ext <| Subgroup.mem_bot.mp <|
    (fixedCocharacters_eq_bot_of_smul_eq_inv hinv).le (torusValuation hsplit hσ t).property

/-- **Naturality of the valuation** in the group. -/
theorem torusValuation_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')]
    (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H') (t : WithConv (H' →ₐ[k] E)) :
    torusValuation hsplit hσ (BialgHom.mapDomain φ t) =
      φ.fixedCocharactersMap σ (torusValuation hsplit' hσ t) := by
  rw [torusValuation_def, torusValuation_def, fixedCocharacterOfPoint_mapDomain hsplit _ _ hsplit']

/-! ### The kernel of the valuation -/

/-- The normalized valuation of the value of a character is continuous on `T(E)`. -/
theorem continuous_normalizedValuation_splitPointsMulEquiv (χ : CharacterGroup k L H) :
    Continuous fun t : WithConv (H →ₐ[k] E) ↦ (valuation (Breve E)).normalizedValuation
      (splitPointsMulEquiv (Breve E) hsplit
        (AlgHom.mapValue (IsScalarTower.toAlgHom k E (Breve E)) t) χ) :=
  (valuation (Breve E)).continuous_normalizedValuation.comp <|
    (continuous_splitPointsMulEquiv_apply (Breve E) hsplit χ).comp <|
      AlgHom.continuous_mapValue (ψ := IsScalarTower.toAlgHom k E (Breve E))
        (isClosedEmbedding_algebraMap E).continuous

/-- **The kernel of the valuation is the group of compact elements** of `T(E)`. -/
theorem generatedByCompactSubgroups_eq_ker_torusValuation :
    generatedByCompactSubgroups (WithConv (H →ₐ[k] E)) = (torusValuation hsplit hσ).ker := by
  ext t
  rw [mem_ker_torusValuation_iff,
    mem_generatedByCompactSubgroups_iff_forall_valuation_eq_one hsplit (valuation (Breve E))]

/-- **The kernel of the valuation is compact.** -/
theorem isCompact_ker_torusValuation :
    IsCompact ((torusValuation hsplit hσ).ker : Set (WithConv (H →ₐ[k] E))) := by
  rw [← generatedByCompactSubgroups_eq_ker_torusValuation]
  exact isCompact_generatedByCompactSubgroups hsplit (valuation (Breve E))

/-- The kernel of the valuation is closed. -/
theorem isClosed_ker_torusValuation :
    IsClosed ((torusValuation hsplit hσ).ker : Set (WithConv (H →ₐ[k] E))) :=
  (isCompact_ker_torusValuation hsplit hσ).isClosed

omit [NoZeroDivisors L] [Module.IsTorsionFree L (L ⊗[k] H)] [Algebra L (Breve E)]
  [IsScalarTower k L (Breve E)] in
include hsplit in
/-- The compact elements of `T(E)` form an open subgroup if the characters of `T` over `L` are
finitely generated. -/
theorem isOpen_generatedByCompactSubgroups_of_splitsOver [Nontrivial L]
    [Group.FG (CharacterGroup k L H)] :
    IsOpen (generatedByCompactSubgroups (WithConv (H →ₐ[k] E)) : Set (WithConv (H →ₐ[k] E))) :=
  have := hsplit.finiteType
  isOpen_generatedByCompactSubgroups

/-- If the characters of `T` over `L` are finitely generated, the kernel of the valuation is
open. -/
theorem isOpen_ker_torusValuation [Group.FG (CharacterGroup k L H)] :
    IsOpen ((torusValuation hsplit hσ).ker : Set (WithConv (H →ₐ[k] E))) := by
  have := (algebraMap L (Breve E)).domain_nontrivial
  rw [← generatedByCompactSubgroups_eq_ker_torusValuation]
  exact isOpen_generatedByCompactSubgroups_of_splitsOver hsplit

/-! ### The quotient by the compact elements -/

/-- **The quotient of `T(E)` by its compact elements** is isomorphic to the group of
`σ`-fixed cocharacters, by the valuation. -/
noncomputable def torusQuotientGeneratedByCompactSubgroupsEquiv :
    WithConv (H →ₐ[k] E) ⧸ generatedByCompactSubgroups (WithConv (H →ₐ[k] E)) ≃*
      fixedCocharacters H σ :=
  QuotientGroup.liftEquiv _ (torusValuation_surjective hsplit hσ)
    (generatedByCompactSubgroups_eq_ker_torusValuation hsplit hσ)

/-- The isomorphism sends the class of `t` to the valuation of `t`. -/
@[simp]
theorem torusQuotientGeneratedByCompactSubgroupsEquiv_mk (t : WithConv (H →ₐ[k] E)) :
    torusQuotientGeneratedByCompactSubgroupsEquiv hsplit hσ (QuotientGroup.mk t) =
      torusValuation hsplit hσ t := by
  rw [torusQuotientGeneratedByCompactSubgroupsEquiv, QuotientGroup.liftEquiv_mk]

/-- For every uniformizer `π` of `E`, the inverse isomorphism sends `λ` to the class of `λ(π)`. -/
theorem torusQuotientGeneratedByCompactSubgroupsEquiv_symm_apply {π : Eˣ} (hπ : IsUniformizer E π)
    (l : fixedCocharacters H σ) :
    (torusQuotientGeneratedByCompactSubgroupsEquiv hsplit hσ).symm l =
      QuotientGroup.mk (pointOfFixedCocharacter hsplit hσ
        (fixedPoints_frobenius E) π l) := by
  rw [MulEquiv.symm_apply_eq, torusQuotientGeneratedByCompactSubgroupsEquiv_mk,
    torusValuation_pointOfFixedCocharacter hsplit hσ hπ]

/-! ### Unramified characters -/

section Characters

variable {M : Type*} [CommGroup M]

include hsplit hσ in
/-- An unramified character is trivial on the points of trivial valuation. -/
theorem apply_eq_one_of_mem_unramifiedCharacters_of_torusValuation_eq_one
    {θ : WithConv (H →ₐ[k] E) →* M}
    (hθ : θ ∈ unramifiedCharacters (WithConv (H →ₐ[k] E)) M) {t : WithConv (H →ₐ[k] E)}
    (ht : torusValuation hsplit hσ t = 1) : θ t = 1 :=
  mem_unramifiedCharacters_iff.mp hθ t <|
    (generatedByCompactSubgroups_eq_ker_torusValuation hsplit hσ).ge (MonoidHom.mem_ker.mpr ht)

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- **The dictionary for unramified characters.** The points with values in `A` of the
diagonalizable group whose character group is the group of `σ`-fixed cocharacters are the
unramified characters of `T(E)` with values in `Aˣ`. The point `s` corresponds to the character
`t ↦ s(v(t))`. -/
noncomputable def torusUnramifiedCharactersEquiv :
    WithConv (MonoidAlgebra R (fixedCocharacters H σ) →ₐ[R] A) ≃*
      unramifiedCharacters (WithConv (H →ₐ[k] E)) Aˣ :=
  (torusValuation_surjective hsplit hσ).pointsUnramifiedCharactersEquiv
    (generatedByCompactSubgroups_eq_ker_torusValuation hsplit hσ)

/-- The character of a point `s` sends `t` to `s(v(t))`. -/
@[simp]
theorem torusUnramifiedCharactersEquiv_apply_apply
    (s : WithConv (MonoidAlgebra R (fixedCocharacters H σ) →ₐ[R] A))
    (t : WithConv (H →ₐ[k] E)) :
    (torusUnramifiedCharactersEquiv hsplit hσ s : WithConv (H →ₐ[k] E) →* Aˣ) t =
      DiagonalizableGroup.pointsMulEquiv s (torusValuation hsplit hσ t) := by
  rw [torusUnramifiedCharactersEquiv,
    Function.Surjective.pointsUnramifiedCharactersEquiv_apply_apply]

/-- The character of a point is smooth if the characters of `T` over `L` are finitely
generated. -/
theorem isSmoothCharacter_torusUnramifiedCharactersEquiv
    [Group.FG (CharacterGroup k L H)]
    (s : WithConv (MonoidAlgebra R (fixedCocharacters H σ) →ₐ[R] A)) :
    IsSmoothCharacter (torusUnramifiedCharactersEquiv hsplit hσ s : WithConv (H →ₐ[k] E) →* Aˣ) :=
  have := (algebraMap L (Breve E)).domain_nontrivial
  (isOpen_generatedByCompactSubgroups_of_splitsOver hsplit)
    |>.isSmoothCharacter_of_mem_unramifiedCharacters
    (torusUnramifiedCharactersEquiv hsplit hσ s).property

/-- The point of an unramified character `θ` sends a `σ`-fixed cocharacter `λ` to `θ(λ(π))`,
for every uniformizer `π` of `E`. -/
theorem pointsMulEquiv_torusUnramifiedCharactersEquiv_symm_apply {π : Eˣ}
    (hπ : IsUniformizer E π) (θ : unramifiedCharacters (WithConv (H →ₐ[k] E)) Aˣ)
    (l : fixedCocharacters H σ) :
    DiagonalizableGroup.pointsMulEquiv
        ((torusUnramifiedCharactersEquiv (R := R) hsplit hσ).symm θ) l =
      (θ : WithConv (H →ₐ[k] E) →* Aˣ)
        (pointOfFixedCocharacter hsplit hσ
          (fixedPoints_frobenius E) π l) := by
  rw [torusUnramifiedCharactersEquiv]
  have h := (torusValuation_surjective hsplit hσ)
    |>.pointsMulEquiv_pointsUnramifiedCharactersEquiv_symm_apply (R := R)
      (generatedByCompactSubgroups_eq_ker_torusValuation hsplit hσ) θ
      (pointOfFixedCocharacter hsplit hσ
        (fixedPoints_frobenius E) π l)
  rwa [torusValuation_pointOfFixedCocharacter hsplit hσ hπ] at h

/-- **Naturality of the dictionary in the coefficients.** -/
theorem torusUnramifiedCharactersEquiv_mapValue {B : Type*} [CommSemiring B] [Algebra R B]
    (f : A →ₐ[R] B)
    (s : WithConv (MonoidAlgebra R (fixedCocharacters H σ) →ₐ[R] A)) :
    (torusUnramifiedCharactersEquiv hsplit hσ (AlgHom.mapValue f s) : WithConv (H →ₐ[k] E) →* Bˣ) =
      (Units.map f.toMonoidHom).comp (torusUnramifiedCharactersEquiv hsplit hσ s) := by
  rw [torusUnramifiedCharactersEquiv, torusUnramifiedCharactersEquiv,
    Function.Surjective.pointsUnramifiedCharactersEquiv_mapValue]

/-- **Naturality of the dictionary in the group.** For a morphism `φ` from `T' = Spec H'` to `T`,
the pullback to `T'(E)` of the character of a point `s` is the character of the image of `s` under
the morphism of diagonalizable groups given by the map of `φ` on fixed cocharacters. -/
theorem torusUnramifiedCharactersEquiv_pointsMap {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')]
    (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')
    (s : WithConv (MonoidAlgebra R (fixedCocharacters H σ) →ₐ[R] A)) :
    (torusUnramifiedCharactersEquiv hsplit' hσ
        (DiagonalizableGroup.pointsMap (φ.fixedCocharactersMap σ) s) :
          WithConv (H' →ₐ[k] E) →* Aˣ) =
      (torusUnramifiedCharactersEquiv hsplit hσ s : WithConv (H →ₐ[k] E) →* Aˣ).comp
        (BialgHom.mapDomain φ) := by
  refine MonoidHom.ext fun t ↦ ?_
  rw [MonoidHom.comp_apply, torusUnramifiedCharactersEquiv_apply_apply,
    torusUnramifiedCharactersEquiv_apply_apply, torusValuation_mapDomain hsplit hσ hsplit',
    DiagonalizableGroup.pointsMulEquiv_pointsMap, MonoidHom.comp_apply]

end Characters

end TauCeti.MaxUnramifiedCompletion
