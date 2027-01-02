/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.UnramifiedCharacters
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.FixedCocharacter
public import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
public import TauCeti.NumberTheory.LocalField.CharacterValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.Topology.Algebra.Group.Generation.CompactSubgroups
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.GaloisPoints
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Topology
import TauCeti.Topology.Algebra.Group.DiscreteCoordinates
import TauCeti.Topology.Algebra.PointTopology.Bounded
import TauCeti.Topology.Algebra.ValuativeRel.NormalizedValuation

/-!
# Unramified characters of an unramified torus

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` the Frobenius of `Breve E` over `E`. Let `T = Spec H` be an affine group over `E`
which becomes diagonalizable over `Breve E`, for instance an unramified torus, and let `X` be the
group of its characters over `Breve E`. Let `Y = Hom(X, ℤ)^σ` be the group of cocharacters fixed by
Frobenius.

The valuation of a point `t` of `T(E)` is the cocharacter `χ ↦ v(χ(t))`, for the normalized
valuation `v` of `Breve E`. This file proves that the valuation is a surjective homomorphism from
`T(E)` to `Y`, split by `λ ↦ λ(π)` for every uniformizer `π` of `E`, and that its kernel is the
subgroup `T(E)⁰` of compact elements, which is itself compact, and open if `X` is finitely
generated. So `T(E) / T(E)⁰` is isomorphic to `Y`. The elements of `Y` come from the cocharacters
`ν` of `T` over `E`, so every point of `T(E)` is the product of a value `ν(π)` and an element of
`T(E)⁰`.

A character of `T(E)` is unramified if it is trivial on `T(E)⁰`
(`TauCeti.unramifiedCharacters`). The unramified characters with
values in the units of a commutative algebra `A` are therefore the homomorphisms from `Y` to `Aˣ`,
that is, the `A`-valued points of the diagonalizable group with character group `Y`. The point `s`
corresponds to the character `t ↦ s(v(t))`, and the unramified character `θ` to the point
`λ ↦ θ(λ(π))`.

If `T` is a torus, the diagonalizable group with character group `Y` is the group scheme of
Frobenius coinvariants of the dual torus: the quotient, as a group scheme, of the torus with
character group `Hom(X, ℤ)` by the image of `y ↦ y / σ(y)`. The `A`-valued points of this quotient
need not be the quotient of the `A`-valued points.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.torusValuation`: the valuation `T(E) → Y`.
* `TauCeti.MaxUnramifiedCompletion.torusQuotientGeneratedByCompactSubgroupsEquiv`: the isomorphism
  from `T(E) / T(E)⁰` to `Y`.
* `TauCeti.MaxUnramifiedCompletion.torusUnramifiedCharactersEquiv`: the isomorphism from the points
  of the diagonalizable group with character group `Y` to the group of unramified characters.

## Main results

* `TauCeti.MaxUnramifiedCompletion.exists_inv_pointsHom_mul_mem_ker_torusValuation`: every point of
  `T(E)` is the product of `ν(π)`, for a cocharacter `ν` over `E`, and a point of trivial valuation.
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
open TauCeti.Cocharacter TauCeti.MultiplicativeType
open scoped TensorProduct TauCeti.PointTopology

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [CommRing H] [HopfAlgebra E H]
  (hsplit : SplitsOver E (Breve E) H)

/-! ### The valuation of a rational point -/

/-- **The valuation of a rational point.** The valuation of a point `t` of `T(E)` is the
Frobenius-fixed cocharacter `χ ↦ v(χ(t))`, for the normalized valuation `v` of `Breve E`. -/
noncomputable def torusValuation :
    WithConv (H →ₐ[E] E) →* fixedCocharacters H (frobenius E) :=
  fixedCocharacterOfPoint hsplit normalizedValuation_comp_frobenius

/-- The valuation of rational points is the homomorphism `fixedCocharacterOfPoint` given by the
normalized valuation of `Breve E`. -/
theorem torusValuation_def :
    torusValuation hsplit = fixedCocharacterOfPoint hsplit normalizedValuation_comp_frobenius := by
  rw [torusValuation]

/-- The pairing of the valuation of `t` with a character `χ` is the normalized valuation of
`χ(t)`. -/
@[simp]
theorem toAdd_torusValuation_apply_ofMul (t : WithConv (H →ₐ[E] E))
    (χ : CharacterGroup E (Breve E) H) :
    (torusValuation hsplit t : Multiplicative (CocharacterGroup E (Breve E) H)).toAdd (.ofMul χ) =
      ((valuation (Breve E)).normalizedValuation (splitPointsMulEquiv (Breve E) hsplit
        (AlgHom.mapValue (Algebra.ofId E (Breve E)) t) χ)).toAdd := by
  rw [torusValuation_def, coe_fixedCocharacterOfPoint, toAdd_cocharacterOfPoint_apply_ofMul]

/-- For a character `χ` defined over `E`, the pairing of the valuation of `t` with `χ` is the
normalized valuation in `E` of the value `χ(t)`, that is, `characterValuation E H E t χ`. -/
@[simp↓]
theorem toAdd_torusValuation_groupLikeBaseChange (t : WithConv (H →ₐ[E] E)) (χ : GroupLike E H) :
    (torusValuation hsplit t : Multiplicative (CocharacterGroup E (Breve E) H)).toAdd
        (.ofMul (groupLikeBaseChange χ)) =
      (characterValuation E H E t χ).toAdd := by
  rw [toAdd_torusValuation_apply_ofMul, characterValuation_apply,
    ← Units.normalizedValuation_algebraMap_breve]
  congr 2
  ext
  simp

/-- A rational point has trivial valuation exactly when all characters have values of valuation `1`
at it. -/
theorem mem_ker_torusValuation_iff {t : WithConv (H →ₐ[E] E)} :
    t ∈ (torusValuation hsplit).ker ↔ ∀ χ : CharacterGroup E (Breve E) H,
      valuation (Breve E) (splitPointsMulEquiv (Breve E) hsplit
        (AlgHom.mapValue (Algebra.ofId E (Breve E)) t) χ : Breve E) = 1 := by
  simp only [MonoidHom.mem_ker, torusValuation_def, fixedCocharacterOfPoint_eq_one_iff,
    Valuation.normalizedValuation_eq_one_iff]

/-- For a uniformizer `π` of `E`, the valuation of the rational point `λ(π)` is `λ`. -/
-- Not `@[simp]`: `isUniformizer_def` simplifies the hypothesis, so `simp` could not discharge it.
theorem torusValuation_pointOfFixedCocharacter {π : Eˣ} (hπ : IsUniformizer E π)
    (l : fixedCocharacters H (frobenius E)) :
    torusValuation hsplit (pointOfFixedCocharacter hsplit (fixedPoints_frobenius E) π l) = l := by
  rw [torusValuation_def, fixedCocharacterOfPoint_pointOfFixedCocharacter hsplit _ _
    (normalizedValuation_algebraMap_of_isUniformizer hπ)]

/-- Every Frobenius-fixed cocharacter is the valuation of a rational point. -/
theorem torusValuation_surjective : Function.Surjective (torusValuation hsplit) := fun l ↦
  let ⟨_, hπ⟩ := exists_isUniformizer E
  ⟨_, torusValuation_pointOfFixedCocharacter hsplit hπ l⟩

/-- **The rational points of a group that splits over `Breve E`.** Let `π` be a uniformizer of `E`.
Every `t ∈ T(E)` is the product of `ν(π)`, for a cocharacter `ν` of `T` over `E`, and a point of
trivial valuation. -/
theorem exists_inv_pointsHom_mul_mem_ker_torusValuation {π : Eˣ} (hπ : IsUniformizer E π)
    (t : WithConv (H →ₐ[E] E)) :
    ∃ ν : H →ₐc[E] LaurentPolynomial E, (pointsHom E ν π)⁻¹ * t ∈ (torusValuation hsplit).ker := by
  obtain ⟨ν, hν⟩ := (mem_fixedCocharacters_iff_exists (FaithfulSMul.algebraMap_injective _ _)
    (fixedPoints_frobenius E).subset hsplit).mp (torusValuation hsplit t).property
  refine ⟨ν, ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv,
    ← pointOfFixedCocharacter_eq_pointsHom (fixedPoints_frobenius E) hsplit hν,
    torusValuation_pointOfFixedCocharacter hsplit hπ, inv_mul_cancel]

/-- If Frobenius acts on the characters by inversion, all rational points have trivial
valuation. -/
theorem torusValuation_eq_one_of_smul_eq_inv
    (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹)
    (t : WithConv (H →ₐ[E] E)) : torusValuation hsplit t = 1 :=
  Subtype.ext <| Subgroup.mem_bot.mp <|
    (fixedCocharacters_eq_bot_of_smul_eq_inv hinv).le (torusValuation hsplit t).property

/-- **Naturality of the valuation** in the group. -/
theorem torusValuation_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra E H']
    (hsplit' : SplitsOver E (Breve E) H') (φ : H →ₐc[E] H') (t : WithConv (H' →ₐ[E] E)) :
    torusValuation hsplit (BialgHom.mapDomain φ t) =
      φ.fixedCocharactersMap (frobenius E) (torusValuation hsplit' t) := by
  rw [torusValuation_def, torusValuation_def, fixedCocharacterOfPoint_mapDomain hsplit _ hsplit']

/-! ### The kernel of the valuation -/

/-- The normalized valuation of the value of a character is continuous on `T(E)`. -/
theorem continuous_normalizedValuation_splitPointsMulEquiv (χ : CharacterGroup E (Breve E) H) :
    Continuous fun t : WithConv (H →ₐ[E] E) ↦ (valuation (Breve E)).normalizedValuation
      (splitPointsMulEquiv (Breve E) hsplit (AlgHom.mapValue (Algebra.ofId E (Breve E)) t) χ) :=
  (valuation (Breve E)).continuous_normalizedValuation.comp <|
    (continuous_splitPointsMulEquiv_apply (Breve E) hsplit χ).comp <|
      AlgHom.continuous_mapValue (ψ := Algebra.ofId E (Breve E))
        (isClosedEmbedding_algebraMap E).continuous

/-- The kernel of the valuation is the intersection, over the characters `χ`, of the sets of points
`t` with `v(χ(t)) = 0`. -/
private theorem coe_ker_torusValuation :
    ((torusValuation hsplit).ker : Set (WithConv (H →ₐ[E] E))) =
      ⋂ χ : CharacterGroup E (Breve E) H, (fun t ↦ (valuation (Breve E)).normalizedValuation
        (splitPointsMulEquiv (Breve E) hsplit
          (AlgHom.mapValue (Algebra.ofId E (Breve E)) t) χ)) ⁻¹' {1} := by
  ext t
  simp only [SetLike.mem_coe, mem_ker_torusValuation_iff, Set.mem_iInter, Set.mem_preimage,
    Set.mem_singleton_iff, Valuation.normalizedValuation_eq_one_iff]

/-- The kernel of the valuation is closed. -/
theorem isClosed_ker_torusValuation :
    IsClosed ((torusValuation hsplit).ker : Set (WithConv (H →ₐ[E] E))) := by
  rw [coe_ker_torusValuation]
  exact isClosed_iInter fun χ ↦ (isClosed_discrete _).preimage
    (continuous_normalizedValuation_splitPointsMulEquiv hsplit χ)

/-- If the characters of `T` over `Breve E` are finitely generated, the kernel of the valuation is
open. -/
theorem isOpen_ker_torusValuation [Group.FG (CharacterGroup E (Breve E) H)] :
    IsOpen ((torusValuation hsplit).ker : Set (WithConv (H →ₐ[E] E))) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp ‹Group.FG (CharacterGroup E (Breve E) H)›
  have := hfin.to_subtype
  -- It is enough to test the finitely many generators.
  rw [← Set.univ_inter ((torusValuation hsplit).ker : Set (WithConv (H →ₐ[E] E)))]
  refine (torusValuation hsplit).isOpen_inter_ker_of_discrete_coordinates isOpen_univ
    (fun (χ : S) l ↦ (l : Multiplicative (CocharacterGroup E (Breve E) H)).toAdd (.ofMul χ.val))
    (fun χ ↦ ?_) fun t _ ht ↦ Subtype.ext <|
      intDual_eq_of_eqOn_dense (X := CharacterGroup E (Breve E) H) hS fun χ hχ ↦ ht ⟨χ, hχ⟩
  simp only [toAdd_torusValuation_apply_ofMul]
  exact (continuous_toAdd.comp
    (continuous_normalizedValuation_splitPointsMulEquiv hsplit χ.val)).continuousOn

/-- **The kernel of the valuation is compact.** -/
theorem isCompact_ker_torusValuation :
    IsCompact ((torusValuation hsplit).ker : Set (WithConv (H →ₐ[E] E))) := by
  -- The values of each function on `T` are bounded on the kernel, first in `Breve E`, then in `E`.
  have hbound (f : H) : ∃ γ : ValueGroupWithZero E, ∀ t ∈ (torusValuation hsplit).ker,
      valuation E (t.ofConv f) ≤ γ := by
    obtain ⟨δ, hδ⟩ := exists_forall_valuation_apply_le hsplit (valuation (Breve E)) f
    obtain ⟨γ, rfl⟩ := mapValueGroupWithZero_breve_surjective δ
    refine ⟨γ, fun t ht ↦ ?_⟩
    rw [← (ValuativeExtension.mapValueGroupWithZero_strictMono (A := E) (B := Breve E)).le_iff_le,
      ValuativeExtension.mapValueGroupWithZero_valuation]
    simpa [Algebra.ofId_apply] using
      hδ _ fun χ ↦ ((mem_ker_torusValuation_iff hsplit).mp ht χ).le
  choose γ hγ using hbound
  exact (isClosed_ker_torusValuation hsplit).isCompact_withConv_of_forall_apply_mem (a := id)
    (by simp) (fun f ↦ IsNonarchimedeanLocalField.isCompact_closedBall E (γ f))
    fun t ht f ↦ hγ f t ht

/-! ### The quotient by the compact elements -/

/-- **The kernel of the valuation is the group of compact elements** of `T(E)`. -/
theorem generatedByCompactSubgroups_eq_ker_torusValuation :
    generatedByCompactSubgroups (WithConv (H →ₐ[E] E)) = (torusValuation hsplit).ker := by
  refine le_antisymm (fun t ht ↦ (mem_ker_torusValuation_iff hsplit).mpr fun χ ↦ ?_)
    ((torusValuation hsplit).ker.le_generatedByCompactSubgroups
      (isCompact_ker_torusValuation hsplit))
  rw [← Valuation.normalizedValuation_eq_one_iff]
  -- The valuation of `χ(t)` is a compact element of the discrete torsion-free group `ℤ`.
  let f : WithConv (H →ₐ[E] E) →* Multiplicative ℤ :=
    ((valuation (Breve E)).normalizedValuation.comp (MonoidHom.eval (N := (Breve E)ˣ) χ)).comp <|
      (splitPointsMulEquiv (Breve E) hsplit).toMonoidHom.comp <|
        AlgHom.mapValue (Algebra.ofId E (Breve E))
  have hf : Continuous f :=
    (continuous_normalizedValuation_splitPointsMulEquiv hsplit χ).congr fun t ↦ by simp [f]
  simpa [f] using f.generatedByCompactSubgroups_le_ker hf ht

include hsplit in
/-- The compact elements of `T(E)` form an open subgroup if the characters of `T` over `Breve E` are
finitely generated. -/
theorem isOpen_generatedByCompactSubgroups_of_splitsOver [Group.FG (CharacterGroup E (Breve E) H)] :
    IsOpen (generatedByCompactSubgroups (WithConv (H →ₐ[E] E)) : Set (WithConv (H →ₐ[E] E))) := by
  rw [generatedByCompactSubgroups_eq_ker_torusValuation hsplit]
  exact isOpen_ker_torusValuation hsplit

/-- **The quotient of `T(E)` by its compact elements** is isomorphic to the group of
Frobenius-fixed cocharacters, by the valuation. -/
noncomputable def torusQuotientGeneratedByCompactSubgroupsEquiv :
    WithConv (H →ₐ[E] E) ⧸ generatedByCompactSubgroups (WithConv (H →ₐ[E] E)) ≃*
      fixedCocharacters H (frobenius E) :=
  QuotientGroup.liftEquiv _ (torusValuation_surjective hsplit)
    (generatedByCompactSubgroups_eq_ker_torusValuation hsplit)

/-- The isomorphism sends the class of `t` to the valuation of `t`. -/
@[simp]
theorem torusQuotientGeneratedByCompactSubgroupsEquiv_mk (t : WithConv (H →ₐ[E] E)) :
    torusQuotientGeneratedByCompactSubgroupsEquiv hsplit (QuotientGroup.mk t) =
      torusValuation hsplit t := by
  rw [torusQuotientGeneratedByCompactSubgroupsEquiv, QuotientGroup.liftEquiv_mk]

/-- For every uniformizer `π` of `E`, the inverse isomorphism sends `λ` to the class of `λ(π)`. -/
theorem torusQuotientGeneratedByCompactSubgroupsEquiv_symm_apply {π : Eˣ} (hπ : IsUniformizer E π)
    (l : fixedCocharacters H (frobenius E)) :
    (torusQuotientGeneratedByCompactSubgroupsEquiv hsplit).symm l =
      QuotientGroup.mk (pointOfFixedCocharacter hsplit (fixedPoints_frobenius E) π l) := by
  rw [MulEquiv.symm_apply_eq, torusQuotientGeneratedByCompactSubgroupsEquiv_mk,
    torusValuation_pointOfFixedCocharacter hsplit hπ]

/-! ### Unramified characters -/

section Characters

variable {M : Type*} [CommGroup M]

include hsplit in
/-- An unramified character is trivial on the points of trivial valuation. -/
theorem apply_eq_one_of_mem_unramifiedCharacters_of_torusValuation_eq_one
    {θ : WithConv (H →ₐ[E] E) →* M}
    (hθ : θ ∈ unramifiedCharacters (WithConv (H →ₐ[E] E)) M) {t : WithConv (H →ₐ[E] E)}
    (ht : torusValuation hsplit t = 1) : θ t = 1 :=
  mem_unramifiedCharacters_iff.mp hθ t <|
    (generatedByCompactSubgroups_eq_ker_torusValuation hsplit).ge (MonoidHom.mem_ker.mpr ht)

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- **The dictionary for unramified characters.** The points with values in `A` of the
diagonalizable group whose character group is the group of Frobenius-fixed cocharacters are the
unramified characters of `T(E)` with values in `Aˣ`. The point `s` corresponds to the character
`t ↦ s(v(t))`. -/
noncomputable def torusUnramifiedCharactersEquiv :
    WithConv (MonoidAlgebra R (fixedCocharacters H (frobenius E)) →ₐ[R] A) ≃*
      unramifiedCharacters (WithConv (H →ₐ[E] E)) Aˣ :=
  (torusValuation_surjective hsplit).pointsUnramifiedCharactersEquiv
    (generatedByCompactSubgroups_eq_ker_torusValuation hsplit)

/-- The character of a point `s` sends `t` to `s(v(t))`. -/
@[simp]
theorem torusUnramifiedCharactersEquiv_apply_apply
    (s : WithConv (MonoidAlgebra R (fixedCocharacters H (frobenius E)) →ₐ[R] A))
    (t : WithConv (H →ₐ[E] E)) :
    (torusUnramifiedCharactersEquiv hsplit s : WithConv (H →ₐ[E] E) →* Aˣ) t =
      DiagonalizableGroup.pointsMulEquiv s (torusValuation hsplit t) := by
  rw [torusUnramifiedCharactersEquiv,
    Function.Surjective.pointsUnramifiedCharactersEquiv_apply_apply]

/-- The character of a point is smooth if the characters of `T` over `Breve E` are finitely
generated. -/
theorem isSmoothCharacter_torusUnramifiedCharactersEquiv
    [Group.FG (CharacterGroup E (Breve E) H)]
    (s : WithConv (MonoidAlgebra R (fixedCocharacters H (frobenius E)) →ₐ[R] A)) :
    IsSmoothCharacter (torusUnramifiedCharactersEquiv hsplit s : WithConv (H →ₐ[E] E) →* Aˣ) :=
  (isOpen_generatedByCompactSubgroups_of_splitsOver hsplit)
    |>.isSmoothCharacter_of_mem_unramifiedCharacters
    (torusUnramifiedCharactersEquiv hsplit s).property

/-- The point of an unramified character `θ` sends a Frobenius-fixed cocharacter `λ` to `θ(λ(π))`,
for every uniformizer `π` of `E`. -/
theorem pointsMulEquiv_torusUnramifiedCharactersEquiv_symm_apply {π : Eˣ}
    (hπ : IsUniformizer E π) (θ : unramifiedCharacters (WithConv (H →ₐ[E] E)) Aˣ)
    (l : fixedCocharacters H (frobenius E)) :
    DiagonalizableGroup.pointsMulEquiv ((torusUnramifiedCharactersEquiv (R := R) hsplit).symm θ) l =
      (θ : WithConv (H →ₐ[E] E) →* Aˣ)
        (pointOfFixedCocharacter hsplit (fixedPoints_frobenius E) π l) := by
  rw [torusUnramifiedCharactersEquiv]
  have h := (torusValuation_surjective hsplit)
    |>.pointsMulEquiv_pointsUnramifiedCharactersEquiv_symm_apply (R := R)
      (generatedByCompactSubgroups_eq_ker_torusValuation hsplit) θ
      (pointOfFixedCocharacter hsplit (fixedPoints_frobenius E) π l)
  rwa [torusValuation_pointOfFixedCocharacter hsplit hπ] at h

/-- **Naturality of the dictionary in the coefficients.** -/
theorem torusUnramifiedCharactersEquiv_mapValue {B : Type*} [CommSemiring B] [Algebra R B]
    (f : A →ₐ[R] B)
    (s : WithConv (MonoidAlgebra R (fixedCocharacters H (frobenius E)) →ₐ[R] A)) :
    (torusUnramifiedCharactersEquiv hsplit (AlgHom.mapValue f s) : WithConv (H →ₐ[E] E) →* Bˣ) =
      (Units.map f.toMonoidHom).comp (torusUnramifiedCharactersEquiv hsplit s) := by
  rw [torusUnramifiedCharactersEquiv, torusUnramifiedCharactersEquiv,
    Function.Surjective.pointsUnramifiedCharactersEquiv_mapValue]

/-- **Naturality of the dictionary in the group.** For a morphism `φ` from `T' = Spec H'` to `T`,
the pullback to `T'(E)` of the character of a point `s` is the character of the image of `s` under
the morphism of diagonalizable groups given by the map of `φ` on fixed cocharacters. -/
theorem torusUnramifiedCharactersEquiv_pointsMap {H' : Type*} [CommRing H'] [HopfAlgebra E H']
    (hsplit' : SplitsOver E (Breve E) H') (φ : H →ₐc[E] H')
    (s : WithConv (MonoidAlgebra R (fixedCocharacters H (frobenius E)) →ₐ[R] A)) :
    (torusUnramifiedCharactersEquiv hsplit'
        (DiagonalizableGroup.pointsMap (φ.fixedCocharactersMap (frobenius E)) s) :
          WithConv (H' →ₐ[E] E) →* Aˣ) =
      (torusUnramifiedCharactersEquiv hsplit s : WithConv (H →ₐ[E] E) →* Aˣ).comp
        (BialgHom.mapDomain φ) := by
  refine MonoidHom.ext fun t ↦ ?_
  rw [MonoidHom.comp_apply, torusUnramifiedCharactersEquiv_apply_apply,
    torusUnramifiedCharactersEquiv_apply_apply, torusValuation_mapDomain hsplit hsplit',
    DiagonalizableGroup.pointsMulEquiv_pointsMap, MonoidHom.comp_apply]

end Characters

end TauCeti.MaxUnramifiedCompletion
