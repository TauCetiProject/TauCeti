/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
public import TauCeti.Algebra.Group.TypeTags.IntDual
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.LinearAlgebra.RootSystem.WeightAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Rational
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The absolute root datum of a reductive group, with its Galois action

Let `G = Spec H` be a reductive group over a field `k`, not necessarily split, and let `T` be a
torus of `G` which is maximal over an algebraic closure. Then `X^*(T)`, the group of characters of
`T` over the algebraic closure, carries the absolute root datum of `G`, and the absolute Galois
group acts on it. `TauCeti.AbsoluteRootData` is such a torus together with a presentation of this
root datum by a reduced integral root datum `Ψ` with a base:

* the weight lattice of `Ψ` is identified with `X^*(T)`, which also identifies its coweight lattice
  with the cocharacters (`TauCeti.AbsoluteRootData.cocharacterEquiv`);
* the roots of `Ψ` are the nonzero weights of `T` on the Lie algebra of `G`;
* the reflections of `Ψ` are induced by points of `G` normalizing `T`. A finite group contains at
  most one reflection in a given vector, so this determines the coroots;
* a finite Galois extension splitting `T` is chosen.

The Galois action is not part of the data; it is constructed.

* `TauCeti.AbsoluteRootData.torusGaloisAction` is the action on `Ψ` which is the Galois action on
  `X^*(T)`. That it respects the coroots uses that the Galois group normalizes the Weyl group.
* It need not preserve the base. `TauCeti.AbsoluteRootData.galoisAction` is its composite with the
  projection of the automorphisms of `Ψ` onto those preserving the base, along the Weyl group. This
  is the action used to define the dual group.

Both actions are trivial on the automorphisms fixing the splitting field, so they factor through
its finite Galois group (`TauCeti.AbsoluteRootData.galoisAction_factor`).

## Main definitions

* `TauCeti.AbsoluteRootData`: an absolute root datum of a reductive group.
* `TauCeti.AbsoluteRootData.torusGaloisAction`: the Galois action on the absolute root datum of the
  torus.
* `TauCeti.AbsoluteRootData.galoisAction`: the Galois action on the based root datum, and
  `TauCeti.AbsoluteRootData.basedGaloisAction`: the same action with values in the based
  automorphisms.
* `TauCeti.AbsoluteRootData.splittingAction`: the action of the Galois group of the splitting field
  on the based root datum, and `TauCeti.AbsoluteRootData.basedSplittingAction`: the same action with
  values in the based automorphisms.
* `TauCeti.AbsoluteRootData.torusRestriction`: the coordinate map of the torus over the algebraic
  closure, with values in the group algebra of its characters.
* `TauCeti.AbsoluteRootData.cocharacterEquiv`: the coweights are the cocharacters of the torus.
* `TauCeti.AbsoluteRootData.cocharacterHom`: a coweight as a homomorphism from the characters of the
  torus to `ℤ`.
* `TauCeti.AbsoluteRootData.characterMulEquiv`: the isomorphism between the characters of two tori
  attached to a linear equivalence of the weights.

## Main results

* `TauCeti.AbsoluteRootData.finite_index`, `TauCeti.AbsoluteRootData.module_free` and
  `TauCeti.AbsoluteRootData.module_finite`: there are finitely many roots, and the weight lattice is
  free of finite rank.
* `TauCeti.AbsoluteRootData.isMaximalTorus_kerOfSurjective_torusRestriction`: the kernel of the
  restriction to the torus is a maximal torus over the algebraic closure.
* `TauCeti.AbsoluteRootData.cocharacterHom_bijective`: every homomorphism from the characters of the
  torus to `ℤ` comes from exactly one coweight.
* `TauCeti.AbsoluteRootData.exists_groupLikeBaseChange_eq_characterEquiv_iff`: a character of the
  torus is defined over `k` exactly when the Galois action fixes it.
* `TauCeti.AbsoluteRootData.galoisAction_eq_iff`: the based action of `σ` is the only based
  automorphism that agrees with the action on the characters of the torus up to the Weyl group.
* `TauCeti.AbsoluteRootData.galoisAction_eq_one_iff`: the based action of `σ` is trivial exactly
  when `σ` acts on the characters of the torus through the Weyl group.
* `TauCeti.AbsoluteRootData.galoisAction_smul_of_mem_corootKer`: the two actions agree on the
  weights killed by every coroot.
* `TauCeti.AbsoluteRootData.galoisAction_eq_torusGaloisAction`: the two actions agree if the action
  on the characters of the torus preserves the base, as for a quasi-split group and the base of a
  Borel subgroup over `k` containing the torus.
* `TauCeti.AbsoluteRootData.galoisAction_factor`: the action factors through the Galois group of the
  splitting field.
* `TauCeti.AbsoluteRootData.continuous_restrictSplittingField`: the restriction to the splitting
  field is continuous for the Krull topology.
* `TauCeti.AbsoluteRootData.restrictSplittingField_comp_surjective`: a homomorphism with dense range
  to the absolute Galois group maps onto the Galois group of the splitting field.
* `TauCeti.AbsoluteRootData.torusGaloisAction_eq_one_of_split_self`,
  `TauCeti.AbsoluteRootData.galoisAction_eq_one_of_split` and
  `TauCeti.AbsoluteRootData.splittingAction_eq_one_of_split`: the actions are trivial if the torus
  splits over `k`.
* `TauCeti.AbsoluteRootData.character_rank_zero` and
  `TauCeti.AbsoluteRootData.cocharacter_rank_zero`: if the torus has no nonzero characters, both
  lattices vanish.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local II*, 4.1.2.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.1.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

/-- **An absolute root datum of a reductive group** `G = Spec H` over a field `k`: a torus of `G`
which is maximal over an algebraic closure, a reduced root datum with a base, and an identification
of its weights with the characters of the torus over the algebraic closure, for which the roots are
the nonzero weights of the adjoint action and the reflections are induced by the normalizer of the
torus; together with a finite Galois extension splitting the torus. The Galois action is
`TauCeti.AbsoluteRootData.galoisAction`. -/
structure AbsoluteRootData {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (ι X Y : Type*) [AddCommGroup X] [AddCommGroup Y] where
  /-- The group is reductive. -/
  reductive : reductiveCommHopfAlgProperty k H
  /-- The Hopf ideal cutting out the torus. -/
  torus : HopfIdeal k H.obj
  /-- The torus is a maximal torus over the algebraic closure. -/
  isMaximalTorus_baseChange :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) torus)
  /-- The root datum. -/
  rootDatum : RootDatum ι X Y
  /-- The root datum is reduced. -/
  isReduced : rootDatum.IsReduced
  /-- The base of the root datum. -/
  base : rootDatum.Base
  /-- The weights are the characters of the torus over the algebraic closure. -/
  characterEquiv :
    X ≃ₗ[ℤ] CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj torus)
  /-- The roots are the nonzero weights of the torus on the Lie algebra. -/
  image_range_root : characterEquiv '' Set.range rootDatum.root =
    torus.absoluteRoots isMaximalTorus_baseChange.of_baseChange_of_isAlgebraic.torus
  /-- The reflections are induced by points normalizing the torus. -/
  exists_reflection (i : ι) : ∃ w ∈ torus.absoluteWeylGroup
      isMaximalTorus_baseChange.of_baseChange_of_isAlgebraic.torus,
    ∀ x, (characterEquiv (rootDatum.reflection i x)).toMul = w (characterEquiv x).toMul
  /-- A finite Galois extension splitting the torus. -/
  splittingField : FiniteGaloisIntermediateField k (AlgebraicClosure k)
  /-- The torus splits over the splitting field. -/
  split : splitTorusCommHopfAlgProperty splittingField
    (FiniteTypeCommHopfAlgCat.baseChange (K := splittingField)
      (FiniteTypeCommHopfAlgCat.quotient H torus))

namespace AbsoluteRootData

attribute [instance] isReduced

variable {k : Type u} [Field k] {H H' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H' ι' X' Y')

/-! ### The torus and its lattices -/

/-- The torus of an absolute root datum is a torus over the base field. -/
theorem isTorus : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H D.torus) :=
  D.isMaximalTorus_baseChange.of_baseChange_of_isAlgebraic.torus

/-- The torus of an absolute root datum is a maximal torus over the base field. -/
theorem isMaximalTorus : HopfIdeal.IsMaximalTorus k H.obj D.torus :=
  D.isMaximalTorus_baseChange.of_baseChange_of_isAlgebraic

/-- A character is an absolute root exactly when it is the character of a root. -/
theorem mem_absoluteRoots_iff
    {χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus)} :
    χ ∈ D.torus.absoluteRoots D.isTorus ↔ ∃ i, D.characterEquiv (D.rootDatum.root i) = χ := by
  rw [← D.image_range_root]
  simp

include D in
/-- An absolute root datum has finitely many roots. -/
theorem finite_index : Finite ι :=
  have := (D.torus.finite_absoluteRoots D.isTorus).to_subtype
  Finite.of_injective (β := D.torus.absoluteRoots D.isTorus)
    (fun i ↦ ⟨_, D.mem_absoluteRoots_iff.mpr ⟨i, rfl⟩⟩) fun _ _ h ↦
      D.rootDatum.root.injective (D.characterEquiv.injective (congrArg Subtype.val h))

/-- The torus of an absolute root datum, as an object of the category of tori. -/
@[expose]
noncomputable def torusObj : TorusCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.quotient H D.torus, D.isTorus⟩

/-- **The restriction to the torus** over the algebraic closure, with values in the group algebra of
its characters: the coordinate map of the closed immersion `T → G` over the algebraic closure, where
`T` is the diagonalizable group with this character group. -/
noncomputable def torusRestriction :
    AlgebraicClosure k ⊗[k] H.obj →ₐc[AlgebraicClosure k] MonoidAlgebra (AlgebraicClosure k)
      (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus)) :=
  (CommHopfAlgCat.mkQuotient H.obj D.torus).hom.characterRestriction
    (D.isTorus.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top

/-- The restriction to the torus in terms of `BialgHom.characterRestriction`. -/
theorem torusRestriction_def :
    D.torusRestriction = (CommHopfAlgCat.mkQuotient H.obj D.torus).hom.characterRestriction
      (D.isTorus.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top :=
  (rfl)

/-- The restriction to the torus is surjective. -/
theorem torusRestriction_surjective : Function.Surjective D.torusRestriction :=
  BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective H.obj D.torus)

/-- A function restricts to zero on the torus exactly when it belongs to the base change of the
ideal of the torus. -/
@[simp]
theorem torusRestriction_eq_zero_iff {x : AlgebraicClosure k ⊗[k] H.obj} :
    D.torusRestriction x = 0 ↔
      x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) D.torus := by
  rw [torusRestriction_def, BialgHom.characterRestriction_mkQuotient_eq_zero_iff]

/-- The kernel of the restriction to the torus is a maximal torus over the algebraic closure. -/
theorem isMaximalTorus_kerOfSurjective_torusRestriction :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (HopfIdeal.kerOfSurjective
        (K := MonoidAlgebra (AlgebraicClosure k)
          (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus)))
        D.torusRestriction D.torusRestriction_surjective) := by
  convert D.isMaximalTorus_baseChange
  ext x
  rw [HopfIdeal.mem_kerOfSurjective]
  exact D.torusRestriction_eq_zero_iff

include D in
/-- The weight lattice of an absolute root datum is free: it is the character lattice of a torus. -/
theorem module_free : Module.Free ℤ X :=
  have ⟨_, ⟨φ⟩⟩ := exists_characterLattice_addEquiv_of_torus k _ D.isTorus
  .of_equiv (D.characterEquiv.trans φ.toIntLinearEquiv).symm

include D in
/-- The weight lattice of an absolute root datum is finitely generated: it is the character lattice
of a torus. -/
theorem module_finite : Module.Finite ℤ X :=
  have ⟨_, ⟨φ⟩⟩ := exists_characterLattice_addEquiv_of_torus k _ D.isTorus
  .equiv (D.characterEquiv.trans φ.toIntLinearEquiv).symm

/-- The dual of the root datum is reduced. -/
instance isReduced_flip : D.rootDatum.flip.IsReduced :=
  have := D.finite_index
  D.rootDatum.flip_isReduced

/-- **The coweights are the cocharacters** of the torus over the algebraic closure: the
identification dual to `TauCeti.AbsoluteRootData.characterEquiv`. -/
noncomputable def cocharacterEquiv : Y ≃ₗ[ℤ] MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
    D.torusObj.toMultiplicativeTypeCommHopfAlgCat :=
  (D.rootDatum.flip.toLinearMap.toPerfPair.trans D.characterEquiv.symm.dualMap).trans
    (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
      D.torusObj.toMultiplicativeTypeCommHopfAlgCat).symm

/-- **The pairing of the root datum is the evaluation pairing** of characters and cocharacters. -/
@[simp]
theorem cocharacterLatticeLinearEquivDual_cocharacterEquiv (x : X) (y : Y) :
    MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual _ (D.cocharacterEquiv y)
      (D.characterEquiv x) = D.rootDatum.toLinearMap x y := by
  have h : MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
      D.torusObj.toMultiplicativeTypeCommHopfAlgCat (D.cocharacterEquiv y) =
        D.characterEquiv.symm.dualMap (D.rootDatum.flip.toLinearMap.toPerfPair y) := by
    rw [cocharacterEquiv]
    -- The last factor of this composite is the inverse of `cocharacterLatticeLinearEquivDual`.
    -- Rewriting with `LinearEquiv.trans_apply` fails, because the characters of `D.torusObj` are
    -- those of the quotient by `D.torus` only after unfolding `torusObj`.
    exact (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
      D.torusObj.toMultiplicativeTypeCommHopfAlgCat).apply_symm_apply _
  have h' : D.characterEquiv.symm.dualMap (D.rootDatum.flip.toLinearMap.toPerfPair y)
      (D.characterEquiv x) = D.rootDatum.toLinearMap x y := by
    simp
  exact (LinearMap.congr_fun h _).trans h'

/-- The homomorphism `χ ↦ ⟨χ, y⟩` from the characters of the torus to `ℤ` given by an element `y` of
the cocharacter lattice. -/
noncomputable def cocharacterHom (y : Y) :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) →*
      Multiplicative ℤ :=
  (AddEquiv.toMultiplicativeLeft D.characterEquiv.toAddEquiv).monoidHomCongrLeftEquiv
    (D.rootDatum.coweightCocharacter y)

/-- The homomorphism of `y` sends the character of `x` to the pairing `⟨x, y⟩`. -/
@[simp]
theorem cocharacterHom_apply (y : Y) (x : X) :
    D.cocharacterHom y (D.characterEquiv x).toMul =
      .ofAdd (D.rootDatum.toLinearMap x y) := by
  simp [cocharacterHom]

/-- A homomorphism from the characters of the torus is that of `y` exactly when it sends the
character of `x` to the pairing `⟨x, y⟩`, for all `x`. -/
theorem cocharacterHom_eq_iff {y : Y}
    {φ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) →*
      Multiplicative ℤ} :
    D.cocharacterHom y = φ ↔
      ∀ x, φ (D.characterEquiv x).toMul = .ofAdd (D.rootDatum.toLinearMap x y) := by
  refine ⟨fun h x ↦ by rw [← h, cocharacterHom_apply], fun h ↦ MonoidHom.ext fun χ ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, (D.characterEquiv x).toMul = χ :=
    ⟨D.characterEquiv.symm (.ofMul χ), by rw [LinearEquiv.apply_symm_apply, toMul_ofMul]⟩
  rw [cocharacterHom_apply, h]

/-- The homomorphism of `0` is trivial. -/
@[simp]
theorem cocharacterHom_zero : D.cocharacterHom 0 = 1 :=
  D.cocharacterHom_eq_iff.mpr fun x ↦ by simp

/-- The homomorphism of a sum is the product of the homomorphisms. -/
@[simp]
theorem cocharacterHom_add (y y' : Y) :
    D.cocharacterHom (y + y') = D.cocharacterHom y * D.cocharacterHom y' :=
  D.cocharacterHom_eq_iff.mpr fun x ↦ by simp

/-- The homomorphism of `-y` is the inverse of the homomorphism of `y`. -/
@[simp]
theorem cocharacterHom_neg (y : Y) : D.cocharacterHom (-y) = (D.cocharacterHom y)⁻¹ :=
  D.cocharacterHom_eq_iff.mpr fun x ↦ by simp

/-- The homomorphism of a difference is the quotient of the homomorphisms. -/
@[simp]
theorem cocharacterHom_sub (y y' : Y) :
    D.cocharacterHom (y - y') = D.cocharacterHom y / D.cocharacterHom y' :=
  D.cocharacterHom_eq_iff.mpr fun x ↦ by simp

/-- The homomorphism of an integer multiple `n • y` is the `n`-th power of the homomorphism
of `y`. -/
@[simp]
theorem cocharacterHom_zsmul (n : ℤ) (y : Y) :
    D.cocharacterHom (n • y) = D.cocharacterHom y ^ n :=
  D.cocharacterHom_eq_iff.mpr fun x ↦ by simp [← ofAdd_zsmul]

/-- Under the duality between characters and cocharacters of the torus, the homomorphism of `y` is
the cocharacter `D.cocharacterEquiv y` of the torus. -/
theorem toAdd_intDualMulEquiv_cocharacterHom (y : Y) :
    (MonoidHom.intDualMulEquiv (D.cocharacterHom y)).toAdd =
      MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
        D.torusObj.toMultiplicativeTypeCommHopfAlgCat (D.cocharacterEquiv y) := by
  refine LinearMap.ext fun χ ↦ ?_
  obtain ⟨x, rfl⟩ := D.characterEquiv.surjective χ
  -- The evaluation lemma is about the characters of `D.torusObj`. They are the characters of the
  -- quotient by `D.torus` only after unfolding `torusObj`, so the lemma cannot be used by `rw`.
  refine Eq.trans ?_ (D.cocharacterLatticeLinearEquivDual_cocharacterEquiv x y).symm
  rw [← ofMul_toMul (D.characterEquiv x), MonoidHom.toAdd_intDualMulEquiv_apply_ofMul,
    cocharacterHom_apply, toAdd_ofAdd]

/-- The homomorphisms from the characters of the torus to `ℤ` are the elements of the cocharacter
lattice. -/
theorem cocharacterHom_bijective : Function.Bijective D.cocharacterHom :=
  (Equiv.bijective _).comp D.rootDatum.coweightCocharacter_bijective

/-- **If the torus has no nonzero characters, then the character lattice vanishes.** -/
theorem character_rank_zero [Subsingleton (CommHopfAlgCat.additiveCharacterGroup
    (CommHopfAlgCat.quotient H.obj D.torus))] : Subsingleton X :=
  D.characterEquiv.toEquiv.subsingleton

/-- **If the torus has no nonzero characters, then the cocharacter lattice vanishes.** -/
theorem cocharacter_rank_zero [Subsingleton (CommHopfAlgCat.additiveCharacterGroup
    (CommHopfAlgCat.quotient H.obj D.torus))] : Subsingleton Y :=
  have := D.character_rank_zero
  D.rootDatum.flip.toLinearMap.toPerfPair.toEquiv.subsingleton

include D in
/-- **The trivial group admits only the datum of rank zero.** -/
theorem subsingleton_of_algebraMap_surjective (h : Function.Surjective (algebraMap k H.obj)) :
    Subsingleton X := by
  have hsurj : Function.Surjective (algebraMap (AlgebraicClosure k)
      (AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient H.obj D.torus)) := by
    refine Algebra.TensorProduct.includeLeft_surjective (AlgebraicClosure k) (AlgebraicClosure k) ?_
    rw [← (CommHopfAlgCat.mkQuotient H.obj D.torus).hom.toAlgHom.comp_algebraMap]
    exact (CommHopfAlgCat.mkQuotient_surjective H.obj D.torus).comp h
  have hone (χ : CommHopfAlgCat.geometricCharacterGroup
      (CommHopfAlgCat.quotient H.obj D.torus)) : χ = 1 := by
    obtain ⟨a, ha⟩ := hsurj χ.val
    have h1 := χ.isGroupLikeElem_val.counit_eq_one
    rw [← ha, Bialgebra.counit_algebraMap] at h1
    exact GroupLike.val_injective (by rw [← ha, h1, map_one, GroupLike.val_one])
  have : Subsingleton (CommHopfAlgCat.additiveCharacterGroup
      (CommHopfAlgCat.quotient H.obj D.torus)) :=
    ⟨fun χ ψ ↦ Additive.toMul.injective ((hone _).trans (hone _).symm)⟩
  exact D.character_rank_zero

/-! ### The Galois action on the characters of the torus -/

/-- The action of the absolute Galois group on the weights, which is its action on the characters of
the torus. -/
noncomputable def weightAction : Field.absoluteGaloisGroup k →* (X ≃ₗ[ℤ] X) where
  toFun σ := (D.characterEquiv.trans (DistribMulAction.toModuleAut ℤ _ σ)).trans
    D.characterEquiv.symm
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]

/-- The action on the weights is the action on the characters of the torus. -/
@[simp]
theorem characterEquiv_weightAction (σ : Field.absoluteGaloisGroup k) (x : X) :
    D.characterEquiv (D.weightAction σ x) = σ • D.characterEquiv x := by
  simp [weightAction]

/-- A linear equivalence between the weights of two absolute root data, possibly of different
groups, as an isomorphism between the characters of their tori. -/
noncomputable def characterMulEquiv (g : X ≃ₗ[ℤ] X') :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) ≃*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H'.obj D'.torus) :=
  MulEquiv.toAdditive.symm (D.characterEquiv.symm.trans (g.trans D'.characterEquiv)).toAddEquiv

/-- The isomorphism of characters attached to `g` sends the character of `x` to that of `g x`. -/
@[simp]
theorem characterMulEquiv_apply (g : X ≃ₗ[ℤ] X') (x : X) :
    D.characterMulEquiv D' g (D.characterEquiv x).toMul = (D'.characterEquiv (g x)).toMul := by
  simp [characterMulEquiv]

/-- The isomorphism of characters attached to `g` is the only one which sends the character of `x`
to that of `g x`. -/
theorem characterMulEquiv_eq_iff {g : X ≃ₗ[ℤ] X'}
    {u : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) ≃*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H'.obj D'.torus)} :
    D.characterMulEquiv D' g = u ↔
      ∀ x, (D'.characterEquiv (g x)).toMul = u (D.characterEquiv x).toMul := by
  refine ⟨fun h x ↦ by rw [← h, characterMulEquiv_apply], fun h ↦ MulEquiv.ext fun χ ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, (D.characterEquiv x).toMul = χ :=
    ⟨D.characterEquiv.symm (.ofMul χ), by rw [LinearEquiv.apply_symm_apply, toMul_ofMul]⟩
  rw [characterMulEquiv_apply, h]

/-- A linear equivalence between the weights is determined by the isomorphism of characters attached
to it. -/
theorem characterMulEquiv_injective : Function.Injective (D.characterMulEquiv D') := fun _ _ h ↦
  LinearEquiv.ext fun x ↦ D'.characterEquiv.injective <| Additive.toMul.injective <| by
    rw [← D.characterMulEquiv_apply D', h, D.characterMulEquiv_apply D']

/-- The isomorphism of characters attached to the identity is the identity. -/
@[simp]
theorem characterMulEquiv_refl : D.characterMulEquiv D (.refl ℤ X) = .refl _ :=
  (D.characterMulEquiv_eq_iff D).mpr fun x ↦ by simp

/-- The isomorphism of characters attached to a composite is the composite. -/
theorem characterMulEquiv_trans {H'' : FiniteTypeCommHopfAlgCat.{u, u} k} {ι'' X'' Y'' : Type*}
    [AddCommGroup X''] [AddCommGroup Y''] (D'' : AbsoluteRootData H'' ι'' X'' Y'')
    (g : X ≃ₗ[ℤ] X') (g' : X' ≃ₗ[ℤ] X'') :
    D.characterMulEquiv D'' (g.trans g') =
      (D.characterMulEquiv D' g).trans (D'.characterMulEquiv D'' g') :=
  (D.characterMulEquiv_eq_iff D'').mpr fun x ↦ by simp

/-- The isomorphism of characters attached to the inverse is the inverse. -/
@[simp]
theorem characterMulEquiv_symm (g : X ≃ₗ[ℤ] X') :
    D'.characterMulEquiv D g.symm = (D.characterMulEquiv D' g).symm :=
  (D'.characterMulEquiv_eq_iff D).mpr fun x ↦ by
    rw [MulEquiv.eq_symm_apply, characterMulEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The isomorphism of characters given by an equivalence of root data is adjoint to its map on
the cocharacter lattices. -/
theorem cocharacterHom_comp_characterMulEquiv (f : D.rootDatum.Equiv D'.rootDatum) (y : Y') :
    (D'.cocharacterHom y).comp (D.characterMulEquiv D' f.weightEquiv).toMonoidHom =
      D.cocharacterHom (f.coweightEquiv y) :=
  ((D.cocharacterHom_eq_iff).mpr fun x ↦ by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, characterMulEquiv_apply,
      cocharacterHom_apply, RootPairing.Equiv.toLinearMap_weightEquiv]).symm

/-- Linear automorphisms of the weights, as automorphisms of the characters of the torus. -/
noncomputable def characterMulAut : (X ≃ₗ[ℤ] X) →* MulAut
    (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus)) where
  toFun v := D.characterMulEquiv D v
  map_one' := by rw [LinearEquiv.one_eq_refl, characterMulEquiv_refl, MulAut.one_def]
  map_mul' v w := by rw [LinearEquiv.mul_eq_trans, D.characterMulEquiv_trans D, MulAut.mul_def]

/-- The automorphism of the characters attached to `v` is the case `D' = D` of
`TauCeti.AbsoluteRootData.characterMulEquiv`. -/
@[simp]
theorem characterMulAut_apply (v : X ≃ₗ[ℤ] X) :
    D.characterMulAut v = D.characterMulEquiv D v :=
  (rfl)

/-- The linear automorphisms of the weights act faithfully on the characters of the torus. -/
theorem characterMulAut_injective : Function.Injective D.characterMulAut := fun v w h ↦
  D.characterMulEquiv_injective D <| by rwa [characterMulAut_apply, characterMulAut_apply] at h

/-- The reflections of the root datum act on the characters through the absolute Weyl group. -/
theorem characterMulEquiv_reflection_mem_absoluteWeylGroup (i : ι) :
    D.characterMulEquiv D (D.rootDatum.reflection i) ∈ D.torus.absoluteWeylGroup D.isTorus := by
  obtain ⟨w, hw, h⟩ := D.exists_reflection i
  rwa [(D.characterMulEquiv_eq_iff D).mpr h]

/-- The isomorphism of characters attached to the action of `σ` on the weights is the action of `σ`
on the characters. -/
@[simp]
theorem characterMulEquiv_weightAction (σ : Field.absoluteGaloisGroup k) :
    D.characterMulEquiv D (D.weightAction σ) = MulDistribMulAction.toMulAut _ _ σ :=
  (D.characterMulEquiv_eq_iff D).mpr fun x ↦ by
    rw [characterEquiv_weightAction, CommHopfAlgCat.toMul_smul,
      MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply]

/-- **The Galois action on the characters of the torus is by automorphisms of the root datum.** It
permutes the roots, and it respects the coroots because it normalizes the Weyl group. -/
theorem weightAction_mem_range_weightHom (σ : Field.absoluteGaloisGroup k) :
    D.weightAction σ ∈ (RootPairing.Equiv.weightHom D.rootDatum).range := by
  have := D.finite_index
  have hσ : D.characterMulAut (D.weightAction σ) = MulDistribMulAction.toMulAut _ _ σ := by
    rw [characterMulAut_apply, characterMulEquiv_weightAction]
  refine RootPairing.mem_range_weightHom_of_conj_mem D.characterMulAut_injective
    (D.torus.absoluteWeylGroup D.isTorus) (fun i ↦ ?_) (fun w hw ↦ ?_) fun i ↦ ?_
  · rw [characterMulAut_apply]
    exact D.characterMulEquiv_reflection_mem_absoluteWeylGroup i
  · rw [map_mul, map_mul, map_inv, hσ]
    exact D.torus.conj_mem_absoluteWeylGroup D.isTorus σ hw
  · obtain ⟨j, hj⟩ := D.mem_absoluteRoots_iff.mp <|
      (D.torus.smul_mem_absoluteRoots_iff D.isTorus σ).mpr (D.mem_absoluteRoots_iff.mpr ⟨i, rfl⟩)
    exact ⟨j, D.characterEquiv.injective (hj.trans (D.characterEquiv_weightAction σ _).symm)⟩

/-- **The Galois action on the absolute root datum of the torus**: the action whose weight maps are
the Galois action on the characters of the torus. It need not preserve the base. -/
noncomputable def torusGaloisAction : Field.absoluteGaloisGroup k →* D.rootDatum.Aut :=
  RootPairing.autOfWeightAction D.weightAction D.weightAction_mem_range_weightHom

/-- The action on the root datum of the torus is the Galois action on its characters. -/
@[simp]
theorem characterEquiv_torusGaloisAction_smul (σ : Field.absoluteGaloisGroup k) (x : X) :
    D.characterEquiv (D.torusGaloisAction σ • x) = σ • D.characterEquiv x := by
  rw [torusGaloisAction, RootPairing.autOfWeightAction_smul, characterEquiv_weightAction]

/-- A character of the torus is defined over the ground field exactly when the action on the root
datum of the torus fixes the corresponding weight. -/
theorem exists_groupLikeBaseChange_eq_characterEquiv_iff :
    (∃ g : GroupLike k (CommHopfAlgCat.quotient H.obj D.torus),
        groupLikeBaseChange g = (D.characterEquiv x).toMul) ↔
      ∀ σ, D.torusGaloisAction σ • x = x := by
  refine (D.isTorus.multiplicativeType.exists_groupLikeBaseChange_eq_iff _).trans <|
    forall_congr' fun σ ↦ ?_
  rw [← D.characterEquiv.injective.eq_iff, characterEquiv_torusGaloisAction_smul,
    ← Additive.toMul.injective.eq_iff, CommHopfAlgCat.toMul_smul]

/-- The isomorphism of characters attached to the action of `σ` on the root datum of the torus is
the action of `σ` on the characters. -/
@[simp]
theorem characterMulEquiv_torusGaloisAction (σ : Field.absoluteGaloisGroup k) :
    D.characterMulEquiv D (D.torusGaloisAction σ).weightEquiv =
      MulDistribMulAction.toMulAut _ _ σ := by
  rw [torusGaloisAction, RootPairing.weightEquiv_autOfWeightAction,
    characterMulEquiv_weightAction]

/-- The weight map of the action of `σ` on the root datum of the torus sends the weight of a
character to that of its image under `σ`. -/
-- Not `@[simp]`: `RootPairing.Equiv.weightEquiv_apply` rewrites the left side.
theorem toMul_characterEquiv_weightEquiv_torusGaloisAction (σ : Field.absoluteGaloisGroup k)
    (x : X) :
    (D.characterEquiv ((D.torusGaloisAction σ).weightEquiv x)).toMul =
      σ • (D.characterEquiv x).toMul := by
  rw [(D.characterMulEquiv_eq_iff D).mp (D.characterMulEquiv_torusGaloisAction σ),
    MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply]

/-- **The dual action on the root datum of the torus is the Galois action on its cocharacters.** -/
theorem cocharacterEquiv_dualGaloisAction_torusGaloisAction_smul
    (σ : Field.absoluteGaloisGroup k) (y : Y) :
    D.cocharacterEquiv (RootPairing.dualGaloisAction D.torusGaloisAction σ • y) =
      MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation _ σ
        (D.cocharacterEquiv y) := by
  refine MultiplicativeTypeCommHopfAlgCat.cocharacterLattice_ext fun χ ↦ ?_
  rw [MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation_apply_apply]
  obtain ⟨x, rfl⟩ := D.characterEquiv.surjective χ
  have hx : D.torusGaloisAction σ • (D.torusGaloisAction σ⁻¹ • x) = x := by
    rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have hsmul (z : X) : D.torusGaloisAction σ • z = (D.torusGaloisAction σ).weightEquiv z := by
    rw [torusGaloisAction, RootPairing.autOfWeightAction_smul,
      RootPairing.weightEquiv_autOfWeightAction]
  -- Both sides evaluate to the pairing of `σ⁻¹ x` with `y`.
  have hl : D.rootDatum.toLinearMap x (RootPairing.dualGaloisAction D.torusGaloisAction σ • y) =
      D.rootDatum.toLinearMap (D.torusGaloisAction σ⁻¹ • x) y := by
    conv_lhs => rw [← hx]
    rw [hsmul, RootPairing.dualGaloisAction_apply, RootPairing.Equiv.autFlip_smul_coweight,
      RootPairing.Equiv.toLinearMap_weightEquiv, LinearEquiv.apply_symm_apply]
  have hr : MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual _
      (D.cocharacterEquiv y) (σ⁻¹ • D.characterEquiv x) =
        D.rootDatum.toLinearMap (D.torusGaloisAction σ⁻¹ • x) y := by
    rw [← characterEquiv_torusGaloisAction_smul, cocharacterLatticeLinearEquivDual_cocharacterEquiv]
  -- The goal is stated for the characters of `D.torusObj`, which are those of the quotient by
  -- `D.torus` only after unfolding `torusObj`, so rewriting with these equations fails.
  exact ((D.cocharacterLatticeLinearEquivDual_cocharacterEquiv x _).trans hl).trans hr.symm

/-- An absolute Galois automorphism acts trivially on the root datum exactly when it fixes the
characters of the torus. -/
theorem torusGaloisAction_eq_one_iff {σ : Field.absoluteGaloisGroup k} :
    D.torusGaloisAction σ = 1 ↔ ∀ χ : CommHopfAlgCat.additiveCharacterGroup
      (CommHopfAlgCat.quotient H.obj D.torus), σ • χ = χ := by
  rw [← (RootPairing.Equiv.weightHom_injective D.rootDatum).eq_iff, map_one, torusGaloisAction,
    RootPairing.weightHom_autOfWeightAction, LinearEquiv.ext_iff,
    D.characterEquiv.surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [one_apply_eq_self, ← characterEquiv_weightAction, D.characterEquiv.injective.eq_iff]

/-- An absolute Galois automorphism acts trivially on the root datum exactly when it fixes the
characters of the torus, written multiplicatively. -/
theorem torusGaloisAction_eq_one_iff_forall_geometricCharacterGroup
    {σ : Field.absoluteGaloisGroup k} :
    D.torusGaloisAction σ = 1 ↔ ∀ χ : CommHopfAlgCat.geometricCharacterGroup
      (CommHopfAlgCat.quotient H.obj D.torus), σ • χ = χ := by
  rw [torusGaloisAction_eq_one_iff, Additive.toMul.forall_congr_left]
  refine forall_congr' fun χ ↦ ?_
  rw [← Additive.toMul.injective.eq_iff, CommHopfAlgCat.toMul_smul, Equiv.apply_symm_apply]

/-- **The absolute Galois automorphisms fixing a splitting field act trivially.** -/
theorem torusGaloisAction_eq_one_of_split {K : Type u} [Field K] [Algebra k K]
    [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)]
    (hK : splitTorusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K)
      (FiniteTypeCommHopfAlgCat.quotient H D.torus)))
    {σ : Field.absoluteGaloisGroup k} (hσ : ∀ a : K,
      σ • algebraMap K (AlgebraicClosure k) a = algebraMap K (AlgebraicClosure k) a) :
    D.torusGaloisAction σ = 1 :=
  D.torusGaloisAction_eq_one_iff.mpr
    (CommHopfAlgCat.smul_eq_self_of_split (hK.groupLikeSpanned _ _) hσ)

/-! ### The Galois action on the based root datum -/

/-- The Galois action on the based root datum, with values in the based automorphisms: the composite
of the action on the root datum of the torus with the projection onto the automorphisms preserving
the base, along the Weyl group. -/
noncomputable def basedGaloisAction : Field.absoluteGaloisGroup k →* D.base.basedAut :=
  have := D.finite_index
  D.base.basedPart.comp D.torusGaloisAction

/-- **The Galois action on the based root datum**, with values in the automorphisms of the root
datum. -/
noncomputable def galoisAction : Field.absoluteGaloisGroup k →* D.rootDatum.Aut :=
  D.base.basedAut.subtype.comp D.basedGaloisAction

@[simp]
theorem coe_basedGaloisAction_apply (σ : Field.absoluteGaloisGroup k) :
    (D.basedGaloisAction σ : D.rootDatum.Aut) = D.galoisAction σ :=
  (rfl)

/-- The Galois action with values in the based automorphisms is trivial exactly when the Galois
action on the root datum is. -/
@[simp]
theorem basedGaloisAction_eq_one_iff : D.basedGaloisAction = 1 ↔ D.galoisAction = 1 := by
  simp [MonoidHom.ext_iff, Subtype.ext_iff]

/-- The based action of `σ` is the based part of its action on the root datum of the torus. The
instance argument is `TauCeti.AbsoluteRootData.finite_index`. -/
theorem galoisAction_apply [Finite ι] (σ : Field.absoluteGaloisGroup k) :
    D.galoisAction σ = D.base.basedPart (D.torusGaloisAction σ) :=
  -- Both sides are the same composite; the finiteness instance in the definition is a proposition.
  (rfl)

/-- **The Galois action preserves the base.** -/
theorem galoisAction_mem_basedAut (σ : Field.absoluteGaloisGroup k) :
    D.galoisAction σ ∈ D.base.basedAut :=
  D.coe_basedGaloisAction_apply σ ▸ SetLike.coe_mem _

/-- **The based action of `σ` is the only automorphism preserving the base which agrees with the
action on the characters of the torus up to the Weyl group.** -/
theorem galoisAction_eq_iff {σ : Field.absoluteGaloisGroup k} {δ : D.rootDatum.Aut}
    (hδ : δ ∈ D.base.basedAut) :
    D.galoisAction σ = δ ↔ ∃ w ∈ D.rootDatum.weylGroup, w * D.torusGaloisAction σ = δ := by
  have := D.finite_index
  rw [← D.base.basedPart_eq_iff (δ := ⟨δ, hδ⟩), galoisAction_apply, Subtype.ext_iff]

/-- An absolute Galois automorphism acts trivially on the based root datum exactly when it acts on
the root datum of the torus through the Weyl group. -/
theorem galoisAction_eq_one_iff {σ : Field.absoluteGaloisGroup k} :
    D.galoisAction σ = 1 ↔ D.torusGaloisAction σ ∈ D.rootDatum.weylGroup := by
  rw [D.galoisAction_eq_iff (one_mem _)]
  exact ⟨fun ⟨w, hw, h⟩ ↦ eq_inv_of_mul_eq_one_right h ▸ inv_mem hw,
    fun h ↦ ⟨_, inv_mem h, inv_mul_cancel _⟩⟩

/-- **The based action agrees with the action on the characters of the torus up to the Weyl
group.** -/
theorem exists_weylGroup_mul_eq_galoisAction (σ : Field.absoluteGaloisGroup k) :
    ∃ w ∈ D.rootDatum.weylGroup, w * D.torusGaloisAction σ = D.galoisAction σ :=
  (D.galoisAction_eq_iff (D.galoisAction_mem_basedAut σ)).mp rfl

/-- **The based action and the action on the characters of the torus agree on the weights killed by
every coroot**, because the Weyl group fixes these weights. -/
theorem galoisAction_smul_of_mem_corootKer (σ : Field.absoluteGaloisGroup k) {x : X}
    (hx : x ∈ D.rootDatum.corootKer) : D.galoisAction σ • x = D.torusGaloisAction σ • x := by
  obtain ⟨w, hw, h⟩ := D.exists_weylGroup_mul_eq_galoisAction σ
  -- The Weyl group is normal, so `w * τ = τ * w'` for an element `w'` of it, which fixes `x`.
  have hw' := Subgroup.Normal.conj_mem' inferInstance w hw (D.torusGaloisAction σ)
  have hx' := RootPairing.weylGroup_smul_eq_self_of_mem_corootKer hx ⟨_, hw'⟩
  rw [Subgroup.mk_smul, mul_assoc, h, mul_smul, inv_smul_eq_iff] at hx'
  exact hx'

/-- **If the action on the characters of the torus preserves the base, it is the based action.** For
a quasi-split group this applies to a maximal torus in a Borel subgroup defined over the base field,
with the base of that Borel subgroup. -/
theorem galoisAction_eq_torusGaloisAction
    (h : ∀ σ, D.torusGaloisAction σ ∈ D.base.basedAut) : D.galoisAction = D.torusGaloisAction :=
  MonoidHom.ext fun σ ↦ (D.galoisAction_eq_iff (h σ)).mpr ⟨1, one_mem _, one_mul _⟩

/-- If the action of `σ` on the characters of the torus preserves the base, the dual of the based
action of `σ` is the action of `σ` on the cocharacters of the torus. -/
theorem cocharacterEquiv_dualGaloisAction_galoisAction_smul {σ : Field.absoluteGaloisGroup k}
    (hσ : D.torusGaloisAction σ ∈ D.base.basedAut) (y : Y) :
    D.cocharacterEquiv (RootPairing.dualGaloisAction D.galoisAction σ • y) =
      MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation _ σ
        (D.cocharacterEquiv y) := by
  rw [RootPairing.dualGaloisAction_apply,
    (D.galoisAction_eq_iff hσ).mpr ⟨1, one_mem _, one_mul _⟩, ← RootPairing.dualGaloisAction_apply,
    cocharacterEquiv_dualGaloisAction_torusGaloisAction_smul]

/-- An absolute Galois automorphism acting trivially on the characters of the torus acts trivially
on the based root datum. -/
theorem ker_torusGaloisAction_le_ker_galoisAction :
    D.torusGaloisAction.ker ≤ D.galoisAction.ker := fun σ hσ ↦ by
  rw [MonoidHom.mem_ker] at hσ ⊢
  exact (D.galoisAction_eq_iff (one_mem _)).mpr ⟨1, one_mem _, by rw [hσ, one_mul]⟩

/-- If the torus of an absolute root datum splits over the ground field, then the absolute Galois
group acts trivially on the root datum of the torus. -/
theorem torusGaloisAction_eq_one_of_split_self (h : splitTorusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient H D.torus)) : D.torusGaloisAction = 1 :=
  MonoidHom.ext fun σ ↦ D.torusGaloisAction_eq_one_of_split (h.baseChange k) fun a ↦ by
    rw [Field.absoluteGaloisGroup.smul_def, AlgEquiv.commutes]

/-- **The Galois action is trivial if the torus splits over the base field.** -/
theorem galoisAction_eq_one_of_split (h : splitTorusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient H D.torus)) : D.galoisAction = 1 :=
  MonoidHom.ext fun σ ↦ D.ker_torusGaloisAction_le_ker_galoisAction <|
    DFunLike.congr_fun (D.torusGaloisAction_eq_one_of_split_self h) σ

/-! ### Factorization through the splitting field -/

/-- The restriction of absolute Galois automorphisms to the splitting field. -/
noncomputable def restrictSplittingField :
    Field.absoluteGaloisGroup k →* Gal(D.splittingField/k) :=
  (AlgEquiv.restrictNormalHom D.splittingField).comp
    Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom

/-- The restriction to the splitting field acts on it as the absolute Galois automorphism. -/
@[simp]
theorem coe_restrictSplittingField_apply (σ : Field.absoluteGaloisGroup k) (a : D.splittingField) :
    (D.restrictSplittingField σ a : AlgebraicClosure k) = σ • (a : AlgebraicClosure k) := by
  rw [restrictSplittingField, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgEquiv.restrictNormalHom_apply, Field.absoluteGaloisGroup.smul_def]

/-- Every automorphism of the splitting field extends to the algebraic closure. -/
theorem restrictSplittingField_surjective : Function.Surjective D.restrictSplittingField :=
  (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure k)).comp
    Field.absoluteGaloisGroup.toAlgEquiv.surjective

/-- The restriction to the splitting field is continuous for the Krull topology. -/
@[fun_prop]
theorem continuous_restrictSplittingField : Continuous D.restrictSplittingField :=
  -- By definition, the absolute Galois group carries the Krull topology of the automorphisms of the
  -- algebraic closure, so `toAlgEquiv` is the identity map of one topological space.
  have hid : Continuous (Field.absoluteGaloisGroup.toAlgEquiv (k := k)) := continuous_id
  (InfiniteGalois.restrictNormalHom_continuous D.splittingField.toIntermediateField).comp hid

/-- **The absolute Galois automorphisms fixing the splitting field act trivially** on the root datum
of the torus. -/
theorem ker_restrictSplittingField_le_ker_torusGaloisAction :
    D.restrictSplittingField.ker ≤ D.torusGaloisAction.ker := fun σ hσ ↦
  D.torusGaloisAction_eq_one_of_split D.split fun a ↦ by
    have h := D.coe_restrictSplittingField_apply σ a
    rw [MonoidHom.mem_ker.mp hσ] at h
    exact h.symm

/-- **The action of the Galois group of the splitting field on the based root datum.** -/
noncomputable def splittingAction : Gal(D.splittingField/k) →* D.rootDatum.Aut :=
  MonoidHom.liftOfSurjective D.restrictSplittingField D.restrictSplittingField_surjective
    ⟨D.galoisAction, D.ker_restrictSplittingField_le_ker_torusGaloisAction.trans
      D.ker_torusGaloisAction_le_ker_galoisAction⟩

/-- **The Galois action factors through the Galois group of the splitting field.** -/
theorem galoisAction_factor : D.galoisAction = D.splittingAction.comp D.restrictSplittingField :=
  (MonoidHom.liftOfRightInverse_comp _ _
    (Function.rightInverse_surjInv D.restrictSplittingField_surjective) ⟨D.galoisAction, _⟩).symm

/-- The action of the restriction of `σ` to the splitting field is the based action of `σ`. -/
@[simp]
theorem splittingAction_restrictSplittingField (σ : Field.absoluteGaloisGroup k) :
    D.splittingAction (D.restrictSplittingField σ) = D.galoisAction σ :=
  (DFunLike.congr_fun D.galoisAction_factor σ).symm

/-- If the torus of an absolute root datum splits over the ground field, then the Galois group of
the chosen splitting field acts trivially on the based root datum. -/
theorem splittingAction_eq_one_of_split (h : splitTorusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient H D.torus)) : D.splittingAction = 1 := by
  refine MonoidHom.ext fun τ ↦ ?_
  obtain ⟨σ, rfl⟩ := D.restrictSplittingField_surjective τ
  rw [splittingAction_restrictSplittingField, D.galoisAction_eq_one_of_split h, one_apply,
    one_apply]

/-- The action of the Galois group of the splitting field preserves the base. -/
theorem splittingAction_mem_basedAut (τ : Gal(D.splittingField/k)) :
    D.splittingAction τ ∈ D.base.basedAut := by
  obtain ⟨σ, rfl⟩ := D.restrictSplittingField_surjective τ
  rw [splittingAction_restrictSplittingField]
  exact D.galoisAction_mem_basedAut σ

/-- **The action of the Galois group of the splitting field on the based root datum**, with values
in the based automorphisms. -/
noncomputable def basedSplittingAction : Gal(D.splittingField/k) →* D.base.basedAut :=
  D.splittingAction.codRestrict _ D.splittingAction_mem_basedAut

/-- Forgetting the base, the based action of the Galois group of the splitting field is
`TauCeti.AbsoluteRootData.splittingAction`. -/
@[simp]
theorem coe_basedSplittingAction_apply (τ : Gal(D.splittingField/k)) :
    (D.basedSplittingAction τ : D.rootDatum.Aut) = D.splittingAction τ :=
  (rfl)

/-- The Galois action with values in the based automorphisms factors through the Galois group of the
splitting field. -/
theorem basedGaloisAction_factor :
    D.basedGaloisAction = D.basedSplittingAction.comp D.restrictSplittingField :=
  MonoidHom.ext fun σ ↦ Subtype.ext <| by simp

/-- The based action of the restriction of `σ` to the splitting field is the based action of `σ`. -/
@[simp]
theorem basedSplittingAction_restrictSplittingField (σ : Field.absoluteGaloisGroup k) :
    D.basedSplittingAction (D.restrictSplittingField σ) = D.basedGaloisAction σ :=
  (DFunLike.congr_fun D.basedGaloisAction_factor σ).symm

/-- A homomorphism with dense range to the absolute Galois group, for example from a Weil group,
maps onto the Galois group of the splitting field. -/
theorem restrictSplittingField_comp_surjective {W : Type*} [Group W]
    {f : W →* Field.absoluteGaloisGroup k} (hf : DenseRange f) :
    Function.Surjective (D.restrictSplittingField.comp f) :=
  denseRange_discrete.mp <| by
    rw [MonoidHom.coe_comp]
    exact D.restrictSplittingField_surjective.denseRange.comp hf D.continuous_restrictSplittingField

/-- The Galois action has the same kernel if its values are taken in the based automorphisms. -/
@[simp]
theorem ker_basedGaloisAction : D.basedGaloisAction.ker = D.galoisAction.ker := by
  rw [galoisAction, MonoidHom.ker_comp_of_injective _ _ D.base.basedAut.subtype_injective]

/-- The Galois action with values in the based automorphisms has finite image. -/
instance finite_range_basedGaloisAction : Finite D.basedGaloisAction.range :=
  D.basedGaloisAction_factor ▸ MonoidHom.finite_range_comp _ _

/-- The Galois action on the based root datum has finite image. -/
instance finite_range_galoisAction : Finite D.galoisAction.range :=
  D.galoisAction_factor ▸ MonoidHom.finite_range_comp _ _

/-- The Galois action on the based root datum has open kernel. -/
theorem isOpen_ker_galoisAction :
    IsOpen (D.galoisAction.ker : Set (Field.absoluteGaloisGroup k)) := by
  rw [D.galoisAction_factor, ← MonoidHom.comap_ker]
  exact (isOpen_discrete _).preimage D.continuous_restrictSplittingField

/-! ### The dual action -/

/-- **The dual Galois action preserves the dual base.** -/
theorem dualGaloisAction_mem_basedAut_flip (σ : Field.absoluteGaloisGroup k) :
    RootPairing.dualGaloisAction D.galoisAction σ ∈ D.base.flip.basedAut :=
  RootPairing.dualGaloisAction_preserves_dualBase D.galoisAction_mem_basedAut σ

/-- **The dual Galois action factors through the Galois group of the splitting field.** -/
theorem dualGaloisAction_factor : RootPairing.dualGaloisAction D.galoisAction =
    (RootPairing.dualGaloisAction D.splittingAction).comp D.restrictSplittingField := by
  rw [← RootPairing.dualGaloisAction_comp, ← galoisAction_factor]

/-- The dual Galois action has open kernel. Its image is finite by
`RootPairing.dualGaloisAction_finite`. -/
theorem isOpen_ker_dualGaloisAction :
    IsOpen ((RootPairing.dualGaloisAction D.galoisAction).ker :
      Set (Field.absoluteGaloisGroup k)) := by
  rw [RootPairing.ker_dualGaloisAction]
  exact D.isOpen_ker_galoisAction

end AbsoluteRootData

end TauCeti
