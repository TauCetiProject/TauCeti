/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.WeightAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.RepresentationTheory.ToMultiplicative

/-!
# Realizing a based root datum on a split maximal torus

The character lattice of a split maximal torus includes the central characters.
Identifying it with the weight lattice of a root datum determines the corresponding
cocharacter identification by the perfect pairing. The model also matches the
adjoint weights, the simple roots selected by a subgroup and the normalizer action
with the given roots, base and Weyl action. The automorphisms of the root datum then act on the
characters of the torus (`TauCeti.SplitMaximalTorus.RootModel.characterAut`), and a homomorphism of
weight lattices gives a homomorphism of the tori of two models
(`TauCeti.SplitMaximalTorus.RootModel.torusHom`). Every homomorphism of the tori comes from exactly
one homomorphism of weight lattices.

For a Borel pair this supplies the geometric lattices for the absolute based root datum
and its integral dual. A pinning supplies such a pair. Over a field of
characteristic zero every based root datum of finite type has a model on a pinned group, see
`TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Existence`.
A model can be transported along an isomorphism of based root data
(`TauCeti.SplitMaximalTorus.RootModel.map`); so a group with a model whose datum is isomorphic to
its dual also has a model for the dual datum. For the realization given by a system of root groups
see `TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.RootGroups`.

A root datum on the character lattice of the torus itself has a model as soon as its roots, its
simple roots and its Weyl group are those of the torus
(`TauCeti.SplitMaximalTorus.RootModel.ofWeylGroupEq`).
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ}

/-- A realization of a based root datum on a split maximal torus identifies the weight
lattice with the character lattice, the roots with nontrivial adjoint weights, the base
with the simple roots relative to `B`, and the Weyl group with the action of the normalizer.
For a pinned group take the torus and Borel of the pinning. -/
structure RootModel (T : SplitMaximalTorus R H r) (B : HopfIdeal R H)
    {P : RootDatum ι X Y} (b : P.Base) where
  /-- The entire weight lattice in coordinates on the torus. -/
  characterEquiv : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)
  /-- The roots give exactly the nontrivial adjoint weights. -/
  range_root_eq : Set.range (fun i ↦ Multiplicative.ofAdd (characterEquiv (P.root i))) =
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom
  /-- The specified base consists of the simple roots relative to the subgroup. -/
  isSimpleRoot_root_iff : ∀ i, T.IsSimpleRoot B (characterEquiv (P.root i)) ↔ i ∈ b.support
  /-- The Weyl group of the torus identified with that of the datum. -/
  weylGroupEquiv : BialgHom.weylGroup T.coordinateMap.hom T.surjective ≃* P.weylGroup
  /-- The two actions agree on the full character lattice. -/
  weylGroupEquiv_apply : ∀ w x, characterEquiv (weylGroupEquiv w • x) =
    Multiplicative.toAdd (w.val (.ofAdd (characterEquiv x)))

namespace RootModel

variable {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus R H r} {B : HopfIdeal R H}
  (M : T.RootModel B b)

attribute [simp] isSimpleRoot_root_iff weylGroupEquiv_apply

/-- Membership in the nontrivial adjoint weights amounts to coming from a root
of the given datum. -/
theorem mem_nontrivialAdjointWeights_iff (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↔
      ∃ i, Multiplicative.ofAdd (M.characterEquiv (P.root i)) = χ := by
  rw [← M.range_root_eq, Set.mem_range]

/-- A root of the model is a nontrivial adjoint weight of the torus. -/
-- Apply before `Derivation.mem_nontrivialAdjointWeights` expands this into two tests.
@[simp↓] theorem root_mem_nontrivialAdjointWeights (i : ι) :
    Multiplicative.ofAdd (M.characterEquiv (P.root i)) ∈
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
  (M.mem_nontrivialAdjointWeights_iff _).mpr ⟨i, rfl⟩

/-- The character of a root of the model is not trivial. -/
theorem characterEquiv_root_ne_zero (i : ι) : M.characterEquiv (P.root i) ≠ 0 :=
  (map_ne_zero_iff _ M.characterEquiv.injective).mpr (P.ne_zero i)

/-- The root space of a root of the model contains a nonzero vector. -/
theorem exists_mem_adjointWeightSpace_root_ne_zero (i : ι) :
    ∃ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (Multiplicative.ofAdd (M.characterEquiv (P.root i))), x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot
    ((Derivation.mem_nontrivialAdjointWeights ..).mp (M.root_mem_nontrivialAdjointWeights i)).2

/-- The action on characters corresponding to a Weyl element of the root datum. -/
@[simp] theorem weylGroupEquiv_symm_apply (w : P.weylGroup) (x : X) :
    (M.weylGroupEquiv.symm w).val (.ofAdd (M.characterEquiv x)) =
      .ofAdd (M.characterEquiv (w • x)) := by
  have h := M.weylGroupEquiv_apply (M.weylGroupEquiv.symm w) x
  rw [MulEquiv.apply_symm_apply] at h
  exact congrArg Multiplicative.ofAdd h.symm

/-- The simple roots relative to the given subgroup are exactly the characters
indexed by the support of the base. -/
theorem isSimpleRoot_iff (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.IsSimpleRoot B α ↔ ∃ i ∈ b.support, M.characterEquiv (P.root i) = α := by
  constructor
  · intro h
    have hpos := ((T.isSimpleRoot_iff B α).mp h).1
    obtain ⟨i, hi⟩ := (M.mem_nontrivialAdjointWeights_iff _).mp
      ((T.isPositiveRoot_iff B α).mp hpos).1
    have he := Multiplicative.ofAdd.injective hi
    exact ⟨i, (M.isSimpleRoot_root_iff i).mp (he.symm ▸ h), he⟩
  · rintro ⟨i, hi, rfl⟩
    exact (M.isSimpleRoot_root_iff i).mpr hi

/-- The character identification determines the model, including the Weyl action. -/
@[ext] theorem ext {M N : T.RootModel B b} (h : M.characterEquiv = N.characterEquiv) :
    M = N := by
  have hw : M.weylGroupEquiv = N.weylGroupEquiv :=
    MulEquiv.ext fun w ↦ RootPairing.weylGroup.ext fun x ↦ N.characterEquiv.injective <| by
      rw [N.weylGroupEquiv_apply, ← h, M.weylGroupEquiv_apply]
  cases M
  cases N
  congr

include M in
/-- The set indexing the roots of a datum with a root model is finite. -/
theorem finite_index : Finite ι := by
  exact BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    (M := ULift.{u} (Fin r) →₀ ℤ) (P := P.mapDual (.refl ι) M.characterEquiv)
    (π := T.coordinateMap.hom) (by
      simp only [RootPairing.mapDual_root_apply]
      exact M.range_root_eq.le)

include M in
/-- A root datum with a root model is reduced. -/
theorem isReduced : P.IsReduced := by
  have := M.finite_index
  exact b.isReduced

/-- **Proper multiples of a root are not weights.** For a root `α_i` of a root model and `n ≥ 2` the
character `n α_i` is not a weight of the torus on `Lie G`. -/
theorem adjointWeightSpace_ofAdd_root_pow_eq_bot (i : ι) {n : ℕ} (hn : 2 ≤ n) :
    Derivation.adjointWeightSpace T.coordinateMap.hom
      (.ofAdd (M.characterEquiv (P.root i)) ^ n) = ⊥ := by
  have := M.finite_index
  have := M.isReduced
  exact Derivation.adjointWeightSpace_ofAdd_map_root_pow_eq_bot
    (f := M.characterEquiv.toLinearMap.toAddMonoidHom) M.characterEquiv.injective
    (fun χ h ↦ (M.mem_nontrivialAdjointWeights_iff χ).mp h) i hn

include M in
/-- The weight lattice of a root datum with a root model has the same rank as the torus,
even when there are no roots. -/
theorem finrank_eq : Module.finrank ℤ X = r := by
  rw [M.characterEquiv.finrank_eq]
  simp

/-- The identification of the coweight lattice with the integral dual of the character
lattice induced by the perfect pairing and the character identification. -/
def cocharacterEquiv : Y ≃ₗ[ℤ] Module.Dual ℤ (ULift.{u} (Fin r) →₀ ℤ) :=
  (P.equivMapDual (.refl ι) M.characterEquiv).coweightEquiv.symm

/-- Evaluation on the character corresponding to `x` recovers the pairing with `x`. -/
@[simp] theorem toLinearMap_cocharacterEquiv_symm_apply (x : X)
    (f : Module.Dual ℤ (ULift.{u} (Fin r) →₀ ℤ)) :
    P.toLinearMap x (M.cocharacterEquiv.symm f) = f (M.characterEquiv x) := by
  rw [cocharacterEquiv, LinearEquiv.symm_symm, ← RootPairing.Equiv.toLinearMap_weightEquiv,
    RootPairing.equivMapDual_weightEquiv, RootPairing.mapDual_toLinearMap_apply]

/-- Evaluating a cocharacter on a torus character gives the root datum pairing. -/
@[simp] theorem cocharacterEquiv_apply (y : Y) (f : ULift.{u} (Fin r) →₀ ℤ) :
    M.cocharacterEquiv y f = P.toLinearMap (M.characterEquiv.symm f) y := by
  simpa using (M.toLinearMap_cocharacterEquiv_symm_apply (M.characterEquiv.symm f)
    (M.cocharacterEquiv y)).symm

/-- Each root reflection on the character lattice comes from a single
normalizer point acting on all characters through inverse conjugation. -/
theorem exists_normalizerCharacterHom_apply_eq_reflection (i : ι) :
    ∃ g, ∀ x, BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective g
        (.ofAdd (M.characterEquiv x)) =
      Multiplicative.ofAdd (M.characterEquiv (P.reflection i x)) := by
  obtain ⟨g, hg⟩ :=
    (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ T.surjective).mp
      (M.weylGroupEquiv.symm (RootPairing.weylGroup.ofIdx P i)).property
  refine ⟨g, fun x ↦ ?_⟩
  rw [hg, M.weylGroupEquiv_symm_apply, RootPairing.weylGroup.ofIdx_smul]
  exact congrArg (fun y ↦ Multiplicative.ofAdd (M.characterEquiv y))
    (RootPairing.Equiv.reflection_smul P i x)

/-- **The Weyl group of the torus in terms of the root datum**: it consists of the automorphisms of
the characters which act through the identification with the weight lattice as elements of the Weyl
group of the root datum. -/
theorem mem_weylGroup_iff {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} :
    w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ↔
      ∃ v : P.weylGroup, ∀ x,
        w (.ofAdd (M.characterEquiv x)) = .ofAdd (M.characterEquiv (v • x)) := by
  refine ⟨fun hw ↦ ⟨M.weylGroupEquiv ⟨w, hw⟩, fun x ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  · exact congrArg Multiplicative.ofAdd (M.weylGroupEquiv_apply ⟨w, hw⟩ x).symm
  · have h : w = (M.weylGroupEquiv.symm v).val := MulEquiv.ext fun χ ↦ by
      obtain ⟨x, rfl⟩ := (M.characterEquiv.toEquiv.trans Multiplicative.ofAdd).surjective χ
      exact (hv x).trans (M.weylGroupEquiv_symm_apply v x).symm
    exact h ▸ (M.weylGroupEquiv.symm v).property

/-- An automorphism of the characters which acts through the identification with the weight lattice
as a root reflection is in the Weyl group of the torus. -/
theorem mem_weylGroup_of_apply_eq_reflection (i : ι)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : ∀ x, w (.ofAdd (M.characterEquiv x)) = .ofAdd (M.characterEquiv (P.reflection i x))) :
    w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective :=
  M.mem_weylGroup_iff.mpr ⟨RootPairing.weylGroup.ofIdx P i, fun x ↦ by
    rw [hw, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]⟩

/-- The action of the automorphisms of the root datum on the characters of the torus, through the
identification of the weight lattice with the character lattice. -/
def characterAut : P.Aut →* MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
  (MulAut.congr (AddEquiv.toMultiplicative M.characterEquiv.toAddEquiv)).toMonoidHom.comp
    (P.weightRepresentation (.id _)).toMulAut

/-- An automorphism of the root datum acts on a character through the corresponding weight. -/
@[simp] theorem characterAut_apply (g : P.Aut) (x : ULift.{u} (Fin r) →₀ ℤ) :
    M.characterAut g (.ofAdd x) = .ofAdd (M.characterEquiv (g • M.characterEquiv.symm x)) := by
  simp [characterAut]

/-- The inverse of the action of an automorphism of the root datum on the characters is the action
of the inverse automorphism. -/
@[simp] theorem characterAut_symm_apply (g : P.Aut) (x : ULift.{u} (Fin r) →₀ ℤ) :
    (M.characterAut g).symm (.ofAdd x) =
      .ofAdd (M.characterEquiv (g⁻¹ • M.characterEquiv.symm x)) := by
  rw [← MulAut.inv_apply, ← map_inv, characterAut_apply]

/-- An automorphism of the root datum is determined by its action on the characters. -/
theorem characterAut_injective : Function.Injective M.characterAut := fun g g' h ↦
  FaithfulSMul.eq_of_smul_eq_smul fun x : X ↦ by
    simpa using DFunLike.congr_fun h (.ofAdd (M.characterEquiv x))

/-- An element of the Weyl group of the torus is the action on the characters of the corresponding
element of the Weyl group of the root datum. -/
@[simp]
theorem characterAut_weylGroupEquiv
    (w : BialgHom.weylGroup T.coordinateMap.hom T.surjective) :
    M.characterAut (M.weylGroupEquiv w) = w := MulEquiv.ext fun χ ↦ by
  obtain ⟨x, rfl⟩ := (Multiplicative.ofAdd.surjective.comp M.characterEquiv.surjective) χ
  have h := M.weylGroupEquiv_symm_apply (M.weylGroupEquiv w) x
  rw [MulEquiv.symm_apply_apply] at h
  rw [Function.comp_apply, characterAut_apply, LinearEquiv.symm_apply_apply, ← Subgroup.smul_def]
  exact h.symm

section TorusHom

variable {ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X'']
  [AddCommGroup Y''] {P' : RootDatum ι' X' Y'} {P'' : RootDatum ι'' X'' Y''} {b' : P'.Base}
  {b'' : P''.Base} {H' H'' : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H']
  [Algebra.FiniteType R H''] [Module.Projective R (Bialgebra.CotangentSpace R H')]
  [Module.Projective R (Bialgebra.CotangentSpace R H'')] {r' r'' : ℕ}
  {T' : SplitMaximalTorus R H' r'} {T'' : SplitMaximalTorus R H'' r''} {B' : HopfIdeal R H'}
  {B'' : HopfIdeal R H''} (M' : T'.RootModel B' b') (M'' : T''.RootModel B'' b'')

/-- **The homomorphism of tori given by a homomorphism of weight lattices.** For root models `M` and
`M'` on tori `T` and `T'`, a homomorphism `p : X → X'` of the weight lattices gives a homomorphism
`T' → T`. This is its map of coordinate rings, which sends the character of a weight `x` to the
character of `p x`. -/
def torusHom (p : X →ₗ[ℤ] X') :
    (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj ⟶
      (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{u} (Fin r')))).obj :=
  (DiagonalizableGroup.coordinateMap R (FGCommGrpCat.ofHom (M'.characterEquiv.toLinearMap ∘ₗ p ∘ₗ
    M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative :
      SplitTorus.characterGroup _ ⟶ SplitTorus.characterGroup _)).hom

/-- The homomorphism of tori given by `p` is the map of group algebras given by the homomorphism of
character lattices. -/
-- Not a `simp` lemma: it would rewrite the left side of `hom_torusHom_single`.
theorem hom_torusHom (p : X →ₗ[ℤ] X') : (M.torusHom M' p).hom =
    MonoidAlgebra.mapDomainBialgHom R (M'.characterEquiv.toLinearMap ∘ₗ
      p ∘ₗ M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative :=
  DiagonalizableGroup.toBialgHom_coordinateMap R _

/-- The homomorphism of tori given by `p` sends the character of a weight to the character of its
image under `p`. -/
@[simp]
theorem hom_torusHom_single (p : X →ₗ[ℤ] X') (x : ULift.{u} (Fin r) →₀ ℤ) (a : R) :
    (M.torusHom M' p).hom (MonoidAlgebra.single (.ofAdd x) a) =
      MonoidAlgebra.single (.ofAdd (M'.characterEquiv (p (M.characterEquiv.symm x)))) a :=
  DiagonalizableGroup.coordinateMap_single R _ _ a

/-- The identity of the weight lattice gives the identity of the torus. -/
@[simp]
theorem torusHom_id : M.torusHom M .id = 𝟙 _ := by
  have h : (M.characterEquiv.toLinearMap ∘ₗ .id ∘ₗ
      M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative = .id _ := by
    ext
    simp
  refine _root_.CommHopfAlgCat.hom_ext ?_
  rw [hom_torusHom, h, MonoidAlgebra.mapDomainBialgHom_id, CommHopfAlgCat.hom_id_eq_bialgHom_id]

/-- The homomorphisms of tori compose. -/
@[reassoc (attr := simp)]
theorem torusHom_comp_torusHom (p : X →ₗ[ℤ] X') (p' : X' →ₗ[ℤ] X'') :
    M.torusHom M' p ≫ M'.torusHom M'' p' = M.torusHom M'' (p' ∘ₗ p) := by
  have h : (M''.characterEquiv.toLinearMap ∘ₗ (p' ∘ₗ p) ∘ₗ
      M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative =
        (M''.characterEquiv.toLinearMap ∘ₗ p' ∘ₗ
          M'.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative.comp
            (M'.characterEquiv.toLinearMap ∘ₗ p ∘ₗ
              M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative := by
    ext
    simp
  refine _root_.CommHopfAlgCat.hom_ext ?_
  rw [_root_.CommHopfAlgCat.hom_comp, hom_torusHom, hom_torusHom, hom_torusHom, h,
    MonoidAlgebra.mapDomainBialgHom_comp]

/-- An isomorphism of weight lattices gives the isomorphism of tori with the corresponding map of
characters. -/
theorem torusHom_linearEquiv (e : X ≃ₗ[ℤ] X') : M.torusHom M' e.toLinearMap =
    (SplitTorus.characterCoordinateRingIso R
      ((M.characterEquiv.symm.trans e).trans M'.characterEquiv).toAddEquiv).hom := by
  have h : (M'.characterEquiv.toLinearMap ∘ₗ e.toLinearMap ∘ₗ
      M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative =
        (AddEquiv.toMultiplicative
          ((M.characterEquiv.symm.trans e).trans M'.characterEquiv).toAddEquiv :
            Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →*
              Multiplicative (ULift.{u} (Fin r') →₀ ℤ)) := by
    ext
    simp
  rw [torusHom, h, SplitTorus.characterCoordinateRingIso_hom]

/-- The homomorphism of tori determines the homomorphism of weight lattices. -/
theorem torusHom_injective : Function.Injective (M.torusHom M') := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  intro p q h
  ext x
  have h' := congrArg (·.hom (MonoidAlgebra.single (.ofAdd (M.characterEquiv x)) 1)) h
  rw [hom_torusHom_single, hom_torusHom_single, LinearEquiv.symm_apply_apply] at h'
  exact M'.characterEquiv.injective <| Multiplicative.ofAdd.injective <|
    MonoidAlgebra.single_left_injective one_ne_zero h'

/-- Two homomorphisms of weight lattices are equal if they give the same homomorphism of tori. -/
@[simp]
theorem torusHom_inj {p q : X →ₗ[ℤ] X'} : M.torusHom M' p = M.torusHom M' q ↔ p = q :=
  (M.torusHom_injective M').eq_iff

/-- Every homomorphism of the tori of two root models comes from a homomorphism of weight
lattices. -/
theorem torusHom_surjective : Function.Surjective (M.torusHom M') := by
  intro F
  let g : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin r') →₀ ℤ) :=
    MonoidAlgebra.mapDomainBialgHomPreimage R F.hom
  refine ⟨M'.characterEquiv.symm.toLinearMap ∘ₗ
    (AddMonoidHom.toMultiplicative.symm g).toIntLinearMap ∘ₗ M.characterEquiv.toLinearMap,
      _root_.CommHopfAlgCat.hom_ext ?_⟩
  rw [hom_torusHom, ← MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage R F.hom]
  congr 1
  ext
  simp [g]

end TorusHom

section Map

variable {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum ι' X' Y'}

/-- **Transport of a root model along an isomorphism of based root data.** If `e : P ≃ Q` carries
the base `b` to the base `c`, a model of `(P, b)` on a torus is also a model of `(Q, c)`. -/
def map (e : P.Equiv Q) {c : Q.Base} (h : b.map e = c) : T.RootModel B c where
  characterEquiv := e.weightEquiv.symm.trans M.characterEquiv
  range_root_eq := by
    rw [← M.range_root_eq, ← e.indexEquiv.surjective.range_comp]
    simp only [Function.comp_def, LinearEquiv.trans_apply,
      RootPairing.Equiv.weightEquiv_symm_root]
  isSimpleRoot_root_iff i := by
    classical
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective i
    rw [LinearEquiv.trans_apply, RootPairing.Equiv.weightEquiv_symm_root,
      M.isSimpleRoot_root_iff, ← h]
    simp
  weylGroupEquiv := M.weylGroupEquiv.trans e.weylGroupEquiv
  weylGroupEquiv_apply w x := by
    obtain ⟨x, rfl⟩ := e.weightEquiv.surjective x
    rw [MulEquiv.trans_apply, RootPairing.Equiv.weylGroupEquiv_smul, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact M.weylGroupEquiv_apply w x

/-- The transported model identifies a weight of `Q` with the character of the corresponding weight
of `P`. -/
@[simp] theorem map_characterEquiv (e : P.Equiv Q) {c : Q.Base} (h : b.map e = c) :
    (M.map e h).characterEquiv = e.weightEquiv.symm.trans M.characterEquiv := (rfl)

/-- The transported model identifies the Weyl groups through that of `P`. -/
@[simp] theorem map_weylGroupEquiv (e : P.Equiv Q) {c : Q.Base} (h : b.map e = c) :
    (M.map e h).weylGroupEquiv = M.weylGroupEquiv.trans e.weylGroupEquiv := (rfl)

end Map

section Copy

variable {T' : SplitMaximalTorus R H r} {B' : HopfIdeal R H}

/-- The same realization for a torus and a subgroup which are equal to the given ones, for example
for those of a pinning which is constructed from `T` and `B`. -/
def copy (hT : T' = T) (hB : B' = B) : T'.RootModel B' b where
  characterEquiv := M.characterEquiv
  range_root_eq := by
    subst hT
    exact M.range_root_eq
  isSimpleRoot_root_iff := by
    subst hT hB
    exact M.isSimpleRoot_root_iff
  weylGroupEquiv := (MulEquiv.subgroupCongr (by subst hT; rfl)).trans M.weylGroupEquiv
  weylGroupEquiv_apply w x := by
    subst hT
    exact M.weylGroupEquiv_apply w x

/-- The copy has the same identification of characters. -/
@[simp] theorem copy_characterEquiv (hT : T' = T) (hB : B' = B) :
    (M.copy hT hB).characterEquiv = M.characterEquiv := (rfl)

/-- The copy identifies the Weyl groups in the same way. -/
@[simp] theorem copy_weylGroupEquiv (hT : T' = T) (hB : B' = B) :
    (M.copy hT hB).weylGroupEquiv =
      (MulEquiv.subgroupCongr (by subst hT; rfl)).trans M.weylGroupEquiv := (rfl)

end Copy

section OfWeylGroupEq

variable {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {b : P.Base}

/-- **A based root datum on the character lattice of a split maximal torus is realized by the
torus** if its roots are the nontrivial adjoint weights, its base consists of the simple roots
relative to `B`, and its Weyl group is that of the torus. The character lattices are identified by
the identity. -/
def ofWeylGroupEq
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hsimple : ∀ i, T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support)
    (hweyl : BialgHom.weylGroup T.coordinateMap.hom T.surjective = P.weylGroup.map
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :
    T.RootModel B b where
  characterEquiv := .refl ℤ _
  range_root_eq := hroots.symm
  isSimpleRoot_root_iff := hsimple
  weylGroupEquiv := BialgHom.weylGroupEquiv (M := ULift.{u} (Fin r) →₀ ℤ) hweyl
  weylGroupEquiv_apply := BialgHom.weylGroupEquiv_smul (M := ULift.{u} (Fin r) →₀ ℤ) hweyl

/-- The realization identifies the character lattices by the identity. -/
@[simp]
theorem ofWeylGroupEq_characterEquiv
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hsimple : ∀ i, T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support)
    (hweyl : BialgHom.weylGroup T.coordinateMap.hom T.surjective = P.weylGroup.map
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :
    (ofWeylGroupEq hroots hsimple hweyl).characterEquiv = .refl ℤ _ :=
  (rfl)

/-- The realization identifies the Weyl groups through their actions on the character lattice. -/
@[simp]
theorem ofWeylGroupEq_weylGroupEquiv
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hsimple : ∀ i, T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support)
    (hweyl : BialgHom.weylGroup T.coordinateMap.hom T.surjective = P.weylGroup.map
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :
    (ofWeylGroupEq hroots hsimple hweyl).weylGroupEquiv =
      BialgHom.weylGroupEquiv (M := ULift.{u} (Fin r) →₀ ℤ) hweyl :=
  (rfl)

end OfWeylGroupEq

end RootModel

end TauCeti.SplitMaximalTorus
