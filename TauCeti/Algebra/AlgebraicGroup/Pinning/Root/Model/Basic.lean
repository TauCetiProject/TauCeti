/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Positive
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
characters of the torus (`TauCeti.SplitMaximalTorus.RootModel.characterAut`).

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
(`TauCeti.SplitMaximalTorus.RootModel.ofWeylGroupEq`). The simple roots are determined by the
positive roots (`TauCeti.SplitMaximalTorus.isSimpleRoot_root_iff_mem_support`).
-/

public section

noncomputable section

namespace TauCeti.SplitMaximalTorus

universe u

/-- If the positive roots of `T` relative to `B` are the positive roots of a base `b` of `P`, then a
root of `P` is simple relative to `B` exactly when it belongs to `b`. -/
theorem isSimpleRoot_root_iff_mem_support {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ}
    {ι Y : Type*} [AddCommGroup Y] {T : SplitMaximalTorus R H r}
    {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {b : P.Base} {B : HopfIdeal R H}
    (h : ∀ α, T.IsPositiveRoot B α ↔ ∃ i, b.IsPos i ∧ P.root i = α) (i : ι) :
    T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support := by
  have h' (i : ι) : T.IsPositiveRoot B (P.root i) ↔ b.IsPos i := by simp [h]
  -- There are finitely many positive roots, so there are finitely many roots.
  have hfin : {i | b.IsPos i}.Finite :=
    ((Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).preimage
      (Multiplicative.ofAdd.injective.comp P.root.injective).injOn).subset fun i hi ↦
        ((T.isPositiveRoot_iff B _).mp ((h' i).mpr hi)).1
  let := P.indexNeg
  have : Finite ι := Set.finite_univ_iff.mp <|
    (hfin.union (hfin.preimage neg_injective.injOn)).subset fun i _ ↦
      RootPairing.Base.IsPos.or_neg b i
  rw [isSimpleRoot_iff, mem_support_iff_isPos_and_forall_ne_add, h']
  refine and_congr_right fun _ ↦ ⟨fun hi j k hj hk ↦ hi _ _ ((h' j).mpr hj) ((h' k).mpr hk),
    fun hi β γ hβ hγ ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (h β).mp hβ
  obtain ⟨k, hk, rfl⟩ := (h γ).mp hγ
  exact hi j k hj hk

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

/-- If the Weyl group of the torus is that of the root datum `P`, an element of the Weyl group of
`P` goes to its action on the character lattice, written multiplicatively. -/
private def weylGroupMulEquiv
    (hweyl : BialgHom.weylGroup T.coordinateMap.hom T.surjective = P.weylGroup.map
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :
    P.weylGroup ≃* BialgHom.weylGroup T.coordinateMap.hom T.surjective :=
  (P.weylGroup.equivMapOfInjective _ (MulDistribMulAction.toMulAut_multiplicative_injective
    (A := ULift.{u} (Fin r) →₀ ℤ))).trans (MulEquiv.subgroupCongr hweyl).symm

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
  weylGroupEquiv := (weylGroupMulEquiv hweyl).symm
  weylGroupEquiv_apply w x := by
    obtain ⟨w, rfl⟩ := (weylGroupMulEquiv hweyl).surjective w
    rw [MulEquiv.symm_apply_apply]
    -- The equivalence sends `w` to its action on `Multiplicative` of the character lattice, which
    -- is by definition the action of `w` on the lattice.
    rfl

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

end OfWeylGroupEq

end RootModel

end TauCeti.SplitMaximalTorus
