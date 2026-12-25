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

/-!
# Realizing a based root datum on a split maximal torus

The character lattice of a split maximal torus includes the central characters.
Identifying it with the weight lattice of a root datum determines the corresponding
cocharacter identification by the perfect pairing. The model also matches the
adjoint weights, the simple roots selected by a subgroup and the normalizer action
with the given roots, base and Weyl action.

For a Borel pair this supplies the geometric lattices for the absolute based root datum
and its integral dual. A pinning supplies such a pair. Existence of a model for a given
datum is a separate question.
-/

public section

noncomputable section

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
  /-- The root datum is reduced. -/
  isReduced : P.IsReduced
  /-- The entire weight lattice in coordinates on the torus. -/
  characterEquiv : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)
  /-- The roots give exactly the nontrivial adjoint weights. -/
  range_root_eq : Set.range (fun i ↦ Multiplicative.ofAdd (characterEquiv (P.root i))) =
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom
  /-- The specified base consists of the simple roots relative to the subgroup. -/
  mem_support_iff_isSimpleRoot : ∀ i, i ∈ b.support ↔ T.IsSimpleRoot B (characterEquiv (P.root i))
  /-- The Weyl group of the torus identified with that of the datum. -/
  weylGroupEquiv : BialgHom.weylGroup T.coordinateMap.hom T.surjective ≃* P.weylGroup
  /-- The two actions agree on the full character lattice. -/
  weylGroupEquiv_apply : ∀ w x, characterEquiv ((weylGroupEquiv w).val.weightMap x) =
    Multiplicative.toAdd (w.val (.ofAdd (characterEquiv x)))

namespace RootModel

variable {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus R H r} {B : HopfIdeal R H}
  (M : T.RootModel B b)

attribute [simp] weylGroupEquiv_apply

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

/-- Test simplicity of a specified root using the support of the base. -/
@[simp] theorem isSimpleRoot_root_iff (i : ι) :
    T.IsSimpleRoot B (M.characterEquiv (P.root i)) ↔ i ∈ b.support :=
  (M.mem_support_iff_isSimpleRoot i).symm

/-- A normalizer action on characters computes the Weyl action on weights. -/
@[simp] theorem characterEquiv_weylGroupEquiv_smul
    (w : BialgHom.weylGroup T.coordinateMap.hom T.surjective) (x : X) :
    M.characterEquiv (M.weylGroupEquiv w • x) =
      Multiplicative.toAdd (w.val (.ofAdd (M.characterEquiv x))) :=
  M.weylGroupEquiv_apply w x

/-- The action on characters corresponding to a Weyl element of the root datum. -/
@[simp] theorem weylGroupEquiv_symm_apply (w : P.weylGroup) (x : X) :
    (M.weylGroupEquiv.symm w).val (.ofAdd (M.characterEquiv x)) =
      .ofAdd (M.characterEquiv (w • x)) := by
  have h := M.characterEquiv_weylGroupEquiv_smul (M.weylGroupEquiv.symm w) x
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
    exact ⟨i, (M.mem_support_iff_isSimpleRoot i).mpr (he.symm ▸ h), he⟩
  · rintro ⟨i, hi, rfl⟩
    exact (M.mem_support_iff_isSimpleRoot i).mp hi

/-- The character identification determines the model, including the Weyl action. -/
@[ext] theorem ext {M N : T.RootModel B b} (h : M.characterEquiv = N.characterEquiv) :
    M = N := by
  have hw : M.weylGroupEquiv = N.weylGroupEquiv := by
    apply MulEquiv.ext
    intro w
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    apply LinearEquiv.ext
    intro x
    apply N.characterEquiv.injective
    have he := M.weylGroupEquiv_apply w x
    rw [h, ← N.weylGroupEquiv_apply] at he
    simpa only [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.weightEquiv_apply] using he
  cases M
  cases N
  congr

include M in
/-- The set indexing the roots of a datum with a root model is finite. -/
theorem finite_index : Finite ι := by
  have hf := Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom
  rw [← M.range_root_eq] at hf
  exact (Set.finite_range_iff (Multiplicative.ofAdd.injective.comp
    (M.characterEquiv.injective.comp P.root.injective))).mp hf

include M in
/-- The rank of the character lattice is the rank of the torus, even for an empty root set. -/
theorem finrank_eq : Module.finrank ℤ X = r := by
  rw [M.characterEquiv.finrank_eq]
  simp

/-- The identification of the coweight lattice with the integral dual of the character
lattice induced by the perfect pairing and the character identification. -/
def cocharacterEquiv : Y ≃ₗ[ℤ] Module.Dual ℤ (ULift.{u} (Fin r) →₀ ℤ) :=
  P.toLinearMap.flip.toPerfPair.trans M.characterEquiv.symm.dualMap

/-- Evaluating a cocharacter on a torus character gives the root datum pairing. -/
@[simp] theorem cocharacterEquiv_apply (y : Y) (f : ULift.{u} (Fin r) →₀ ℤ) :
    M.cocharacterEquiv y f = P.toLinearMap (M.characterEquiv.symm f) y := by
  simp [cocharacterEquiv]

/-- Evaluation on the character corresponding to `x` recovers the pairing with `x`. -/
@[simp] theorem toLinearMap_cocharacterEquiv_symm_apply (x : X)
    (f : Module.Dual ℤ (ULift.{u} (Fin r) →₀ ℤ)) :
    P.toLinearMap x (M.cocharacterEquiv.symm f) = f (M.characterEquiv x) := by
  simpa using M.cocharacterEquiv_apply (M.cocharacterEquiv.symm f) (M.characterEquiv x) |>.symm

/-- Every Weyl element is realized by inverse conjugation by a point, with
the specified action on all the torus characters. -/
theorem exists_mem_normalizerPoints_weightMap_eq (w : P.weylGroup) :
    ∃ g ∈ BialgHom.normalizerPoints T.coordinateMap.hom T.surjective,
      T.coordinateMap.hom.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
        (MonoidAlgebra.domCongr R R (M.weylGroupEquiv.symm w).val).toAlgHom.comp
          T.coordinateMap.hom.toAlgHom ∧
      ∀ x, M.characterEquiv (w.val.weightMap x) =
        Multiplicative.toAdd ((M.weylGroupEquiv.symm w).val (.ofAdd (M.characterEquiv x))) := by
  let v := M.weylGroupEquiv.symm w
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ T.surjective).mp v.property
  refine ⟨g, BialgHom.mem_normalizerPoints_of_comp_eq _ T.surjective g v.val hg, hg, fun x ↦ ?_⟩
  rw [M.weylGroupEquiv_symm_apply]
  rfl

/-- The reflection attached to a root is the action of an actual
normalizer element, with exponent given by the specified coroot. -/
theorem exists_mem_normalizerPoints_reflection (i : ι) :
    let w := RootPairing.weylGroup.ofIdx P i
    ∃ g ∈ BialgHom.normalizerPoints T.coordinateMap.hom T.surjective,
      T.coordinateMap.hom.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
        (MonoidAlgebra.domCongr R R (M.weylGroupEquiv.symm w).val).toAlgHom.comp
          T.coordinateMap.hom.toAlgHom ∧
      ∀ x, M.characterEquiv (x - P.toLinearMap x (P.coroot i) • P.root i) =
        Multiplicative.toAdd ((M.weylGroupEquiv.symm w).val (.ofAdd (M.characterEquiv x))) := by
  obtain ⟨g, hg, h, _⟩ := M.exists_mem_normalizerPoints_weightMap_eq
    (RootPairing.weylGroup.ofIdx P i)
  refine ⟨g, hg, h, fun x ↦ ?_⟩
  rw [M.weylGroupEquiv_symm_apply, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, P.reflection_apply]
  rfl

end RootModel

end TauCeti.SplitMaximalTorus
