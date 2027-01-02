/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Galois
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.GeometricModel
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Realization
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Pinning.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Automorphism
import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic

/-!
# Realizing the absolute root datum on a geometric Borel pair

`AbsoluteRootData` computes the based Galois action using a maximal torus over the
ground field. To compare with a local group by scalar extension one also wants a
Borel pair over the algebraic closure on which to read off this action. The pair
need not descend. Its character identification must be induced by conjugation.
In characteristic zero, `GeometricAbsoluteRootData.ofDatum` uses the original
torus over the algebraic closure and chooses a Borel realizing the given base.
For each Galois element, `GeometricAbsoluteRootData.exists_conjugate_borel_pair_scalarConj`
compares the Borel ideals and parametrized tori by a single inner conjugation.
Its consequence `GeometricAbsoluteRootData.exists_conj_geometricAction` gives the action on points.

The proof computes the action on the characters in two ways. Transport from the
rational torus determines it up to the Weyl group. Conjugating the Borel pair
gives a representative preserving the simple roots. The uniqueness of the based
representative identifies this with the action of `AbsoluteRootData.galoisAction`.
The resulting point formula applies the inverse action to the character and the
direct action to its value.

The canonical comparison with another absolute root datum carries its action to the
same action on the geometric torus whenever the comparison is inner at the chosen
Galois element. This includes an inner twist and in particular a change of rational
maximal torus in one group.

See Buzzard–Gee, _The conjectural connections between automorphic representations
and Galois representations_, §2.1.
-/

public section

open CategoryTheory

universe u v w z

namespace TauCeti

variable {k : Type u} [Field k]

open scoped TensorProduct

/-- An absolute root datum together with a geometric Borel pair realizing its base.
The action is the one computed from the rational torus of `datum`. The geometric
torus in the pair need not be the scalar extension of that rational torus. -/
structure GeometricAbsoluteRootData (G : FiniteTypeCommHopfAlgCat.{u, u} k) where
  /-- A model of the geometric fiber. -/
  fiber : CommHopfAlgCat.GeometricModel G.obj
  /-- Indices for the absolute roots and their corresponding coroots. -/
  index : Type v
  /-- The character lattice of the geometric maximal torus. -/
  character : Type w
  /-- The cocharacter lattice paired with the absolute character lattice. -/
  cocharacter : Type z
  [charAdd : AddCommGroup character]
  [cocharAdd : AddCommGroup cocharacter]
  /-- The absolute based root datum with its rational maximal torus. -/
  datum : AbsoluteRootData G index character cocharacter
  /-- The dimension of the maximal torus, including the central directions. -/
  rank : ℕ
  /-- The chosen split maximal torus over the algebraic closure. -/
  torus : SplitMaximalTorus (AlgebraicClosure k) fiber.obj rank
  /-- The ideal defining the geometric Borel subgroup. -/
  borel : HopfIdeal (AlgebraicClosure k) fiber.obj
  /-- The chosen subgroup is a Borel. -/
  isBorel : borel.IsBorelOver (AlgebraicClosure k) fiber.obj
  /-- The geometric torus lies in the Borel subgroup. -/
  borel_le_torus : borel ≤ torus.definingIdeal
  /-- The realization of the based root datum on the geometric torus. -/
  model : torus.RootModel borel datum.base
  /-- Restriction to the geometric torus agrees with restriction to the rational torus
  after inner conjugation. Without this condition even inversion on a split torus
  could be used to relabel the weights. -/
  isConjugationEquiv :
    (datum.torusRestriction.comp fiber.identify.hom.hom).IsConjugationEquiv
      torus.coordinateMap.hom
      (MulEquiv.toAdditive.symm (datum.characterEquiv.symm.trans model.characterEquiv).toAddEquiv)

namespace GeometricAbsoluteRootData

attribute [instance] charAdd cocharAdd

variable {G : FiniteTypeCommHopfAlgCat.{u, u} k} (A : GeometricAbsoluteRootData.{u, v, w, z} G)

open Field.absoluteGaloisGroup

local notation "C" => AlgebraicClosure k
local notation "F" => CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj

section OfDatum

variable [CharZero k] {ι : Type v} {X : Type w} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData G ι X Y)

/-- Realize a given absolute root datum over a field of characteristic zero on the
geometric fiber itself. The maximal torus is the scalar extension of the original one,
and the chosen Borel has the prescribed simple roots. -/
@[expose] noncomputable def ofDatum : GeometricAbsoluteRootData.{u, v, w, z} G :=
  let e := D.geometricBasis.repr
  let h := D.exists_isBorelOver_geometricTorus e
  { fiber := ⟨F, Iso.refl F⟩
    index := ι
    character := X
    cocharacter := Y
    datum := D
    rank := Module.finrank ℤ X
    torus := D.geometricTorus e
    borel := h.choose
    isBorel := h.choose_spec.1
    borel_le_torus := h.choose_spec.2.1
    model := h.choose_spec.2.2.choose
    isConjugationEquiv := by
      rw [h.choose_spec.2.2.choose_spec, ← D.geometricCoordinates_def e]
      simp only [Iso.refl_hom]
      rw [CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.comp_id]
      exact D.isConjugationEquiv_geometricTorus e }

@[simp]
theorem ofDatum_datum : (ofDatum D).datum = D := rfl

@[simp]
theorem ofDatum_fiber : (ofDatum D).fiber = ⟨F, Iso.refl F⟩ := rfl

@[simp]
theorem ofDatum_rank : (ofDatum D).rank = Module.finrank ℤ X := rfl

/-- The torus of the realization uses the chosen basis of the character lattice. -/
@[simp]
theorem ofDatum_torus : (ofDatum D).torus = D.geometricTorus D.geometricBasis.repr :=
  (rfl)

/-- The root model uses the same coordinates as the torus. -/
@[simp]
theorem ofDatum_model_characterEquiv :
    (ofDatum D).model.characterEquiv = D.geometricBasis.repr :=
  (D.exists_isBorelOver_geometricTorus D.geometricBasis.repr).choose_spec.2.2.choose_spec

end OfDatum

/-- The parametrized torus transported from the chosen model to the scalar extension
of the original group. -/
noncomputable abbrev standardTorus : SplitMaximalTorus C F A.rank :=
  A.torus.comapOfIso A.fiber.identify.symm

/-- Conjugation still realizes the character identification after transporting the
chosen torus back to the scalar extension. -/
theorem standardTorus_conjugation :
    A.datum.torusRestriction.IsConjugationEquiv A.standardTorus.coordinateMap.hom
      (MulEquiv.toAdditive.symm
        (A.datum.characterEquiv.symm.trans A.model.characterEquiv).toAddEquiv) := by
  have h := A.isConjugationEquiv.comp_right A.fiber.identify.inv.hom
  have hi : A.fiber.identify.hom.hom.comp A.fiber.identify.inv.hom =
      BialgHom.id _ _ := by
    rw [← _root_.CommHopfAlgCat.hom_comp, A.fiber.identify.inv_hom_id,
      CommHopfAlgCat.hom_id_eq_bialgHom_id]
  rw [BialgHom.comp_assoc, hi, BialgHom.comp_id] at h
  rw [standardTorus, SplitMaximalTorus.comapOfIso_coordinateMap,
    _root_.CommHopfAlgCat.hom_comp, Iso.symm_hom]
  exact h

private theorem isConjugationEquiv_torusGaloisAction (σ : Field.absoluteGaloisGroup k) :
    (A.standardTorus.scalarConj (toAlgEquiv σ)).coordinateMap.hom.IsConjugationEquiv
      A.standardTorus.coordinateMap.hom (A.model.characterAut (A.datum.torusGaloisAction σ)) := by
  have h := A.standardTorus_conjugation
  have h' := A.standardTorus.isConjugationEquiv_scalarConj h (toAlgEquiv σ)
    (MulDistribMulAction.toMulAut _ _ (toAlgEquiv σ)) (fun x ↦ by
      rw [AbsoluteRootData.torusRestriction_def]
      exact BialgHom.characterRestriction_smul _ _ _ _)
  convert h'.symm.trans h using 1
  apply MulEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨z, rfl⟩ := A.model.characterEquiv.surjective y
  rw [A.model.characterAut_apply, LinearEquiv.symm_apply_apply]
  rw [← A.datum.geometricCoordinates_def A.model.characterEquiv, MulEquiv.trans_apply,
    ← A.datum.geometricCoordinates_apply A.model.characterEquiv z]
  simp only [MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.symm_apply_apply,
    MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply]
  -- The Galois action on geometric characters is the action through toAlgEquiv.
  change _ = A.datum.geometricCoordinates A.model.characterEquiv
    (σ • A.datum.characterEquiv z).toMul
  rw [← A.datum.characterEquiv_torusGaloisAction_smul,
    AbsoluteRootData.geometricCoordinates_apply]

-- The conjugation found using the Borels and the one coming from the rational torus
-- differ, on characters, by a Weyl element.
private theorem characterAut_eq_of_conj (σ : Field.absoluteGaloisGroup k)
    (φ : (ULift.{u} (Fin A.rank) →₀ ℤ) ≃+ (ULift.{u} (Fin A.rank) →₀ ℤ))
    (hφ : (A.standardTorus.scalarConj (toAlgEquiv σ)).coordinateMap.hom.IsConjugationEquiv
      A.standardTorus.coordinateMap.hom (φ.toMultiplicative)) :
    ∃ w : A.datum.rootDatum.weylGroup,
      A.model.characterAut (w.val * A.datum.torusGaloisAction σ) = φ.toMultiplicative := by
  have h := (A.isConjugationEquiv_torusGaloisAction σ).symm.trans hφ
  have h' := h.comp_right A.fiber.identify.hom.hom
  have hi : A.fiber.identify.inv.hom.comp A.fiber.identify.hom.hom =
      BialgHom.id _ _ := by
    rw [← _root_.CommHopfAlgCat.hom_comp, A.fiber.identify.hom_inv_id,
      CommHopfAlgCat.hom_id_eq_bialgHom_id]
  rw [standardTorus, SplitMaximalTorus.comapOfIso_coordinateMap,
    _root_.CommHopfAlgCat.hom_comp, Iso.symm_hom, BialgHom.comp_assoc, hi, BialgHom.comp_id] at h'
  let n := (BialgHom.isConjugationEquiv_self_iff A.torus.surjective).mp h'
  refine ⟨A.model.weylGroupEquiv ⟨_, n⟩, ?_⟩
  rw [map_mul, A.model.characterAut_weylGroupEquiv]
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- The defining ideal of the Borel on the scalar extension of the original group. -/
noncomputable abbrev standardBorel : HopfIdeal C F :=
  A.borel.comapOfSurjective A.fiber.identify.inv.hom
    (ConcreteCategory.bijective_of_isIso A.fiber.identify.inv).2

/-- Transporting the Borel ideal along the identification of the geometric fiber
gives a Borel subgroup of the scalar extension. -/
theorem isBorelOver_standardBorel : A.standardBorel.IsBorelOver C F :=
  A.isBorel.comapOfIso A.fiber.identify.symm

/-- The transported maximal torus lies in the transported Borel subgroup. -/
theorem standardBorel_le_definingIdeal_standardTorus :
    A.standardBorel ≤ A.standardTorus.definingIdeal := by
  rw [standardTorus, SplitMaximalTorus.definingIdeal_comapOfIso]
  exact HopfIdeal.comapOfSurjective_mono _ _ A.borel_le_torus

private theorem mem_basedAut_of_characterCongr (δ : A.datum.rootDatum.Aut)
    (φ : (ULift.{u} (Fin A.rank) →₀ ℤ) ≃+ (ULift.{u} (Fin A.rank) →₀ ℤ))
    (he : φ = A.model.characterCongr A.model δ)
    (hφ : ∀ α, A.standardTorus.IsSimpleRoot A.standardBorel α →
      A.standardTorus.IsSimpleRoot A.standardBorel (φ α)) :
    δ ∈ A.datum.base.basedAut := by
  refine RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr fun i hi ↦ ?_
  rw [← A.model.isSimpleRoot_root_iff, ← A.model.characterCongr_characterEquiv_root, ← he]
  apply (A.torus.isSimpleRoot_comapOfIso_iff A.borel A.fiber.identify.symm _).mp
  apply hφ
  exact (A.torus.isSimpleRoot_comapOfIso_iff A.borel A.fiber.identify.symm _).mpr
    ((A.model.isSimpleRoot_root_iff i).mpr hi)

-- The choice of Borel singles out the based representative of this Weyl coset.
private theorem permutation_eq (σ : Field.absoluteGaloisGroup k)
    (g : WithConv (F →ₐ[C] C))
    (φ : (ULift.{u} (Fin A.rank) →₀ ℤ) ≃+ (ULift.{u} (Fin A.rank) →₀ ℤ))
    (hT : A.standardTorus.comapOfIso ((F).innerConjugationIso g) =
      (A.standardTorus.scalarConj (toAlgEquiv σ)).reindex φ)
    (hB : CommHopfAlgCat.mapBaseChangeHopfIdeal (toAlgEquiv σ) A.standardBorel =
      A.standardBorel.comapOfSurjective ((F).innerConjugationIso g).hom.hom
        (ConcreteCategory.bijective_of_isIso ((F).innerConjugationIso g).hom).2) :
    A.model.characterCongr A.model (A.datum.galoisAction σ) = φ := by
  obtain ⟨w, hw⟩ := A.characterAut_eq_of_conj σ φ
    (SplitMaximalTorus.isConjugationEquiv_of_comapOfIso _ _ g φ hT)
  have he : φ = A.model.characterCongr A.model (w.val * A.datum.torusGaloisAction σ) := by
    refine (A.model.eq_characterCongr_iff A.model).mpr fun x ↦ ?_
    have h := A.model.characterAut_apply (w.val * A.datum.torusGaloisAction σ)
      (A.model.characterEquiv x)
    rw [hw, LinearEquiv.symm_apply_apply] at h
    exact congrArg Multiplicative.toAdd h
  have hs : w.val * A.datum.torusGaloisAction σ ∈ A.datum.base.basedAut := by
    apply A.mem_basedAut_of_characterCongr _ φ he
    intro α hα
    rw [← SplitMaximalTorus.isSimpleRoot_scalarConj_iff (toAlgEquiv σ),
      hB] at hα
    rw [← SplitMaximalTorus.isSimpleRoot_comapOfIso_iff A.standardTorus A.standardBorel
      ((F).innerConjugationIso g), hT, SplitMaximalTorus.isSimpleRoot_reindex_iff,
      AddEquiv.symm_apply_apply]
    exact hα
  rw [(A.datum.galoisAction_eq_iff hs).mpr ⟨w, w.property, rfl⟩, ← he]

/-- A single inner conjugation identifies the Galois translate of the Borel pair
with the original pair. The parametrization of the torus changes by the based Galois
action. Both equalities are on the geometric fiber, so they can be extended to a
larger field. -/
theorem exists_conjugate_borel_pair_scalarConj (σ : Field.absoluteGaloisGroup k) :
    ∃ g : WithConv (F →ₐ[C] C),
      A.standardTorus.comapOfIso ((F).innerConjugationIso g) =
        (A.standardTorus.scalarConj (toAlgEquiv σ)).reindex
        (A.model.characterCongr A.model (A.datum.galoisAction σ)) ∧
      CommHopfAlgCat.mapBaseChangeHopfIdeal (toAlgEquiv σ) A.standardBorel =
        A.standardBorel.comapOfSurjective ((F).innerConjugationIso g).hom.hom
          (ConcreteCategory.bijective_of_isIso ((F).innerConjugationIso g).hom).2 := by
  have : Algebra.Smooth k G.obj := A.datum.reductive.smooth
  have hB := A.isBorelOver_standardBorel
  have hBT := A.standardBorel_le_definingIdeal_standardTorus
  obtain ⟨g, φ, hg, hconj⟩ := A.standardTorus.exists_conjugate_borel_pair
    (A.standardTorus.scalarConj (toAlgEquiv σ)) hB hBT
      (hB.mapBaseChangeHopfIdeal (toAlgEquiv σ))
    (by
      rw [SplitMaximalTorus.definingIdeal_scalarConj]
      exact CommHopfAlgCat.mapBaseChangeHopfIdeal_mono _ hBT)
  have hb : CommHopfAlgCat.mapBaseChangeHopfIdeal (toAlgEquiv σ) A.standardBorel =
      A.standardBorel.comapOfSurjective ((F).innerConjugationIso g).hom.hom
        (ConcreteCategory.bijective_of_isIso ((F).innerConjugationIso g).hom).2 := by
    simp only [_root_.CommHopfAlgCat.innerConjugationIso_hom_hom,
      ← HopfIdeal.conjugate_eq_comapOfSurjective, hconj]
  exact ⟨g, (A.permutation_eq σ g φ hg hb).symm ▸ hg, hb⟩

-- Move the point identities back to the standard geometric fiber, on which scalar
-- conjugation acts on the first factor of the tensor product.
private noncomputable abbrev onStandard :
    WithConv (A.fiber.obj →ₐ[C] C) ≃* WithConv (F →ₐ[C] C) :=
  (_root_.CommHopfAlgCat.ofIso A.fiber.identify.symm).mapDomainMulEquiv

private theorem onStandard_smul (σ : Field.absoluteGaloisGroup k)
    (x : WithConv (A.fiber.obj →ₐ[C] C)) (a : C ⊗[k] G.obj) :
    (A.onStandard (A.fiber.identify.geometricAction σ x)).ofConv (toAlgEquiv σ • a) =
      toAlgEquiv σ ((A.onStandard x).ofConv a) := by
  simp only [onStandard, BialgEquiv.mapDomainMulEquiv_apply, BialgHom.mapDomain_apply_apply,
    BialgEquiv.coe_toBialgHom]
  -- The bialgebra equivalence of the inverse identification evaluates by its inverse map.
  exact A.fiber.identify.geometricAction_apply_smul σ x a

private theorem onStandard_mem_iff (x : WithConv (A.fiber.obj →ₐ[C] C)) :
    x ∈ CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.borel (CommAlgCat.of C C) ↔
      A.onStandard x ∈
        CommHopfAlgCat.quotientPointsSubgroup F A.standardBorel (CommAlgCat.of C C) := by
  rw [onStandard, BialgEquiv.mapDomainMulEquiv_apply, CommHopfAlgCat.coe_ofIso]
  exact (BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff
    A.fiber.identify.inv.hom (ConcreteCategory.bijective_of_isIso A.fiber.identify.inv).2
    A.borel (CommAlgCat.of C C) x).symm

private theorem onStandard_borel (σ : Field.absoluteGaloisGroup k)
    (g : WithConv (F →ₐ[C] C))
    (hB : CommHopfAlgCat.mapBaseChangeHopfIdeal (toAlgEquiv σ) A.standardBorel =
      A.standardBorel.comapOfSurjective ((F).innerConjugationIso g).hom.hom
        (ConcreteCategory.bijective_of_isIso ((F).innerConjugationIso g).hom).2)
    (x : WithConv (A.fiber.obj →ₐ[C] C)) :
    A.onStandard x ∈ CommHopfAlgCat.quotientPointsSubgroup F A.standardBorel (CommAlgCat.of C C) ↔
      g⁻¹ * A.onStandard (A.fiber.identify.geometricAction σ x) * g ∈
        CommHopfAlgCat.quotientPointsSubgroup F A.standardBorel (CommAlgCat.of C C) := by
  let y := A.onStandard (A.fiber.identify.geometricAction σ x)
  have hm := CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff A.standardBorel g (g⁻¹ * y * g)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at hm
  simp only [_root_.CommHopfAlgCat.innerConjugationIso_hom_hom,
    ← HopfIdeal.conjugate_eq_comapOfSurjective] at hB
  rw [← hB] at hm
  refine Iff.trans ?_ hm
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  have hs (a : C ⊗[k] G.obj) : toAlgEquiv σ • a ∈
      CommHopfAlgCat.mapBaseChangeHopfIdeal (toAlgEquiv σ) A.standardBorel ↔
      a ∈ A.standardBorel := by
    rw [← ScalarAut.tensorProductMap_eq_smul, CommHopfAlgCat.mem_mapBaseChangeHopfIdeal_map_iff]
  have he (a : C ⊗[k] G.obj) : y.ofConv (toAlgEquiv σ • a) = 0 ↔
      (A.onStandard x).ofConv a = 0 := by
    unfold y
    rw [A.onStandard_smul, map_eq_zero_iff _ (toAlgEquiv σ).injective]
  constructor
  · intro h a ha
    obtain ⟨b, rfl⟩ := MulAction.surjective (toAlgEquiv σ) a
    exact (he b).mpr (h b ((hs b).mp ha))
  · exact fun h a ha ↦ (he a).mp (h _ ((hs a).mpr ha))

private theorem torus_eval (σ : Field.absoluteGaloisGroup k)
    (t : Multiplicative A.character →* (C)ˣ)
    (y : MonoidAlgebra C (Multiplicative (ULift.{u} (Fin A.rank) →₀ ℤ))) :
    (A.model.torusPointsMulEquiv (A.datum.galoisAction.torusPointAction σ t)).ofConv
      ((SplitTorus.characterCoordinateRingIso C
          (A.model.characterCongr A.model (A.datum.galoisAction σ))).hom.hom
        (MonoidAlgebra.mapAlgHom _ (toAlgEquiv σ : C →ₐ[k] C) y)) =
      toAlgEquiv σ ((A.model.torusPointsMulEquiv t).ofConv y) := by
  rw [A.model.torusPointsMulEquiv_apply_characterCoordinateRingIso]
  let e := toAlgEquiv σ
  have ht : (A.datum.galoisAction.torusPointAction σ t).comp
      (A.datum.galoisAction σ).weightEquiv.toAddMonoidHom.toMultiplicative =
        (Units.map e.toAlgHom.toMonoidHom).comp t := by
    refine MonoidHom.ext fun x ↦ Units.ext ?_
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp only [MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
      toAdd_ofAdd, Units.coe_map, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
      MonoidHom.torusPointAction_apply, LinearEquiv.symm_apply_apply]
    -- The map on units is the underlying ring map of the same automorphism.
    rfl
  rw [ht]
  let ψ := DiagonalizableGroup.pointsMulEquiv (A.model.torusPointsMulEquiv t)
  have hm : DiagonalizableGroup.pointsMulEquiv
      (A.model.torusPointsMulEquiv ((Units.map e.toAlgHom.toMonoidHom).comp t)) =
        (Units.map e.toAlgHom.toMonoidHom).comp ψ := by
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp only [ψ, A.model.pointsMulEquiv_torusPointsMulEquiv, MonoidHom.comp_apply]
  rw [← DiagonalizableGroup.point_charOfPoint (A.model.torusPointsMulEquiv _).ofConv,
    ← DiagonalizableGroup.pointsMulEquiv_apply, hm,
    ← DiagonalizableGroup.point_charOfPoint (A.model.torusPointsMulEquiv t).ofConv,
    ← DiagonalizableGroup.pointsMulEquiv_apply]
  let : Algebra C C := e.toAlgHom.toRingHom.toAlgebra
  exact MonoidHom.charEval_mapAlgHom (A := C) ψ y

private theorem onStandard_torus (σ : Field.absoluteGaloisGroup k)
    (g : WithConv (F →ₐ[C] C))
    (hg : A.standardTorus.comapOfIso ((F).innerConjugationIso g) =
      (A.standardTorus.scalarConj (toAlgEquiv σ)).reindex
        (A.model.characterCongr A.model (A.datum.galoisAction σ)))
    (t : Multiplicative A.character →* (C)ˣ) :
    g⁻¹ * A.onStandard (A.fiber.identify.geometricAction σ (A.model.torusPoints t)) * g =
      A.onStandard (A.model.torusPoints (A.datum.galoisAction.torusPointAction σ t)) := by
  rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← mul_assoc]
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := MulAction.surjective (toAlgEquiv σ) a
  rw [A.onStandard_smul, ← _root_.CommHopfAlgCat.innerConjugationIso_hom_apply]
  simp only [onStandard, BialgEquiv.mapDomainMulEquiv_apply]
  rw [CommHopfAlgCat.coe_ofIso, Iso.symm_hom, BialgHom.mapDomain_apply_apply,
    BialgHom.mapDomain_apply_apply, A.model.torusPoints_apply, A.model.torusPoints_apply]
  have eq := congrArg (fun T ↦ T.coordinateMap.hom (toAlgEquiv σ • b)) hg
  simp only [SplitMaximalTorus.comapOfIso_coordinateMap,
    SplitMaximalTorus.reindex_coordinateMap, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, SplitTorus.hom_characterCoordinateRingIso_hom] at eq
  rw [SplitMaximalTorus.hom_scalarConj_coordinateMap_smul (toAlgEquiv σ)
    A.standardTorus b, standardTorus, SplitMaximalTorus.comapOfIso_coordinateMap,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, Iso.symm_hom] at eq
  rw [eq]
  have h := A.torus_eval σ t (A.torus.coordinateMap.hom (A.fiber.identify.inv.hom b))
  rw [SplitTorus.hom_characterCoordinateRingIso_hom] at h
  exact h.symm

/-- A single inner conjugation brings the conjugate Borel
back to the chosen Borel and acts on the torus by the based Galois action.
The inverse action on the character is paired with the direct action on its value. -/
theorem exists_conj_geometricAction (σ : Field.absoluteGaloisGroup k) :
    let U := CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.borel
      (CommAlgCat.of C C)
    ∃ g : WithConv (A.fiber.obj →ₐ[C] C),
      (∀ x, x ∈ U ↔
        g * A.fiber.identify.geometricAction σ x * g⁻¹ ∈ U) ∧
      ∀ t, g * A.fiber.identify.geometricAction σ (A.model.torusPoints t) * g⁻¹ =
        A.model.torusPoints (A.datum.galoisAction.torusPointAction σ t) := by
  obtain ⟨g, hg, hb⟩ := A.exists_conjugate_borel_pair_scalarConj σ
  refine ⟨(A.onStandard.symm g)⁻¹, ?_, ?_⟩
  · intro x
    rw [A.onStandard_mem_iff, A.onStandard_mem_iff]
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, inv_inv]
    exact A.onStandard_borel σ g hb x
  · intro t
    apply A.onStandard.injective
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, inv_inv]
    exact A.onStandard_torus σ g hg t

/-- The canonical comparison is the unique based equivalence whose map on characters
of the two tori is induced by conjugation through the geometric model. In particular
even for another presentation of the same group one cannot twist this map by a
nontrivial based automorphism. -/
theorem comparison_eq_iff
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
    {f : D.rootDatum.Equiv A.datum.rootDatum} :
    D.comparison A.datum e = f ↔
      ((D.torusRestriction.comp e.hom.hom).comp A.fiber.identify.hom.hom).IsConjugationEquiv
        A.torus.coordinateMap.hom (MulEquiv.toAdditive.symm
          (D.characterEquiv.symm.trans (f.weightEquiv.trans A.model.characterEquiv)).toAddEquiv) ∧
      D.base.map f = A.datum.base := by
  rw [AbsoluteRootData.comparison_eq_iff, AbsoluteRootData.isConjugation_iff,
    HopfIdeal.isCharacterConjugation_iff, ← D.torusRestriction_def,
    ← A.datum.torusRestriction_def]
  apply and_congr_left'
  constructor
  · intro h
    have h' := (h.comp_right A.fiber.identify.hom.hom).trans A.isConjugationEquiv
    convert h' using 1
    apply MulEquiv.ext
    intro x
    obtain ⟨y, hy⟩ := D.characterEquiv.surjective (Additive.ofMul x)
    rw [← show (D.characterEquiv y).toMul = x from congrArg Additive.toMul hy,
      MulEquiv.trans_apply, D.characterMulEquiv_apply]
    rw [← D.geometricCoordinates_def (f.weightEquiv.trans A.model.characterEquiv),
      ← A.datum.geometricCoordinates_def A.model.characterEquiv,
      AbsoluteRootData.geometricCoordinates_apply, AbsoluteRootData.geometricCoordinates_apply,
      LinearEquiv.trans_apply]
  · intro h
    have h' := (h.trans A.isConjugationEquiv.symm).comp_right A.fiber.identify.inv.hom
    have he : A.fiber.identify.hom.hom.comp A.fiber.identify.inv.hom =
        BialgHom.id _ _ := by
      rw [← _root_.CommHopfAlgCat.hom_comp, A.fiber.identify.inv_hom_id,
        CommHopfAlgCat.hom_id_eq_bialgHom_id]
    simp only [BialgHom.comp_assoc, he, BialgHom.comp_id] at h'
    convert h' using 1
    rw [D.characterMulEquiv_eq_iff]
    intro x
    rw [MulEquiv.trans_apply,
      ← D.geometricCoordinates_def (f.weightEquiv.trans A.model.characterEquiv),
      ← A.datum.geometricCoordinates_def A.model.characterEquiv,
      AbsoluteRootData.geometricCoordinates_apply, LinearEquiv.trans_apply,
      ← A.datum.geometricCoordinates_apply A.model.characterEquiv (f.weightEquiv x),
      MulEquiv.symm_apply_apply]

/-- If the scalar conjugate of the comparison differs by an inner automorphism at
`σ`, the same conjugator of the geometric Borel pair works on all torus points after
transport through the canonical based equivalence. -/
theorem exists_conj_geometricAction_of_scalarConj_eq
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}
    (σ : Field.absoluteGaloisGroup k) {u : GaloisPoints k H.obj (AlgebraicClosure k)}
    (hσ : e.hom.hom.scalarConj σ = (e.hom ≫ (GaloisPoints.conjIso u).hom).hom) :
    let U := CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.borel
      (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k))
    let f := (D.comparison A.datum e).weightEquiv.symm.toAddEquiv.toMultiplicative.toMonoidHom
    ∃ g : WithConv (A.fiber.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      (∀ x, x ∈ U ↔
        g * A.fiber.identify.geometricAction σ x * g⁻¹ ∈ U) ∧
      ∀ t : Multiplicative X →* (AlgebraicClosure k)ˣ,
        g * A.fiber.identify.geometricAction σ (A.model.torusPoints (t.comp f)) * g⁻¹ =
          A.model.torusPoints ((D.galoisAction.torusPointAction σ t).comp f) := by
  obtain ⟨g, hg, ht⟩ := A.exists_conj_geometricAction σ
  refine ⟨g, hg, fun t ↦ ?_⟩
  rw [ht, MonoidHom.torusPointAction_comp_weightEquiv_symm D.galoisAction A.datum.galoisAction
    (D.comparison A.datum e) σ (D.autCongr_comparison_galoisAction A.datum hσ)]

/-- The canonical based equivalence transports the Galois action of an inner form to the
one read on the geometric Borel pair. The same conjugator works for every torus point.
Taking the identity twist allows an arbitrary change of rational maximal torus. -/
theorem exists_conj_geometricAction_of_isInnerTwist
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}
    (h : GaloisPoints.IsInnerTwist e) (σ : Field.absoluteGaloisGroup k) :
    let U := CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.borel
      (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k))
    let f := (D.comparison A.datum e).weightEquiv.symm.toAddEquiv.toMultiplicative.toMonoidHom
    ∃ g : WithConv (A.fiber.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      (∀ x, x ∈ U ↔
        g * A.fiber.identify.geometricAction σ x * g⁻¹ ∈ U) ∧
      ∀ t : Multiplicative X →* (AlgebraicClosure k)ˣ,
        g * A.fiber.identify.geometricAction σ (A.model.torusPoints (t.comp f)) * g⁻¹ =
          A.model.torusPoints ((D.galoisAction.torusPointAction σ t).comp f) := by
  obtain ⟨u, hu⟩ := GaloisPoints.isInnerTwist_iff.mp h σ
  exact A.exists_conj_geometricAction_of_scalarConj_eq D σ hu

end GeometricAbsoluteRootData

end TauCeti
