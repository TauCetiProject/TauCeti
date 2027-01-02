/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Galois
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.GeometricModel
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PointAction
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Realizing the absolute root datum on a geometric Borel pair

`AbsoluteRootData` computes the based Galois action using a maximal torus over the
ground field. To compare with a local group by scalar extension one also wants a
Borel pair over the algebraic closure on which to read off this action. The pair
need not descend. Its character identification must be induced by conjugation.
For each Galois element, `GeometricAbsoluteRootData.compatible` produces one
conjugation returning the Borel subgroup and realizing the prescribed action on
every point of the torus.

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

section Characters

variable {K H A : Type u} [Field K] [Algebra k K] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [HopfAlgebra k A]

-- Scalar conjugation changes the coefficients and the labels at the same time.
private theorem characterRestriction_smul (f : H →ₐc[k] A)
    (hK : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k] A))) = ⊤)
    (σ : K ≃ₐ[k] K) (x : K ⊗[k] H) :
    f.characterRestriction hK (σ • x) = MonoidAlgebra.domCongr K K
      (MulDistribMulAction.toMulAut _ _ σ : MulAut (GroupLike K (K ⊗[k] A)))
      (MonoidAlgebra.mapAlgHom _ (σ : K →ₐ[k] K) (f.characterRestriction hK x)) := by
  let _ : Algebra K K := (σ : K →ₐ[k] K).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : K →ₐ[k] K)
  have hs : IsScalarTower.toAlgHom k K K = σ.toAlgHom := AlgHom.ext fun _ ↦ rfl
  rw [← ScalarAut.algebraTensorProductMap_eq_smul, ← hs,
    BialgHom.characterRestriction_baseChange f hK hK]
  generalize f.characterRestriction hK x = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single χ c =>
    have he : groupLikeScalarTowerEquiv hK χ = σ • χ := by
      apply GroupLike.val_injective
      rw [val_groupLikeScalarTowerEquiv, hs, ScalarAut.val_smul,
        ScalarAut.algebraTensorProductMap_eq_smul]
    simp only [MonoidAlgebra.mapAlgHom_single, MonoidAlgebra.domCongr_single, he,
      MulDistribMulAction.toMulAut_apply]
    rfl

end Characters

section Conjugation

variable {K : Type u} [Field K] [Algebra k K] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

open TauCeti.CommHopfAlgCat

omit [Algebra.FiniteType k H] in
private theorem scalarConjIso_inner (σ : K ≃ₐ[k] K)
    (g : WithConv (baseChange (K := K) H →ₐ[K] K)) :
    scalarConjIso σ ((baseChange (K := K) H).innerConjugationIso g) =
      (baseChange (K := K) H).innerConjugationIso ((SemilinearAut.standard H σ).toPointsAut g) := by
  have hid : (_root_.CommHopfAlgCat.Hom.hom (𝟙 (baseChange (K := K) H))).scalarConj σ =
      _root_.CommHopfAlgCat.Hom.hom (𝟙 (baseChange (K := K) H)) := by
    rw [hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id]
  have h := scalarConj_innerConjugation σ g (𝟙 (baseChange (K := K) H))
  rw [Category.comp_id, hid, _root_.CommHopfAlgCat.ofHom_hom, Category.comp_id] at h
  apply Iso.ext
  rw [_root_.CommHopfAlgCat.hom_ext_iff, scalarConjIso_hom, _root_.CommHopfAlgCat.hom_ofHom, h]

private theorem scalarConj_isConjugationEquiv
    (T : SplitMaximalTorus K (baseChange (K := K) H) r)
    {X : Type*} [CommMonoid X] {π : baseChange (K := K) H →ₐc[K] MonoidAlgebra K X}
    {u : X ≃* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (h : π.IsConjugationEquiv T.coordinateMap.hom u)
    (σ : K ≃ₐ[k] K) (a : X ≃* X)
    (ha : ∀ x, π (σ • x) =
      MonoidAlgebra.domCongr K K a (MonoidAlgebra.mapAlgHom _ (σ : K →ₐ[k] K) (π x))) :
    π.IsConjugationEquiv (T.scalarConj σ).coordinateMap.hom (a.symm.trans u) := by
  rw [BialgHom.isConjugationEquiv_iff] at h ⊢
  obtain ⟨g, hg⟩ := h
  refine ⟨(SemilinearAut.standard H σ).toPointsAut g, ?_⟩
  have eq (x : K ⊗[k] H) :
      (T.comapOfIso ((baseChange (K := K) H).innerConjugationIso g)).coordinateMap.hom x =
        MonoidAlgebra.domCongr K K u (π x) := by
    rw [SplitMaximalTorus.comapOfIso_coordinateMap, _root_.CommHopfAlgCat.hom_comp,
      BialgHom.comp_apply, ← BialgHom.coe_toAlgHom
        ((baseChange (K := K) H).innerConjugationIso g).hom.hom,
      _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
    exact DFunLike.congr_fun hg x
  apply AlgHom.ext
  intro z
  obtain ⟨x, rfl⟩ := MulAction.surjective σ z
  have he := SplitMaximalTorus.hom_scalarConj_coordinateMap_smul σ
    (T.comapOfIso ((baseChange (K := K) H).innerConjugationIso g)) x
  rw [SplitMaximalTorus.scalarConj_comapOfIso, scalarConjIso_inner,
    SplitMaximalTorus.comapOfIso_coordinateMap, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, eq x] at he
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, BialgHom.coe_toAlgHom,
    BialgHom.coe_toAlgHom, ha, ← _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom
      (baseChange (K := K) H)]
  refine he.trans ?_
  generalize π x = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single χ c => simp [MonoidAlgebra.domCongr_single]

private theorem isBorelOver_scalarConj
    {B : HopfIdeal K (baseChange (K := K) H)}
    (hB : B.IsBorelOver K (baseChange (K := K) H)) (σ : K ≃ₐ[k] K) :
    (mapBaseChangeHopfIdeal σ B).IsBorelOver K (baseChange (K := K) H) := by
  let _ : Algebra K K := (σ : K →ₐ[k] K).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : K →ₐ[k] K)
  rw [mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso σ
    (σ : K →ₐ[k] K).algebraMap_toAlgebra_apply]
  exact (hB.baseChange K).comapOfIso (baseChangeTowerIso k K H).symm

end Conjugation

section BorelPair

variable {K : Type u} [Field K] [IsAlgClosed K] {H : _root_.CommHopfAlgCat.{u} K}
    [Algebra.FiniteType K H] {r : ℕ}

-- Conjugate the Borels first, then move the two tori inside the second Borel.
private theorem exists_conj_pair
    (T S : SplitMaximalTorus K H r) {B D : HopfIdeal K H}
    (hB : B.IsBorelOver K H) (hBT : B ≤ T.definingIdeal)
    (hD : D.IsBorelOver K H) (hDS : D ≤ S.definingIdeal) :
    ∃ (g : WithConv (H →ₐ[K] K)) (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)),
      T.comapOfIso (H.innerConjugationIso g) = S.reindex φ ∧
      D = B.comapOfSurjective (H.innerConjugationIso g).hom.hom
        (ConcreteCategory.bijective_of_isIso (H.innerConjugationIso g).hom).2 := by
  have h := (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed ..).mp hB
  have h' := (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed ..).mp hD
  obtain ⟨a, ha⟩ := h.exists_conjugate_eq h'
  obtain ⟨b, hb, hbT⟩ := (HopfIdeal.IsMaximalTorus.conjugate (H := FiniteTypeCommHopfAlgCat.of K H)
    T.isMaximalTorus_definingIdeal a).exists_mem_quotientPointsSubgroup_conjugate_eq
      S.isMaximalTorus_definingIdeal (ha.ge.trans (HopfIdeal.conjugate_mono a hBT)) hDS
  obtain ⟨φ, hφ⟩ := SplitMaximalTorus.definingIdeal_eq_iff_exists_reindex_eq.mp
    (show S.definingIdeal = (T.comapOfIso (H.innerConjugationIso (b * a))).definingIdeal by
      rw [SplitMaximalTorus.definingIdeal_comapOfIso_innerConjugationIso,
        HopfIdeal.conjugate_mul, hbT])
  refine ⟨b * a, φ, hφ.symm, ?_⟩
  simp only [_root_.CommHopfAlgCat.innerConjugationIso_hom_hom,
    ← HopfIdeal.conjugate_eq_comapOfSurjective, HopfIdeal.conjugate_mul, ha,
    HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb]

omit [IsAlgClosed K] in
private theorem isConjugationEquiv_of_comapOfIso
    (T S : SplitMaximalTorus K H r) (g : WithConv (H →ₐ[K] K))
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))
    (hT : T.comapOfIso (H.innerConjugationIso g) = S.reindex φ) :
    S.coordinateMap.hom.IsConjugationEquiv T.coordinateMap.hom (φ.toMultiplicative) := by
  rw [BialgHom.isConjugationEquiv_iff]
  refine ⟨g, ?_⟩
  have h := congrArg (fun U ↦ U.coordinateMap.hom.toAlgHom) hT
  rw [SplitMaximalTorus.comapOfIso_coordinateMap, SplitMaximalTorus.reindex_coordinateMap,
    _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom, BialgHom.comp_toAlgHom,
    BialgHom.comp_toAlgHom, _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom,
    MonoidAlgebra.domCongrBialgEquiv_toAlgHom] at h
  exact h

end BorelPair

/-- The coordinate algebra of a reductive group is smooth over its base field. -/
instance ReductiveCommHopfAlgCat.smooth (G : ReductiveCommHopfAlgCat.{u} k) :
    Algebra.Smooth k G.obj.obj :=
  G.property.smooth

/-- An absolute root datum together with a geometric Borel pair realizing its base.
The action is the one computed from the rational torus of `datum`. The geometric
torus in the pair need not be the scalar extension of that rational torus. -/
structure GeometricAbsoluteRootData (G : ReductiveCommHopfAlgCat.{u} k) where
  /-- A model of the geometric fiber. -/
  fiber : CommHopfAlgCat.GeometricModel G.obj.obj
  /-- Indices for the absolute roots and their corresponding coroots. -/
  index : Type v
  /-- The character lattice of the geometric maximal torus. -/
  character : Type w
  /-- The cocharacter lattice paired with the absolute character lattice. -/
  cocharacter : Type z
  [charAdd : AddCommGroup character]
  [cocharAdd : AddCommGroup cocharacter]
  /-- The absolute based root datum with its rational maximal torus. -/
  datum : AbsoluteRootData G.obj index character cocharacter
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

variable {G : ReductiveCommHopfAlgCat.{u} k} (A : GeometricAbsoluteRootData.{u, v, w, z} G)

open Field.absoluteGaloisGroup

local notation "C" => AlgebraicClosure k
local notation "F" => CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj

private noncomputable abbrev standardTorus : SplitMaximalTorus C F A.rank :=
  A.torus.comapOfIso A.fiber.identify.symm

private theorem standardTorus_conjugation :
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
  have h' := scalarConj_isConjugationEquiv A.standardTorus h (toAlgEquiv σ)
    (MulDistribMulAction.toMulAut _ _ (toAlgEquiv σ)) (fun x ↦ by
      rw [AbsoluteRootData.torusRestriction_def]
      exact characterRestriction_smul _ _ _ _)
  convert h'.symm.trans h using 1
  apply MulEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨z, rfl⟩ := A.model.characterEquiv.surjective y
  rw [A.model.characterAut_apply, LinearEquiv.symm_apply_apply]
  change Multiplicative.ofAdd (A.model.characterEquiv (A.datum.torusGaloisAction σ • z)) =
    Multiplicative.ofAdd (A.model.characterEquiv (A.datum.characterEquiv.symm
      (σ • A.datum.characterEquiv (A.model.characterEquiv.symm (A.model.characterEquiv z)))))
  rw [LinearEquiv.symm_apply_apply, ← A.datum.characterEquiv_torusGaloisAction_smul,
    LinearEquiv.symm_apply_apply]

private theorem characterAut_weylGroup
    (n : BialgHom.weylGroup A.torus.coordinateMap.hom A.torus.surjective) :
    A.model.characterAut (A.model.weylGroupEquiv n).val = n.val := by
  apply MulEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨z, rfl⟩ := A.model.characterEquiv.surjective y
  rw [A.model.characterAut_apply, LinearEquiv.symm_apply_apply]
  apply Multiplicative.toAdd.injective
  exact A.model.weylGroupEquiv_apply n z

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
  rw [map_mul, A.characterAut_weylGroup]
  apply MulEquiv.ext
  intro x
  exact congrArg (φ.toMultiplicative)
    ((A.model.characterAut (A.datum.torusGaloisAction σ)).symm_apply_apply x)

private noncomputable abbrev standardBorel : HopfIdeal C F :=
  A.borel.comapOfSurjective A.fiber.identify.inv.hom
    (ConcreteCategory.bijective_of_isIso A.fiber.identify.inv).2

private noncomputable abbrev permutation (σ : Field.absoluteGaloisGroup k) :
    (ULift.{u} (Fin A.rank) →₀ ℤ) ≃+ (ULift.{u} (Fin A.rank) →₀ ℤ) :=
  AddEquiv.toMultiplicative.symm (A.model.characterAut (A.datum.galoisAction σ))

private theorem mem_basedAut_of_characterAut (δ : A.datum.rootDatum.Aut)
    (φ : (ULift.{u} (Fin A.rank) →₀ ℤ) ≃+ (ULift.{u} (Fin A.rank) →₀ ℤ))
    (he : A.model.characterAut δ = φ.toMultiplicative)
    (hφ : ∀ α, A.standardTorus.IsSimpleRoot A.standardBorel α →
      A.standardTorus.IsSimpleRoot A.standardBorel (φ α)) :
    δ ∈ A.datum.base.basedAut := by
  refine RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr fun i hi ↦ ?_
  rw [← A.model.isSimpleRoot_root_iff, RootPairing.Equiv.root_indexEquiv_eq_smul]
  have hx := A.model.characterAut_apply δ (A.model.characterEquiv (A.datum.rootDatum.root i))
  rw [he, LinearEquiv.symm_apply_apply] at hx
  have hf : φ (A.model.characterEquiv (A.datum.rootDatum.root i)) =
      A.model.characterEquiv (δ • A.datum.rootDatum.root i) := congrArg Multiplicative.toAdd hx
  rw [← hf]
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
    A.permutation σ = φ := by
  obtain ⟨w, hw⟩ := A.characterAut_eq_of_conj σ φ
    (isConjugationEquiv_of_comapOfIso _ _ g φ hT)
  have hs : w.val * A.datum.torusGaloisAction σ ∈ A.datum.base.basedAut := by
    apply A.mem_basedAut_of_characterAut _ φ hw
    intro α hα
    rw [← SplitMaximalTorus.isSimpleRoot_scalarConj_iff (toAlgEquiv σ),
      hB] at hα
    rw [← SplitMaximalTorus.isSimpleRoot_comapOfIso_iff A.standardTorus A.standardBorel
      ((F).innerConjugationIso g), hT, SplitMaximalTorus.isSimpleRoot_reindex_iff,
      AddEquiv.symm_apply_apply]
    exact hα
  rw [permutation, (A.datum.galoisAction_eq_iff hs).mpr ⟨w, w.property, rfl⟩, hw,
    Equiv.symm_apply_apply]

private theorem exists_inner (σ : Field.absoluteGaloisGroup k) :
    ∃ g : WithConv (F →ₐ[C] C),
      A.standardTorus.comapOfIso ((F).innerConjugationIso g) =
        (A.standardTorus.scalarConj (toAlgEquiv σ)).reindex (A.permutation σ) ∧
      CommHopfAlgCat.mapBaseChangeHopfIdeal (toAlgEquiv σ) A.standardBorel =
        A.standardBorel.comapOfSurjective ((F).innerConjugationIso g).hom.hom
          (ConcreteCategory.bijective_of_isIso ((F).innerConjugationIso g).hom).2 := by
  have hB : A.standardBorel.IsBorelOver C F := A.isBorel.comapOfIso A.fiber.identify.symm
  have hBT : A.standardBorel ≤ A.standardTorus.definingIdeal := by
    rw [standardTorus, SplitMaximalTorus.definingIdeal_comapOfIso]
    exact HopfIdeal.comapOfSurjective_mono _ _ A.borel_le_torus
  obtain ⟨g, φ, hg, hb⟩ := exists_conj_pair A.standardTorus
    (A.standardTorus.scalarConj (toAlgEquiv σ)) hB hBT (isBorelOver_scalarConj hB (toAlgEquiv σ))
    (by
      rw [SplitMaximalTorus.definingIdeal_scalarConj]
      exact CommHopfAlgCat.mapBaseChangeHopfIdeal_mono _ hBT)
  exact ⟨g, (A.permutation_eq σ g φ hg hb).symm ▸ hg, hb⟩

-- Move the point identities back to the standard geometric fiber, on which scalar
-- conjugation acts on the first factor of the tensor product.
private noncomputable abbrev onStandard :
    WithConv (A.fiber.obj →ₐ[C] C) →* WithConv (F →ₐ[C] C) :=
  BialgHom.mapDomain A.fiber.identify.inv.hom

private theorem onStandard_apply (x : WithConv (A.fiber.obj →ₐ[C] C)) (a : F) :
    (A.onStandard x).ofConv a = x.ofConv (A.fiber.identify.inv a) := by
  rw [onStandard, BialgHom.mapDomain_apply_apply]

private theorem onStandard_injective : Function.Injective A.onStandard := by
  intro x y h
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso A.fiber.identify.inv).2 a
  rw [← A.onStandard_apply, ← A.onStandard_apply, h]

private theorem onStandard_right_inv (g : WithConv (F →ₐ[C] C)) :
    A.onStandard (BialgHom.mapDomain A.fiber.identify.hom.hom g) = g := by
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  rw [A.onStandard_apply, BialgHom.mapDomain_apply_apply]
  change g.ofConv (A.fiber.identify.hom (A.fiber.identify.inv a)) = _
  rw [← ConcreteCategory.comp_apply, A.fiber.identify.inv_hom_id, ConcreteCategory.id_apply]

private theorem onStandard_smul (σ : Field.absoluteGaloisGroup k)
    (x : WithConv (A.fiber.obj →ₐ[C] C)) (a : C ⊗[k] G.obj.obj) :
    (A.onStandard (A.fiber.identify.geometricAction σ x)).ofConv (toAlgEquiv σ • a) =
      toAlgEquiv σ ((A.onStandard x).ofConv a) := by
  rw [← ScalarAut.tensorProductMap_eq_smul]
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul r a =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, A.onStandard_apply, A.onStandard_apply,
      Iso.geometricAction_apply_tmul]
    have h : r ⊗ₜ[k] a = r • ((1 : C) ⊗ₜ[k] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    change toAlgEquiv σ r * _ =
      toAlgEquiv σ (x.ofConv (A.fiber.identify.inv.hom (r • ((1 : C) ⊗ₜ[k] a))))
    rw [map_smul, map_smul, smul_eq_mul, map_mul]

private theorem onStandard_mem_iff (x : WithConv (A.fiber.obj →ₐ[C] C)) :
    x ∈ CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.borel (CommAlgCat.of C C) ↔
      ∀ a ∈ A.standardBorel, (A.onStandard x).ofConv a = 0 := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  constructor
  · intro h a ha
    rw [A.onStandard_apply]
    exact h _ (HopfIdeal.mem_comapOfSurjective.mp ha)
  · intro h a ha
    obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso A.fiber.identify.inv).2 a
    rw [← A.onStandard_apply]
    exact h b (HopfIdeal.mem_comapOfSurjective.mpr ha)

private theorem inner_apply (g y : WithConv (F →ₐ[C] C)) (a : F) :
    y.ofConv (((F).innerConjugationIso g).hom a) = (g * y * g⁻¹).ofConv a := by
  change (y.ofConv.comp ((F).innerConjugationIso g).hom.hom.toAlgHom) a = _
  rw [_root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
  exact DFunLike.congr_fun
    (congrArg WithConv.ofConv (HopfAlgebra.comp_pointConjugationAlgHom_self g y)) a

private theorem onStandard_borel (σ : Field.absoluteGaloisGroup k)
    (g : WithConv (F →ₐ[C] C))
    (hB : CommHopfAlgCat.mapBaseChangeHopfIdeal (toAlgEquiv σ) A.standardBorel =
      A.standardBorel.comapOfSurjective ((F).innerConjugationIso g).hom.hom
        (ConcreteCategory.bijective_of_isIso ((F).innerConjugationIso g).hom).2)
    (x : WithConv (A.fiber.obj →ₐ[C] C)) :
    (∀ a ∈ A.standardBorel, (A.onStandard x).ofConv a = 0) ↔
      ∀ a ∈ A.standardBorel,
        (g⁻¹ * A.onStandard (A.fiber.identify.geometricAction σ x) * g).ofConv a = 0 := by
  let e := (F).innerConjugationIso g
  have hm (a : C ⊗[k] G.obj.obj) : e.hom (toAlgEquiv σ • a) ∈ A.standardBorel ↔
      a ∈ A.standardBorel := by
    change e.hom.hom (toAlgEquiv σ • a) ∈ A.standardBorel ↔ _
    rw [← HopfIdeal.mem_comapOfSurjective
      (hf := (ConcreteCategory.bijective_of_isIso e.hom).2), ← hB,
      CommHopfAlgCat.mem_mapBaseChangeHopfIdeal_iff, ScalarAut.tensorProductMap_eq_smul]
    exact iff_of_eq (congrArg (· ∈ A.standardBorel) (inv_smul_smul (toAlgEquiv σ) a))
  have he (a : C ⊗[k] G.obj.obj) :
      (g⁻¹ * A.onStandard (A.fiber.identify.geometricAction σ x) * g).ofConv
        (e.hom (toAlgEquiv σ • a)) = 0 ↔ (A.onStandard x).ofConv a = 0 := by
    rw [inner_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right,
      A.onStandard_smul, map_eq_zero_iff _ (toAlgEquiv σ).injective]
  constructor
  · intro h a ha
    obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 a
    obtain ⟨c, rfl⟩ := MulAction.surjective (toAlgEquiv σ) b
    exact (he c).mpr (h c ((hm c).mp ha))
  · exact fun h a ha ↦ (he a).mp (h _ ((hm a).mpr ha))

private theorem torus_eval (σ : Field.absoluteGaloisGroup k)
    (t : Multiplicative A.character →* (C)ˣ)
    (y : MonoidAlgebra C (Multiplicative (ULift.{u} (Fin A.rank) →₀ ℤ))) :
    (A.model.torusPointsMulEquiv (A.datum.galoisAction.torusPointAction σ t)).ofConv
      (MonoidAlgebra.domCongrBialgEquiv C C (A.model.characterAut (A.datum.galoisAction σ))
        (MonoidAlgebra.mapAlgHom _ (toAlgEquiv σ : C →ₐ[k] C) y)) =
      toAlgEquiv σ ((A.model.torusPointsMulEquiv t).ofConv y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single χ c =>
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective χ
    obtain ⟨z, rfl⟩ := A.model.characterEquiv.surjective x
    rw [MonoidAlgebra.mapAlgHom_single,
      MonoidAlgebra.domCongrBialgEquiv_single, A.model.characterAut_apply,
      LinearEquiv.symm_apply_apply]
    have he (x : ULift.{u} (Fin A.rank) →₀ ℤ) (s : C)
        (u : Multiplicative A.character →* (C)ˣ) :
        (A.model.torusPointsMulEquiv u).ofConv (MonoidAlgebra.single (.ofAdd x) s) =
          s * u (.ofAdd (A.model.characterEquiv.symm x)) := by
      rw [← mul_one s, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, smul_eq_mul,
        A.model.torusPointsMulEquiv_apply_single, smul_eq_mul, mul_one]
    rw [he, he, MonoidHom.torusPointAction_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, map_mul]
    exact congrArg (fun b ↦ toAlgEquiv σ c * toAlgEquiv σ (t (.ofAdd b)))
      ((A.datum.galoisAction σ).weightEquiv.symm_apply_apply z)

private theorem onStandard_torus (σ : Field.absoluteGaloisGroup k)
    (g : WithConv (F →ₐ[C] C))
    (hg : A.standardTorus.comapOfIso ((F).innerConjugationIso g) =
      (A.standardTorus.scalarConj (toAlgEquiv σ)).reindex (A.permutation σ))
    (t : Multiplicative A.character →* (C)ˣ) :
    g⁻¹ * A.onStandard (A.fiber.identify.geometricAction σ (A.model.torusPoints t)) * g =
      A.onStandard (A.model.torusPoints (A.datum.galoisAction.torusPointAction σ t)) := by
  rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← mul_assoc]
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := MulAction.surjective (toAlgEquiv σ) a
  rw [A.onStandard_smul, ← inner_apply, A.onStandard_apply, A.onStandard_apply,
    A.model.torusPoints_apply, A.model.torusPoints_apply]
  have eq := congrArg (fun T ↦ T.coordinateMap.hom (toAlgEquiv σ • b)) hg
  simp only [SplitMaximalTorus.comapOfIso_coordinateMap,
    SplitMaximalTorus.reindex_coordinateMap, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, SplitTorus.hom_characterCoordinateRingIso_hom] at eq
  rw [SplitMaximalTorus.hom_scalarConj_coordinateMap_smul (toAlgEquiv σ)
    A.standardTorus b, standardTorus, SplitMaximalTorus.comapOfIso_coordinateMap,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, Iso.symm_hom] at eq
  rw [eq]
  exact (A.torus_eval σ t _).symm

/-- A single inner conjugation brings the conjugate Borel
back to the chosen Borel and acts on the torus by the based Galois action.
The inverse action on the character is paired with the direct action on its value. -/
theorem compatible (σ : Field.absoluteGaloisGroup k) :
    let U := CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.borel
      (CommAlgCat.of C C)
    ∃ g : WithConv (A.fiber.obj →ₐ[C] C),
      (∀ x, x ∈ U ↔
        g * A.fiber.identify.geometricAction σ x * g⁻¹ ∈ U) ∧
      ∀ t, g * A.fiber.identify.geometricAction σ (A.model.torusPoints t) * g⁻¹ =
        A.model.torusPoints (A.datum.galoisAction.torusPointAction σ t) := by
  obtain ⟨g, hg, hb⟩ := A.exists_inner σ
  refine ⟨(BialgHom.mapDomain A.fiber.identify.hom.hom g)⁻¹, ?_, ?_⟩
  · intro x
    rw [A.onStandard_mem_iff, A.onStandard_mem_iff]
    simp only [map_mul, map_inv, A.onStandard_right_inv, inv_inv]
    exact A.onStandard_borel σ g hb x
  · intro t
    apply A.onStandard_injective
    simp only [map_mul, map_inv, A.onStandard_right_inv, inv_inv]
    exact A.onStandard_torus σ g hg t

/-- The canonical comparison is the unique based equivalence whose map on characters
of the two tori is induced by conjugation through the geometric model. In particular
even for another presentation of the same group one cannot twist this map by a
nontrivial based automorphism. -/
theorem comparison_eq_iff
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj ≅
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
    change Multiplicative.ofAdd (A.model.characterEquiv
        (f.weightEquiv (D.characterEquiv.symm (D.characterEquiv y)))) =
      Multiplicative.ofAdd (A.model.characterEquiv
        (A.datum.characterEquiv.symm (A.datum.characterEquiv (f.weightEquiv y))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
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
    change (A.datum.characterEquiv (f.weightEquiv x)).toMul =
      (A.datum.characterEquiv (A.model.characterEquiv.symm (A.model.characterEquiv
        (f.weightEquiv (D.characterEquiv.symm (D.characterEquiv x)))))).toMul
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- If the scalar conjugate of the comparison differs by an inner automorphism at
`σ`, the same conjugator of the geometric Borel pair works on all torus points after
transport through the canonical based equivalence. -/
theorem exists_conj_geometricAction_of_scalarConj_eq
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj ≅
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
  obtain ⟨g, hg, ht⟩ := A.compatible σ
  refine ⟨g, hg, fun t ↦ ?_⟩
  rw [ht, MonoidHom.torusPointAction_comp_weightEquiv_symm D.galoisAction A.datum.galoisAction
    (D.comparison A.datum e) σ (D.autCongr_comparison_galoisAction A.datum hσ)]

/-- The canonical based equivalence transports the Galois action of an inner form to the
one read on the geometric Borel pair. The same conjugator works for every torus point.
Taking the identity twist allows an arbitrary change of rational maximal torus. -/
theorem exists_conj_geometricAction_of_isInnerTwist
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj ≅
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
