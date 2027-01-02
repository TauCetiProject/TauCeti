/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange.Range
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Reindex
import TauCeti.LinearAlgebra.RootSystem.WeightAction
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# The root datum of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
such that the cotangent space of `G` at the identity is projective. Let `P` be a root datum whose
weight lattice is the character lattice of `T`. We say that `T` *has the root datum* `P` if

* the weight space of weight `1` in `Lie G` is `Lie T`,
* the other weights of `T` on `Lie G` are roots of `P`,
* the root spaces are free of rank one, and
* for every ring map `R → K` to an algebraically closed field in the universe of `R`, each
  reflection of `P` is induced by a point of the geometric fibre `G_K` normalizing `T_K`.

None of the conditions follows from the others. For example, consider the diagonal torus of `GL₂`.
The first three conditions also hold for the roots `±(1, -1)` with coroots `±(2, 0)` of matching
signs. Over a nonzero ring the last condition excludes this and determines the coroots, because
a finite group of automorphisms of the integral character lattice contains at most one reflection
in a given vector.

This is a property of `T` and `P`. The structure `TauCeti.AbsoluteRootData` instead contains a root
datum, for a maximal torus over a field, with the same condition on the reflections. The group `G`
need not be reductive, and `P` need not be reduced: the diagonal torus of `SL₂ ⋉ 𝔾ₐ²`, for the
standard representation, has a root datum with the roots `±1` and `±2`.

An isomorphism of root data corresponds to a reparametrization of `T`, by `HasRootDatum.reindex`. If
the weight lattice of `P` is another lattice, first transport `P` to the character lattice of `T`
with `RootPairing.mapDual`, from `TauCeti.LinearAlgebra.RootSystem.EquivComp`. The isomorphism
`RootPairing.equivMapDual` goes from `P` to its transport. To compare two transports of `P`,
compose the inverse of the first isomorphism with the second.

## Main definitions

* `TauCeti.SplitMaximalTorus.HasRootDatum`: the predicate.

## Main results

* `TauCeti.SplitMaximalTorus.HasRootDatum.adjointWeightSpace_one`: the weight space of weight `1`
  is `Lie T`.
* `TauCeti.SplitMaximalTorus.HasRootDatum.nontrivialAdjointWeights_eq_range_root`: over a
  nonzero ring the roots are exactly the nontrivial adjoint weights.
* `TauCeti.SplitMaximalTorus.HasRootDatum.exists_conjugatesBy_reflection`: for every ring map
  `R → K` to an algebraically closed field in any universe, a point of the geometric fibre `G_K`
  normalizes `T_K` and induces a given reflection.
* `TauCeti.SplitMaximalTorus.HasRootDatum.reflection_mem_weylGroup`: if the ground ring is an
  algebraically closed field, then the Weyl group of `T` contains the reflections.
* `TauCeti.SplitMaximalTorus.HasRootDatum.weylGroup_eq_map_weylGroup`: if moreover `G` is smooth and
  connected and `P` is reduced, then the Weyl group of `T` is the Weyl group of `P`.
* `TauCeti.SplitMaximalTorus.HasRootDatum.comapOfIso`: transport along an isomorphism of groups.
* `TauCeti.SplitMaximalTorus.HasRootDatum.baseChange`: stability under base change.
* `TauCeti.SplitMaximalTorus.HasRootDatum.reindex`: transport along an isomorphism of root data,
  which reparametrizes `T`.
* `TauCeti.SplitMaximalTorus.HasRootDatum.exists_equiv_weightEquiv_eq_refl`: over a nonzero ring
  the root datum is determined by `T`, up to relabelling the roots.
* `TauCeti.SplitMaximalTorus.HasRootDatum.iff_exists_equiv_weightEquiv_eq_refl`:
  over a nonzero ring,
  if `T` has the root datum `P`, then its root data are exactly those isomorphic to `P` by the
  identity on characters.
* `TauCeti.SplitMaximalTorus.HasRootDatum.coroot'_eq_of_mem_weylGroup`: over a ring with connected
  spectrum, a reflection in a root which lies in the Weyl group of `T` determines the coroot.
* `TauCeti.SplitMaximalTorus.HasRootDatum.weylGroup_le_map_weylGroup`: over a ring with connected
  spectrum, if some fiber of `G` is smooth and connected and `P` is reduced, then the Weyl group of
  `T` is contained in that of `P`.

## References

For the conditions on roots, coroots and root spaces of a split reductive group, see

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), LNM 153, Springer, 1970,
  Exposé XXII, Definition 1.13.
* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, Definition 5.1.1.
-/

public section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

universe u v w t

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]

/-- A split maximal torus `T` of `G` *has the root datum* `P` on its character lattice if the weight
space of weight `1` in `Lie G` is `Lie T`, the other weights are roots, the root spaces are free of
rank one, and for every ring map `R → K` to an algebraically closed field in the universe of `R`,
each reflection is induced by a point of the geometric fibre `G_K` normalizing `T_K`. -/
structure HasRootDatum (T : SplitMaximalTorus R H r)
    (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) : Prop where
  /-- The weight space of weight `1` is contained in `Lie T`. They are equal by
  `adjointWeightSpace_one`. -/
  adjointWeightSpace_one_le : Derivation.adjointWeightSpace T.coordinateMap.hom 1 ≤
    LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom)
  /-- The nontrivial weights of `T` on `Lie G` are roots. Over a nonzero ring they are exactly the
  roots, by `nontrivialAdjointWeights_eq_range_root`. -/
  nontrivialAdjointWeights_subset_range_root :
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i)
  /-- The root spaces are free of rank one. -/
  nonempty_linearEquiv_adjointWeightSpace_root (i : ι) :
    Nonempty (R ≃ₗ[R] Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)))
  /-- For every ring map `R → K` to an algebraically closed field in the universe of `R`, a point
  of the geometric fibre `G_K` normalizes `T_K` and induces the reflection in a given root.
  By `exists_conjugatesBy_reflection` this holds for algebraically closed fields in any
  universe. -/
  exists_conjugatesBy_reflection' (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] (i : ι) :
    ∃ n : WithConv (H →ₐ[R] K), T.coordinateMap.hom.ConjugatesBy n
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection P i)).toMonoidHom

namespace HasRootDatum

variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- **The weight space of weight `1` in `Lie G` is `Lie T`.** -/
theorem adjointWeightSpace_one (h : T.HasRootDatum P) :
    Derivation.adjointWeightSpace T.coordinateMap.hom 1 =
      LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) := by
  refine h.adjointWeightSpace_one_le.antisymm ?_
  simpa only [BialgHom.id_comp] using
    T.coordinateMap.hom.range_dualCotangentMap_le_adjointWeightSpace_one (.id R _)

/-- **The roots are exactly the nontrivial weights of `T` on `Lie G`**, over a nonzero ring. Over
the zero ring there are no nontrivial weights, but there can be roots. -/
theorem nontrivialAdjointWeights_eq_range_root [Nontrivial R] (h : T.HasRootDatum P) :
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i) := by
  refine h.nontrivialAdjointWeights_subset_range_root.antisymm
    (Derivation.range_subset_nontrivialAdjointWeights
      (fun i ↦ (ofAdd_eq_one (x := P.root i)).not.mpr (P.ne_zero i)) fun i ↦ ?_)
  obtain ⟨e⟩ := h.nonempty_linearEquiv_adjointWeightSpace_root i
  exact e.toEquiv.symm.nontrivial

/-- Over a nonzero ring there are finitely many roots. -/
theorem finite_index [Nontrivial R] (h : T.HasRootDatum P) : Finite ι :=
  BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    h.nontrivialAdjointWeights_eq_range_root.ge

/-- The root spaces are free. -/
theorem free_adjointWeightSpace_root (h : T.HasRootDatum P) (i : ι) :
    Module.Free R (Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) := by
  obtain ⟨e⟩ := h.nonempty_linearEquiv_adjointWeightSpace_root i
  exact .of_equiv e

/-- The root spaces have rank one. -/
theorem finrank_adjointWeightSpace_root (h : T.HasRootDatum P) (i : ι) :
    Module.finrank R (Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) =
      1 := by
  obtain ⟨e⟩ := h.nonempty_linearEquiv_adjointWeightSpace_root i
  exact e.finrank_eq.symm.trans (CommSemiring.finrank_self R)

/-- **Reflections come from geometric points.** For every ring map `R → K` to an algebraically
closed field in any universe, a point of the geometric fibre `G_K` normalizes `T_K` and induces the
reflection in a given root. -/
theorem exists_conjugatesBy_reflection (h : T.HasRootDatum P) (K : Type t) [Field K]
    [IsAlgClosed K] [Algebra R K] (i : ι) :
    ∃ n : WithConv (H →ₐ[R] K), T.coordinateMap.hom.ConjugatesBy n
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection P i)).toMonoidHom := by
  -- The point is defined over an algebraic closure of the residue field of the image of `Spec K`.
  let p := RingHom.ker (algebraMap R K)
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower (F := K) p rfl
  let φ : AlgebraicClosure p.ResidueField →ₐ[p.ResidueField] K := IsAlgClosed.lift
  obtain ⟨n, hn⟩ := h.exists_conjugatesBy_reflection' (AlgebraicClosure p.ResidueField) i
  exact ⟨_, hn.mapValue (φ.restrictScalars R)⟩

/-- Over an algebraically closed field the Weyl group of a torus with a root datum contains the
reflections. For another ground ring apply this to `HasRootDatum.baseChange`. -/
theorem reflection_mem_weylGroup {K : Type u} [Field K] [IsAlgClosed K] {H : CommHopfAlgCat.{u} K}
    [Algebra.FiniteType K H] {T : SplitMaximalTorus K H r} (h : T.HasRootDatum P) (i : ι) :
    MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection P i) ∈
      BialgHom.weylGroup T.coordinateMap.hom T.surjective :=
  (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ _).mpr (h.exists_conjugatesBy_reflection K i)

/-- **The Weyl group of `T` is the Weyl group of its root datum**, for a smooth connected group over
an algebraically closed field and a reduced root datum. -/
theorem weylGroup_eq_map_weylGroup {K : Type u} [Field K] [IsAlgClosed K] {H : CommHopfAlgCat.{u} K}
    [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)] {T : SplitMaximalTorus K H r}
    [P.IsReduced] (h : T.HasRootDatum P) :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective = P.weylGroup.map
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
  BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ)
    h.nontrivialAdjointWeights_eq_range_root h.reflection_mem_weylGroup

/-- **Transport along an isomorphism of groups.** If a torus of `G` has the root datum `P` and
`G' ≃ G`, then the corresponding torus of `G'` has the root datum `P`. -/
theorem comapOfIso {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    [Module.Projective R (Bialgebra.CotangentSpace R L)] (h : T.HasRootDatum P) (e : L ≅ H) :
    (T.comapOfIso e).HasRootDatum P := by
  refine ⟨?_, ?_, fun i ↦ ?_, fun K _ _ _ i ↦ ?_⟩ <;> rw [hom_comapOfIso_coordinateMap]
  · rw [← Derivation.map_dualCotangentMap_adjointWeightSpace, h.adjointWeightSpace_one,
      Derivation.dualCotangentMap_comp, LinearMap.range_comp]
  · rw [Derivation.nontrivialAdjointWeights_comp_bialgEquiv]
    exact h.nontrivialAdjointWeights_subset_range_root
  · obtain ⟨f⟩ := h.nonempty_linearEquiv_adjointWeightSpace_root i
    exact ⟨f ≪≫ₗ Derivation.adjointWeightSpaceEquiv _ _ _⟩
  · obtain ⟨n, hn⟩ := h.exists_conjugatesBy_reflection K i
    exact ⟨_, hn.comp _⟩

/-- **Transport along an isomorphism of root data.** If `T` has the root datum `P`, then an
isomorphism `e : P ≃ P'` gives the root datum `P'` for `T` reparametrized by the action of `e` on
the characters. -/
theorem reindex {ι' Y' : Type*} [AddCommGroup Y'] {P' : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'}
    (h : T.HasRootDatum P) (e : P.Equiv P') :
    (T.reindex e.weightEquiv.toAddEquiv).HasRootDatum P' := by
  have hroot (j : ι') : e.weightEquiv.toAddEquiv.symm (P'.root j) = P.root (e.indexEquiv.symm j) :=
    by
      rw [LinearEquiv.coe_toAddEquiv, ← LinearEquiv.coe_toAddEquiv_symm,
        LinearEquiv.coe_addEquiv_apply]
      simpa only [Equiv.apply_symm_apply] using e.weightEquiv_symm_root (e.indexEquiv.symm j)
  refine ⟨?_, fun α hα ↦ ?_, fun j ↦ ?_, fun K _ _ _ j ↦ ?_⟩
  · rw [adjointWeightSpace_one_reindex, range_dualCotangentMap_reindex, h.adjointWeightSpace_one]
  · obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective α
    obtain ⟨i, hi⟩ := h.nontrivialAdjointWeights_subset_range_root
      ((T.mem_nontrivialAdjointWeights_reindex_iff _ a).mp hα)
    refine ⟨e.indexEquiv i,
      congrArg Multiplicative.ofAdd (e.weightEquiv.toAddEquiv.symm.injective ?_)⟩
    rw [hroot, Equiv.symm_apply_apply]
    exact Multiplicative.ofAdd.injective hi
  · rw [adjointWeightSpace_reindex, hroot]
    exact h.nonempty_linearEquiv_adjointWeightSpace_root _
  · obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
    obtain ⟨n, hn⟩ := h.exists_conjugatesBy_reflection K i
    refine ⟨n, ?_⟩
    rw [reindex_coordinateMap, CommHopfAlgCat.hom_comp,
      SplitTorus.hom_characterCoordinateRingIso_hom, MonoidAlgebra.domCongrBialgEquiv_toBialgHom]
    refine hn.mapDomainBialgHom_comp _ (MonoidHom.ext fun χ ↦ ?_)
    apply (Multiplicative.toAdd (α := ULift.{u} (Fin r) →₀ ℤ)).injective
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply,
      AddEquiv.toMultiplicative_apply_apply e.weightEquiv.toAddEquiv]
    simp only [toAdd_ofAdd, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
      Multiplicative.toAdd_smul (A := ULift.{u} (Fin r) →₀ ℤ), RootPairing.Equiv.reflection_smul]
    exact e.weightEquiv_reflection i χ.toAdd

/-- An isomorphism of root data that is the identity on the characters transports the property of
having a root datum. Over a nonzero ring the converse is `exists_equiv_weightEquiv_eq_refl`. -/
theorem of_equiv_weightEquiv_eq_refl {ι' Y' : Type*} [AddCommGroup Y']
    {P' : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'}
    (h : T.HasRootDatum P) (e : P.Equiv P') (he : e.weightEquiv = .refl ℤ _) :
    T.HasRootDatum P' := by
  have h' := h.reindex e
  rw [he] at h'
  -- The additive equivalence of the identity linear map is definitionally AddEquiv.refl.
  exact T.reindex_refl ▸ h'

/-- **The property of having a root datum is stable under arbitrary base change.** -/
theorem baseChange (h : T.HasRootDatum P) (S : Type u) [CommRing S] [Algebra R S] :
    (T.baseChange S).HasRootDatum P := by
  have hπ := baseChange_coordinateMap_hom_one_tmul S T
  refine ⟨?_, ?_, fun i ↦ ?_, fun K _ _ _ i ↦ ?_⟩
  · rw [adjointWeightSpace_baseChange, h.adjointWeightSpace_one, baseChange_coordinateMap,
      CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_baseChangeMap]
    simpa only [← CommHopfAlgCat.coe_ofIso, BialgHom.range_dualCotangentMap_bialgEquiv_comp] using
      Derivation.map_baseChange_range_dualCotangentMap_le S T.coordinateMap.hom
  · intro α hmem
    obtain ⟨hα, hne⟩ := Derivation.mem_nontrivialAdjointWeights.mp hmem
    refine h.nontrivialAdjointWeights_subset_range_root
      (Derivation.mem_nontrivialAdjointWeights.mpr ⟨hα, fun hbot ↦ hne ?_⟩)
    rw [adjointWeightSpace_baseChange, hbot, Submodule.baseChange_bot, Submodule.map_bot]
  · obtain ⟨e⟩ := h.nonempty_linearEquiv_adjointWeightSpace_root i
    exact ⟨(TensorProduct.AlgebraTensorModule.rid R S S).symm ≪≫ₗ e.baseChange R S _ _ ≪≫ₗ
      Derivation.adjointWeightSpaceBaseChangeEquiv _ _ hπ _⟩
  · let : Algebra R K := Algebra.compHom K (algebraMap R S)
    have : IsScalarTower R S K := .of_algebraMap_eq (Algebra.compHom_algebraMap_apply _ _)
    obtain ⟨n, hn⟩ := h.exists_conjugatesBy_reflection K i
    exact ⟨_, (BialgHom.conjugatesBy_baseChangePointsMulEquiv_iff hπ).mpr hn⟩

/-- **A torus has at most one root datum, up to relabelling the roots.** If `T` has the root data
`P` and `P'` over a nonzero ring, then the identity of the character lattice is an isomorphism from
`P` to `P'`. -/
theorem exists_equiv_weightEquiv_eq_refl [Nontrivial R] {ι' Y' : Type*} [AddCommGroup Y']
    {P' : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'} (h : T.HasRootDatum P)
    (h' : T.HasRootDatum P') : ∃ e : P.Equiv P', e.weightEquiv = .refl ℤ _ := by
  have hrange : Set.range P.root = Set.range P'.root := by
    refine Multiplicative.ofAdd.injective.image_injective ?_
    rw [← Set.range_comp, ← Set.range_comp]
    exact h.nontrivialAdjointWeights_eq_range_root.symm.trans
      h'.nontrivialAdjointWeights_eq_range_root
  -- Adapt the common Weyl group argument of `TauCeti.AbsoluteRootData.exists_isConjugation`
  -- to the geometric fibre at a maximal ideal.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  let φ := (mulAutMultiplicativeEquivIntLinearEquiv (ULift.{u} (Fin r) →₀ ℤ)).symm
  let W := BialgHom.weylGroup (T.baseChange K).coordinateMap.hom (T.baseChange K).surjective
  refine RootPairing.exists_weightEquiv_eq_of_conj_mem P P' (g := .refl ℤ _)
    (φ := φ.toMonoidHom) φ.injective W ?_ ?_ ?_
  · intro i
    rw [LinearEquiv.refl_symm, LinearEquiv.refl_trans, LinearEquiv.trans_refl,
      MulEquiv.coe_toMonoidHom,
      RootPairing.Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection]
    exact (h.baseChange K).reflection_mem_weylGroup i
  · intro j
    rw [MulEquiv.coe_toMonoidHom,
      RootPairing.Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection]
    exact (h'.baseChange K).reflection_mem_weylGroup j
  · exact (Set.image_id' _).trans hrange

/-- **The coroots are determined by the torus and the roots.** If `T` has the root data `P` and `P'`
over a nonzero ring and a root of `P` is equal to a root of `P'`, then the two coroots define the
same functional on the characters. -/
theorem coroot'_eq_of_root_eq [Nontrivial R] {ι' Y' : Type*} [AddCommGroup Y']
    {P' : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'} (h : T.HasRootDatum P) (h' : T.HasRootDatum P')
    {i : ι} {j : ι'} (hij : P.root i = P'.root j) : P.coroot' i = P'.coroot' j := by
  obtain ⟨e, he⟩ := h.exists_equiv_weightEquiv_eq_refl h'
  have hi : e.indexEquiv i = j := by
    apply P'.root.injective
    have hi := e.toHom.root_weightMap_apply P P' i
    rw [← RootPairing.Equiv.weightEquiv_apply, he, LinearEquiv.refl_apply] at hi
    exact hi.symm.trans hij
  apply LinearMap.ext
  intro x
  simpa only [he, hi, LinearEquiv.refl_apply] using (e.coroot'_weightEquiv i x).symm

/-- **The root data of a torus.** If `T` has the root datum `P` over a nonzero ring, then its root
data are exactly the root data `P'` with an isomorphism from `P` to `P'` that is the identity on the
characters. -/
theorem iff_exists_equiv_weightEquiv_eq_refl [Nontrivial R] {ι' Y' : Type*} [AddCommGroup Y']
    {P' : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'} (h : T.HasRootDatum P) :
    T.HasRootDatum P' ↔ ∃ e : P.Equiv P', e.weightEquiv = .refl ℤ _ :=
  ⟨h.exists_equiv_weightEquiv_eq_refl, fun ⟨e, he⟩ ↦ h.of_equiv_weightEquiv_eq_refl e he⟩

/-- **The reflections in the Weyl group determine the coroots.** Let `T` have the root datum `P`
over a ring with connected spectrum, and let `f` be a linear form on the characters with
`f (P.root i) = 2`. If the reflection `χ ↦ χ - f χ • P.root i` lies in the Weyl group of `T`, then
`f` is the coroot of `P.root i`. For a reflection in the Weyl group of a base change of `T`, apply
this to `HasRootDatum.baseChange`. -/
theorem coroot'_eq_of_mem_weylGroup [ConnectedSpace (PrimeSpectrum R)] (h : T.HasRootDatum P)
    (i : ι) {f : Module.Dual ℤ (ULift.{u} (Fin r) →₀ ℤ)} (hf : f (P.root i) = 2)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective)
    (hwf : ∀ χ, (w (Multiplicative.ofAdd χ)).toAdd = χ - f χ • P.root i) : P.coroot' i = f := by
  have : Nontrivial R := nontrivial_of_connectedSpace_primeSpectrum
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  -- The finite geometric Weyl group at `m` contains both reflections.
  refine Module.Dual.eq_of_reflection_mem (T.baseChange (R ⧸ m)).geometricWeylGroup
    (P.coroot_root_two i) hf (mem_geometricWeylGroup.mpr ?_) (mem_geometricWeylGroup.mpr ?_)
  · rw [P.reflection_coroot_root_two,
      RootPairing.Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection]
    exact ((h.baseChange (R ⧸ m)).baseChange _).reflection_mem_weylGroup i
  · rw [(Module.mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection_eq_iff hf).mpr hwf]
    exact (T.baseChange (R ⧸ m)).weylGroup_le_weylGroup_baseChange _
      (T.weylGroup_le_weylGroup_baseChange (R ⧸ m) hw)

/-- **The Weyl group of `T` is contained in the Weyl group of its root datum**, if the root datum is
reduced. Here the base ring `R` has connected spectrum and the fiber of `G` over some field `K`
under `R` is smooth and connected. Over an algebraically closed field the two groups are equal, by
`weylGroup_eq_map_weylGroup`. -/
theorem weylGroup_le_map_weylGroup [ConnectedSpace (PrimeSpectrum R)] [P.IsReduced]
    (h : T.HasRootDatum P) (K : Type u) [Field K] [Algebra R K] [Algebra.Smooth K (K ⊗[R] H)]
    [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))] :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤ P.weylGroup.map
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  -- A connected group over `K` stays connected over the algebraic closure.
  have := (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace K
    (CommHopfAlgCat.baseChange (K := K) H)).connectedSpace_algebraicClosureBaseChange
  exact (T.weylGroup_le_weylGroup_baseChange K).trans <|
    ((T.baseChange K).weylGroup_le_weylGroup_baseChange (AlgebraicClosure K)).trans
      ((h.baseChange K).baseChange (AlgebraicClosure K)).weylGroup_eq_map_weylGroup.le

end HasRootDatum

end TauCeti.SplitMaximalTorus
