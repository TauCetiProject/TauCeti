/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.GraphAutomorphism
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Steinberg
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso

/-!
# Graph automorphisms of Chevalley group schemes are pinned

Let `𝒢` be the simply connected Chevalley group scheme over `ℤ` of type `t`, with its standard
pinning. A symmetry `σ` of the Dynkin diagram defines an automorphism of the based root datum, and
it also defines the graph automorphism `γ_σ` of the group of matrices `𝒢(A)`, for every commutative
ring `A`. This file proves that the graph automorphism is the automorphism of `𝒢` which the
isomorphism theorem attaches to the automorphism of the based root datum: an automorphism of the
coordinate Hopf algebra is pinned over the automorphism of the root datum if and only if its inverse
induces `γ_σ` on points. There is exactly one such automorphism over `ℤ`.

The same holds after base change. Over a ring `R` with connected spectrum, in every characteristic,
the automorphism of `𝒢_R` which induces `γ_σ` on points is pinned. Over a domain of characteristic
zero it is the only pinned automorphism over `σ`. So an action on `𝒢_R` by pinned automorphisms,
such as the Galois action in the construction of a quasi-split group, is on points an action by
graph automorphisms.

The direction of the maps is as follows. The automorphism `e` of the coordinate Hopf algebra which
is pinned over the automorphism of the root datum acts on the characters of the torus as that
automorphism. Its action on points by precomposition is contravariant, so `γ_σ` is precomposition
with `e⁻¹`.

## Main results

* `TauCeti.DynkinType.isPinnedIso_diagramAut_iff`: an automorphism over `ℤ` is pinned over the
  diagram symmetry `σ` if and only if its inverse induces `γ_σ` on points.
* `TauCeti.DynkinType.existsUnique_isPinnedIso_diagramAut`: there is exactly one such automorphism.
* `TauCeti.DynkinType.mulEquiv_mapDomain_inv_of_isPinnedIso`: its effect on points with values in
  rings of every universe.
* `TauCeti.DynkinType.isPinnedIso_baseChange_diagramAut_of_forall`: the graph automorphism over a
  ring with connected spectrum is pinned.
* `TauCeti.DynkinType.mapDomain_inv_of_isPinnedIso_baseChange`: over a domain of characteristic zero
  every pinned automorphism over `σ` induces `γ_σ` on points.
* `TauCeti.DynkinType.pointsAction_baseChangePointsMulEquiv`: the version for actions by pinned
  automorphisms.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016), Chapter 10.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Théorème 4.1.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
-/

public section

open CategoryTheory WithConv

universe v w

namespace TauCeti.DynkinType

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)

/-- A change of the value ring commutes with the graph automorphism, for the points of the
coordinate Hopf algebra. -/
private theorem mulEquiv_mapValue {A : CommAlgCat.{v} ℤ} {B : CommAlgCat.{w} ℤ} (φ : A →ₐ[ℤ] B)
    (x y : WithConv ((t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[ℤ] A))
    (h : ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x =
      t.chevalleyGraphAut ht hσ A (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv y)) :
    ((t.scChevalleyDatum ht).pointsPresentation B).mulEquiv (AlgHom.mapValue φ x) =
      t.chevalleyGraphAut ht hσ B
        (((t.scChevalleyDatum ht).pointsPresentation B).mulEquiv (AlgHom.mapValue φ y)) := by
  rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply,
    GeneralLinear.IntegralPointsPresentation.mulEquiv_toConv_comp
      (ChevalleyDatum.pointsPresentation _ A),
    GeneralLinear.IntegralPointsPresentation.mulEquiv_toConv_comp
      (ChevalleyDatum.pointsPresentation _ A),
    toConv_ofConv, toConv_ofConv, h, map_chevalleyGraphAut]

/-- By the Yoneda lemma some automorphism of the coordinate Hopf algebra induces the graph
automorphism on points. -/
private theorem exists_iso : ∃ e : (t.scChevalleyDatum ht).coordinateHopfAlgebra ≅
      (t.scChevalleyDatum ht).coordinateHopfAlgebra,
    ∀ (A : CommAlgCat.{0} ℤ)
      (x : WithConv ((t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[ℤ] A)),
      ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv (BialgHom.mapDomain e.inv.hom x) =
        t.chevalleyGraphAut ht hσ A (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x) :=
  ⟨CommHopfAlgCat.isoOfPoints (fun A ↦ (t.scChevalleyDatum ht).points A)
      (fun A ↦ ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv)
      (fun A ↦ ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv.trans
        (t.chevalleyGraphAut ht hσ A))
      (fun φ x y h ↦ mulEquiv_mapValue ht hσ φ.hom x y h),
    fun A x ↦ by
      rw [BialgHom.mapDomain_apply]
      exact CommHopfAlgCat.apply_comp_isoOfPoints_inv_self
        (fun A ↦ (t.scChevalleyDatum ht).points A)
        (fun A ↦ ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv)
        (fun A ↦ ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv.trans
          (t.chevalleyGraphAut ht hσ A)) _ A x⟩

variable {e : (t.scChevalleyDatum ht).coordinateHopfAlgebra ≅
  (t.scChevalleyDatum ht).coordinateHopfAlgebra}

/-- If the inverse of `e` induces the graph automorphism, then `e` induces the inverse of the graph
automorphism. -/
private theorem mulEquiv_mapDomain_hom {A : CommAlgCat.{v} ℤ}
    (he : ∀ x : WithConv ((t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[ℤ] A),
      ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv (BialgHom.mapDomain e.inv.hom x) =
        t.chevalleyGraphAut ht hσ A (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x))
    (x : WithConv ((t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[ℤ] A)) :
    ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv (BialgHom.mapDomain e.hom.hom x) =
      (t.chevalleyGraphAut ht hσ A).symm
        (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x) := by
  rw [MulEquiv.eq_symm_apply, ← he]
  congr 1
  rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, ofConv_toConv]
  exact CommHopfAlgCat.toConv_comp_inv_comp_hom e.symm x

/-- A homomorphism which preserves the points of the Borel subgroup preserves its ideal. -/
private theorem hom_mem_borel {φ : (t.scChevalleyDatum ht).coordinateHopfAlgebra ⟶
      (t.scChevalleyDatum ht).coordinateHopfAlgebra}
    (hφ : ∀ (A : CommAlgCat.{0} ℤ)
      (x : WithConv ((t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[ℤ] A)),
      ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x ∈
          (t.scChevalleyDatum ht).borelSubgroup A →
        ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv (BialgHom.mapDomain φ.hom x) ∈
          (t.scChevalleyDatum ht).borelSubgroup A)
    {f : (t.scChevalleyDatum ht).coordinateHopfAlgebra}
    (hf : f ∈ (t.scChevalleyDatum ht).pinning.borel) :
    φ.hom f ∈ (t.scChevalleyDatum ht).pinning.borel := by
  rw [ChevalleyDatum.pinning_borel] at hf ⊢
  -- Test on the universal point of the Borel subgroup.
  rw [← CommHopfAlgCat.universalPoint_apply_eq_zero_iff, ← BialgHom.mapDomain_apply_apply]
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ (.of ℤ _) _).mp ?_ f hf
  exact ((t.scChevalleyDatum ht).mem_quotientPointsSubgroup_unipotentTorusIdeal_weightDegree_iff
    _).mpr (hφ (.of ℤ _) _ (((t.scChevalleyDatum ht)
      |>.mem_quotientPointsSubgroup_unipotentTorusIdeal_weightDegree_iff _).mp
        (CommHopfAlgCat.universalPoint_mem_quotientPointsSubgroup _ _)))

/-- An automorphism whose inverse induces the graph automorphism on points is pinned. -/
private theorem isPinnedIso_of_forall (he : ∀ (A : CommAlgCat.{0} ℤ)
      (x : WithConv ((t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[ℤ] A)),
      ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv (BialgHom.mapDomain e.inv.hom x) =
        t.chevalleyGraphAut ht hσ A (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x)) :
    (t.scRootModel ht).IsPinnedIso (t.scRootModel ht) (t.diagramAut ht hσ) e := by
  have he' (A : CommAlgCat.{0} ℤ) := t.mulEquiv_mapDomain_hom ht hσ (he A)
  refine SplitMaximalTorus.RootModel.isPinnedIso_iff_forall.mpr ⟨?_, fun f ↦ ⟨fun hf ↦ ?_, ?_⟩,
    fun i j hij ↦ ?_⟩
  · apply ((t.scChevalleyDatum ht).pointsPresentation _).mulEquiv
      (A := CommAlgCat.of ℤ (MonoidAlgebra ℤ (Multiplicative (Fin t.rank → ℤ)))) |>.injective
    rw [he', mulEquiv_scRootModel_torusPoints, mulEquiv_scRootModel_torusPoints,
      chevalleyGraphAut_symm_torusPoints]
    congr 1
    ext i : 1
    refine congrArg (fun x ↦ (MonoidAlgebra.of ℤ (Multiplicative (Fin t.rank → ℤ))).toHomUnits
      (Multiplicative.ofAdd x)) ?_
    ext j
    simp [RootPairing.Equiv.weightEquiv_apply, Pi.single_apply, Equiv.symm_apply_eq]
  · have h := t.hom_mem_borel ht (φ := e.inv) (fun A x hx ↦ by
      rw [he]
      exact (t.isBased_chevalleyGraphAut ht hσ A).map_borelSubgroup_le ⟨_, hx, rfl⟩) hf
    rwa [← _root_.CommHopfAlgCat.comp_apply, e.hom_inv_id] at h
  · exact t.hom_mem_borel ht (φ := e.hom) fun A x hx ↦ by
      rw [he', chevalleyGraphAut_symm]
      exact (t.isBased_chevalleyGraphAut ht _ A).map_borelSubgroup_le ⟨_, hx, rfl⟩
  · obtain ⟨n, rfl⟩ := (t.simpleSupportEquivSimplyConnectedBase ht).surjective i
    rw [scRootModel_simpleRootVector, scRootModel_simpleRootVector, ← hij]
    refine (t.scChevalleyDatum ht).rootGroups.dualCotangentMap_rootVector_of_mapDomain_rootPoints
      (t.scChevalleyDatum ht).rootGroups fun A _ _ a ↦ ?_
    obtain rfl : Ring.toIntAlgebra A = ‹Algebra ℤ A› := Subsingleton.elim _ _
    apply ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv
      (A := CommAlgCat.of ℤ A) |>.injective
    rw [he' (.of ℤ A), ChevalleyDatum.mulEquiv_rootGroups_rootPoints,
      ChevalleyDatum.mulEquiv_rootGroups_rootPoints, MulEquiv.symm_apply_eq,
      coe_simpleSupportEquivSimplyConnectedBase_apply, diagramAut_indexEquiv,
      diagramRootPerm_simpleIndex, chevalleyGraphAut_rootSubgroupPoints_simpleIndex]

/-- **The pinned automorphism of a diagram symmetry is the graph automorphism.** An automorphism `e`
of the coordinate Hopf algebra of the simply connected Chevalley group scheme over `ℤ` is pinned
over the automorphism of the based root datum given by `σ` if and only if precomposition with `e⁻¹`
is the graph automorphism of `σ` on the points with values in every commutative ring. It suffices to
consider rings of the lowest universe. -/
theorem isPinnedIso_diagramAut_iff :
    (t.scRootModel ht).IsPinnedIso (t.scRootModel ht) (t.diagramAut ht hσ) e ↔
      ∀ (A : CommAlgCat.{0} ℤ)
        (x : WithConv ((t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[ℤ] A)),
        ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv
            (BialgHom.mapDomain e.inv.hom x) =
          t.chevalleyGraphAut ht hσ A
            (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x) := by
  refine ⟨fun he ↦ ?_, t.isPinnedIso_of_forall ht hσ⟩
  obtain ⟨e', he'⟩ := t.exists_iso ht hσ
  rwa [he.eq (t.isPinnedIso_of_forall ht hσ he')]

/-- **There is exactly one automorphism of the simply connected Chevalley group scheme over `ℤ`
which is pinned over a given symmetry of the Dynkin diagram.** -/
theorem existsUnique_isPinnedIso_diagramAut :
    ∃! e : (t.scChevalleyDatum ht).coordinateHopfAlgebra ≅
      (t.scChevalleyDatum ht).coordinateHopfAlgebra,
      (t.scRootModel ht).IsPinnedIso (t.scRootModel ht) (t.diagramAut ht hσ) e :=
  have ⟨e, he⟩ := t.exists_iso ht hσ
  ⟨e, t.isPinnedIso_of_forall ht hσ he, fun _ h ↦ h.eq (t.isPinnedIso_of_forall ht hσ he)⟩

variable {ht hσ}

/-- **A pinned automorphism over a diagram symmetry is the graph automorphism on points**, for every
commutative ring `A`. -/
theorem mulEquiv_mapDomain_inv_of_isPinnedIso
    (he : (t.scRootModel ht).IsPinnedIso (t.scRootModel ht) (t.diagramAut ht hσ) e)
    {A : CommAlgCat.{v} ℤ}
    (x : WithConv ((t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[ℤ] A)) :
    ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv (BialgHom.mapDomain e.inv.hom x) =
      t.chevalleyGraphAut ht hσ A (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x) := by
  -- Specialize the universal point of the group.
  have h := mulEquiv_mapValue ht hσ (A := .of ℤ (t.scChevalleyDatum ht).coordinateHopfAlgebra)
    x.ofConv (BialgHom.mapDomain e.inv.hom (toConv (AlgHom.id ℤ _))) (toConv (AlgHom.id ℤ _))
    ((t.isPinnedIso_diagramAut_iff ht hσ).mp he _ _)
  rwa [BialgHom.mapDomain_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv,
    ofConv_toConv, AlgHom.id_comp, AlgHom.comp_id, toConv_ofConv, ← BialgHom.mapDomain_apply] at h

/-- The pullback along a pinned automorphism over a diagram symmetry is the inverse of the graph
automorphism on points. -/
theorem mulEquiv_mapDomain_hom_of_isPinnedIso
    (he : (t.scRootModel ht).IsPinnedIso (t.scRootModel ht) (t.diagramAut ht hσ) e)
    {A : CommAlgCat.{v} ℤ}
    (x : WithConv ((t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[ℤ] A)) :
    ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv (BialgHom.mapDomain e.hom.hom x) =
      (t.chevalleyGraphAut ht hσ A).symm
        (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x) :=
  t.mulEquiv_mapDomain_hom ht hσ (mulEquiv_mapDomain_inv_of_isPinnedIso he) x

/-! ### Change of the base ring -/

section BaseChange

variable {R : Type} [CommRing R]

/-- The scalar extension to `R` of a pinned automorphism over a diagram symmetry is the graph
automorphism on points, for every `R`-algebra `B`. Nothing is assumed about `R`. -/
theorem mapDomain_mapIso_inv_of_isPinnedIso
    (he : (t.scRootModel ht).IsPinnedIso (t.scRootModel ht) (t.diagramAut ht hσ) e)
    {B : Type v} [CommRing B] [Algebra R B] (g : (t.scChevalleyDatum ht).points B) :
    BialgHom.mapDomain ((CommHopfAlgCat.baseChangeFunctor (K := R)).mapIso e).inv.hom
        ((t.scChevalleyDatum ht).baseChangePointsMulEquiv R B g) =
      (t.scChevalleyDatum ht).baseChangePointsMulEquiv R B (t.chevalleyGraphAut ht hσ B g) := by
  obtain ⟨x, rfl⟩ := ((t.scChevalleyDatum ht).pointsPresentation B).mulEquiv
    (A := CommAlgCat.of ℤ B) |>.surjective g
  have h := mulEquiv_mapDomain_inv_of_isPinnedIso he (A := .of ℤ B) x
  rw [← h, ChevalleyDatum.baseChangePointsMulEquiv_mulEquiv,
    ChevalleyDatum.baseChangePointsMulEquiv_mulEquiv, BialgHom.baseChangePointsMulEquiv_mapDomain]
  -- The scalar extension of a morphism is by definition the tensor product with the identity.
  rfl

variable [ConnectedSpace (PrimeSpectrum R)]
  {e' : CommHopfAlgCat.baseChange (K := R) (t.scChevalleyDatum ht).coordinateHopfAlgebra ≅
    CommHopfAlgCat.baseChange (K := R) (t.scChevalleyDatum ht).coordinateHopfAlgebra}

/-- **The graph automorphism over `R` is pinned**: an automorphism of the coordinate Hopf algebra
over a ring `R` with connected spectrum, for instance over any field, is pinned over the diagram
automorphism of `σ` if its inverse induces the graph automorphism of `σ` on points. -/
theorem isPinnedIso_baseChange_diagramAut_of_forall
    (he' : ∀ (B : Type) [CommRing B] [Algebra R B] (g : (t.scChevalleyDatum ht).points B),
      BialgHom.mapDomain e'.inv.hom ((t.scChevalleyDatum ht).baseChangePointsMulEquiv R B g) =
        (t.scChevalleyDatum ht).baseChangePointsMulEquiv R B (t.chevalleyGraphAut ht hσ B g)) :
    ((t.scRootModel ht).baseChange R).IsPinnedIso ((t.scRootModel ht).baseChange R)
      (t.diagramAut ht hσ) e' := by
  obtain ⟨e, he, -⟩ := t.existsUnique_isPinnedIso_diagramAut ht hσ
  have h : (CommHopfAlgCat.baseChangeFunctor (K := R)).mapIso e = e' :=
    Iso.ext_inv <| CommHopfAlgCat.hom_ext_of_apply_points (fun _ x ↦ x)
      (fun _ ↦ Function.injective_id) fun B x ↦ by
        obtain ⟨g, rfl⟩ := ((t.scChevalleyDatum ht).baseChangePointsMulEquiv R B).surjective x
        rw [← BialgHom.mapDomain_apply, ← BialgHom.mapDomain_apply, he',
          mapDomain_mapIso_inv_of_isPinnedIso he]
  exact h ▸ he.baseChange R

variable [IsDomain R] [CharZero R]

/-- **Pinned automorphisms over a diagram symmetry are graph automorphisms on points**, over a
domain `R` of characteristic zero and for every `R`-algebra `B`. -/
theorem mapDomain_inv_of_isPinnedIso_baseChange
    (he' : ((t.scRootModel ht).baseChange R).IsPinnedIso ((t.scRootModel ht).baseChange R)
      (t.diagramAut ht hσ) e')
    {B : Type v} [CommRing B] [Algebra R B] (g : (t.scChevalleyDatum ht).points B) :
    BialgHom.mapDomain e'.inv.hom ((t.scChevalleyDatum ht).baseChangePointsMulEquiv R B g) =
      (t.scChevalleyDatum ht).baseChangePointsMulEquiv R B (t.chevalleyGraphAut ht hσ B g) := by
  obtain ⟨e, he, -⟩ := t.existsUnique_isPinnedIso_diagramAut ht hσ
  rw [he'.eq (he.baseChange R), mapDomain_mapIso_inv_of_isPinnedIso he]

/-- **An action by pinned automorphisms is an action by graph automorphisms.** If a lift `L` of an
action on the based root datum acts at `q` through the diagram automorphism of `σ`, then `q` acts on
the points with values in every `R`-algebra `B` by the graph automorphism of `σ`. -/
theorem pointsAction_baseChangePointsMulEquiv {Q : Type*} [Monoid Q]
    {a : Q →* (t.simplyConnectedBase ht).basedAut}
    (L : ((t.scRootModel ht).baseChange R).PinnedAction a) {q : Q}
    (hq : (a q : (t.simplyConnectedRootDatum ht).Aut) = t.diagramAut ht hσ)
    {B : Type v} [CommRing B] [Algebra R B] (g : (t.scChevalleyDatum ht).points B) :
    CommHopfAlgCat.pointsAction L.coordinate B q
        ((t.scChevalleyDatum ht).baseChangePointsMulEquiv R B g) =
      (t.scChevalleyDatum ht).baseChangePointsMulEquiv R B (t.chevalleyGraphAut ht hσ B g) := by
  rw [CommHopfAlgCat.pointsAction_apply, Aut.inv_asIso, Iso.symm_hom,
    mapDomain_inv_of_isPinnedIso_baseChange (hq ▸ L.isPinnedIso_coordinate q)]

end BaseChange

end TauCeti.DynkinType
