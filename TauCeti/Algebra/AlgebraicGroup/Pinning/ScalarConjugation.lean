/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.Algebra.Hom

/-!
# Conjugates of pinnings by automorphisms of the base

Let `L` be an algebra over a commutative ring `k` and let `G` be a smooth affine group over `k`. An
automorphism `σ` of `L` over `k` carries a pinning `P` of `G_L`, which need not be defined over `k`,
to another one, the conjugate `P.scalarConj σ`. Its torus, its Borel subgroup and its simple root
vectors are the conjugates of those of `P`.

The pinning is stable under `σ` if the conjugate is a reindexing of `P`, that is if `σ` preserves
the torus, the Borel subgroup and the set of simple root vectors. If `G` is a split group over `k`
and `P` comes from a pinning over `k`, then the conjugate is `P` itself. If a reductive group over a
field of characteristic zero has a Borel subgroup over that field which contains a closed subgroup
over it that is a maximal torus over an algebraic closure, then over a finite Galois extension there
is a pinning whose simple root vectors are permuted by every `σ`; see
`TauCeti.HopfIdeal.IsBorel.exists_finiteGalois_pinning_scalarConj_eq_reindex` in the file
`TauCeti/Algebra/AlgebraicGroup/Pinning/QuasiSplit.lean`.

## Main declarations

* `TauCeti.SplitMaximalTorus.isPositiveRoot_scalarConj_iff`,
  `TauCeti.SplitMaximalTorus.isSimpleRoot_scalarConj_iff`: the positive and the simple roots of a
  conjugate torus.
* `TauCeti.SplitMaximalTorus.isPositiveRoot_symm_iff_of_scalarConj_eq_reindex`,
  `TauCeti.SplitMaximalTorus.isSimpleRoot_symm_iff_of_scalarConj_eq_reindex`: an automorphism of the
  base which preserves a torus and a subgroup permutes the positive and the simple roots.
* `TauCeti.SplitMaximalTorus.isPositiveRoot_scalarAction_iff`,
  `TauCeti.SplitMaximalTorus.isSimpleRoot_scalarAction_iff`: the automorphisms of the base permute
  the positive and the simple roots of a stable torus and a stable subgroup.
* `TauCeti.Pinning.scalarConj`: the conjugate of a pinning, with root vectors
  `TauCeti.Pinning.scalarConj_rootVector`.
* `TauCeti.Pinning.scalarConj_one`, `TauCeti.Pinning.scalarConj_mul`: the action laws.
* `TauCeti.Pinning.scalarConj_baseChange`: a pinning defined over `k` is fixed.
* `TauCeti.Pinning.scalarConj_reindex`, `TauCeti.Pinning.scalarConj_comapOfIso`: compatibility with
  reindexing and with transport along isomorphisms.
* `TauCeti.Pinning.smul_rootVector_of_scalarConj_eq_reindex`: if a pinning is stable under `σ`, then
  `σ` permutes its simple root vectors.
* `TauCeti.Pinning.comapOfIso_scalarConjIso_eq_reindex`: the conjugate of an isomorphism which
  matches two stable pinnings matches them too, and `TauCeti.Pinning.scalarConjIso_eq_self_iff` says
  when it is the same isomorphism.
* `TauCeti.Pinning.scalarConjIso_asIso_eq_self_of_mem_pinnedAut`: the automorphisms which preserve a
  fixed pinning are fixed by conjugation.
* `TauCeti.Pinning.comapOfIso_symm_trans_scalarConjIso_eq_reindex`: if a pinning is stable under
  `σ`, then the automorphism of the split group which describes the action of `σ` is pinned.
* `TauCeti.Pinning.existsUnique_comapOfIso_mapIso_eq_reindex_iff`: over a field of characteristic
  zero, an isomorphism which matches two pinnings descends to the ground field, by a unique
  isomorphism, exactly when conjugation fixes it.
* `TauCeti.Pinning.pinnedAut_le_range_mapAut`: over a field of characteristic zero, the pinned
  automorphisms of a pinning which is fixed by the Galois group are defined over the ground field.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Chapter 7.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

namespace SplitMaximalTorus

variable [Module.Projective k (Bialgebra.CotangentSpace k H)]
variable (σ : L ≃ₐ[k] L) (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)

/-- The positive roots for the base change of a torus along an isomorphism `e : L → M`, read in
`M ⊗[k] H`. -/
private theorem isPositiveRoot_comapOfIso_baseChange_iff {M : Type u} [CommRing M] [Algebra k M]
    [Algebra L M] [IsScalarTower k L M]
    (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)
    (B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)) (e : L ≃ₐ[k] M)
    (he : ∀ x, algebraMap L M x = e x) (α : ULift.{u} (Fin r) →₀ ℤ) :
    ((T.baseChange M).comapOfIso (CommHopfAlgCat.baseChangeTowerIso k M H).symm).IsPositiveRoot
        (CommHopfAlgCat.mapBaseChangeHopfIdeal e B) α ↔ T.IsPositiveRoot B α := by
  have : FaithfulSMul L M := (faithfulSMul_iff_algebraMap_injective L M).mpr fun x y h ↦
    e.injective (by rwa [he, he] at h)
  rw [CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e he]
  exact (isPositiveRoot_comapOfIso_iff _ _ (CommHopfAlgCat.baseChangeTowerIso k M H).symm α).trans
    (T.isPositiveRoot_baseChange_iff M B α)

/-- **The positive roots of a conjugate torus**, for the conjugate subgroup, have the same
coordinates as those of the original torus. -/
@[simp]
theorem isPositiveRoot_scalarConj_iff (B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H))
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    (T.scalarConj σ).IsPositiveRoot (CommHopfAlgCat.mapBaseChangeHopfIdeal σ B) α ↔
      T.IsPositiveRoot B α := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_comapOfIso_baseChange]
  exact isPositiveRoot_comapOfIso_baseChange_iff (M := L) T B σ
    (σ : L →ₐ[k] L).algebraMap_toAlgebra_apply α

/-- **The simple roots of a conjugate torus**, for the conjugate subgroup, have the same coordinates
as those of the original torus. -/
@[simp]
theorem isSimpleRoot_scalarConj_iff (B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H))
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    (T.scalarConj σ).IsSimpleRoot (CommHopfAlgCat.mapBaseChangeHopfIdeal σ B) α ↔
      T.IsSimpleRoot B α := by
  simp only [isSimpleRoot_iff, isPositiveRoot_scalarConj_iff]

section ScalarConjEqReindex

variable {σ T} {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
  {B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)}

/-- If the conjugate of a torus by `σ` is its reparametrization by `φ`, and `σ` preserves a
subgroup, then `φ` permutes the positive roots. -/
theorem isPositiveRoot_symm_iff_of_scalarConj_eq_reindex (hT : T.scalarConj σ = T.reindex φ)
    (hB : CommHopfAlgCat.mapBaseChangeHopfIdeal σ B = B) (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.IsPositiveRoot B (φ.symm α) ↔ T.IsPositiveRoot B α := by
  rw [← T.isPositiveRoot_scalarConj_iff σ B α, hB, hT, isPositiveRoot_reindex_iff]

/-- If the conjugate of a torus by `σ` is its reparametrization by `φ`, and `σ` preserves a
subgroup, then `φ` permutes the simple roots. -/
theorem isSimpleRoot_symm_iff_of_scalarConj_eq_reindex (hT : T.scalarConj σ = T.reindex φ)
    (hB : CommHopfAlgCat.mapBaseChangeHopfIdeal σ B = B) (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.IsSimpleRoot B (φ.symm α) ↔ T.IsSimpleRoot B α := by
  rw [← T.isSimpleRoot_scalarConj_iff σ B α, hB, hT, isSimpleRoot_reindex_iff]

/-- If the conjugate of a torus by `σ` is its reparametrization by `φ`, then the action of `σ` on
the first factor of `L ⊗[k] Lie G` carries the vectors of weight `α` to those of weight
`φ.symm α`. -/
theorem cotangentDualBaseChangeEquiv_smul_mem_adjointWeightSpace_iff_of_scalarConj_eq_reindex
    (hT : T.scalarConj σ = T.reindex φ) (α : ULift.{u} (Fin r) →₀ ℤ)
    {z : L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)} :
    Derivation.cotangentDualBaseChangeEquiv k L H (σ • z) ∈
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α)) ↔
      Derivation.cotangentDualBaseChangeEquiv k L H z ∈
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) := by
  rw [← T.adjointWeightSpace_reindex, ← hT]
  exact T.cotangentDualBaseChangeEquiv_smul_mem_adjointWeightSpace_scalarConj_iff σ

end ScalarConjEqReindex

section ScalarAction

variable [Nontrivial L] {hT : ∀ σ : L ≃ₐ[k] L, ∃ φ, T.scalarConj σ = T.reindex φ}
  {B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)}

/-- **The automorphisms of the base permute the positive roots** of a stable torus and a stable
subgroup, through their action on the characters. -/
@[simp]
theorem isPositiveRoot_scalarAction_iff
    (hB : CommHopfAlgCat.mapBaseChangeHopfIdeal σ B = B) (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.IsPositiveRoot B ((T.scalarAction hT σ).toAdd α) ↔ T.IsPositiveRoot B α := by
  have h := isPositiveRoot_symm_iff_of_scalarConj_eq_reindex
    (T.scalarConj_eq_reindex_scalarAction hT σ) hB α
  rwa [AddEquiv.symm_symm] at h

/-- **The automorphisms of the base permute the simple roots** of a stable torus and a stable
subgroup, through their action on the characters. -/
@[simp]
theorem isSimpleRoot_scalarAction_iff
    (hB : CommHopfAlgCat.mapBaseChangeHopfIdeal σ B = B) (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.IsSimpleRoot B ((T.scalarAction hT σ).toAdd α) ↔ T.IsSimpleRoot B α := by
  have h := isSimpleRoot_symm_iff_of_scalarConj_eq_reindex
    (T.scalarConj_eq_reindex_scalarAction hT σ) hB α
  rwa [AddEquiv.symm_symm] at h

/-- **The automorphisms of the base permute the root spaces** of a stable torus: the action of `σ`
on the first factor of `L ⊗[k] Lie G` carries the vectors of weight `α` to those of weight
`σ α`. -/
theorem cotangentDualBaseChangeEquiv_smul_mem_adjointWeightSpace_scalarAction_iff
    (α : ULift.{u} (Fin r) →₀ ℤ) {z : L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)} :
    Derivation.cotangentDualBaseChangeEquiv k L H (σ • z) ∈
        Derivation.adjointWeightSpace T.coordinateMap.hom
          (Multiplicative.ofAdd ((T.scalarAction hT σ).toAdd α)) ↔
      Derivation.cotangentDualBaseChangeEquiv k L H z ∈
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) := by
  have h := cotangentDualBaseChangeEquiv_smul_mem_adjointWeightSpace_iff_of_scalarConj_eq_reindex
    (T.scalarConj_eq_reindex_scalarAction hT σ) α (z := z)
  rwa [AddEquiv.symm_symm] at h

end ScalarAction

end SplitMaximalTorus

namespace Pinning

variable [Algebra.Smooth k H]

section Along

variable [ConnectedSpace (PrimeSpectrum L)]
variable {M : Type u} [CommRing M] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
  [ConnectedSpace (PrimeSpectrum M)]

variable (k M) in
/-- The base change along `L → M` of a pinning of `L ⊗[k] H`, read in `M ⊗[k] H`. -/
private noncomputable def baseChangeAlong
    (P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r) :
    Pinning M (CommHopfAlgCat.baseChange (K := M) H) r :=
  (P.baseChange M).comapOfIso (CommHopfAlgCat.baseChangeTowerIso k M H).symm

private theorem baseChangeAlong_torus (P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r) :
    (P.baseChangeAlong k M).torus =
      (P.torus.baseChange M).comapOfIso (CommHopfAlgCat.baseChangeTowerIso k M H).symm := by
  rw [baseChangeAlong, comapOfIso_torus, baseChange_torus]

private theorem baseChangeAlong_borel
    (P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r) (e : L ≃ₐ[k] M)
    (he : ∀ x, algebraMap L M x = e x) :
    (P.baseChangeAlong k M).borel = CommHopfAlgCat.mapBaseChangeHopfIdeal e P.borel := by
  rw [CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e he,
    baseChangeAlong, comapOfIso_borel, baseChange_borel]
  simp only [Iso.symm_hom]

private theorem baseChangeAlong_rootVector
    (P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r) (f : L →ₐ[k] M)
    (hf : ∀ x, algebraMap L M x = f x) (α)
    (hP : P.torus.IsSimpleRoot P.borel α)
    (hα : (P.baseChangeAlong k M).torus.IsSimpleRoot (P.baseChangeAlong k M).borel α)
    (z : L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H))
    (hz : Derivation.cotangentDualBaseChangeEquiv k L H z = P.rootVector ⟨α, hP⟩) :
    (P.baseChangeAlong k M).rootVector ⟨α, hα⟩ = Derivation.cotangentDualBaseChangeEquiv k M H
      (TensorProduct.map f.toLinearMap .id z) := by
  obtain rfl : IsScalarTower.toAlgHom k L M = f := AlgHom.ext hf
  refine (comapOfIso_rootVector (P.baseChange M) (CommHopfAlgCat.baseChangeTowerIso k M H).symm
    ⟨α, hα⟩).trans ?_
  rw [baseChange_rootVector, ← hz, Iso.symm_hom, CommHopfAlgCat.hom_baseChangeTowerIso_inv]
  exact Derivation.dualCotangentMap_baseChangeTowerBialgEquiv_symm_cotangentDualBaseChangeEquiv z

end Along

variable [ConnectedSpace (PrimeSpectrum L)] (σ τ : L ≃ₐ[k] L)
  (P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r)

/-- **The conjugate of a pinning by an automorphism `σ` of the base.** It is the base change of the
pinning along `σ : L → L`, read in the same group, which is defined over `k`. Its torus, its Borel
subgroup and its root vectors are the conjugates of those of the pinning. -/
noncomputable def scalarConj : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r :=
  letI : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  P.baseChangeAlong k L

/-- The conjugate pinning is the base change of `P` along the algebra structure `σ : L → L`. -/
private theorem scalarConj_eq_baseChangeAlong :
    letI : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
    haveI := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
    P.scalarConj σ = P.baseChangeAlong k L :=
  (rfl)

/-- The torus of the conjugate pinning is the conjugate torus. -/
@[simp]
theorem scalarConj_torus : (P.scalarConj σ).torus = P.torus.scalarConj σ := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_baseChangeAlong, baseChangeAlong_torus,
    SplitMaximalTorus.scalarConj_eq_comapOfIso_baseChange]

/-- The Borel subgroup of the conjugate pinning is the conjugate Borel subgroup. -/
@[simp]
theorem scalarConj_borel :
    (P.scalarConj σ).borel = CommHopfAlgCat.mapBaseChangeHopfIdeal σ P.borel := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_baseChangeAlong]
  exact P.baseChangeAlong_borel (M := L) σ (σ : L →ₐ[k] L).algebraMap_toAlgebra_apply

/-- The simple roots of the conjugate pinning have the same coordinates as those of the pinning.
The attribute is `simp↓` so that `simp` applies it before it rewrites the torus and the Borel
subgroup. -/
@[simp↓]
theorem isSimpleRoot_scalarConj_iff (α : ULift.{u} (Fin r) →₀ ℤ) :
    (P.scalarConj σ).torus.IsSimpleRoot (P.scalarConj σ).borel α ↔
      P.torus.IsSimpleRoot P.borel α := by
  rw [scalarConj_torus, scalarConj_borel, SplitMaximalTorus.isSimpleRoot_scalarConj_iff]

/-- **The root vectors of the conjugate pinning** are the conjugates of the root vectors of the
pinning, for the action of `σ` on the first factor of `L ⊗[k] Lie G`. -/
theorem scalarConj_rootVector (α : {α // (P.scalarConj σ).torus.IsSimpleRoot
      (P.scalarConj σ).borel α}) :
    (P.scalarConj σ).rootVector α = Derivation.cotangentDualBaseChangeEquiv k L H
      (σ • (Derivation.cotangentDualBaseChangeEquiv k L H).symm
        (P.rootVector ⟨α.val, (P.isSimpleRoot_scalarConj_iff σ _).mp α.property⟩)) := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [← ScalarAut.tensorProductMap_eq_smul]
  -- The type of `α` mentions `P.scalarConj σ`, so `scalarConj_eq_baseChangeAlong` cannot be used to
  -- rewrite the goal: `exact` unfolds `scalarConj` to `baseChangeAlong`.
  exact P.baseChangeAlong_rootVector (M := L) (σ : L →ₐ[k] L)
    (σ : L →ₐ[k] L).algebraMap_toAlgebra_apply _ _ _ _ (LinearEquiv.apply_symm_apply _ _)

/-- The trivializations of the conjugate pinning are the conjugates of those of the pinning, at the
same simple roots. -/
@[simp]
theorem coe_scalarConj_rootSpaceEquiv_apply (α : {α // (P.scalarConj σ).torus.IsSimpleRoot
      (P.scalarConj σ).borel α}) (c : L) :
    ((P.scalarConj σ).rootSpaceEquiv α c :
        Module.Dual L (Bialgebra.CotangentSpace L (L ⊗[k] H))) =
      Derivation.cotangentDualBaseChangeEquiv k L H
        (σ • (Derivation.cotangentDualBaseChangeEquiv k L H).symm (P.rootSpaceEquiv
          ⟨α.val, (P.isSimpleRoot_scalarConj_iff σ _).mp α.property⟩ (σ.symm c)).val) := by
  rw [coe_rootSpaceEquiv_apply, scalarConj_rootVector, coe_rootSpaceEquiv_apply,
    LinearEquiv.map_smul, ScalarAut.smul_smulₛₗ, LinearEquiv.map_smul, AlgEquiv.apply_symm_apply]

/-- Conjugation by the identity does nothing. -/
@[simp]
theorem scalarConj_one : P.scalarConj (1 : L ≃ₐ[k] L) = P :=
  ext_rootVector (by rw [scalarConj_torus, SplitMaximalTorus.scalarConj_one])
    (by rw [scalarConj_borel, AlgEquiv.aut_one, CommHopfAlgCat.mapBaseChangeHopfIdeal_refl])
    fun α _ _ ↦ by
      rw [scalarConj_rootVector]
      exact (congrArg (Derivation.cotangentDualBaseChangeEquiv k L H)
        (one_smul (L ≃ₐ[k] L) _)).trans (LinearEquiv.apply_symm_apply _ _)

/-- Conjugation by a product is successive conjugation. -/
theorem scalarConj_mul : P.scalarConj (σ * τ) = (P.scalarConj τ).scalarConj σ :=
  ext_rootVector (by simp only [scalarConj_torus, SplitMaximalTorus.scalarConj_mul])
    (by simp only [scalarConj_borel, AlgEquiv.aut_mul,
      CommHopfAlgCat.mapBaseChangeHopfIdeal_trans]) fun α _ _ ↦ by
      rw [scalarConj_rootVector, scalarConj_rootVector, scalarConj_rootVector,
        LinearEquiv.symm_apply_apply, ScalarAut.mul_smul_tensor]

/-- A pinning defined over `k` is fixed by conjugation. -/
@[simp]
theorem scalarConj_baseChange [ConnectedSpace (PrimeSpectrum k)] (P : Pinning k H r) :
    (P.baseChange L).scalarConj σ = P.baseChange L := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_baseChangeAlong, baseChangeAlong, baseChange_baseChange, comapOfIso_comapOfIso,
    Iso.symm_self_id, comapOfIso_refl]

/-- Conjugation commutes with reindexing. -/
theorem scalarConj_reindex (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) :
    (P.reindex φ).scalarConj σ = (P.scalarConj σ).reindex φ := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_baseChangeAlong, scalarConj_eq_baseChangeAlong, baseChangeAlong,
    baseChangeAlong, baseChange_reindex, comapOfIso_reindex]

/-- Conjugation is compatible with transport along isomorphisms, which are conjugated too. -/
theorem scalarConj_comapOfIso {H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
    [Algebra.Smooth k H']
    (e : CommHopfAlgCat.baseChange (K := L) H' ≅ CommHopfAlgCat.baseChange (K := L) H) :
    (P.comapOfIso e).scalarConj σ =
      (P.scalarConj σ).comapOfIso (CommHopfAlgCat.scalarConjIso σ e) := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_baseChangeAlong, scalarConj_eq_baseChangeAlong, baseChangeAlong,
    baseChangeAlong, baseChange_comapOfIso, comapOfIso_comapOfIso, comapOfIso_comapOfIso,
    CommHopfAlgCat.baseChangeTowerIso_symm_trans_mapIso]

section ScalarConjEqReindex

variable {σ : L ≃ₐ[k] L} {P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r} {φ}

/-- The Borel subgroup of a pinning which is stable under `σ` is stable under `σ`. -/
theorem mapBaseChangeHopfIdeal_borel_of_scalarConj_eq_reindex
    (hP : P.scalarConj σ = P.reindex φ) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal σ P.borel = P.borel := by
  rw [← scalarConj_borel, hP, reindex_borel]

/-- If the conjugate of a pinning by `σ` is its reindexing by `φ`, then `φ` permutes the simple
roots. -/
theorem isSimpleRoot_symm_iff_of_scalarConj_eq_reindex (hP : P.scalarConj σ = P.reindex φ)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    P.torus.IsSimpleRoot P.borel (φ.symm α) ↔ P.torus.IsSimpleRoot P.borel α :=
  SplitMaximalTorus.isSimpleRoot_symm_iff_of_scalarConj_eq_reindex
    (by rw [← scalarConj_torus, hP, reindex_torus])
    (mapBaseChangeHopfIdeal_borel_of_scalarConj_eq_reindex hP) α

/-- **A stable pinning has permuted root vectors**: if the conjugate of a pinning by `σ` is its
reindexing by `φ`, then `σ` maps the root vector at `α` to the root vector at `φ.symm α`. -/
theorem smul_rootVector_of_scalarConj_eq_reindex (hP : P.scalarConj σ = P.reindex φ)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) :
    Derivation.cotangentDualBaseChangeEquiv k L H
        (σ • (Derivation.cotangentDualBaseChangeEquiv k L H).symm (P.rootVector α)) =
      P.rootVector ⟨φ.symm α.val,
        (isSimpleRoot_symm_iff_of_scalarConj_eq_reindex hP _).mpr α.property⟩ := by
  have h := rootVector_congr hP α.val ((P.isSimpleRoot_scalarConj_iff σ _).mpr α.property)
    ((P.isSimpleRoot_reindex_iff φ _).mpr
      ((isSimpleRoot_symm_iff_of_scalarConj_eq_reindex hP _).mpr α.property))
  rwa [scalarConj_rootVector, reindex_rootVector] at h

end ScalarConjEqReindex

/-- **The conjugate of an isomorphism which matches two stable pinnings matches them too.** Let `e`
match the pinnings `P` and `Q`, acting on the characters by `ψ`. If the conjugates of `P` and `Q` by
`σ` are their reindexings by `φ` and `φ'`, then the conjugate of `e` by `σ` matches `P` and `Q` and
acts on the characters by `ψ` composed with the two actions of `σ`. -/
theorem comapOfIso_scalarConjIso_eq_reindex {H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
    [Algebra.Smooth k H'] {σ : L ≃ₐ[k] L}
    {P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r}
    {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H') r}
    {e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H'} {φ φ' ψ}
    (he : Q.comapOfIso e = P.reindex ψ) (hP : P.scalarConj σ = P.reindex φ)
    (hQ : Q.scalarConj σ = Q.reindex φ') :
    Q.comapOfIso (CommHopfAlgCat.scalarConjIso σ e) =
      P.reindex (φ.trans (ψ.trans φ'.symm)) := by
  have h := congrArg (fun U ↦ U.reindex φ'.symm) (Q.scalarConj_comapOfIso σ e)
  rw [he, scalarConj_reindex, hP, hQ, comapOfIso_reindex] at h
  rw [reindex_reindex, reindex_reindex, reindex_reindex, AddEquiv.self_trans_symm,
    reindex_refl] at h
  exact h.symm

/-- **When an isomorphism which matches two stable pinnings is fixed by conjugation.** Over a domain
of characteristic zero, an isomorphism which matches the pinnings `P` and `Q` and acts on the
characters by `ψ` is its own conjugate by `σ` exactly when `ψ` intertwines the actions of `σ`. -/
theorem scalarConjIso_eq_self_iff [IsDomain L] [CharZero L] {H' : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H'] [Algebra.Smooth k H'] {σ : L ≃ₐ[k] L}
    {P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r}
    {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H') r}
    {e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H'} {φ φ' ψ}
    (he : Q.comapOfIso e = P.reindex ψ) (hP : P.scalarConj σ = P.reindex φ)
    (hQ : Q.scalarConj σ = Q.reindex φ') :
    CommHopfAlgCat.scalarConjIso σ e = e ↔ φ.trans ψ = ψ.trans φ' := by
  rw [← Q.comapOfIso_inj, comapOfIso_scalarConjIso_eq_reindex he hP hQ, he, reindex_inj]
  simp only [AddEquiv.ext_iff, AddEquiv.trans_apply, AddEquiv.symm_apply_eq]

/-- **Pinned automorphisms of a fixed pinning are fixed by conjugation.** Over a domain of
characteristic zero, if a pinning is its own conjugate by `σ`, then so is every automorphism which
preserves it. -/
theorem scalarConjIso_asIso_eq_self_of_mem_pinnedAut [IsDomain L] [CharZero L] {σ : L ≃ₐ[k] L}
    {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r} (hQ : Q.scalarConj σ = Q)
    {a : Aut (CommHopfAlgCat.baseChange (K := L) H)} (ha : a ∈ Q.pinnedAut) :
    CommHopfAlgCat.scalarConjIso σ a.asIso = a.asIso := by
  obtain ⟨φ, hφ⟩ := Q.mem_pinnedAut_iff.mp ha
  have h := hQ.trans Q.reindex_refl.symm
  exact (scalarConjIso_eq_self_iff hφ h h).mpr (AddEquiv.ext fun _ ↦ by simp)

/-- **The twisting automorphism of a stable pinning is pinned.** Let `e` be an isomorphism of
coordinate algebras over `L` which matches a pinning `Q`, fixed by `σ`, with a pinning `P`, up to
the lattice automorphism `ψ`. If the conjugate of `P` by `σ` is the reindexing of `P` by `φ`, then
the automorphism `e⁻¹ ≫ σ • e` transports `Q` to one of its reindexings.

For `Q` the base change of a pinning of a split group over `k`, these automorphisms are the values
at `σ` of the cocycle which describes the group of `P` as a form of the split group. So the cocycle
takes values in the pinned automorphisms. -/
theorem comapOfIso_symm_trans_scalarConjIso_eq_reindex {H' : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H'] [Algebra.Smooth k H'] {σ : L ≃ₐ[k] L}
    {P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r}
    {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H') r}
    {e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H'} {φ ψ}
    (he : Q.comapOfIso e = P.reindex ψ) (hQ : Q.scalarConj σ = Q)
    (hP : P.scalarConj σ = P.reindex φ) :
    Q.comapOfIso (e.symm ≪≫ CommHopfAlgCat.scalarConjIso σ e) =
      Q.reindex (ψ.symm.trans (φ.trans ψ)) := by
  exact comapOfIso_trans_eq_reindex (comapOfIso_scalarConjIso_eq_reindex he hP
    (hQ.trans Q.reindex_refl.symm)) (comapOfIso_symm_eq_reindex he)

section GaloisDescent

variable {k L : Type u} [Field k] [Field L] [CharZero L] [Algebra k L]
  [Algebra.IsInvariant k L (L ≃ₐ[k] L)] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H]

/-- **Descent of an isomorphism which matches pinnings.** Let `e` be an isomorphism over `L` which
matches two pinnings and acts on the characters by `ψ`. There is a unique isomorphism over `k` with
these properties exactly when `e` is fixed by conjugation. -/
theorem existsUnique_comapOfIso_mapIso_eq_reindex_iff {H' : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H'] [Algebra.Smooth k H']
    {P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r}
    {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H') r}
    {e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H'} {ψ}
    (he : Q.comapOfIso e = P.reindex ψ) :
    (∃! f : H ≅ H', Q.comapOfIso ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso f) =
      P.reindex ψ) ↔ ∀ σ : L ≃ₐ[k] L, CommHopfAlgCat.scalarConjIso σ e = e := by
  simp only [← he, Q.comapOfIso_inj, CommHopfAlgCat.existsUnique_mapIso_eq_iff]

/-- **The pinned automorphisms of a pinning fixed by the Galois group are defined over the ground
field.** Here `L` is a field of characteristic zero with fixed field `k`. The hypothesis holds for
the base change of a pinning over `k`, by `TauCeti.Pinning.scalarConj_baseChange`. -/
theorem pinnedAut_le_range_mapAut {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r}
    (hQ : ∀ σ : L ≃ₐ[k] L, Q.scalarConj σ = Q) :
    Q.pinnedAut ≤ ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapAut H).range := by
  intro a ha
  obtain ⟨f, hf, -⟩ := CommHopfAlgCat.existsUnique_mapIso_eq_iff.mpr fun σ ↦
    scalarConjIso_asIso_eq_self_of_mem_pinnedAut (hQ σ) ha
  exact ⟨.of f, Aut.ext ((Functor.mapAut_apply_asIso ..).trans hf)⟩

end GaloisDescent

end Pinning

end TauCeti
