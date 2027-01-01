/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.CharacterLattice
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.HopfAlgebra.GroupLike.FiniteExtension
public import TauCeti.Algebra.Bialgebra.GroupLike.PurelyInseparable
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Reconstruction
public import Mathlib.FieldTheory.Galois.GaloisClosure
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

/-!
# Finite Galois splitting fields for groups of multiplicative type

Every finite-type affine group of multiplicative type becomes diagonalizable over a finite
Galois intermediate field of an algebraic closure. Purely inseparable descent first gives
splitting over the separable closure. Finitely many character generators then give a finite
separable splitting field, whose normal closure is Galois. Neither perfectness nor smoothness
is required. In particular the group is split by every separably closed extension of the base field
(`TauCeti.multiplicativeTypeCommHopfAlgProperty.span_groupLike_eq_top_of_isSepClosed`). Two such
groups have a common finite Galois splitting field
(`TauCeti.multiplicativeTypeCommHopfAlgProperty.exists_finiteGalois_splitsOver_and`). The original
coordinate Hopf algebra is recovered as the invariant group algebra of its characters over a finite
Galois splitting field.

All geometric characters are defined over any splitting field, so the absolute Galois automorphisms
fixing it act trivially on them (`TauCeti.CommHopfAlgCat.smul_eq_self_of_split`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

/-- **The geometric characters of a group are fixed by the absolute Galois automorphisms fixing a
splitting field**, a field over which the group is diagonalizable. -/
theorem CommHopfAlgCat.smul_eq_self_of_split {k : Type u} [Field k]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} {K : Type u} [Field K] [Algebra k K]
    [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)]
    (hT : DiagonalizableGroup.groupLikeSpannedProperty K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) T))
    {σ : Field.absoluteGaloisGroup k}
    (hσ : ∀ a : K, σ • algebraMap K (AlgebraicClosure k) a = algebraMap K (AlgebraicClosure k) a)
    (χ : CommHopfAlgCat.additiveCharacterGroup T.obj) : σ • χ = χ := by
  apply Additive.toMul.injective
  simp only [Field.absoluteGaloisGroup.smul_def] at hσ
  rw [CommHopfAlgCat.toMul_smul, ← Field.absoluteGaloisGroup.toAlgEquiv.symm_apply_apply σ,
    AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike]
  exact GroupLike.smul_eq_self_of_span_eq_top
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp <|
      (DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp hT) hσ _

namespace multiplicativeTypeCommHopfAlgProperty

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Over the separable closure, a multiplicative-type coordinate algebra is spanned
by its group-like elements, even when the ground field is imperfect. -/
theorem span_groupLike_separableClosure_eq_top
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    Submodule.span (separableClosure k (AlgebraicClosure k))
      (Set.range (_root_.GroupLike.val
        (R := separableClosure k (AlgebraicClosure k))
        (A := separableClosure k (AlgebraicClosure k) ⊗[k] H))) = ⊤ := by
  have hspanΩ := (DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
    ((multiplicativeTypeCommHopfAlgProperty_iff k H).mp hH)
  apply span_groupLike_eq_top_of_isPurelyInseparable
    (k := separableClosure k (AlgebraicClosure k)) (L := AlgebraicClosure k)
    (A := separableClosure k (AlgebraicClosure k) ⊗[k] H)
  rw [← Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top]
  exact (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k
      (separableClosure k (AlgebraicClosure k)) H (AlgebraicClosure k)).toCoalgEquiv).mpr hspanΩ

/-- **A group of multiplicative type is split by every separably closed extension**: if `K` is a
separably closed field extension of `k`, then `K ⊗[k] H` is spanned by its group-like elements. -/
theorem span_groupLike_eq_top_of_isSepClosed (hH : multiplicativeTypeCommHopfAlgProperty k H)
    (K : Type*) [Field K] [Algebra k K] [IsSepClosed K] :
    Submodule.span K (Set.range (_root_.GroupLike.val (R := K) (A := K ⊗[k] H))) = ⊤ := by
  let φ : separableClosure k (AlgebraicClosure k) →ₐ[k] K := IsSepClosed.lift
  let _ : Algebra (separableClosure k (AlgebraicClosure k)) K := φ.toAlgebra
  have : IsScalarTower k (separableClosure k (AlgebraicClosure k)) K := .of_algHom φ
  exact span_groupLike_eq_top_of_scalarTower hH.span_groupLike_separableClosure_eq_top

/-- Every finite-type group of multiplicative type becomes diagonalizable over a finite
Galois intermediate field of the algebraic closure, over an arbitrary base field. -/
theorem exists_finiteGalois_groupLikeSpanned_baseChange
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    ∃ L : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      DiagonalizableGroup.groupLikeSpannedProperty L
        (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) := by
  let F := separableClosure k (AlgebraicClosure k)
  have hspanF : Submodule.span F
      (Set.range (_root_.GroupLike.val (R := F) (A := F ⊗[k] H))) = ⊤ :=
    hH.span_groupLike_separableClosure_eq_top
  obtain ⟨E, hE, hspanE⟩ := exists_finiteDimensional_span_groupLike_eq_top hspanF
  let _ := hE
  let i : E →ₐ[k] AlgebraicClosure k := (IsScalarTower.toAlgHom k F _).comp E.val
  let _ : Algebra E (AlgebraicClosure k) := i.toRingHom.toAlgebra
  let _ : IsScalarTower k E (AlgebraicClosure k) := IsScalarTower.of_algHom i
  let _ : Algebra.IsSeparable k E := Algebra.isSeparable_tower_bot_of_isSeparable k E F
  let M : FiniteGaloisIntermediateField k (AlgebraicClosure k) :=
    { IntermediateField.normalClosure k E (AlgebraicClosure k) with
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  let _ : Algebra E M := inferInstanceAs
    (Algebra E (IntermediateField.normalClosure k E (AlgebraicClosure k)))
  let _ : IsScalarTower k E M := inferInstanceAs
    (IsScalarTower k E (IntermediateField.normalClosure k E (AlgebraicClosure k)))
  have hsplitE : DiagonalizableGroup.groupLikeSpannedProperty E
      (FiniteTypeCommHopfAlgCat.baseChange (K := E) H) :=
    (DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mpr
      (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mpr hspanE)
  exact ⟨M, (DiagonalizableGroup.groupLikeSpannedProperty M).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := E) k M H) (hsplitE.baseChange M)⟩

/-- Every finite-type group of multiplicative type splits over a finite Galois extension `M` of the
base field inside the algebraic closure, in the sense that its characters over `M` span its
coordinate ring over `M`. -/
theorem exists_finiteGalois_splitsOver (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    ∃ M : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      MultiplicativeType.SplitsOver k M H :=
  hH.exists_finiteGalois_groupLikeSpanned_baseChange.imp fun _ h ↦
    MultiplicativeType.splitsOver_iff_groupLikeSpannedProperty_baseChange.2 h

/-- Two finite-type groups of multiplicative type split over a common finite Galois extension of the
base field inside the algebraic closure. -/
theorem exists_finiteGalois_splitsOver_and {H' : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : multiplicativeTypeCommHopfAlgProperty k H)
    (hH' : multiplicativeTypeCommHopfAlgProperty k H') :
    ∃ M : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      MultiplicativeType.SplitsOver k M H ∧ MultiplicativeType.SplitsOver k M H' := by
  obtain ⟨M, hsplit⟩ := hH.exists_finiteGalois_splitsOver
  obtain ⟨M', hsplit'⟩ := hH'.exists_finiteGalois_splitsOver
  let N : FiniteGaloisIntermediateField k (AlgebraicClosure k) := M ⊔ M'
  let _ : Algebra M N := (IntermediateField.inclusion (le_sup_left : M ≤ M ⊔ M')).toAlgebra
  let _ : Algebra M' N := (IntermediateField.inclusion (le_sup_right : M' ≤ M ⊔ M')).toAlgebra
  exact ⟨N, span_groupLike_eq_top_of_scalarTower hsplit,
    span_groupLike_eq_top_of_scalarTower hsplit'⟩

/-- A group of multiplicative type is commutative: its coordinate Hopf algebra is cocommutative. -/
theorem isCocomm (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    _root_.Coalgebra.IsCocomm k H.obj :=
  let ⟨_, hL⟩ := hH.exists_finiteGalois_groupLikeSpanned_baseChange
  (MultiplicativeType.splitsOver_iff_groupLikeSpannedProperty_baseChange.2 hL).isCocomm

/-- Every finite-type group of multiplicative type is diagonalizable over a finite algebraic
extension. -/
theorem exists_finiteDimensional_groupLikeSpanned_baseChange
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    ∃ L : IntermediateField k (AlgebraicClosure k), FiniteDimensional k L ∧
      DiagonalizableGroup.groupLikeSpannedProperty L
        (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) :=
  let ⟨L, hL⟩ := hH.exists_finiteGalois_groupLikeSpanned_baseChange
  ⟨L, inferInstance, hL⟩

/-- A finite-type group of multiplicative type is reconstructed from its characters over
some finite Galois splitting field. The invariants use the simultaneous action on coefficients
and characters, and the comparison preserves the Hopf algebra structure. -/
theorem exists_finiteGalois_bialgEquiv_groupAlgebraInvariants
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    ∃ L : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      Nonempty (H ≃ₐc[k] GaloisDescent.groupAlgebraInvariants
        (Representation.ofMulDistribMulAction (L ≃ₐ[k] L)
          (GroupLike L (CommHopfAlgCat.baseChange (K := L) H.obj)))) := by
  obtain ⟨L, hspan⟩ := exists_finiteGalois_groupLikeSpanned_baseChange hH
  refine ⟨L, ?_⟩
  have h := Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff L _).mp hspan)
  -- The statement's `CommSemiring L` comes from `SubsemiringClass`, the reconstruction's from
  -- the field structure. `exact` checks the whole equivalence type against the goal and runs out
  -- of heartbeats; `convert` compares the instances directly.
  convert (⟨GaloisDescent.characterGroupAlgebraInvariantsEquiv k L H h⟩ :
    Nonempty (H ≃ₐc[k] _)) using 0

end multiplicativeTypeCommHopfAlgProperty

end TauCeti
