/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.OffDiagonal
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Tangent vectors of a maximal torus

Let `T` be a split maximal torus of an affine group `G` over an algebraically closed field of
characteristic zero. This file shows that `T` accounts for all semisimple tangent vectors which
commute with it: a tangent vector `d` of `G` that is fixed by the adjoint action of `T` and acts
semisimply in a faithful representation `V` lies in the Lie algebra of `T`.

For the proof, `T` and `d` have a joint eigenbasis in `V`. The closed subgroup of `G` acting
diagonally in this basis is diagonalizable, contains `T`, and has `d` as a tangent vector. In
characteristic zero its identity component is a torus with the same Lie algebra, and it equals `T`
by maximality.

## Main declarations

* `TauCeti.DiagonalizableGroup.exists_basis_mem_weightSpace_and_eigenspace`: joint eigenbases of a
  diagonalizable group and a semisimple endomorphism preserving its weight spaces.
* `TauCeti.torus_quotient_identityComponent`: the identity component of a diagonalizable closed
  subgroup is a torus.
* `TauCeti.SplitMaximalTorus.isMaximalTorus`: a split maximal torus over an algebraically closed
  field is a maximal torus.
* `TauCeti.SplitMaximalTorus.mem_lieSubalgebra_of_isSemisimple_differential`: semisimple tangent
  vectors fixed by a maximal torus are tangent to it.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 17.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§8 and 11.
-/

public section

open CategoryTheory Module TauCeti

universe u

variable {k : Type u} [Field k]

namespace TauCeti

section JointEigenbasis

variable {A V X : Type*} [CommRing A] [Bialgebra k A]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k A V]

/-- **Joint eigenbases.** A semisimple endomorphism `f` of a finite-dimensional representation of a
diagonalizable group which preserves every weight space has a basis of eigenvectors which are also
weight vectors. -/
theorem DiagonalizableGroup.exists_basis_mem_weightSpace_and_eigenspace
    [IsAlgClosed k] (π : A →ₗc[k] MonoidAlgebra k X) {f : Module.End k V} (hf : f.IsSemisimple)
    (hfπ : ∀ x, ∀ v ∈ weightSpace V π x, f v ∈ weightSpace V π x) :
    ∃ (b : Basis (Fin (finrank k V)) k V) (χ : Fin (finrank k V) → X) (μ : Fin (finrank k V) → k),
      ∀ i, b i ∈ weightSpace V π (χ i) ∧ f (b i) = μ i • b i := by
  classical
  have hfe : ⨆ μ, f.genEigenspace μ 1 = ⊤ := hf.iSup_eigenspace_eq_top
  let s : Set V := {v | (∃ x, v ∈ weightSpace V π x) ∧ ∃ μ : k, f v = μ • v}
  have hs : ⊤ ≤ Submodule.span k s := by
    rw [← (isInternal_weightSpace V π).submodule_iSup_eq_top]
    refine iSup_le fun x ↦ ?_
    rw [Submodule.eq_iSup_inf_genEigenspace 1 (hfπ x) hfe]
    exact iSup_le fun μ v hv ↦ Submodule.subset_span
      ⟨⟨x, hv.1⟩, μ, End.mem_eigenspace_iff.mp hv.2⟩
  let b₀ := Basis.ofSpan hs
  have : Finite _ := Module.Finite.finite_basis b₀
  let := Fintype.ofFinite ((linearIndepOn_empty k id).extend (Set.empty_subset s))
  let b := b₀.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis b₀).symm)
  have hb (i) : b i ∈ s := Basis.ofSpan_subset hs ⟨_, (b₀.reindex_apply _ i).symm⟩
  choose χ hχ using fun i ↦ (hb i).1
  choose μ hμ using fun i ↦ (hb i).2
  exact ⟨b, χ, μ, fun i ↦ ⟨hχ i, hμ i⟩⟩

omit [FiniteDimensional k V] in
private theorem map_matrixCoefficient_of_mem_weightSpace {π : A →ₗc[k] MonoidAlgebra k X} {x : X}
    {v : V} (hv : v ∈ DiagonalizableGroup.weightSpace V π x) (φ : Dual k V) :
    π (Comodule.matrixCoefficient (R := k) (C := A) φ v) = φ v • MonoidAlgebra.single x 1 := by
  have h := congrArg (TensorProduct.lid k _ ∘ TensorProduct.map φ LinearMap.id)
    (DiagonalizableGroup.mem_weightSpace.mp hv)
  simp only [Function.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    LinearMap.id_apply] at h
  rw [← h, Comodule.matrixCoefficient_def]
  generalize Comodule.coact (R := k) (C := A) v = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a y => simp

end JointEigenbasis

section IdentityComponent

variable {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The identity component of a diagonalizable closed subgroup is a torus** in characteristic
zero. -/
theorem torus_quotient_identityComponent [CharZero k] {I : HopfIdeal k G}
    (hI : DiagonalizableGroup.groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.quotient G I)) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I.identityComponent) := by
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient G I.identityComponent)) :=
    I.geometricallyConnected_identityComponent.connectedSpace
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient G I.identityComponent) :=
    HopfAlgebra.isReduced_of_charZero k _
  refine splitTorusCommHopfAlgProperty.torus k _
    (splitTorusCommHopfAlgProperty.of_groupLikeSetSpan_eq_top _ ?_)
  exact (DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mp
    (DiagonalizableGroup.groupLikeSpannedProperty.of_surjective k _ _
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe G I.le_identityComponent)
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe_surjective G I.le_identityComponent) hI)

private theorem groupLikeSpanned_quotient_map (G : FiniteTypeCommHopfAlgCat.{u, u} k) {n : ℕ}
    (φ : GeneralLinear.coordinateHopfAlgebra k n →ₐc[k] G) (hφ : Function.Surjective φ) :
    DiagonalizableGroup.groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.quotient G
      ((GeneralLinear.diagonalTorusDefiningIdeal k n).map φ)) := by
  let L := FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n)
  let f : L ⟶ G := ObjectProperty.homMk (CommHopfAlgCat.ofHom φ)
  exact DiagonalizableGroup.groupLikeSpannedProperty.of_surjective k _ _
    (FiniteTypeCommHopfAlgCat.quotientMap (H := L)
      (GeneralLinear.diagonalTorusDefiningIdeal k n) _ f le_rfl)
    (fun y ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, rfl⟩ := hφ y
      exact ⟨_, FiniteTypeCommHopfAlgCat.quotientMap_mk (H := L) _ _ f le_rfl x⟩)
    ((GeneralLinear.splitTorusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal
        k _).groupLikeSpanned k _)

end IdentityComponent

namespace SplitMaximalTorus

variable [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- A chosen split maximal torus over an algebraically closed field is a maximal torus. -/
theorem isMaximalTorus (T : SplitMaximalTorus k H r) :
    HopfIdeal.IsMaximalTorus k H T.definingIdeal := by
  let e : FiniteTypeCommHopfAlgCat.of k H ≅
      FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H) :=
    ObjectProperty.isoMk _ (CommHopfAlgCat.baseChangeSelfIso H).symm
  have h := (T.isMaximalTorus_geometricFiber k).comapOfIso e
  have hT := congrArg SplitMaximalTorus.definingIdeal T.comapOfIso_baseChange_self
  rw [definingIdeal_comapOfIso, definingIdeal_baseChange] at hT
  rw [← hT]
  exact h

variable [CharZero k]

/-- **A semisimple tangent vector commuting with a maximal torus is tangent to the torus.** Here
commuting means that the adjoint action of the torus fixes `x`, and semisimplicity is tested in a
faithful representation `V`. -/
theorem mem_lieSubalgebra_of_isSemisimple_differential (T : SplitMaximalTorus k H r)
    (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1)
    (hss : (Comodule.differential (R := k) (H := H) (M := V)
      (Derivation.cotangentLinearEquiv (B := k) x)).IsSemisimple) :
    Derivation.cotangentLinearEquiv (B := k) x ∈ T.definingIdeal.lieSubalgebra (B := k) := by
  classical
  set d := Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) x
  have := hV.finite
  obtain ⟨b, χ, μ, hb⟩ := DiagonalizableGroup.exists_basis_mem_weightSpace_and_eigenspace
    T.coordinateMap.hom.toCoalgHom hss
    fun _ _ hv ↦ Derivation.differential_mem_weightSpace_of_mem_adjointWeightSpace_one hx hv
  let φ := Comodule.coordinateBialgHom (H := H) b
  have hφ : Function.Surjective φ :=
    (Comodule.coordinateBialgHom_surjective_iff_isFaithful b).mpr hV
  let D := GeneralLinear.diagonalTorusDefiningIdeal k (finrank k V)
  let I : HopfIdeal k H := D.map φ
  have hD := GeneralLinear.diagonalTorusDefiningIdeal_toIdeal_eq_span k (N := finrank k V)
  have hX (i j : Fin (finrank k V)) : φ (GeneralLinear.coordinateHopfAlgebraAlgEquiv k _
      (GeneralLinear.coordinateRingMap k _ (MvPolynomial.X (i, j)))) =
      Comodule.matrixCoefficient (R := k) (C := H) (b.coord i) (b j) :=
    (Comodule.coordinateBialgHom_X b i j).trans (Comodule.coefficientMatrix_apply ..)
  have hIT : I ≤ T.definingIdeal := by
    refine HopfIdeal.map_le_iff.mpr fun y hy ↦ ?_
    rw [← HopfIdeal.mem_toIdeal, hD] at hy
    refine Ideal.span_le (I := T.definingIdeal.toIdeal.comap (φ : _ →+* H)).mpr ?_ hy
    intro z hz
    obtain ⟨i, j, hij, rfl⟩ := (GeneralLinear.mem_offDiagonalCoordinateSet k).mp hz
    have h := map_matrixCoefficient_of_mem_weightSpace (hb j).1 (b.coord i)
    rw [SetLike.mem_coe, Ideal.mem_comap, HopfIdeal.mem_toIdeal, T.mem_definingIdeal,
      RingHom.coe_coe, hX]
    refine h.trans ?_
    simp [Finsupp.single_eq_of_ne hij]
  have hdI : d ∈ I.lieSubalgebra (B := k) := by
    rw [HopfIdeal.lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply,
      HopfIdeal.mem_lieSubalgebra_iff_of_toIdeal_eq_span _ hD]
    intro z hz
    obtain ⟨i, j, hij, rfl⟩ := (GeneralLinear.mem_offDiagonalCoordinateSet k).mp hz
    apply (Bialgebra.CounitAlgebra.algEquivSelf k _ k).injective
    rw [algEquivSelf_derivationComp_apply, map_zero]
    refine (congrArg (fun y ↦ Bialgebra.CounitAlgebra.algEquivSelf k H k (d y)) (hX i j)).trans ?_
    rw [d.apply_matrixCoefficient, (hb j).2]
    simp [Finsupp.single_eq_of_ne hij]
  let G := FiniteTypeCommHopfAlgCat.of k H
  let J : HopfIdeal k G := HopfIdeal.identityComponent (H := G) I
  have hJT : J ≤ T.definingIdeal := HopfIdeal.identityComponent_le_of_le hIT
    (torusCommHopfAlgProperty.geometricallyConnected k _
      (splitTorusCommHopfAlgProperty.torus k _ T.splitTorus_quotient))
  have hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G J) := by
    exact torus_quotient_identityComponent (G := G) (groupLikeSpanned_quotient_map G φ hφ)
  have hTJ := ((HopfIdeal.isMaximalTorus_iff _ _ _).mp T.isMaximalTorus).2 J hJ hJT
  rw [← HopfIdeal.lieSubalgebra_identityComponent (H := G) I] at hdI
  exact HopfIdeal.lieSubalgebra_antitone hTJ hdI

end SplitMaximalTorus

end TauCeti
