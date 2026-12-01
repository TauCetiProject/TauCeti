/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Triangular
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.Commutator
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Trigonalizable
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Basic
public import TauCeti.RepresentationTheory.Unipotent.DerivedEigenvector
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Derived.Connected
import TauCeti.Algebra.AlgebraicGroup.Derived.PointClosure
import TauCeti.Algebra.AlgebraicGroup.Derived.Smooth
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.Algebra.Coalgebra.Comodule.Flag.Extension
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.Coalgebra.Subcomodule.Finrank
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# The Lie--Kolchin theorem

Let `H` be the coordinate Hopf algebra of a reduced affine group of finite type over an
algebraically closed field. This file proves the Lie--Kolchin theorem: if `H` has connected
spectrum and its group of rational points is solvable, then every nonzero finite-dimensional
`H`-comodule has a weight vector, and every finite-dimensional comodule is upper
triangularizable with characters on the diagonal.

The file first proves the representation-theoretic reduction to the derived subgroup: if the
derived closed subgroup has only unipotent points, the same conclusions hold. The abstract
argument applies to a representation `ρ` and a normal subgroup `N` containing the commutator
subgroup. Kolchin gives a nonzero vector fixed by `N`. The whole group preserves the space of
`N`-fixed vectors, and its action there factors through the commutative quotient `G/N`.
Simultaneous triangularization of commuting operators then gives a common eigenvector. For an
affine group, take `N` to be the points of the scheme-theoretic derived subgroup. Point
separation promotes the resulting point-stable eigenline to a one-dimensional subcomodule.

For a connected group, a nonzero joint weight of the abstract commutator subgroup also
supplies an ambient weight vector: the joint weight is trivial, so the action on its weight
space factors through a commutative quotient. The Lie--Kolchin theorem follows by induction on
the derived length of the group of rational points. The derived closed subgroup of a reduced
connected group is again reduced and connected, and its rational points have strictly smaller
derived length (`TauCeti.CommHopfAlgCat.derivedSeries_points_derived_eq_bot`). A weight vector
for the derived subgroup, supplied by induction, is a joint eigenvector of the abstract
commutator subgroup, and hence yields an ambient weight vector.

## Main declarations

* `TauCeti.Comodule.hasNonzeroWeightVector_of_nonzeroJointWeight_commutator`: a commutator
  joint weight supplies an ambient weight vector for a connected group.
* `TauCeti.Comodule.hasNonzeroWeightVector_of_forall_isUnipotentPoint_derived`: unipotence of the
  derived subgroup supplies a weight vector in every nonzero finite-dimensional comodule.
* `TauCeti.Comodule.hasNonzeroWeightVector_of_geometricallyUnipotent_derived`: the same conclusion
  phrased using the geometric-unipotence object property.
* `exists_basis_coefficientMatrix_isUpperTriangular_of_forall_isUnipotentPoint_derived`:
  the resulting Lie--Kolchin upper-triangular basis.
* `exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallyUnipotent_derived`:
  the geometric-unipotence formulation of that basis theorem.
* `TauCeti.Comodule.hasNonzeroWeightVector_of_isSolvable`: every nonzero finite-dimensional
  representation of a connected solvable group has a weight vector.
* `TauCeti.Comodule.hasNonzeroWeightVector_of_geometricallySolvable`: the same conclusion
  stated with the geometric connectedness and solvability object properties.
* `TauCeti.Comodule.exists_basis_coefficientMatrix_isUpperTriangular_of_isSolvable`: **the
  Lie--Kolchin theorem**, every finite-dimensional representation of a connected solvable group
  is upper triangularizable.
* `TauCeti.Comodule.exists_basis_coefficientMatrix_isUpperTriangular_first_span_of_isSolvable`:
  an upper-triangular basis whose first vector spans a prescribed one-dimensional subcomodule.
* `exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallySolvable`: the same theorem
  stated with the geometric connectedness and solvability object properties.
* `TauCeti.Comodule.exists_weightVector_mod_of_isSolvable`: for subrepresentations `N < O`, a
  vector of `O` outside `N` that is a weight vector modulo `N`.

The corresponding declarations taking `I` and `hID` apply to any closed subgroup containing the
derived subgroup.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, Theorem 6.3.1.
* A. Borel, *Linear Algebraic Groups*, Section 10.5.
* J. E. Humphreys, *Linear Algebraic Groups*, Section 17.6.
-/

public section

open scoped TensorProduct commutatorElement

namespace TauCeti

open CategoryTheory WithConv

universe u v w

noncomputable section

namespace Comodule

variable {k : Type u} {H : Type v} {M : Type w}
variable [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
variable [Algebra.FiniteType k H] [IsReduced H]
variable [AddCommGroup M] [Module k M] [Comodule k H M]

/-- A nonzero joint weight for the commutator subgroup supplies a weight vector for the whole
reduced connected affine group. This is the induction step from a commutator eigenvector to an
ambient eigenline in Lie--Kolchin. -/
theorem hasNonzeroWeightVector_of_nonzeroJointWeight_commutator
    [FiniteDimensional k M] [ConnectedSpace (PrimeSpectrum H)]
    (χ : NonzeroJointWeight (commutator (WithConv (H →ₐ[k] k)))
      (basePointsRepresentation (R := k) (H := H) M)) :
    HasNonzeroWeightVector k H M := by
  let ρ : _root_.Representation k (WithConv (H →ₐ[k] k)) M :=
    basePointsRepresentation (R := k) (H := H) M
  let W := normalWeightSubcomodule _ χ
  let σ := ρ.subrepresentation W.toSubmodule
    (fun x _ hv ↦ basePointsRepresentation_mem W x hv)
  have hW : W.toSubmodule ≠ ⊥ := by
    rw [ne_eq, Subcomodule.toSubmodule_eq_bot]
    exact normalWeightSubcomodule_ne_bot _ χ
  let _ : Nontrivial W.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hW
  have hfixed (n : commutator (WithConv (H →ₐ[k] k))) : σ n = 1 := by
    ext v
    have hv := (mem_normalWeightSubcomodule _ χ v).mp v.property n
    simp only [nonzeroJointWeight_commutator_eq_one χ, MonoidHom.one_apply,
      Units.val_one, one_smul] at hv
    exact hv
  -- The restricted operators commute because their group homomorphism kills every commutator.
  have hcomm : Pairwise fun g h ↦ Commute (σ g) (σ h) := by
    intro g h _
    have heq : σ.asGroupHom ⁅g, h⁆ = 1 := by
      apply Units.ext
      exact hfixed ⟨⁅g, h⁆, Subgroup.commutator_mem_commutator
        (Subgroup.mem_top g) (Subgroup.mem_top h)⟩
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at heq
    exact congrArg Units.val heq
  obtain ⟨ψ, v, hv, heigen⟩ :=
    exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed σ hcomm
  have hv0 : (v : M) ≠ 0 := Submodule.coe_eq_zero.not.mpr hv
  have heigen' (g : WithConv (H →ₐ[k] k)) : ρ g v = (ψ g : k) • (v : M) :=
    congrArg Subtype.val (heigen g)
  apply hasNonzeroWeightVector_of_basePointsRepresentation_stable (k ∙ (v : M)) v hv0 rfl
  intro g m hm
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
  rw [map_smul, heigen' g]
  exact Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (v : M)))

private theorem hasNonzeroWeightVector_of_forall_isUnipotentPoint_of_le_derivedDefiningIdeal_aux
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]
    [FiniteDimensional k V] [Nontrivial V]
    (I : HopfIdeal k H) (hID : I ≤ CommHopfAlgCat.derivedDefiningIdeal H)
    (hI : ∀ g : WithConv
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) I →ₐ[k] k),
      HopfAlgebra.IsUnipotentPoint g) :
    HasNonzeroWeightVector k H V := by
  let A := _root_.CommHopfAlgCat.of k H
  let Q := CommHopfAlgCat.quotient A I
  let q : H →ₐc[k] Q := (CommHopfAlgCat.mkQuotient A I).hom
  let G := HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)
  let N := CommHopfAlgCat.quotientPointsSubgroup A I (CommAlgCat.of k k)
  let _ : N.Normal := CommHopfAlgCat.quotientPointsSubgroup_normal A I
    (CommHopfAlgCat.isNormal_of_le_derivedDefiningIdeal A I hID) (CommAlgCat.of k k)
  let rho : _root_.Representation k G (k ⊗[k] V) :=
    pointsRepresentation (R := k) (H := H) (A := k) V
  have hrho (g : G) : rho g = endOfPoint V g.ofConv := by
    simp only [rho, G, pointsRepresentation_apply]
  have hcomm : _root_.commutator G ≤ N :=
    CommHopfAlgCat.commutator_le_quotientPointsSubgroup_of_le_derivedDefiningIdeal
      A I hID (CommAlgCat.of k k)
  have hunipotent (n : N) : IsNilpotent (rho n - 1) := by
    obtain ⟨g, hg⟩ := n.property
    have hg' : HopfAlgebra.IsUnipotentPoint (BialgHom.mapDomain q g) :=
      (hI g).mapDomain q
    have hnil :=
      (HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one
        (BialgHom.mapDomain q g)).mp hg'
        (FGComoduleCat.of (R := k) (C := H) V)
    have hinclude : CommHopfAlgCat.quotientPointsHom A I (CommAlgCat.of k k) g =
        BialgHom.mapDomain q g := by
      rw [CommHopfAlgCat.quotientPointsHom_apply, BialgHom.mapDomain_apply]
    have hn : (n : G) = BialgHom.mapDomain q g := hg.symm.trans hinclude
    rw [hrho n, hn]
    exact hnil
  obtain ⟨χ, w, hw, haction⟩ :=
    rho.exists_unitHom_jointEigenvector_of_commutator_le_of_isUnipotent N hcomm hunipotent
  let e := TensorProduct.lid k V
  let v := e w
  have hv : v ≠ 0 := e.map_ne_zero_iff.mpr hw
  have hv' : (1 : k) ⊗ₜ[k] v = w := by
    exact (TensorProduct.lid_symm_apply (R := k) v).symm.trans (e.symm_apply_apply w)
  have haction' (g : WithConv (H →ₐ[k] k)) :
      basePointsRepresentation (R := k) (H := H) V g v = (χ g : k) • v := by
    rw [basePointsRepresentation_apply, hv']
    have hg := haction g
    rw [hrho g] at hg
    rw [hg, map_smul]
  let p : Submodule k V := k ∙ v
  have hact (g : WithConv (H →ₐ[k] k)) {m : V} (hm : m ∈ p) :
      basePointsRepresentation (R := k) (H := H) V g m ∈ p := by
    rw [Submodule.mem_span_singleton] at hm
    obtain ⟨a, rfl⟩ := hm
    rw [map_smul, haction' g]
    exact p.smul_mem _ (p.smul_mem _ (Submodule.mem_span_singleton_self v))
  exact hasNonzeroWeightVector_of_basePointsRepresentation_stable p v hv rfl hact

/-- If a closed subgroup containing the derived subgroup acts unipotently, then every nonzero
finite-dimensional representation has a nonzero weight vector. -/
theorem hasNonzeroWeightVector_of_forall_isUnipotentPoint_of_le_derivedDefiningIdeal
    [FiniteDimensional k M] [Nontrivial M]
    (I : HopfIdeal k H) (hID : I ≤ CommHopfAlgCat.derivedDefiningIdeal H)
    (hI : ∀ g : WithConv
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) I →ₐ[k] k),
      HopfAlgebra.IsUnipotentPoint g) :
    HasNonzeroWeightVector k H M := by
  let e : M ≃ₗ[k] (Fin (Module.finrank k M) → k) := (Module.finBasis k M).equivFun
  let _ : Comodule k H (Fin (Module.finrank k M) → k) := Comodule.Transport e
  let _ : Nontrivial (Fin (Module.finrank k M) → k) := e.symm.toEquiv.nontrivial
  have hweight : HasNonzeroWeightVector k H (Fin (Module.finrank k M) → k) :=
    hasNonzeroWeightVector_of_forall_isUnipotentPoint_of_le_derivedDefiningIdeal_aux I hID hI
  exact hasNonzeroWeightVector_of_injective (Comodule.transportInvHom e)
    (Comodule.transportInvHom_injective e) hweight

/-- If every point of the derived closed subgroup acts unipotently, then every nonzero
finite-dimensional representation has a nonzero weight vector.

This is the representation-theoretic reduction in Lie--Kolchin. The hypothesis concerns the
coordinate algebra `H / derivedDefiningIdeal H` of the scheme-theoretic derived subgroup, not
merely the abstract commutator subgroup of `H(k)`.
-/
theorem hasNonzeroWeightVector_of_forall_isUnipotentPoint_derived
    [FiniteDimensional k M] [Nontrivial M]
    (hderived : ∀ g : WithConv
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (CommHopfAlgCat.derivedDefiningIdeal (R := k) H) →ₐ[k] k),
      HopfAlgebra.IsUnipotentPoint g) :
    HasNonzeroWeightVector k H M :=
  hasNonzeroWeightVector_of_forall_isUnipotentPoint_of_le_derivedDefiningIdeal
    (CommHopfAlgCat.derivedDefiningIdeal H) le_rfl hderived

/-- If a geometrically unipotent closed subgroup contains the derived subgroup, then every nonzero
finite-dimensional representation has a nonzero weight vector. -/
theorem hasNonzeroWeightVector_of_geometricallyUnipotent_of_le_derivedDefiningIdeal
    [FiniteDimensional k M] [Nontrivial M]
    (I : HopfIdeal k H) (hID : I ≤ CommHopfAlgCat.derivedDefiningIdeal H)
    (hI : geometricallyUnipotentPointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) I)) :
    HasNonzeroWeightVector k H M := by
  apply hasNonzeroWeightVector_of_forall_isUnipotentPoint_of_le_derivedDefiningIdeal I hID
  intro g
  let φ : k →ₐ[k] AlgebraicClosure k := _root_.Algebra.ofId k (AlgebraicClosure k)
  have hgeom := (geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mp hI
  exact (HopfAlgebra.isUnipotentPoint_mapValue_iff_of_injective g φ φ.injective).mp
    (hgeom (AlgHom.mapValue φ g))

/-- If the derived closed subgroup is geometrically unipotent, then every nonzero
finite-dimensional representation has a nonzero weight vector. -/
theorem hasNonzeroWeightVector_of_geometricallyUnipotent_derived
    [FiniteDimensional k M] [Nontrivial M]
    (hderived : geometricallyUnipotentPointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (CommHopfAlgCat.derivedDefiningIdeal (R := k) H))) :
    HasNonzeroWeightVector k H M :=
  hasNonzeroWeightVector_of_geometricallyUnipotent_of_le_derivedDefiningIdeal
    (CommHopfAlgCat.derivedDefiningIdeal H) le_rfl hderived

/-- If a unipotent closed subgroup contains the derived subgroup, then every finite-dimensional
representation admits an upper-triangular basis with characters on the diagonal. -/
theorem exists_basis_coefficientMatrix_isUpperTriangular_of_unipotentPoints_of_le_derived
    [FiniteDimensional k M]
    (I : HopfIdeal k H) (hID : I ≤ CommHopfAlgCat.derivedDefiningIdeal H)
    (hI : ∀ g : WithConv
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) I →ₐ[k] k),
      HopfAlgebra.IsUnipotentPoint g) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
      (coefficientMatrix (C := H) b).IsUpperTriangular ∧
        ∀ i, IsGroupLikeElem k (coefficientMatrix (C := H) b i i) :=
  exists_basis_coefficientMatrix_isUpperTriangular_of_weight_vectors
    fun V _ _ _ _ _ ↦
      hasNonzeroWeightVector_of_forall_isUnipotentPoint_of_le_derivedDefiningIdeal
        (M := V) I hID hI

/-- **Lie--Kolchin under unipotence of the derived subgroup.** If every point of the derived
closed subgroup of a reduced finite-type affine group over an algebraically closed field is
unipotent, then every finite-dimensional representation admits a basis in which its coefficient
matrix is upper triangular, with characters on the diagonal. -/
theorem exists_basis_coefficientMatrix_isUpperTriangular_of_forall_isUnipotentPoint_derived
    [FiniteDimensional k M]
    (hderived : ∀ g : WithConv
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (CommHopfAlgCat.derivedDefiningIdeal (R := k) H) →ₐ[k] k),
      HopfAlgebra.IsUnipotentPoint g) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
      (coefficientMatrix (C := H) b).IsUpperTriangular ∧
        ∀ i, IsGroupLikeElem k (coefficientMatrix (C := H) b i i) :=
  exists_basis_coefficientMatrix_isUpperTriangular_of_unipotentPoints_of_le_derived
    (CommHopfAlgCat.derivedDefiningIdeal H) le_rfl hderived

/-- If a geometrically unipotent closed subgroup contains the derived subgroup, then every
finite-dimensional representation admits an upper-triangular basis with characters on the
diagonal. -/
theorem exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallyUnipotent_of_le_derived
    [FiniteDimensional k M]
    (I : HopfIdeal k H) (hID : I ≤ CommHopfAlgCat.derivedDefiningIdeal H)
    (hI : geometricallyUnipotentPointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) I)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
      (coefficientMatrix (C := H) b).IsUpperTriangular ∧
        ∀ i, IsGroupLikeElem k (coefficientMatrix (C := H) b i i) :=
  exists_basis_coefficientMatrix_isUpperTriangular_of_weight_vectors
    fun V _ _ _ _ _ ↦
      hasNonzeroWeightVector_of_geometricallyUnipotent_of_le_derivedDefiningIdeal
        (M := V) I hID hI

/-- **Geometric Lie--Kolchin reduction.** If the derived closed subgroup of a reduced
finite-type affine group over an algebraically closed field is geometrically unipotent, then every
finite-dimensional representation admits an upper-triangular basis with characters on the
diagonal. -/
theorem exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallyUnipotent_derived
    [FiniteDimensional k M]
    (hderived : geometricallyUnipotentPointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (CommHopfAlgCat.derivedDefiningIdeal (R := k) H))) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
      (coefficientMatrix (C := H) b).IsUpperTriangular ∧
        ∀ i, IsGroupLikeElem k (coefficientMatrix (C := H) b i i) :=
  exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallyUnipotent_of_le_derived
    (CommHopfAlgCat.derivedDefiningIdeal H) le_rfl hderived

-- The proof is by induction on derived length; the derived subgroup decreases it by one.
/-- If the rational points of a reduced connected affine group have derived length at most `n`,
every nonzero finite-dimensional representation has a weight vector. -/
private theorem hasNonzeroWeightVector_of_derivedSeries_eq_bot (n : ℕ) :
    ∀ (H : Type v) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsReduced H]
      [ConnectedSpace (PrimeSpectrum H)],
      Subgroup.derivedSeries (WithConv (H →ₐ[k] k)) n = ⊥ →
      ∀ (M : Type w) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M]
        [Nontrivial M], HasNonzeroWeightVector k H M := by
  induction n with
  | zero =>
    intro H _ _ _ _ _ hn M _ _ _ _ _
    rw [Subgroup.derivedSeries_zero] at hn
    have hone (g : WithConv (H →ₐ[k] k)) : g = 1 := Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top g)
    apply hasNonzeroWeightVector_of_pairwise_commute
    intro g h _
    rw [hone g, map_one]
    exact Commute.one_left _
  | succ n ih =>
    intro H _ _ _ _ _ hn M _ _ _ _ _
    let A := _root_.CommHopfAlgCat.of k H
    let I := CommHopfAlgCat.derivedDefiningIdeal (R := k) H
    let D := CommHopfAlgCat.quotient A I
    let q : H →ₐc[k] D := (CommHopfAlgCat.mkQuotient A I).hom
    let _ : IsReduced D := CommHopfAlgCat.isReduced_quotient_derivedDefiningIdeal A
    let _ : ConnectedSpace (PrimeSpectrum D) := CommHopfAlgCat.connectedSpace_derived H
    let _ : Comodule k D M := Corestrict q.toCoalgHom
    obtain ⟨v, c, hv, -, hvc⟩ := (hasNonzeroWeightVector_iff (k := k) (C := D)).mp
      (ih D (CommHopfAlgCat.derivedSeries_points_derived_eq_bot hn) M)
    obtain ⟨c, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective A I c
    let ρ := basePointsRepresentation (R := k) (H := H) M
    let N := commutator (WithConv (H →ₐ[k] k))
    -- Every commutator is a point of the derived subgroup, which scales `v` by its value at `c`.
    have hmem (x : N) : v ∈ (ρ x).eigenspace (x.val.ofConv c) := by
      obtain ⟨g, hg⟩ :=
        CommHopfAlgCat.commutator_le_quotientPointsSubgroup_of_le_derivedDefiningIdeal
          A I le_rfl (CommAlgCat.of k k) x.property
      have hinclude : CommHopfAlgCat.quotientPointsHom A I (CommAlgCat.of k k) g =
          BialgHom.mapDomain q g := by
        rw [CommHopfAlgCat.quotientPointsHom_apply, BialgHom.mapDomain_apply]
      rw [Module.End.mem_eigenspace_iff, ← hg, CommHopfAlgCat.quotientPointsHom_apply_apply]
      simp only [ρ, hinclude, ← basePointsRepresentation_corestrict, basePointsRepresentation_apply,
        endOfPoint_tmul, hvc]
      simp
    let χ := (ρ.comp N.subtype).unitHomOfJointEigenvector (fun x ↦ x.val.ofConv c) v hv hmem
    have hχ : v ∈ ⨅ x : N, (ρ x).eigenspace (χ x) :=
      (Submodule.mem_iInf _).mpr fun x ↦ by
        have hχx : (χ x : k) = x.val.ofConv c :=
          MonoidHom.unitHomOfJointEigenvector_apply _ _ _ _ _ x
        rw [hχx]
        exact hmem x
    exact hasNonzeroWeightVector_of_nonzeroJointWeight_commutator
      ⟨χ, (Submodule.ne_bot_iff _).mpr ⟨v, hχ, hv⟩⟩

/-- **Lie--Kolchin, weight-vector form.** If the rational points of a reduced connected affine
group of finite type over an algebraically closed field form a solvable group, every nonzero
finite-dimensional representation has a nonzero weight vector: a line on which the group acts
through a character. -/
theorem hasNonzeroWeightVector_of_isSolvable
    [FiniteDimensional k M] [Nontrivial M] [ConnectedSpace (PrimeSpectrum H)]
    [Group.IsSolvable (WithConv (H →ₐ[k] k))] :
    HasNonzeroWeightVector k H M := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := WithConv (H →ₐ[k] k))
  exact hasNonzeroWeightVector_of_derivedSeries_eq_bot n H hn M

/-- **Lie--Kolchin, geometric weight-vector form.** Over an algebraically closed field, every
nonzero finite-dimensional representation of a reduced, geometrically connected, geometrically
solvable affine group of finite type has a nonzero weight vector. -/
theorem hasNonzeroWeightVector_of_geometricallySolvable
    [FiniteDimensional k M] [Nontrivial M]
    (hconn : geometricallyConnectedCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k H))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k H)) :
    HasNonzeroWeightVector k H M := by
  let _ : ConnectedSpace (PrimeSpectrum H) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k _).mp hconn
  let _ : Group.IsSolvable (WithConv (H →ₐ[k] AlgebraicClosure k)) :=
    (geometricallySolvablePointsCommHopfAlgProperty_iff k _).mp hsolv
  let φ : k →ₐ[k] AlgebraicClosure k := Algebra.ofId k (AlgebraicClosure k)
  let _ : Group.IsSolvable (WithConv (H →ₐ[k] k)) :=
    Group.isSolvable_of_isSolvable_injective (AlgHom.mapValue_injective φ.injective)
  exact hasNonzeroWeightVector_of_isSolvable

/-- **The Lie--Kolchin theorem.** If the rational points of a reduced connected affine group of
finite type over an algebraically closed field form a solvable group, every finite-dimensional
representation admits a basis in which its coefficient matrix is upper triangular, with
characters on the diagonal. -/
theorem exists_basis_coefficientMatrix_isUpperTriangular_of_isSolvable
    [FiniteDimensional k M] [ConnectedSpace (PrimeSpectrum H)]
    [Group.IsSolvable (WithConv (H →ₐ[k] k))] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
      (coefficientMatrix (C := H) b).IsUpperTriangular ∧
        ∀ i, IsGroupLikeElem k (coefficientMatrix (C := H) b i i) :=
  exists_basis_coefficientMatrix_isUpperTriangular_of_weight_vectors
    fun _ _ _ _ _ _ ↦ hasNonzeroWeightVector_of_isSolvable

/-- **Lie--Kolchin with a prescribed first line.** A one-dimensional subcomodule of a
finite-dimensional representation of a reduced connected solvable affine group can be the
first line of an upper-triangular basis. The remaining basis vectors lift an upper-triangular
basis of the quotient by that line. -/
theorem exists_basis_coefficientMatrix_isUpperTriangular_first_span_of_isSolvable
    [FiniteDimensional k M] [ConnectedSpace (PrimeSpectrum H)]
    [Group.IsSolvable (WithConv (H →ₐ[k] k))]
    (L : Subcomodule k H M) (hL : Module.finrank k L = 1) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (1 + n)) k M),
      (coefficientMatrix (C := H) b).IsUpperTriangular ∧ k ∙ b 0 = L.toSubmodule := by
  let : AddCommGroup L := Module.addCommMonoidToAddCommGroup k
  let bL : Module.Basis (Fin 1) k L := Module.basisUnique (Fin 1) hL
  obtain ⟨n, bQ, hQ, -⟩ :=
    exists_basis_coefficientMatrix_isUpperTriangular_of_isSolvable
      (k := k) (H := H) (M := M ⧸ L.toSubmodule)
  refine ⟨n, extensionBasis L bL bQ,
    coefficientMatrix_extensionBasis_isUpperTriangular L bL bQ ?_ hQ, ?_⟩
  · intro i j hji
    simp only [Fin.fin_one_eq_zero, lt_self_iff_false] at hji
  · have hzero : (0 : Fin (1 + n)) = Fin.castAdd n (0 : Fin 1) := rfl
    rw [hzero, extensionBasis_castAdd]
    apply (eq_span_singleton_of_mem_of_finrank_eq_one
      ((Subcomodule.finrank_toSubmodule L).trans hL) (bL 0).property ?_).symm
    exact fun h ↦ bL.ne_zero 0 (Subtype.ext h)

/-- A nonzero vector in a representation of a reduced connected solvable affine group
has a group-like matrix coefficient, hence one invertible on the whole group scheme. -/
theorem exists_isGroupLikeElem_matrixCoefficient_of_isSolvable
    [FiniteDimensional k M] [ConnectedSpace (PrimeSpectrum H)]
    [Group.IsSolvable (WithConv (H →ₐ[k] k))] {m : M} (hm : m ≠ 0) :
    ∃ φ : Module.Dual k M, IsGroupLikeElem k (matrixCoefficient (C := H) φ m) := by
  obtain ⟨n, b, hb, hdiag⟩ :=
    exists_basis_coefficientMatrix_isUpperTriangular_of_isSolvable (k := k) (H := H) (M := M)
  exact b.exists_isGroupLikeElem_matrixCoefficient_of_isUpperTriangular hb hdiag hm

/-- **The Lie--Kolchin theorem for the geometric object properties.** Over an algebraically
closed field, every finite-dimensional representation of a reduced, geometrically connected,
geometrically solvable affine group of finite type admits a basis in which its coefficient
matrix is upper triangular, with characters on the diagonal.

These are the connectedness and solvability conditions in the definition of a Borel
candidate. -/
theorem exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallySolvable
    [FiniteDimensional k M]
    (hconn : geometricallyConnectedCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k H))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k H)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
      (coefficientMatrix (C := H) b).IsUpperTriangular ∧
        ∀ i, IsGroupLikeElem k (coefficientMatrix (C := H) b i i) := by
  exact exists_basis_coefficientMatrix_isUpperTriangular_of_weight_vectors
    fun _ _ _ _ _ _ ↦ hasNonzeroWeightVector_of_geometricallySolvable hconn hsolv

/-- **Lie--Kolchin modulo a subrepresentation.** For subrepresentations `N < O` of a
finite-dimensional representation of a reduced connected solvable affine group, some `v ∈ O`
outside `N` is a weight vector modulo `N`: every rational point moves `v` to a multiple of `v`
modulo `N`, through a group-like weight. It lifts a weight vector of `O / N`. -/
theorem exists_weightVector_mod_of_isSolvable
    [FiniteDimensional k M] [ConnectedSpace (PrimeSpectrum H)]
    [Group.IsSolvable (WithConv (H →ₐ[k] k))] (N O : Subcomodule k H M)
    (hNO : N.toSubmodule < O.toSubmodule) :
    ∃ v ∈ O, v ∉ N ∧ ∃ c : H, IsGroupLikeElem k c ∧ ∀ g : WithConv (H →ₐ[k] k),
      basePointsRepresentation (H := H) M g v - g.ofConv c • v ∈ N := by
  have : Module.Finite k O := O.finite
  let K := N.comap O.subtype
  have hK : K.toSubmodule ≠ ⊤ := by
    intro h
    obtain ⟨x, hxO, hxN⟩ := IsConcreteLE.exists_of_lt hNO
    have hx : (⟨x, hxO⟩ : O) ∈ K.toSubmodule := h ▸ Submodule.mem_top
    exact hxN (by simpa only [K, Subcomodule.mem_toSubmodule, Subcomodule.mem_comap,
      Subcomodule.subtype_apply] using hx)
  have : Nontrivial (O ⧸ K.toSubmodule) := Submodule.Quotient.nontrivial_iff.mpr hK
  obtain ⟨q, c, hq, hc, hcoact⟩ :=
    (hasNonzeroWeightVector_iff (k := k) (C := H)).mp
      (hasNonzeroWeightVector_of_isSolvable (k := k) (H := H) (M := O ⧸ K.toSubmodule))
  obtain ⟨v, rfl⟩ := K.mkQ_surjective q
  refine ⟨v, v.property, fun hvN ↦ hq ((K.mkQ_eq_zero_iff v).mpr ?_), c, hc, fun g ↦ ?_⟩
  · simpa only [K, Subcomodule.mem_comap, Subcomodule.subtype_apply] using hvN
  have hw : K.mkQ v ∈ GroupLike.weightSpace (M := O ⧸ K.toSubmodule) ⟨c, hc⟩ :=
    GroupLike.mem_weightSpace.mpr hcoact
  have e : K.mkQ (basePointsRepresentation (H := H) O g v) = g.ofConv c • K.mkQ v := by
    rw [Hom.map_basePointsRepresentation, basePointsRepresentation_apply_of_mem_weightSpace g hw]
  rw [K.mkQ_apply, K.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at e
  have hmem : basePointsRepresentation (H := H) O g v - g.ofConv c • v ∈ K := by
    simpa only [Subcomodule.mem_toSubmodule] using e
  simpa only [K, Subcomodule.mem_comap, Subcomodule.subtype_apply, AddSubgroupClass.coe_sub,
    SetLike.val_smul, Subcomodule.coe_basePointsRepresentation] using hmem

end Comodule

end

end TauCeti
