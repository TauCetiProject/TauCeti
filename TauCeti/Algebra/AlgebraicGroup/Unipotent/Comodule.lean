/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Triangular
import TauCeti.Algebra.Coalgebra.Subcomodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# Unipotent affine groups: the comodule definition

An affine group `G` over a field `k`, with coordinate Hopf algebra `H`, is unipotent when every
nonzero representation of `G` has a nonzero fixed vector, that is, every nonzero `H`-comodule `M`
contains some `v ≠ 0` with coaction `v ↦ v ⊗ 1` (Milne, *Algebraic Groups*, 6.45, p. 135). The
object property `TauCeti.unipotentCommHopfAlgProperty` asks this of the finite-dimensional
comodules in the universe of `k`; this is equivalent to the condition on all comodules in all
universes (`unipotentCommHopfAlgProperty.hasNonzeroFixedVector`), since a nonzero vector lies in a
finite-dimensional subcomodule. Unlike the geometric-point criterion
`TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty`, this definition sees the infinitesimal
structure of nonreduced groups. The property is closed under isomorphisms of commutative Hopf
algebras, by corestricting comodules along the inverse isomorphism.

Equivalently, every finite-dimensional representation has a basis in which its coefficient matrix
is upper unitriangular (`unipotentCommHopfAlgProperty_iff_forall_exists_basis`; the forward
direction, for comodules in every universe, is
`unipotentCommHopfAlgProperty.exists_basis_coefficientMatrix_isUpperUnitriangular`). So every
point of `G`, with values in any commutative `k`-algebra, is a unipotent element
(`unipotentCommHopfAlgProperty.isUnipotentPoint`), and dually to the fixed vector every nonzero
finite-dimensional representation has a nonzero invariant linear functional, the last coordinate
in such a basis
(`unipotentCommHopfAlgProperty.exists_dual_ne_zero_matrixCoefficient_eq_smul_one`). Over an
algebraically closed field, for a reduced finite-type `H`, the converse holds by Kolchin's
theorem, so there the comodule and geometric-point definitions agree
(`unipotentCommHopfAlgProperty_iff_geometricallyUnipotentPoints`).

A group-like element `c ≠ 1` of `H`, that is, a nontrivial character of `G`, rules out
unipotence: the line of `c` in the regular representation does not contain `1`
(`not_unipotentCommHopfAlgProperty_of_isGroupLikeElem`), so the only character of a unipotent group
is trivial (`unipotentCommHopfAlgProperty.eq_one_of_isGroupLikeElem`).

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty`: unipotence of an affine group, by fixed vectors.
* `TauCeti.unipotentCommHopfAlgProperty.hasNonzeroFixedVector`: every nonzero comodule, in any
  universe and of any dimension, has a nonzero fixed vector.
* `TauCeti.unipotentCommHopfAlgProperty.exists_mem_ne_zero_lTensor_coact_eq_tmul_one`: a nonzero
  subrepresentation of a representation of a larger group contains a nonzero vector fixed by a
  unipotent subgroup.
* `TauCeti.unipotentCommHopfAlgProperty.one_mem_of_ne_bot`: a nonzero subrepresentation of the
  regular representation of a unipotent group contains the constant functions.
* `TauCeti.unipotentCommHopfAlgProperty.exists_basis_coefficientMatrix_isUpperUnitriangular`:
  upper-unitriangular bases of finite-dimensional comodules.
* `TauCeti.unipotentCommHopfAlgProperty.exists_isUpperUnitriangular_coordinateBialgHom_surjective`:
  a unipotent group of finite type has a faithful upper-unitriangular representation.
* `TauCeti.unipotentCommHopfAlgProperty.exists_dual_ne_zero_matrixCoefficient_eq_smul_one`
  and
  `TauCeti.unipotentCommHopfAlgProperty.exists_dual_ne_zero_map_matrixCoefficient_eq_smul_one`:
  a nonzero finite-dimensional representation has a nonzero invariant linear functional, also for
  a unipotent subgroup of a larger group.
* `TauCeti.unipotentCommHopfAlgProperty_iff_forall_exists_basis`: unipotence is equivalent to
  every finite-dimensional representation being upper unitriangular in some basis.
* `TauCeti.unipotentCommHopfAlgProperty.isUnipotentPoint`: every point of a unipotent group is
  unipotent.
* `TauCeti.unipotentCommHopfAlgProperty_iff_geometricallyUnipotentPoints`: over an algebraically
  closed field, for reduced finite-type groups, the two definitions agree.
* `TauCeti.not_unipotentCommHopfAlgProperty_of_isGroupLikeElem`: a nontrivial character excludes
  unipotence.
* `TauCeti.unipotentCommHopfAlgProperty.eq_one_of_isGroupLikeElem`: the only character of a
  unipotent group is trivial.
* `TauCeti.unipotentCommHopfAlgProperty.injective_of_forall_mem_fixedSubcomodule`: a morphism is
  injective if it is injective on the fixed vectors.

## References

* J. S. Milne, *Algebraic Groups* (2017), 6.45, p. 135, and Proposition 14.3, p. 280.
-/

public section

open scoped TensorProduct

namespace TauCeti

open Comodule

universe u v w

noncomputable section

/-- **Unipotent affine groups.** A commutative Hopf algebra `H` over a field `k` is unipotent when
every nonzero finite-dimensional `H`-comodule has a nonzero fixed vector `v`, with coaction
`v ↦ v ⊗ 1`. The comodules range over the universe of `k`;
`unipotentCommHopfAlgProperty.hasNonzeroFixedVector` gives every nonzero comodule in every
universe. -/
def unipotentCommHopfAlgProperty (k : Type u) [Field k] :
    CategoryTheory.ObjectProperty (CommHopfAlgCat.{v} k) :=
  fun H ↦ ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M]
    [Nontrivial M], HasNonzeroFixedVector k H M

/-- Membership in `unipotentCommHopfAlgProperty`. -/
@[simp]
theorem unipotentCommHopfAlgProperty_iff (k : Type u) [Field k] (H : CommHopfAlgCat.{v} k) :
    unipotentCommHopfAlgProperty k H ↔
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M]
        [Nontrivial M], HasNonzeroFixedVector k H M :=
  Iff.rfl

/-- Unipotence is invariant under isomorphisms of commutative Hopf algebras: corestrict a comodule
along the inverse isomorphism. -/
instance (k : Type u) [Field k] :
    (unipotentCommHopfAlgProperty k :
      CategoryTheory.ObjectProperty (CommHopfAlgCat.{v} k)).IsClosedUnderIsomorphisms where
  of_iso {H K} e hH M _ _ _ _ _ := by
    let e' : H ≃ₐc[k] K := CommHopfAlgCat.ofIso e
    let _ : Comodule k H M := Corestrict e'.symm.toBialgHom.toCoalgHom
    obtain ⟨v, hv, hvc⟩ := hasNonzeroFixedVector_iff.mp (hH M)
    refine hasNonzeroFixedVector_iff.mpr ⟨v, hv, ?_⟩
    have hid : e'.toBialgHom.toCoalgHom.comp e'.symm.toBialgHom.toCoalgHom = CoalgHom.id k K := by
      ext; simp
    have h := congrArg (TensorProduct.map LinearMap.id e'.toBialgHom.toCoalgHom.toLinearMap) hvc
    rw [← LinearMap.congr_fun (corestrictCoact_id (R := k) (M := M)) v, ← hid,
      corestrictCoact_comp]
    simpa using h

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]

namespace unipotentCommHopfAlgProperty

variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- A nonzero finite-dimensional comodule over a unipotent group, in any universe, has a nonzero
fixed vector: transport it to coordinates `Fin n → k`. -/
private theorem hasNonzeroFixedVector_of_finiteDimensional {M : Type w} [AddCommGroup M]
    [Module k M] [Comodule k H M] [FiniteDimensional k M] [Nontrivial M] :
    HasNonzeroFixedVector k H M := by
  let e : M ≃ₗ[k] (Fin (Module.finrank k M) → k) := (Module.finBasis k M).equivFun
  let _ : Comodule k H (Fin (Module.finrank k M) → k) := Comodule.Transport e
  have : Nontrivial (Fin (Module.finrank k M) → k) := e.injective.nontrivial
  exact hasNonzeroFixedVector_of_injective (transportInvHom e) (transportInvHom_injective e)
    (hH (Fin (Module.finrank k M) → k))

/-- **Every nonzero representation of a unipotent group has a nonzero fixed vector**, in any
universe and of any dimension: a nonzero vector lies in a finite-dimensional subcomodule. -/
theorem hasNonzeroFixedVector {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]
    [Nontrivial M] : HasNonzeroFixedVector k H M :=
  hasNonzeroFixedVector_of_forall_subcomodule fun _ _ _ ↦
    hasNonzeroFixedVector_of_finiteDimensional hH

/-- **A nonzero subrepresentation contains a nonzero vector fixed by a unipotent subgroup.** Let
`M` be a representation of an affine group `G = Spec C` over a field, and let the unipotent group
`U = Spec H` map to `G` through a coalgebra morphism `g : C →ₗc[k] H`. Every nonzero subcomodule
`W` of `M` contains a nonzero vector `v` fixed by `U`: its coaction restricted to `H` is
`v ⊗ 1`. -/
theorem exists_mem_ne_zero_lTensor_coact_eq_tmul_one {C : Type*} [AddCommGroup C] [Module k C]
    [Coalgebra k C] {M : Type w} [AddCommGroup M] [Module k M] [Comodule k C M]
    (g : C →ₗc[k] H) {W : Subcomodule k C M} (hW : W ≠ ⊥) :
    ∃ v ∈ W, v ≠ 0 ∧ (g : C →ₗ[k] H).lTensor M (coact (R := k) (C := C) (M := M) v) =
      v ⊗ₜ[k] (1 : H) := by
  obtain ⟨v, hvW, hv⟩ := Subcomodule.ne_bot_iff.mp hW
  have : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, fun h ↦ hv (congrArg Subtype.val h)⟩⟩
  let _ : Comodule k H W := Corestrict g
  obtain ⟨n, hn, hnc⟩ := hasNonzeroFixedVector_iff.mp (hH.hasNonzeroFixedVector (M := W))
  exact ⟨n, n.property, fun h ↦ hn (Subtype.ext h), W.map_id_coact_coe_eq_tmul_one g hnc⟩

/-- **Every nonzero subrepresentation of the regular representation of a unipotent group contains
the constant functions**: a nonzero subcomodule of `H` contains `1`. -/
theorem one_mem_of_ne_bot {W : Subcomodule k H H} (hW : W ≠ ⊥) : (1 : H) ∈ W := by
  obtain ⟨v, hvW, hv, hvc⟩ := hH.exists_mem_ne_zero_lTensor_coact_eq_tmul_one (.id k H) hW
  have hv1 : v = Coalgebra.counit (R := k) v • (1 : H) :=
    Coalgebra.eq_counit_smul_of_comul_eq_tmul (by simpa using hvc)
  have hv0 : Coalgebra.counit (R := k) v ≠ 0 := fun h ↦ hv (by rw [hv1, h, zero_smul])
  rw [hv1] at hvW
  exact (W.toSubmodule.smul_mem_iff hv0).mp hvW

/-- **Every finite-dimensional representation of a unipotent group is unipotent**: it has a basis
in which its coefficient matrix is upper unitriangular. -/
theorem exists_basis_coefficientMatrix_isUpperUnitriangular {M : Type w} [AddCommGroup M]
    [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
      (coefficientMatrix (C := H) b).IsUpperUnitriangular :=
  exists_basis_coefficientMatrix_isUpperUnitriangular_of_fixed_vectors fun _ _ _ _ _ _ ↦
    hasNonzeroFixedVector_of_finiteDimensional hH

/-- **A unipotent group of finite type has a faithful upper-unitriangular representation**: a
finite-dimensional subcomodule of the regular comodule and a basis for which the coefficient matrix
is upper unitriangular and the coordinate morphism `O(GLₙ) → H` is surjective. -/
theorem exists_isUpperUnitriangular_coordinateBialgHom_surjective [Algebra.FiniteType k H] :
    ∃ (M : Subcomodule k H H) (n : ℕ) (b : Module.Basis (Fin n) k M),
      (coefficientMatrix (C := H) b).IsUpperUnitriangular ∧
        Function.Surjective (coordinateBialgHom (H := H) b) :=
  exists_isUpperUnitriangular_coordinateBialgHom_surjective_of_fixed_vectors fun _ _ _ _ _ _ ↦
    hasNonzeroFixedVector_of_finiteDimensional hH

/-- **Every nonzero finite-dimensional representation of a unipotent group has a nonzero invariant
linear functional**: a functional `φ ≠ 0` all of whose matrix coefficients `g ↦ φ(g m)` are the
constant functions `φ(m)`. In a basis with upper unitriangular coefficient matrix, the last
coordinate is such a functional. -/
theorem exists_dual_ne_zero_matrixCoefficient_eq_smul_one {M : Type w} [AddCommGroup M]
    [Module k M] [Comodule k H M] [FiniteDimensional k M] [Nontrivial M] :
    ∃ φ : Module.Dual k M, φ ≠ 0 ∧ ∀ m, matrixCoefficient (C := H) φ m = φ m • (1 : H) := by
  obtain ⟨n, b, hb⟩ := exists_basis_coefficientMatrix_isUpperUnitriangular hH (M := M)
  obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
    subst h
    exact not_subsingleton M b.repr.toEquiv.subsingleton
  refine ⟨b.coord (Fin.last n), fun h ↦ ?_, fun m ↦ ?_⟩
  · simpa using LinearMap.congr_fun h (b (Fin.last n))
  · rw [b.matrixCoefficient_coord_eq_smul_diagonal_of_isUpperTriangular hb.isUpperTriangular m
      (Fin.last n) fun j hj ↦ absurd hj (Fin.le_last j).not_gt, hb.apply_diag,
      Module.Basis.coord_apply]

/-- **Every nonzero finite-dimensional representation has a nonzero linear functional invariant
under a unipotent subgroup.** Let `f : C → H` be a morphism of coalgebras into the coordinate ring
of a unipotent group. A nonzero finite-dimensional `C`-comodule has a functional `φ ≠ 0` all of
whose matrix coefficients restrict along `f` to the constant functions `φ(m)`. -/
theorem exists_dual_ne_zero_map_matrixCoefficient_eq_smul_one {C : Type*} [AddCommMonoid C]
    [Module k C] [Coalgebra k C] (f : C →ₗc[k] H) {M : Type w} [AddCommGroup M] [Module k M]
    [Comodule k C M] [FiniteDimensional k M] [Nontrivial M] :
    ∃ φ : Module.Dual k M, φ ≠ 0 ∧ ∀ m, f (matrixCoefficient (C := C) φ m) = φ m • (1 : H) := by
  let _ : Comodule k H M := Corestrict f
  obtain ⟨φ, hφ, h⟩ := exists_dual_ne_zero_matrixCoefficient_eq_smul_one hH (M := M)
  exact ⟨φ, hφ, fun m ↦ by rw [← f.matrixCoefficient_corestrict, h]⟩

/-- **Every point of a unipotent group is unipotent**, with values in any commutative
`k`-algebra: in an upper-unitriangular basis of a finite-dimensional comodule the point acts by
an upper-unitriangular matrix. -/
theorem isUnipotentPoint {K : Type w} [CommRing K] [Algebra k K] (g : WithConv (H →ₐ[k] K)) :
    HopfAlgebra.IsUnipotentPoint g := by
  rw [HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one]
  intro M
  obtain ⟨n, b, hb⟩ := exists_basis_coefficientMatrix_isUpperUnitriangular hH (M := M)
  exact isNilpotent_endOfPoint_sub_one_of_isUpperUnitriangular b g.ofConv (hb.map g.ofConv)

/-- A unipotent group has only unipotent geometric points. -/
theorem geometricallyUnipotentPoints :
    geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k H) :=
  (geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mpr fun g ↦ isUnipotentPoint hH g

/-- A morphism of representations of a unipotent group is injective if it is injective on the fixed
vectors. -/
theorem injective_of_forall_mem_fixedSubcomodule {M N : Type*} [AddCommGroup M] [Module k M]
    [Comodule k H M] [AddCommGroup N] [Module k N] [Comodule k H N] (f : Hom k H M N)
    (hf : ∀ m ∈ fixedSubcomodule k H M, f m = 0 → m = 0) : Function.Injective f := by
  by_contra h
  have hker : f.ker ≠ ⊥ := by
    rw [Ne, ← Subcomodule.toSubmodule_eq_bot, Hom.ker_toSubmodule, LinearMap.ker_eq_bot]
    exact h
  obtain ⟨m, hm, hm₀, hfix⟩ := hH.exists_mem_ne_zero_lTensor_coact_eq_tmul_one
    (CoalgHom.id k H) hker
  exact hm₀ (hf m (mem_fixedSubcomodule.mpr (by simpa using hfix)) (by simpa using hm))

end unipotentCommHopfAlgProperty

/-- **Unitriangular representations make a group unipotent**: if every finite-dimensional
comodule in the universe of `k` has a basis in which its coefficient matrix is upper
unitriangular, then `H` is unipotent. The first basis vector of a nonzero comodule is fixed, since
the first column of an upper-unitriangular matrix is `(1, 0, …, 0)`. -/
theorem unipotentCommHopfAlgProperty_of_forall_exists_basis
    (h : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M],
      ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
        (coefficientMatrix (C := H) b).IsUpperUnitriangular) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) := fun M _ _ _ _ _ ↦ by
  obtain ⟨n, b, hb⟩ := h M
  obtain ⟨i₀⟩ := b.index_nonempty
  let z : Fin n := ⟨0, i₀.pos⟩
  refine (hasNonzeroFixedVector_iff (k := k)).mpr ⟨b z, b.ne_zero z, ?_⟩
  rw [coact_basis_eq_sum_coefficientMatrix, Finset.sum_eq_single z, hb.apply_diag]
  · intro i _ hi
    have hzi : z < i := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0))
    rw [((Matrix.isUpperUnitriangular_iff _).mp hb).1 hzi, TensorProduct.tmul_zero]
  · simp

/-- **Unipotence by unitriangular representations**: `H` is unipotent exactly when every
finite-dimensional comodule in the universe of `k` has a basis in which its coefficient matrix is
upper unitriangular. -/
theorem unipotentCommHopfAlgProperty_iff_forall_exists_basis :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M],
        ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
          (coefficientMatrix (C := H) b).IsUpperUnitriangular :=
  ⟨fun hH _ _ _ _ _ ↦ hH.exists_basis_coefficientMatrix_isUpperUnitriangular,
    unipotentCommHopfAlgProperty_of_forall_exists_basis⟩

/-- **Kolchin's criterion**: over an algebraically closed field, a reduced finite-type affine group
whose rational points are all unipotent is unipotent. -/
theorem unipotentCommHopfAlgProperty_of_forall_isUnipotentPoint [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H]
    (hH : ∀ g : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint g) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) :=
  fun _ _ _ _ _ _ ↦ hasNonzeroFixedVector_of_forall_isUnipotentPoint hH

/-- Over an algebraically closed field, for reduced finite-type affine groups, the comodule
definition of unipotence agrees with the geometric-point criterion. -/
theorem unipotentCommHopfAlgProperty_iff_geometricallyUnipotentPoints [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H] :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) ↔
      geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k H) :=
  ⟨unipotentCommHopfAlgProperty.geometricallyUnipotentPoints, fun h ↦
    unipotentCommHopfAlgProperty_of_forall_isUnipotentPoint
      (geometricallyUnipotentPointsCommHopfAlgProperty.forall_isUnipotentPoint h)⟩

/-- **A unipotent group has no nontrivial characters**: its only group-like element is `1`. -/
theorem unipotentCommHopfAlgProperty.eq_one_of_isGroupLikeElem
    (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H)) {c : H}
    (hc : IsGroupLikeElem k c) : c = 1 := by
  -- The line of `c` is a subcomodule of `H`, so it contains `1`.
  -- The element of `H` underlying `g` is `c` by definition.
  let g : GroupLike k H := ⟨c, hc⟩
  have hW : (Subcoalgebra.groupLikeSpan g).toRegularSubcomodule ≠ ⊥ := Subcomodule.ne_bot_iff.mpr
    ⟨c, Subcoalgebra.mem_toRegularSubcomodule.mpr (Subcoalgebra.groupLike_mem_groupLikeSpan g),
      hc.ne_zero⟩
  obtain ⟨a, ha⟩ : ∃ a : k, a • c = 1 := Subcoalgebra.mem_groupLikeSpan.mp
    (Subcoalgebra.mem_toRegularSubcomodule.mp (hH.one_mem_of_ne_bot hW))
  have ha1 : a = 1 := by simpa [hc.counit_eq_one] using congrArg (Coalgebra.counit (R := k)) ha
  rwa [ha1, one_smul] at ha

/-- **A nontrivial character excludes unipotence.** If `H` has a group-like element `c ≠ 1`, then
`H` is not unipotent. -/
theorem not_unipotentCommHopfAlgProperty_of_isGroupLikeElem {c : H} (hc : IsGroupLikeElem k c)
    (hc1 : c ≠ 1) : ¬ unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) :=
  fun hH ↦ hc1 (hH.eq_one_of_isGroupLikeElem hc)

end

end TauCeti
