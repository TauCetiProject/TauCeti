/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Nakayama
public import TauCeti.RingTheory.Ideal.Extended
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Coefficient matrices modulo an extended ideal

Let `A` be an `R`-algebra with a finite basis `b`, and let `φ : V →ₗ[R] A` be a linear map from a
module with a finite basis `v`. The coefficient matrix of `φ` is Mathlib's
`LinearMap.toMatrix v b φ`, with rows indexed by the basis of `A`: its entry at `(i, j)` is the
coordinate `b.repr (φ (v j)) i`. The coordinate `i` of `φ (∑ j, x j • v j)` is the `i`-th row of
this matrix applied to `x` (`LinearMap.toMatrix_mulVec_eq_repr`), and since membership in an
extended ideal `J A` is read off the coordinates (`Ideal.mem_map_algebraMap_iff` with
`Module.Basis.mem_smul_top_iff`), the value `φ (∑ j, x j • v j)` lies in `J A` exactly when every
row applied to `x` lies in `J`.

For a commutative `A` and an arbitrary ideal `J` of `R`, the quotient `A ⧸ J A` is free over
`R ⧸ J` on the classes of the basis vectors (`Module.Basis.quotient`): this is the base change of
`b` to `R ⧸ J`, transported along `(R ⧸ J) ⊗[R] A ≃ A ⧸ J A`. The coordinates of the class of `x`
are the classes of the coordinates of `x`, so the coefficient matrix of a reduction of `φ` is the
entrywise reduction of the coefficient matrix of `φ`. At the maximal ideal of a local ring this
basis is Mathlib's `IsLocalRing.basisQuotient`.

The coordinate map `A → ι → R` is not a ring homomorphism, so none of this computes the
determinant of an `A`-valued matrix coordinatewise.

## Main definitions

* `Module.Basis.quotientEquiv`: coordinates modulo an extended ideal in an algebra that may
  be noncommutative, as a linear equivalence over the original scalar ring.
* `Module.Basis.quotient`: the basis of `A ⧸ J A` over `R ⧸ J` given by the classes of a basis of
  `A` over `R`.

## Main results

* `LinearMap.apply_sum_smul_mem_map_algebraMap_iff`: `φ (∑ j, x j • v j) ∈ J A` exactly when every
  row of the coefficient matrix applied to `x` lies in `J`.
* `LinearMap.range_le_smul_top_iff_forall_toMatrix_mem`: a linear map between modules with finite
  bases takes values in `J M` exactly when its coefficient matrix has entries in `J`.
* `Module.Basis.notMem_span_algebraMap_of_repr_eq_one`: an element with a coordinate equal to `1`
  is not a multiple of the image of a nonunit scalar.
* `Module.Basis.mem_span_algebraMap_iff`: an element is a multiple of the image of `r` exactly when
  `r` divides each of its coordinates.
* `Module.Basis.quotient_repr_mk`: the coordinates of a class are the classes of the coordinates.
* `Module.Basis.quotientEquiv_symm_single_mk`: a single residue coordinate represents a scalar
  multiple of a basis vector, including in noncommutative algebras.
* `Module.Basis.linearIndependent_mk_smul_top`: for a module `M` with a basis, not necessarily
  an algebra, the classes of the basis vectors are linearly independent over `R ⧸ J` in
  `M ⧸ J M`.
* `Module.Basis.span_mk_smul_top`: the classes of the basis vectors span `M ⧸ J M` over
  `R ⧸ J`.
* `Module.Free.quotientSMulTop`: hence `M ⧸ J M` is free over `R ⧸ J` when `M` is free over
  `R`.
* `Submodule.Quotient.mk_linearCombination_eq_linearCombination_mapRange`: reducing a linear
  combination modulo `J M` gives the combination over `R ⧸ J` of the reductions, with the
  coefficients reduced modulo `J`.
* `Module.Basis.liftOfLeJacobson`: conversely, for `J` in the Jacobson radical and `M` finite free,
  lifts to `M` of a basis of `M ⧸ J M` over `R ⧸ J` form a basis of `M`.
* `LinearMap.toMatrix_quotient`: the coefficient matrix of a reduction of `φ` is the entrywise
  reduction of the coefficient matrix of `φ`.

## References

* H. Matsumura, *Commutative Ring Theory*, Chapter 1, §2 (the module `M ⧸ J M ≅ (R ⧸ J) ⊗ M` and
  base change of free modules).
-/

public section

open Module Matrix

variable {R A V ι κ : Type*}

namespace LinearMap

section Coordinates

variable [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V] [Module R V]
  [Fintype κ] [DecidableEq κ] [Finite ι]

/-- **Extended-ideal membership through the coefficient matrix.** For an ideal `J` of `R`, the
value `φ (∑ j, x j • v j)` lies in the extended ideal `J A` exactly when every row of the
coefficient matrix `LinearMap.toMatrix v b φ` applied to `x` lies in `J`. -/
theorem apply_sum_smul_mem_map_algebraMap_iff (v : Basis κ R V) (b : Basis ι R A)
    (φ : V →ₗ[R] A) (J : Ideal R) (x : κ → R) :
    φ (∑ j, x j • v j) ∈ J.map (algebraMap R A) ↔ ∀ i, (toMatrix v b φ *ᵥ x) i ∈ J := by
  rw [Ideal.mem_map_algebraMap_iff, b.mem_smul_top_iff, toMatrix_mulVec_eq_repr]

/-- **Values in `J M` through the coefficient matrix.** For bases `v` of `V` and `b` of `M` and an
ideal `J` of `R`, a linear map `φ : V →ₗ[R] M` takes values in `J M` exactly when every entry of
its coefficient matrix `LinearMap.toMatrix v b φ` lies in `J`. -/
theorem range_le_smul_top_iff_forall_toMatrix_mem {M : Type*} [AddCommMonoid M] [Module R M]
    (v : Basis κ R V) (b : Basis ι R M) (φ : V →ₗ[R] M) (J : Ideal R) :
    range φ ≤ J • (⊤ : Submodule R M) ↔ ∀ i j, toMatrix v b φ i j ∈ J := by
  rw [range_eq_map, ← v.span_eq, Submodule.map_span, Submodule.span_le, ← Set.range_comp,
    Set.range_subset_iff]
  simp only [Function.comp_apply, SetLike.mem_coe, b.mem_smul_top_iff, toMatrix_apply]
  exact forall_comm

end Coordinates

end LinearMap

namespace Module.Basis

section QuotientEquiv

variable [CommRing R] [Ring A] [Algebra R A]

/-- Coordinates modulo an extended scalar ideal are finitely supported families of scalar
residue classes. The algebra need not be commutative, and the equivalence is linear over `R`. -/
noncomputable def quotientEquiv (b : Basis ι R A) (J : Ideal R) :
    (A ⧸ J.map (algebraMap R A)) ≃ₗ[R] (ι →₀ R ⧸ J) :=
  (Submodule.quotEquivOfEqRestrictScalars (J • (⊤ : Submodule R A))
      (J.map (algebraMap R A)) (Ideal.smul_top_eq_restrictScalars_map J)).symm ≪≫ₗ
    (TensorProduct.quotTensorEquivQuotSMul A J).symm ≪≫ₗ
      (b.baseChange (R ⧸ J)).repr.restrictScalars R

/-- The quotient coordinates of a representative are its original coordinates reduced
modulo the scalar ideal. -/
@[simp]
theorem quotientEquiv_mk (b : Basis ι R A) (J : Ideal R) (x : A) (i : ι) :
    b.quotientEquiv J (Ideal.Quotient.mk _ x) i =
      Ideal.Quotient.mk J (b.repr x i) := by
  simp only [quotientEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  rw [← Ideal.Quotient.mk_eq_mk, Submodule.quotEquivOfEqRestrictScalars_symm_mk
      (J • (⊤ : Submodule R A))
      (J.map (algebraMap R A)) (Ideal.smul_top_eq_restrictScalars_map J) x,
    TensorProduct.quotTensorEquivQuotSMul_symm_mk, baseChange_repr_tmul]
  simp [Algebra.smul_def]

/-- A single residue coefficient corresponds to the class of the scalar multiple of its
basis vector, also when the algebra is noncommutative. -/
@[simp↓]
theorem quotientEquiv_symm_single_mk (b : Basis ι R A) (J : Ideal R) (i : ι) (r : R) :
    (b.quotientEquiv J).symm (Finsupp.single i (Ideal.Quotient.mk J r)) =
      Ideal.Quotient.mk _ (r • b i) := by
  classical
  apply (b.quotientEquiv J).injective
  ext j
  by_cases h : i = j <;> simp [h]

/-- Reduction along an inclusion of scalar ideals reduces each coordinate by the scalar
quotient map. -/
@[simp]
theorem quotientEquiv_factor (b : Basis ι R A) {J K : Ideal R} (h : J ≤ K)
    (x : A ⧸ J.map (algebraMap R A)) (i : ι) :
    b.quotientEquiv K (Ideal.Quotient.factor (Ideal.map_mono h) x) i =
      Ideal.Quotient.factor h (b.quotientEquiv J x i) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [Ideal.Quotient.factor_mk, quotientEquiv_mk]

end QuotientEquiv

section SpanSingleton

variable [CommRing R] [Ring A] [Algebra R A]

/-- A multiple of the image of a nonunit `r : R` has no coordinate equal to `1`: an element of `A`
with a coordinate equal to `1` in an `R`-basis does not lie in the ideal `A r`. -/
theorem notMem_span_algebraMap_of_repr_eq_one (b : Basis ι R A) {r : R} (hr : ¬IsUnit r) {x : A}
    {i : ι} (hx : b.repr x i = 1) : x ∉ Ideal.span {algebraMap R A r} := by
  intro hmem
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hmem
  rw [← Algebra.commutes, repr_smul'] at hx
  exact hr (.of_mul_eq_one _ hx)

/-- **Membership in `A r`, in coordinates.** An element of `A` lies in the ideal generated by the
image of `r : R` exactly when `r` divides each of its coordinates in an `R`-basis. -/
theorem mem_span_algebraMap_iff (b : Basis ι R A) {r : R} {x : A} :
    x ∈ Ideal.span {algebraMap R A r} ↔ ∀ i, r ∣ b.repr x i := by
  rw [← Set.image_singleton, ← Ideal.map_span, Ideal.mem_map_algebraMap_iff, b.mem_smul_top_iff]
  simp only [Ideal.mem_span_singleton]

end SpanSingleton

section Quotient

variable [CommRing R] [CommRing A] [Algebra R A]

/-- **Reduction of a basis modulo an extended ideal.** For an arbitrary ideal `J` of `R`, the
classes of a basis of `A` over `R` form a basis of `A ⧸ J A` over `R ⧸ J`, using the quotient
coordinates `Basis.quotientEquiv`. -/
noncomputable def quotient (b : Basis ι R A) (J : Ideal R) :
    Basis ι (R ⧸ J) (A ⧸ J.map (algebraMap R A)) :=
  .ofRepr ((b.quotientEquiv J).extendScalarsOfSurjective Ideal.Quotient.mk_surjective)

/-- The coordinates of the class of `x` in `b.quotient J` are the classes of the coordinates of
`x` in `b`. -/
@[simp]
theorem quotient_repr_mk (b : Basis ι R A) (J : Ideal R) (x : A) (i : ι) :
    (b.quotient J).repr (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk J (b.repr x i) := by
  rw [quotient, LinearEquiv.extendScalarsOfSurjective_apply]
  exact b.quotientEquiv_mk J x i

@[simp]
theorem quotient_apply (b : Basis ι R A) (J : Ideal R) (i : ι) :
    b.quotient J i = Ideal.Quotient.mk _ (b i) := by
  simp only [quotient, Basis.coe_ofRepr, LinearEquiv.extendScalarsOfSurjective_symm,
    LinearEquiv.extendScalarsOfSurjective_apply]
  simpa only [map_one, one_smul] using b.quotientEquiv_symm_single_mk J i (1 : R)

end Quotient

section QuotientSMulTop

variable {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The classes of a basis of a module `M` over `R` are linearly independent over `R ⧸ J` in
`M ⧸ J M`, for every two-sided ideal `J` of `R`. -/
theorem linearIndependent_mk_smul_top (b : Basis ι R M) (J : Ideal R) [J.IsTwoSided] :
    LinearIndependent (R ⧸ J)
      (fun i ↦ Submodule.Quotient.mk (p := J • (⊤ : Submodule R M)) (b i)) := by
  classical
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  -- Lift the coefficients to `R`; the relation then says that a combination lies in `J M`.
  let r := Function.surjInv (Ideal.Quotient.mk_surjective (I := J))
  have hr (j : ι) : Ideal.Quotient.mk J (r (g j)) = g j :=
    Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := J)) (g j)
  have hmem : ∑ j ∈ s, r (g j) • b j ∈ J • (⊤ : Submodule R M) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← hg, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.mkQ_apply, ← Module.Quotient.mk_smul_mk, hr]
  -- Coordinate `i` of `∑ j ∈ s, r (g j) • b j` is `r (g i)`, so `r (g i) ∈ J`.
  have hi' : r (g i) ∈ J := by
    simpa [Finsupp.single_apply, hi] using b.mem_smul_top_iff.1 hmem i
  rw [← hr i]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hi'

/-- The classes of a basis of a module `M` over `R` span `M ⧸ J M` over `R ⧸ J`, for every
two-sided ideal `J` of `R`. -/
theorem span_mk_smul_top (b : Basis ι R M) (J : Ideal R) [J.IsTwoSided] :
    Submodule.span (R ⧸ J)
      (Set.range fun i ↦ Submodule.Quotient.mk (p := J • (⊤ : Submodule R M)) (b i)) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ Submodule.span_le_restrictScalars R (R ⧸ J) _ ?_
  -- Over `R`, the classes span the image of the span of `b`, which is everything.
  have hrange : (Set.range fun i ↦ Submodule.Quotient.mk (p := J • (⊤ : Submodule R M)) (b i)) =
      (J • ⊤ : Submodule R M).mkQ '' Set.range b := by
    rw [← Set.range_comp]
    simp [Function.comp_def, Submodule.mkQ_apply]
  rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_mkQ]
  trivial

/-- The reduction `M ⧸ J M` of a free `R`-module is free over `R ⧸ J`, on the classes of any
basis of `M`. -/
instance _root_.Module.Free.quotientSMulTop [Module.Free R M] (J : Ideal R) [J.IsTwoSided] :
    Module.Free (R ⧸ J) (M ⧸ J • (⊤ : Submodule R M)) :=
  let b := Module.Free.chooseBasis R M
  .of_basis (Basis.mk (b.linearIndependent_mk_smul_top J) (b.span_mk_smul_top J).ge)

end QuotientSMulTop

section LiftOfLeJacobson

variable {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {J : Ideal R}

variable [Module.Free R M] [Module.Finite R M]

/-- **Lifting a basis modulo an ideal in the Jacobson radical.** Let `J` lie in the Jacobson
radical of `R` and let `M` be finite free over `R`. A family `v` in `M` whose classes form a basis
`b` of `M ⧸ J M` over `R ⧸ J` is a basis of `M`. -/
noncomputable def liftOfLeJacobson (hJ : J ≤ Ring.jacobson R)
    (b : Basis ι (R ⧸ J) (M ⧸ J • (⊤ : Submodule R M))) (v : ι → M)
    (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) : Basis ι R M :=
  have hspan : Submodule.span R (Set.range v) = ⊤ := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
    refine LinearMap.surjective_of_surjective_comp_mkQ _ J hJ ?_
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, Finsupp.range_linearCombination,
      Submodule.map_mkQ_span_eq_restrictScalars_span hv, b.span_eq, Submodule.restrictScalars_top]
  Basis.mk (v := v) (by
    rcases subsingleton_or_nontrivial (R ⧸ J) with _ | _
    · have := Ideal.subsingleton_of_le_jacobson hJ
      exact linearIndependent_of_subsingleton
    have : Nontrivial R := (Ideal.Quotient.mk J).domain_nontrivial
    have := Module.Finite.finite_basis b
    have := Fintype.ofFinite ι
    let bM := Module.Free.chooseBasis R M
    refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_
    rw [Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_basis b,
      Module.finrank_eq_card_basis
        (Basis.mk (bM.linearIndependent_mk_smul_top J) (bM.span_mk_smul_top J).ge)])
    hspan.ge

@[simp]
theorem coe_liftOfLeJacobson (hJ : J ≤ Ring.jacobson R)
    (b : Basis ι (R ⧸ J) (M ⧸ J • (⊤ : Submodule R M))) (v : ι → M)
    (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) : ⇑(liftOfLeJacobson hJ b v hv) = v := by
  rw [liftOfLeJacobson, Basis.coe_mk]

theorem liftOfLeJacobson_apply (hJ : J ≤ Ring.jacobson R)
    (b : Basis ι (R ⧸ J) (M ⧸ J • (⊤ : Submodule R M))) (v : ι → M)
    (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) (i : ι) : liftOfLeJacobson hJ b v hv i = v i := by
  rw [coe_liftOfLeJacobson]

end LiftOfLeJacobson

end Module.Basis

namespace Submodule.Quotient

variable {S M ι : Type*} [CommRing S] [AddCommGroup M] [Module S M] {J : Ideal S}

/-- Reducing a linear combination of `v` modulo `J M` gives the linear combination over `S ⧸ J`
of the reductions `b` of `v`, with the coefficients reduced modulo `J`. -/
theorem mk_linearCombination_eq_linearCombination_mapRange {v : ι → M}
    {b : ι → M ⧸ J • (⊤ : Submodule S M)} (hv : ∀ i, Submodule.Quotient.mk (v i) = b i)
    (c : ι →₀ S) :
    Submodule.Quotient.mk (Finsupp.linearCombination S v c) =
      Finsupp.linearCombination (S ⧸ J) b (c.mapRange (Ideal.Quotient.mk J) (map_zero _)) := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, ← mkQ_apply, map_finsuppSum,
    ← hv]

end Submodule.Quotient

namespace LinearMap

variable [CommRing R] [CommRing A] [Algebra R A] [AddCommMonoid V] [Module R V]
  [Fintype κ] [DecidableEq κ] [Finite ι]

/-- **Reduction of the coefficient matrix.** If `φ' : V' →ₗ[R ⧸ J] A ⧸ J A` reduces
`φ : V →ₗ[R] A`, in the sense that `φ' (v' j)` is the class of `φ (v j)` for bases `v` and `v'`
indexed by the same type, then its coefficient matrix in the basis `b.quotient J` is the entrywise
reduction modulo `J` of the coefficient matrix of `φ`. -/
theorem toMatrix_quotient {J : Ideal R} {V' : Type*} [AddCommMonoid V'] [Module (R ⧸ J) V']
    (v : Basis κ R V) (v' : Basis κ (R ⧸ J) V')
    (b : Basis ι R A) (φ : V →ₗ[R] A) (φ' : V' →ₗ[R ⧸ J] A ⧸ J.map (algebraMap R A))
    (h : ∀ j, φ' (v' j) = Ideal.Quotient.mk _ (φ (v j))) :
    toMatrix v' (b.quotient J) φ' = (toMatrix v b φ).map (Ideal.Quotient.mk J) := by
  ext i j
  rw [toMatrix_apply, h, Basis.quotient_repr_mk, map_apply, toMatrix_apply]

end LinearMap
