/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.MonoidAlgebra

/-!
# Induction to the trivial group is the invariant submodule

Let `R` be a commutative ring, regarded as a coalgebra over itself: the coordinate ring of the
trivial group. A coalgebra morphism `f : R →ₗc[R] D` is determined by the group-like element
`f 1`, and for a right `D`-comodule `M` the induced comodule `Ind_f M = M □_D R` of
`TauCeti.Comodule.induced` is a submodule of `M ⊗[R] R = M`. This file identifies it: a vector
`m` lies in it exactly when `ρ(m) = m ⊗ f 1`, so that `Ind_f M` is the weight space of `f 1`.

The case of interest is a bialgebra `K` and its unit `R → K`, which for `K = O(G)` is the
comorphism of the map from `G` to the trivial group. This is not a surjection of coordinate
rings, and the induced comodule is the submodule of invariants
`TauCeti.Comodule.fixedSubcomodule R K M`: induction from `G` to the trivial group is the functor
of `G`-invariants. The identification is evaluation at the identity
(`TauCeti.Comodule.inducedEval`), and it is natural in `M`.

Two computations follow. For the trivial comodule the induced comodule is everything. For a
comodule over a monoid algebra `R[G]` all of whose vectors have one weight `g ≠ 1`, such as the
weight-one line of the multiplicative group, whose coordinate ring is `R[ℤ]`, it is zero.

## Main declarations

* `TauCeti.Comodule.mem_induced_iff_coact_rid`: membership in `Ind_f M` for a coalgebra morphism
  `f` out of the base ring.
* `TauCeti.Comodule.inducedEquivWeightSpace`: `Ind_f M` is the weight space of the group-like
  element `f 1`.
* `TauCeti.Comodule.inducedUnitEquiv`: induction along the unit of a bialgebra is the fixed
  subcomodule, naturally in the comodule (`TauCeti.Comodule.inducedUnitEquiv_inducedMap`).
* `TauCeti.Comodule.induced_unitBialgHom_trivial`,
  `TauCeti.Comodule.induced_unitBialgHom_eq_bot_of_weightSpace_eq_top` and
  `TauCeti.Comodule.induced_unitBialgHom_groupLike_eq_bot`: the trivial comodule and the
  comodules of a single nontrivial weight.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.10 for fixed points and
  I.3.3–I.3.4 for induction and reciprocity.
-/

public section

open scoped TensorProduct

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.Comodule

universe u v w x

section WeightSpace

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable (f : R →ₗc[R] D)
variable {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R D M]
variable {M' : Type x} [AddCommMonoid M'] [Module R M'] [Comodule R D M']

/-- For a coalgebra morphism `f` out of the base ring, the tensor `m ⊗ 1` lies in the induced
comodule exactly when `m` has coaction `m ⊗ f 1`. -/
theorem tmul_one_mem_induced_iff {m : M} :
    m ⊗ₜ[R] (1 : R) ∈ induced f M ↔ coact (R := R) (C := D) m = m ⊗ₜ[R] f 1 := by
  rw [mem_induced_iff, ← (TensorProduct.rid R (M ⊗[R] D)).injective.eq_iff]
  simp

/-- For a coalgebra morphism `f` out of the base ring, a tensor in `M ⊗[R] R` lies in the induced
comodule exactly when the corresponding vector of `M` has coaction `m ⊗ f 1`. -/
theorem mem_induced_iff_coact_rid {t : M ⊗[R] R} :
    t ∈ induced f M ↔
      coact (R := R) (C := D) (TensorProduct.rid R M t) = TensorProduct.rid R M t ⊗ₜ[R] f 1 := by
  rw [← tmul_one_mem_induced_iff, ← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]

/-- For a coalgebra morphism out of the base ring, evaluation at the identity is the canonical
identification of `M ⊗[R] R` with `M`. -/
theorem inducedEval_eq_rid (t : induced f M) :
    letI := Corestrict (M := induced f M) f
    inducedEval f t = TensorProduct.rid R M (t : M ⊗[R] R) := by
  have h : (Coalgebra.counit : R →ₗ[R] R) = LinearMap.id :=
    LinearMap.ext (CommSemiring.counit_apply R)
  simp [cofreeCounit_def, h]

/-- **Induction from the base ring is a weight space.** For a coalgebra morphism
`f : R →ₗc[R] D` with `f 1` the group-like element `c`, the induced comodule `Ind_f M` is the
weight space of `c` in `M`, through the canonical identification of `M ⊗[R] R` with `M`. -/
noncomputable def inducedEquivWeightSpace (c : GroupLike R D) (hc : f 1 = c) :
    induced f M ≃ₗ[R] _root_.GroupLike.weightSpace (M := M) c where
  toFun t := ⟨TensorProduct.rid R M (t : M ⊗[R] R), _root_.GroupLike.mem_weightSpace.mpr
    (hc ▸ (mem_induced_iff_coact_rid f).mp t.property)⟩
  map_add' t t' := Subtype.ext (map_add (TensorProduct.rid R M) _ _)
  map_smul' r t := Subtype.ext (map_smul (TensorProduct.rid R M) _ _)
  invFun m := ⟨(m : M) ⊗ₜ[R] (1 : R), (tmul_one_mem_induced_iff f).mpr
    (hc ▸ _root_.GroupLike.mem_weightSpace.mp m.property)⟩
  left_inv t := Subtype.ext <|
    (TensorProduct.rid_symm_apply (R := R) _).symm.trans
      ((TensorProduct.rid R M).symm_apply_apply _)
  right_inv m := Subtype.ext <| by simp

/-- The identification of `Ind_f M` with a weight space sends a tensor to the corresponding vector
of `M`. -/
@[simp]
theorem coe_inducedEquivWeightSpace_apply (c : GroupLike R D) (hc : f 1 = c) (t : induced f M) :
    (inducedEquivWeightSpace f c hc t : M) = TensorProduct.rid R M (t : M ⊗[R] R) :=
  (rfl)

/-- The inverse identification sends a weight vector `m` to `m ⊗ 1`. -/
@[simp]
theorem coe_inducedEquivWeightSpace_symm_apply (c : GroupLike R D) (hc : f 1 = c)
    (m : _root_.GroupLike.weightSpace (M := M) c) :
    (((inducedEquivWeightSpace f c hc).symm m : induced f M) : M ⊗[R] R) = (m : M) ⊗ₜ[R] (1 : R) :=
  (rfl)

/-- The identification of `Ind_f M` with a weight space is natural in the coefficient
comodule. -/
theorem inducedEquivWeightSpace_inducedMap (c : GroupLike R D) (hc : f 1 = c)
    (h : Hom R D M M') (t : induced f M) :
    (inducedEquivWeightSpace f c hc (inducedMap f h t) : M') =
      h (inducedEquivWeightSpace f c hc t) := by
  rw [coe_inducedEquivWeightSpace_apply, coe_inducedMap_apply, LinearMap.rid_rTensor_apply,
    coe_inducedEquivWeightSpace_apply, Hom.coe_toLinearMap]

end WeightSpace

section Unit

variable {R : Type u} [CommRing R]
variable {K : Type v} [Semiring K] [Bialgebra R K]
variable {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R K M]
variable {M' : Type x} [AddCommMonoid M'] [Module R M'] [Comodule R K M']

/-- A tensor in `M ⊗[R] R` lies in the comodule induced along the unit of a bialgebra exactly
when the corresponding vector of `M` is invariant. -/
theorem mem_induced_unitBialgHom_iff {t : M ⊗[R] R} :
    t ∈ induced (Bialgebra.unitBialgHom R K).toCoalgHom M ↔
      TensorProduct.rid R M t ∈ fixedSubcomodule R K M := by
  rw [mem_induced_iff_coact_rid, mem_fixedSubcomodule, BialgHom.toCoalgHom_apply, map_one]

variable (R K M) in
/-- **Induction to the trivial group is the invariant submodule.** For a bialgebra `K` over `R`
and a right `K`-comodule `M`, the comodule induced along the unit `R → K` is the fixed subcomodule
of `M`, through the canonical identification of `M ⊗[R] R` with `M`. -/
noncomputable def inducedUnitEquiv :
    induced (Bialgebra.unitBialgHom R K).toCoalgHom M ≃ₗ[R] fixedSubcomodule R K M :=
  inducedEquivWeightSpace (Bialgebra.unitBialgHom R K).toCoalgHom 1
      (by rw [BialgHom.toCoalgHom_apply, map_one, _root_.GroupLike.val_one]) ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      rw [← _root_.GroupLike.weightSubcomodule_toSubmodule,
        _root_.GroupLike.weightSubcomodule_one]) ≪≫ₗ
    (fixedSubcomodule R K M).toSubmoduleEquiv.symm

/-- The identification of unit induction with the invariants sends a tensor to the corresponding
vector of `M`. -/
@[simp]
theorem coe_inducedUnitEquiv_apply (t : induced (Bialgebra.unitBialgHom R K).toCoalgHom M) :
    (inducedUnitEquiv R K M t : M) = TensorProduct.rid R M (t : M ⊗[R] R) := by
  simp [inducedUnitEquiv]

/-- The inverse identification sends an invariant vector `m` to `m ⊗ 1`. -/
@[simp]
theorem coe_inducedUnitEquiv_symm_apply (m : fixedSubcomodule R K M) :
    (((inducedUnitEquiv R K M).symm m :
      induced (Bialgebra.unitBialgHom R K).toCoalgHom M) : M ⊗[R] R) = (m : M) ⊗ₜ[R] (1 : R) := by
  simp [inducedUnitEquiv]

/-- The identification of unit induction with the invariants is natural: it carries the map
induced by a comodule morphism to its restriction to invariants. -/
theorem inducedUnitEquiv_inducedMap (h : Hom R K M M')
    (t : induced (Bialgebra.unitBialgHom R K).toCoalgHom M) :
    inducedUnitEquiv R K M' (inducedMap (Bialgebra.unitBialgHom R K).toCoalgHom h t) =
      h.fixedMap (inducedUnitEquiv R K M t) :=
  Subtype.ext <| by
    rw [coe_inducedUnitEquiv_apply, coe_inducedMap_apply, LinearMap.rid_rTensor_apply,
      Hom.fixedMap_apply, coe_inducedUnitEquiv_apply, Hom.coe_toLinearMap]

end Unit

section Examples

variable (R : Type u) [CommRing R]

/-- Induction of a trivial comodule along the unit of a bialgebra is the whole of
`M ⊗[R] R`: every vector of a trivial comodule is invariant. -/
theorem induced_unitBialgHom_trivial (K : Type v) [Semiring K] [Bialgebra R K]
    (M : Type w) [AddCommMonoid M] [Module R M] :
    letI := Comodule.trivial (R := R) (C := K) (M := M)
    induced (Bialgebra.unitBialgHom R K).toCoalgHom M = ⊤ :=
  letI := Comodule.trivial (R := R) (C := K) (M := M)
  Subcomodule.ext fun t ↦ by
    simp [mem_induced_unitBialgHom_iff]

variable {R} in
/-- Induction along the unit of a monoid algebra `R[G]` kills a comodule all of whose vectors
have the same weight `g ≠ 1`: such a comodule has no nonzero invariant. For
`G = Multiplicative ℤ` this is the vanishing of the induction of a nontrivial character of the
multiplicative group to the trivial group. -/
theorem induced_unitBialgHom_eq_bot_of_weightSpace_eq_top {G : Type v} [Monoid G]
    {V : Type w} [AddCommMonoid V] [Module R V] [Comodule R (MonoidAlgebra R G) V]
    {g : G} (hg : g ≠ 1) (hV : weightSpace R G V g = ⊤) :
    induced (Bialgebra.unitBialgHom R (MonoidAlgebra R G)).toCoalgHom V = ⊥ :=
  Subcomodule.ext fun t ↦ by
    rw [Subcomodule.mem_bot]
    refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ zero_mem _⟩
    have h1 : TensorProduct.rid R V t ∈ weightSpace R G V 1 := by
      rw [mem_weightSpace, ← MonoidAlgebra.one_def]
      exact mem_fixedSubcomodule.mp (mem_induced_unitBialgHom_iff.mp ht)
    have hg' : TensorProduct.rid R V t ∈ weightSpace R G V g := hV ▸ Submodule.mem_top
    rw [← (TensorProduct.rid R V).map_eq_zero_iff, ← weightProj_of_mem h1]
    exact weightProj_of_mem_of_ne hg.symm hg'

variable {R} in
/-- Induction along the unit of a monoid algebra `R[G]` kills the module `M` with coaction
`m ↦ m ⊗ g` for `g ≠ 1`. For `G = Multiplicative ℤ` and `M = R` this is the line of weight `g`
of the multiplicative group. -/
theorem induced_unitBialgHom_groupLike_eq_bot {G : Type v} [Monoid G] {g : G} (hg : g ≠ 1)
    (M : Type w) [AddCommMonoid M] [Module R M] :
    letI : Comodule R (MonoidAlgebra R G) M := groupLike (R := R) (M := M)
      ⟨MonoidAlgebra.single g 1, MonoidAlgebra.isGroupLikeElem_single_one g⟩
    induced (Bialgebra.unitBialgHom R (MonoidAlgebra R G)).toCoalgHom M = ⊥ :=
  letI : Comodule R (MonoidAlgebra R G) M := groupLike (R := R) (M := M)
    ⟨MonoidAlgebra.single g 1, MonoidAlgebra.isGroupLikeElem_single_one g⟩
  induced_unitBialgHom_eq_bot_of_weightSpace_eq_top hg
    (eq_top_iff.mpr fun m _ ↦ mem_weightSpace.mpr (groupLike_coact_apply _ m))

end Examples

end TauCeti.Comodule
