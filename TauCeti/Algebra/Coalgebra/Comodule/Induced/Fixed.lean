/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.MonoidAlgebra

/-!
# Invariants and induction

For a bialgebra map `f : C → D`, the invariants of the induced comodule `Ind_f V`
are naturally isomorphic to the invariants of `V`.

Let `R` be a commutative ring, regarded as a coalgebra over itself: the coordinate ring of the
trivial group. A coalgebra morphism `f : R →ₗc[R] D` is determined by the group-like element
`f 1`, and for a right `D`-comodule `M` the induced comodule `Ind_f M = M □_D R` of
`TauCeti.Comodule.induced` is a submodule of `M ⊗[R] R = M`. This file identifies it: a vector
`m` lies in it exactly when `ρ(m) = m ⊗ f 1`, so that `Ind_f M` is the weight space of `f 1`.

The case of interest is a bialgebra `K` and its unit `R → K`, which for `K = O(G)` is the
comorphism of the map from `G` to the trivial group. The unit need not be surjective (it is not
for the Laurent polynomial ring `R[ℤ]` over a nonzero ring `R`), and no surjectivity is used: the
induced comodule is the submodule of invariants `TauCeti.Comodule.fixedSubcomodule R K M`, so
that induction from `G` to the trivial group is the functor of `G`-invariants. The identification
is evaluation at the identity (`TauCeti.Comodule.inducedEval`), and it is natural in `M`.

Two computations follow. For the trivial comodule the induced comodule is everything. For a
comodule over a monoid algebra `R[G]` all of whose vectors have one weight `g ≠ 1`, such as the
weight-one line of the multiplicative group, whose coordinate ring is `R[ℤ]`, it is zero.

## Main declarations

* `BialgHom.fixedInducedEquiv` identifies the invariants of `Ind_f V` with those of `V`.
* `BialgHom.inducedCompFixedFunctorIso` gives this identification as a natural isomorphism.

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
    induced f M ≃ₗ[R] _root_.GroupLike.weightSpace (M := M) c :=
  (induced f M).toSubmoduleEquiv ≪≫ₗ
    (TensorProduct.rid R M).ofSubmodules _ _ (Submodule.ext fun m ↦ by
      rw [Submodule.mem_map_equiv, Subcomodule.mem_toSubmodule, mem_induced_iff_coact_rid,
        LinearEquiv.apply_symm_apply, _root_.GroupLike.mem_weightSpace, hc])

/-- The identification of `Ind_f M` with a weight space sends a tensor to the corresponding vector
of `M`. -/
@[simp]
theorem coe_inducedEquivWeightSpace_apply (c : GroupLike R D) (hc : f 1 = c) (t : induced f M) :
    (inducedEquivWeightSpace f c hc t : M) = TensorProduct.rid R M (t : M ⊗[R] R) := by
  simp [inducedEquivWeightSpace]

/-- The inverse identification sends a weight vector `m` to `m ⊗ 1`. -/
@[simp]
theorem coe_inducedEquivWeightSpace_symm_apply (c : GroupLike R D) (hc : f 1 = c)
    (m : _root_.GroupLike.weightSpace (M := M) c) :
    (((inducedEquivWeightSpace f c hc).symm m : induced f M) : M ⊗[R] R) =
      (m : M) ⊗ₜ[R] (1 : R) := by
  simp [inducedEquivWeightSpace]

/-- The identification of `Ind_f M` with a weight space is natural in the coefficient
comodule. -/
theorem inducedEquivWeightSpace_inducedMap (c : GroupLike R D) (hc : f 1 = c)
    (h : Hom R D M M') (t : induced f M) :
    (inducedEquivWeightSpace f c hc (inducedMap f h t) : M') =
      h (inducedEquivWeightSpace f c hc t) := by
  simp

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
  Subtype.ext <| by simp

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


open CategoryTheory TauCeti TauCeti.Comodule TauCeti.ComoduleCat
open scoped TensorProduct

section

universe u v w y

namespace BialgHom

section Fixed

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)
variable (V : Type y) [AddCommMonoid V] [Module R V] [Comodule R D V]

attribute [local instance] Comodule.cofree

/-- An invariant vector of an induced comodule is the tensor `v ⊗ 1` of its value `v` at the
identity. -/
private theorem eq_tmul_one_of_mem_fixed {t : induced f.toCoalgHom V}
    (ht : t ∈ fixedSubcomodule R C (induced f.toCoalgHom V)) :
    (t : V ⊗[R] C) = cofreeCounit R C V t ⊗ₜ[R] (1 : C) := by
  have h := (Subcomodule.subtype (induced f.toCoalgHom V)).mem_fixedSubcomodule ht
  simp only [Subcomodule.subtype_apply] at h
  exact ((mem_fixedSubcomodule_cofree_iff (R := R) (H := C) (N := V) t.val).mp h).symm

/-- The value at the identity of an invariant vector is invariant. -/
private theorem cofreeCounit_mem_fixed {t : induced f.toCoalgHom V}
    (ht : t ∈ fixedSubcomodule R C (induced f.toCoalgHom V)) :
    cofreeCounit R C V t ∈ fixedSubcomodule R D V := by
  let := Corestrict (M := induced f.toCoalgHom V) f.toCoalgHom
  have h := (inducedEval f.toCoalgHom (M := V)).mem_fixedSubcomodule (m := t) (by
    rw [mem_fixedSubcomodule, corestrict_coact_apply, mem_fixedSubcomodule.mp ht]
    simp)
  rwa [inducedEval_apply] at h

/-- The tensor `v ⊗ 1` with an invariant vector `v` lies in the induced comodule. -/
private theorem tmul_one_mem_induced {v : V} (hv : v ∈ fixedSubcomodule R D V) :
    v ⊗ₜ[R] (1 : C) ∈ induced f.toCoalgHom V := by
  rw [mem_induced_iff, LinearMap.rTensor_tmul, mem_fixedSubcomodule.mp hv]
  simp [Algebra.TensorProduct.one_def]

private theorem tmul_one_mem_fixed {v : V} (hv : v ∈ fixedSubcomodule R D V) :
    (⟨v ⊗ₜ[R] (1 : C), tmul_one_mem_induced f V hv⟩ : induced f.toCoalgHom V) ∈
      fixedSubcomodule R C (induced f.toCoalgHom V) := by
  rw [← Hom.mem_fixedSubcomodule_iff_of_injective
    (Subcomodule.subtype (induced f.toCoalgHom V))
      (Subcomodule.subtype_injective _), mem_fixedSubcomodule]
  simp [Algebra.TensorProduct.one_def]

/-- **Invariants of an induced comodule.** Evaluation at the identity is an isomorphism from the
invariants of `Ind_f V` to the invariants of `V`. -/
noncomputable def fixedInducedEquiv :
    fixedSubcomodule R C (induced f.toCoalgHom V) ≃ₗ[R] fixedSubcomodule R D V where
  toFun t := ⟨cofreeCounit R C V t.val, cofreeCounit_mem_fixed f V t.property⟩
  map_add' s t := Subtype.ext (by simp)
  map_smul' r t := Subtype.ext (by simp)
  invFun v := ⟨⟨v.val ⊗ₜ[R] (1 : C), tmul_one_mem_induced f V v.property⟩,
    tmul_one_mem_fixed f V v.property⟩
  left_inv t := Subtype.ext (Subtype.ext (eq_tmul_one_of_mem_fixed f V t.property).symm)
  right_inv v := Subtype.ext (by simp)

variable {V}

/-- The comparison of invariants applies the counit of `C`. -/
@[simp]
theorem coe_fixedInducedEquiv_apply
    (t : fixedSubcomodule R C (induced f.toCoalgHom V)) :
    (fixedInducedEquiv f V t : V) = cofreeCounit R C V t.val :=
  (rfl)

/-- The inverse comparison of invariants sends `v` to `v ⊗ 1`. -/
@[simp]
theorem coe_fixedInducedEquiv_symm_apply (v : fixedSubcomodule R D V) :
    (((fixedInducedEquiv f V).symm v).val : V ⊗[R] C) = v.val ⊗ₜ[R] (1 : C) :=
  (rfl)

end Fixed

end BialgHom

namespace BialgHom

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- **Invariants of induced comodules, as functors.** Induction followed by the invariants of `C`
is the functor of invariants of `D`. -/
noncomputable def inducedCompFixedFunctorIso :
    TauCeti.ComoduleCat.inducedFunctor.{u, v, w, max v y} f.toCoalgHom ⋙
      TauCeti.ComoduleCat.fixedFunctor R C ≅
      TauCeti.ComoduleCat.fixedFunctor.{u, w, max v y} R D :=
  NatIso.ofComponents (fun V ↦ (f.fixedInducedEquiv V).toModuleIso) fun {V V'} g ↦ by
    ext t
    refine Subtype.ext ?_
    have h := Comodule.inducedEval_inducedMap f.toCoalgHom g t.val
    rw [Comodule.inducedEval_apply, Comodule.inducedEval_apply] at h
    have h' := TauCeti.ComoduleCat.coe_fixedFunctor_map_hom_apply R C
      ((TauCeti.ComoduleCat.inducedFunctor f.toCoalgHom).map g) t
    -- Unfolding NatIso.ofComponents and Functor.comp_map gives the composite in ModuleCat.
    -- Its underlying linear map evaluates the fixed vector by the cofree counit on both
    -- sides, by LinearEquiv.toModuleIso and the definition of fixedInducedEquiv.
    refine (congrArg (fun z : Comodule.induced f.toCoalgHom V' ↦ Comodule.cofreeCounit R C V' z)
      h').trans ?_
    exact h.trans
      (TauCeti.ComoduleCat.coe_fixedFunctor_map_hom_apply R D g (f.fixedInducedEquiv V t)).symm

/-- The isomorphism of functors evaluates an invariant vector at the identity. -/
-- The type annotations expose the fixed submodules behind the composed functor objects.
@[simp]
theorem coe_inducedCompFixedFunctorIso_hom_app_apply (V : ComoduleCat.{u, w, max v y} R D)
    (t : Comodule.fixedSubcomodule R C (Comodule.induced f.toCoalgHom V)) :
    Subtype.val (ModuleCat.Hom.hom
      (show (fixedFunctor R C).obj ((inducedFunctor f.toCoalgHom).obj V) ⟶
        (fixedFunctor R D).obj V from (inducedCompFixedFunctorIso f).hom.app V) t) =
      Comodule.cofreeCounit R C V t.val :=
  f.coe_fixedInducedEquiv_apply t

/-- The inverse on invariants tensors with the unit of the source bialgebra. -/
-- The type annotations expose the fixed submodules behind the composed functor objects.
@[simp]
theorem coe_inducedCompFixedFunctorIso_inv_app_apply (V : ComoduleCat.{u, w, max v y} R D)
    (t : Comodule.fixedSubcomodule R D V) :
    Subtype.val (show Comodule.induced f.toCoalgHom V from
      Subtype.val (ModuleCat.Hom.hom
        (show (fixedFunctor R D).obj V ⟶ (fixedFunctor R C).obj
          ((inducedFunctor f.toCoalgHom).obj V) from (inducedCompFixedFunctorIso f).inv.app V)
          t)) = t.val ⊗ₜ[R] (1 : C) :=
  f.coe_fixedInducedEquiv_symm_apply t

end BialgHom

end
