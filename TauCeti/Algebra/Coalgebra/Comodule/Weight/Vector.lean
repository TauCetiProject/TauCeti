/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Coalgebra.Primitive
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finrank

/-!
# Weight vectors of a comodule

A **weight vector** of a comodule `M` over a coalgebra `C` is a vector `v` whose coaction is
`v ↦ v ⊗ c` for a single element `c` of `C`. Over a field, this is equivalent to the line it
spans being a subcomodule.
When `C` is the coordinate Hopf algebra of an affine group, this says that every point of the
group scales `v`, by the value it takes on `c`.

Over a field, the weight of a nonzero weight vector is automatically group-like: the counit law
forces `ε c = 1` and coassociativity forces `Δ c = c ⊗ c`, because a nonzero vector of a vector
space is detected by a linear functional. So a one-dimensional subcomodule of a comodule over a
field is specified by a group-like element. When `C` is the coordinate Hopf algebra of an affine
group, that group-like element is a character, so there is no need to carry group-likeness as a
hypothesis. The weight-detection results also hold for projective modules over semifields,
where nonzero vectors are likewise detected by normalized linear functionals. Over a general
commutative semiring, `HasNonzeroWeightVector` explicitly requires its exhibited weight to be
group-like, while stability of a weight under taking its span needs no further assumptions.

Weight vectors are the eigenvector form of the fixed vectors of
`TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic`: a fixed vector is a weight vector of weight `1`.
They are what the Lie--Kolchin argument produces for a connected solvable group, where fixed vectors
are unavailable, and the flag induction of
`TauCeti.Algebra.Coalgebra.Comodule.Flag.Triangular` turns them into a complete invariant flag.

## Main declarations

* `TauCeti.Comodule.HasNonzeroWeightVector`: a comodule contains a nonzero weight vector.
* `TauCeti.Comodule.weightSpan`: the line spanned by a weight vector, as a subcomodule.
* `TauCeti.Comodule.isGroupLikeElem_of_coact_eq_tmul`: the weight of a nonzero weight vector is
  group-like.
* `TauCeti.Comodule.eq_of_coact_eq_tmul`: the weight of a nonzero weight vector is unique.
* `TauCeti.Comodule.exists_isGroupLikeElem_coact_eq_tmul_of_toSubmodule_eq_span`: a subcomodule
  spanned by a single nonzero vector exhibits it as a weight vector.
* `TauCeti.Comodule.isSkewPrimitiveElem_of_coact_eq_tmul_add_tmul`: the coefficient of an
  extension of a weight vector by a nonzero weight vector is skew-primitive.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, §§2.4 and 6.3.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w

noncomputable section

section Semiring

variable {k : Type u} {C : Type v} {M : Type w}
variable [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable [AddCommMonoid M] [Module k M] [Comodule k C M]

/-- A comodule has a nonzero weight vector if some nonzero `v` has coaction `v ⊗ c` for a
group-like `c`.

When `C` is the coordinate Hopf algebra of an affine group, this says that the group acts on the
line spanned by `v` through the character corresponding to `c`. -/
def HasNonzeroWeightVector (k : Type u) (C : Type v) (M : Type w)
    [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
    [AddCommMonoid M] [Module k M] [Comodule k C M] : Prop :=
  ∃ (v : M) (c : C), v ≠ 0 ∧ IsGroupLikeElem k c ∧
    coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c

/-- The defining characterization of a nonzero weight vector. -/
@[simp]
theorem hasNonzeroWeightVector_iff :
    HasNonzeroWeightVector k C M ↔
      ∃ (v : M) (c : C), v ≠ 0 ∧ IsGroupLikeElem k c ∧
        coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c :=
  Iff.rfl

/-- Every vector of a line spanned by a weight vector is a weight vector of the same weight. -/
theorem coact_eq_tmul_of_mem_span {v : M} {c : C}
    (h : coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c) {x : M} (hx : x ∈ k ∙ v) :
    coact (R := k) (C := C) (M := M) x = x ⊗ₜ[k] c := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, h, TensorProduct.smul_tmul']

/-- The line spanned by a weight vector, as a subcomodule. -/
def weightSpan (v : M) (c : C) (hv : coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c) :
    Subcomodule k C M :=
  Subcomodule.ofSubmodule (k ∙ v) fun m hm ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hm
    refine ⟨a • ((⟨v, Submodule.mem_span_singleton_self v⟩ : k ∙ v) ⊗ₜ[k] c), ?_⟩
    simp only [map_smul, TensorProduct.map_tmul, Submodule.coe_subtype,
      LinearMap.id_coe, id_eq, TensorProduct.smul_tmul', hv]

/-- The underlying submodule of `TauCeti.Comodule.weightSpan` is the line spanned by the weight
vector. -/
@[simp]
theorem weightSpan_toSubmodule (v : M) (c : C)
    (hv : coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c) :
    (weightSpan v c hv).toSubmodule = k ∙ v :=
  Subcomodule.ofSubmodule_carrier _ _

/-- A vector lies in `TauCeti.Comodule.weightSpan` exactly when it lies in the line spanned by
the weight vector. -/
theorem mem_weightSpan {v : M} {c : C} {hv : coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c}
    {x : M} : x ∈ weightSpan v c hv ↔ x ∈ k ∙ v :=
  Subcomodule.mem_ofSubmodule

end Semiring

section Finrank

variable {k : Type u} {C : Type v} {M : Type w}
variable [Field k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable [AddCommGroup M] [Module k M] [Comodule k C M]

/-- The subcomodule spanned by a nonzero weight vector has dimension one. -/
theorem weightSpan_finrank (v : M) (c : C)
    (hv : coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c) (hv₀ : v ≠ 0) :
    Module.finrank k (weightSpan v c hv) = 1 := by
  rw [← Subcomodule.finrank_toSubmodule, weightSpan_toSubmodule]
  exact finrank_span_singleton hv₀

end Finrank

section Projective

variable {k : Type u} {C : Type v} {M : Type w}
variable [Semifield k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable [AddCommMonoid M] [Module k M] [Module.Projective k M] [Comodule k C M]

/-- The weight of a nonzero weight vector is a group-like element. -/
theorem isGroupLikeElem_of_coact_eq_tmul {v : M} (hv : v ≠ 0) {c : C}
    (h : coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c) :
    IsGroupLikeElem k c := by
  obtain ⟨phi, hphi⟩ := Module.Projective.exists_dual_eq_one k hv
  constructor
  · have hcounit := lTensor_counit_coact (R := k) (C := C) v
    rw [h] at hcounit
    have := congrArg (TensorProduct.rid k M) hcounit
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] at this
    -- `this : Coalgebra.counit c • v = v`; test it against a functional taking `v` to `1`.
    have hphi' := congrArg phi this
    simpa [hphi] using hphi'
  · have hassoc := coassoc_apply (R := k) (C := C) v
    rw [h] at hassoc
    simp only [LinearMap.rTensor_tmul, h, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul] at hassoc
    have hphi' := congrArg
      (fun z ↦ TensorProduct.lid k (C ⊗[k] C)
        (TensorProduct.map phi (LinearMap.id : C ⊗[k] C →ₗ[k] C ⊗[k] C) z)) hassoc
    simpa [hphi] using hphi'.symm

/-- The weight of a nonzero weight vector is unique. -/
theorem eq_of_coact_eq_tmul {v : M} (hv : v ≠ 0) {c d : C}
    (hc : coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c)
    (hd : coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] d) : c = d := by
  obtain ⟨phi, hphi⟩ := Module.Projective.exists_dual_eq_one k hv
  have h := hc.symm.trans hd
  have hphi' := congrArg
    (fun z ↦ TensorProduct.lid k C
      (TensorProduct.map phi (LinearMap.id : C →ₗ[k] C) z)) h
  simpa [hphi] using hphi'

/-- A vector whose coaction lies in the tensor product of the line it spans with the coalgebra is
a weight vector, and its weight is group-like. -/
theorem exists_isGroupLikeElem_coact_eq_tmul_of_mem_range {v : M} (hv : v ≠ 0)
    (h : coact (R := k) (C := C) (M := M) v ∈
      LinearMap.range (TensorProduct.map (k ∙ v).subtype (LinearMap.id : C →ₗ[k] C))) :
    ∃ c : C, IsGroupLikeElem k c ∧ coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c := by
  have hmem : coact (R := k) (C := C) (M := M) v ∈
      LinearMap.range (TensorProduct.mk k M C v) := by
    simpa only [TensorProduct.range_map, Submodule.range_subtype, LinearMap.range_id,
      Submodule.map₂_span_singleton_eq_map, Submodule.map_top] using h
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, isGroupLikeElem_of_coact_eq_tmul hv hc.symm, hc.symm⟩

/-- A subcomodule spanned by a single nonzero vector exhibits that vector as a weight vector. -/
theorem exists_isGroupLikeElem_coact_eq_tmul_of_toSubmodule_eq_span
    (N : Subcomodule k C M) {v : M} (hv : v ≠ 0) (hN : N.toSubmodule = k ∙ v) :
    ∃ c : C, IsGroupLikeElem k c ∧ coact (R := k) (C := C) (M := M) v = v ⊗ₜ[k] c := by
  refine exists_isGroupLikeElem_coact_eq_tmul_of_mem_range hv ?_
  have hmem : v ∈ N := by
    rw [← Subcomodule.mem_toSubmodule, hN]
    exact Submodule.mem_span_singleton_self v
  have := N.coact_mem hmem
  rwa [← N.toSubmodule_carrier, hN] at this

/-- A subcomodule spanned by a single nonzero vector makes the ambient comodule have a nonzero
weight vector. -/
theorem hasNonzeroWeightVector_of_toSubmodule_eq_span
    (N : Subcomodule k C M) {v : M} (hv : v ≠ 0) (hN : N.toSubmodule = k ∙ v) :
    HasNonzeroWeightVector k C M := by
  obtain ⟨c, hc, hcoact⟩ :=
    exists_isGroupLikeElem_coact_eq_tmul_of_toSubmodule_eq_span N hv hN
  exact ⟨v, c, hv, hc, hcoact⟩

end Projective

section SkewPrimitive

variable {k : Type u} {C : Type v} {M : Type w}
variable [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [AddCommGroup M] [Module k M] [Comodule k C M]

/-- **The coefficient of an extension of a weight vector by a weight vector is skew-primitive.**
If `v ≠ 0` has coaction `v ⊗ g` and `w` has coaction `w ⊗ h + v ⊗ a` for a group-like element
`h`, then `Δ a = g ⊗ a + a ⊗ h`. For a representation of an affine group, `[[g, a], [0, h]]` is
the matrix of the action on the span of `v` and `w`. -/
theorem isSkewPrimitiveElem_of_coact_eq_tmul_add_tmul {v w : M} {g h a : C} (hv : v ≠ 0)
    (hh : IsGroupLikeElem k h) (hvg : coact (R := k) (C := C) v = v ⊗ₜ[k] g)
    (hw : coact (R := k) (C := C) w = w ⊗ₜ[k] h + v ⊗ₜ[k] a) :
    Coalgebra.IsSkewPrimitiveElem k g h a := by
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hv
  have hassoc := coassoc_apply (R := k) (C := C) w
  rw [hw] at hassoc
  simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hw, hvg,
    TensorProduct.add_tmul, TensorProduct.assoc_tmul, hh.comul_eq_tmul_self, add_assoc] at hassoc
  -- Contract the first factor of the `v`-terms against a functional taking `v` to `1`.
  have h2 := congrArg (fun z ↦ TensorProduct.lid k (C ⊗[k] C) (ψ.rTensor (C ⊗[k] C) z))
    (add_left_cancel hassoc)
  simp only [map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hψ, one_smul] at h2
  exact .of_comul_eq_tmul_add_tmul (isGroupLikeElem_of_coact_eq_tmul hv hvg).counit_eq_one
    hh.counit_eq_one (by rw [← h2, add_comm])

end SkewPrimitive

end

end TauCeti.Comodule
