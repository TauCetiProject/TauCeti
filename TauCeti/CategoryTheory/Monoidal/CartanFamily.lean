/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Tensor.Generator
public import TauCeti.CategoryTheory.Monoidal.SubquotientHull
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily
import TauCeti.CategoryTheory.Monoidal.Rigid.Exact
import TauCeti.CategoryTheory.Semisimple.Object
import TauCeti.CategoryTheory.Simple.Biproduct

/-!
# Families of simple objects closed under Cartan products

The irreducible representations of a split reductive group in characteristic zero are indexed by
the monoid of dominant weights, and the tensor product `V_μ ⊗ V_ν` contains `V_(μ + ν)`, the
*Cartan product* of `V_μ` and `V_ν`. This file isolates that structure in a preadditive monoidal
category `C` with finite biproducts. A *Cartan family* (`TauCeti.IsCartanFamily`) is a family
`S : M → C` of pairwise nonisomorphic simple objects, indexed by a type `M` with an addition, such
that every object of `C` is a finite direct sum of members and `S (μ + ν)` is a subquotient of a
finite sum of copies of `S μ ⊗ S ν`. Nothing is assumed about the other constituents of
`S μ ⊗ S ν`, and the members need not have scalar endomorphisms.

Two properties of the index `M` then control the tensor structure of an abelian `C`.

* Suppose that every object of `C` has a right dual. If finitely many `g i` generate `M` under
  addition, the sum of the `S (g i)` tensor-generates `C`
  (`TauCeti.IsCartanFamily.isTensorGenerator_biproduct`). If `M` has a zero, it suffices that they
  generate `M` as a monoid, since `S 0` is a constituent of the unit
  (`TauCeti.IsCartanFamily.isTensorGenerator_biproduct_of_addSubmonoidClosure_eq_top`).
* Suppose that `M` is a monoid and that the unit of `C` is simple. If the multiples of every nonzero
  `μ` are pairwise distinct, then a tensor-closed hull of a single object consists of sums of units
  (`TauCeti.IsCartanFamily.isSumOfUnits_of_tensorLE`). A hull containing `S μ` and closed under
  tensor products contains all the `S (n • μ)`, `n ≥ 1`, but the hull of one object contains only
  finitely many simple objects up to isomorphism.

For the finite-dimensional representations of an affine group scheme over a field, a tensor
generator exists exactly when the group is of finite type (Deligne–Milne, Proposition 2.20). If
every object with a tensor-closed hull is a sum of units, the group is connected. In characteristic
zero the converse holds (Deligne–Milne, Corollary 2.22), but not in characteristic `p`: there the
group `μ_p` is connected, and the hull of its regular representation is everything.

The second statement needs the hypothesis on multiples: for the group `ℤ/2` over a field of
characteristic other than two, the trivial and the sign representation form a Cartan family indexed
by `ℤ/2`, and the hull of the regular representation is everything. It also needs the members to be
nonisomorphic: the powers `sgn ^ n` are indexed by `ℕ`.

## Main definitions

* `TauCeti.IsCartanFamily`: a complete family of simple objects closed under Cartan products.

## Main results

* `TauCeti.IsCartanFamily.of_isFiniteSemisimpleCategory` and
  `TauCeti.IsSplitSimpleFamily.isCartanFamily`: Cartan families from the simple objects of a finite
  semisimple category, and from a split simple family.
* `TauCeti.IsCartanFamily.of_iso` and `TauCeti.IsCartanFamily.comp_addEquiv`: replacing the members
  by isomorphic objects, and the index by an isomorphic one.
* `CategoryTheory.Equivalence.isCartanFamily_obj_iff`: Cartan families correspond under a monoidal
  equivalence.
* `TauCeti.IsCartanFamily.isTensorGenerator_biproduct`,
  `TauCeti.IsCartanFamily.isTensorGenerator_biproduct_of_addSubmonoidClosure_eq_top` and
  `TauCeti.IsCartanFamily.exists_isTensorGenerator`: tensor generators of a right rigid category.
* `TauCeti.IsCartanFamily.nonempty_iso_tensorUnit`: the member at `0` is the unit, if the unit is
  simple.
* `TauCeti.IsCartanFamily.isSumOfUnits_of_tensorLE`: if the unit is simple and the multiples of
  every nonzero index are pairwise distinct, an object with a tensor-closed hull is a
  finite sum of units.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.20 and Corollary 2.22.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VI.11.1, where the two arguments are applied to the Satake category.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti

universe v u v' u'

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [MonoidalCategory C] {M : Type*}

/-- A **Cartan family** in a monoidal category `C`: pairwise nonisomorphic simple objects `S μ`,
indexed by a type with an addition, such that every object of `C` is a finite direct sum of members
and `S (μ + ν)`, the Cartan product of `S μ` and `S ν`, is a subquotient of a finite sum of copies
of `S μ ⊗ S ν`. -/
structure IsCartanFamily [Add M] (S : M → C) : Prop where
  /-- The members of the family are simple. -/
  simple (μ : M) : Simple (S μ)
  /-- Isomorphic members have the same index. -/
  eq_of_iso {μ ν : M} (e : S μ ≅ S ν) : μ = ν
  /-- Every object is a finite direct sum of members of the family. -/
  exists_iso_biproduct (X : C) :
    ∃ (κ : Type) (_ : Finite κ) (f : κ → M), Nonempty (X ≅ ⨁ fun k ↦ S (f k))
  /-- The Cartan product `S (μ + ν)` is a constituent of `S μ ⊗ S ν`. -/
  subquotientHull_tensor (μ ν : M) : subquotientHull (S μ ⊗ S ν) (S (μ + ν))

/-- A split simple family over a field is a Cartan family as soon as `S (μ + ν)` is a constituent
of `S μ ⊗ S ν`. -/
theorem IsSplitSimpleFamily.isCartanFamily {k : Type*} [Field k] [CategoryTheory.Linear k C]
    [Add M] {S : M → C} (hS : IsSplitSimpleFamily k S)
    (h : ∀ μ ν, subquotientHull (S μ ⊗ S ν) (S (μ + ν))) : IsCartanFamily S where
  simple := hS.simple
  eq_of_iso := hS.eq_of_iso
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, e⟩ := hS.exists_iso_biproduct X
    exact ⟨κ, inferInstance, f, e⟩
  subquotientHull_tensor := h

namespace IsCartanFamily

variable [Add M] {S : M → C} (hS : IsCartanFamily S)
include hS

/-- Every simple object is isomorphic to a member of a Cartan family. -/
theorem exists_nonempty_iso (X : C) [Simple X] : ∃ μ, Nonempty (S μ ≅ X) := by
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  obtain ⟨k, hk⟩ := e.exists_nonempty_iso_of_biproduct
  exact ⟨f k, hk⟩

/-- A family isomorphic to a Cartan family is a Cartan family. -/
theorem of_iso {T : M → C} (e : ∀ μ, S μ ≅ T μ) : IsCartanFamily T where
  simple μ := have := hS.simple μ; Simple.of_iso (e μ).symm
  eq_of_iso {μ ν} i := hS.eq_of_iso (e μ ≪≫ i ≪≫ (e ν).symm)
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, ⟨i⟩⟩ := hS.exists_iso_biproduct X
    exact ⟨κ, inferInstance, f, ⟨i ≪≫ biproduct.mapIso fun k ↦ e (f k)⟩⟩
  subquotientHull_tensor μ ν := (subquotientHull _).prop_of_iso (e (μ + ν))
    ((hS.subquotientHull_tensor μ ν).mono_left (e μ ⊗ᵢ e ν).hom)

/-- Reindexing a Cartan family along an additive equivalence gives a Cartan family. -/
theorem comp_addEquiv {N : Type*} [Add N] (e : N ≃+ M) : IsCartanFamily fun ν ↦ S (e ν) where
  simple ν := hS.simple (e ν)
  eq_of_iso i := e.injective (hS.eq_of_iso i)
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, ⟨i⟩⟩ := hS.exists_iso_biproduct X
    exact ⟨κ, inferInstance, fun k ↦ e.symm (f k), by simpa using ⟨i⟩⟩
  subquotientHull_tensor μ ν := by simpa using hS.subquotientHull_tensor (e μ) (e ν)

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  [MonoidalCategory D]

/-- A monoidal equivalence sends Cartan families to Cartan families. -/
theorem map_equivalence (E : C ≌ D) [E.functor.Monoidal] :
    IsCartanFamily fun μ ↦ E.functor.obj (S μ) where
  simple μ := have := hS.simple μ; simple_obj E.functor (S μ)
  eq_of_iso i := hS.eq_of_iso (E.functor.preimageIso i)
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, ⟨i⟩⟩ := hS.exists_iso_biproduct (E.inverse.obj X)
    exact ⟨κ, inferInstance, f,
      ⟨(E.counitIso.app X).symm ≪≫ E.functor.mapIso i ≪≫ E.functor.mapBiproduct _⟩⟩
  subquotientHull_tensor μ ν := ((E.subquotientHull_obj_iff _ _).2
    (hS.subquotientHull_tensor μ ν)).mono_left (Functor.Monoidal.μIso E.functor _ _).inv

end IsCartanFamily

/-- A monoidal equivalence preserves and reflects Cartan families. -/
@[simp]
theorem _root_.CategoryTheory.Equivalence.isCartanFamily_obj_iff {D : Type u'} [Category.{v'} D]
    [Preadditive D] [HasFiniteBiproducts D] [MonoidalCategory D] [Add M] {S : M → C} (E : C ≌ D)
    [E.functor.Monoidal] : (IsCartanFamily fun μ ↦ E.functor.obj (S μ)) ↔ IsCartanFamily S := by
  let := E.inverseMonoidal
  exact ⟨fun h ↦ (h.map_equivalence E.symm).of_iso fun μ ↦ (E.unitIso.app (S μ)).symm,
    fun h ↦ h.map_equivalence E⟩

end Preadditive

attribute [local instance] Abelian.hasFiniteBiproducts

/-- In a finite semisimple abelian category, a family of pairwise nonisomorphic simple objects which
contains every simple object up to isomorphism is a Cartan family as soon as `S (μ + ν)` is a
constituent of `S μ ⊗ S ν`. -/
theorem IsCartanFamily.of_isFiniteSemisimpleCategory {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [IsFiniteSemisimpleCategory C] {M : Type*} [Add M] {S : M → C}
    (simple : ∀ μ, Simple (S μ)) (eq_of_iso : ∀ {μ ν}, (S μ ≅ S ν) → μ = ν)
    (complete : ∀ (X : C) [Simple X], ∃ μ, Nonempty (X ≅ S μ))
    (h : ∀ μ ν, subquotientHull (S μ ⊗ S ν) (S (μ + ν))) : IsCartanFamily S where
  simple := simple
  eq_of_iso := eq_of_iso
  exists_iso_biproduct X := by
    obtain ⟨κ, _, T, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.1
      (IsFiniteSemisimpleCategory.isSemisimpleObject X)
    choose f i using fun k ↦ complete (T k)
    exact ⟨κ, inferInstance, f, ⟨e ≪≫ biproduct.mapIso fun k ↦ (i k).some⟩⟩
  subquotientHull_tensor := h

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] {M : Type*} {S : M → C}

namespace IsCartanFamily

section Add

variable [Add M] (hS : IsCartanFamily S)
include hS

/-- A category with a Cartan family is finite semisimple. -/
theorem isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory C where
  isSemisimpleObject X := by
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
    exact IsSemisimpleObject.of_iso_biproduct (fun k ↦ hS.simple (f k)) e

/-- **Tensor generators from generators of the index.** Suppose that `C` is right rigid and has a
Cartan family `S : M → C`. An object `X` tensor-generates `C` if, for all `μ` in a set generating
`M` under addition, `S μ` is a subquotient of a finite sum of copies of a retract of a finite sum of
tensor powers of `X`. -/
theorem isTensorGenerator_of_closure_eq_top [RightRigidCategory C] {T : Set M}
    (hT : AddSubsemigroup.closure T = ⊤) {X : C}
    (hX : ∀ μ ∈ T, ∃ W, tensorPowRetractHull X W ∧ subquotientHull W (S μ)) :
    IsTensorGenerator X := by
  have := monoidalPreadditive_of_rightRigidCategory C
  have := hS.isFiniteSemisimpleCategory
  -- By rigidity `X ⊗ -` preserves monomorphisms and `- ⊗ X` preserves epimorphisms. The other two
  -- conditions hold since monomorphisms and epimorphisms split.
  have (X : C) : (tensorRight X).PreservesMonomorphisms :=
    ⟨fun f _ ↦ have := isSplitMono_of_mono f; inferInstance⟩
  have (X : C) : (tensorLeft X).PreservesEpimorphisms :=
    ⟨fun f _ ↦ have := (IsFiniteSemisimpleCategory.isSemisimpleObject _).isSplitEpi f
      inferInstance⟩
  refine .of_closure_eq_top (fun X ↦ ?_) hS.subquotientHull_tensor hT hX
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  exact ⟨κ, inferInstance, f, (subquotientHull _).prop_of_iso e.symm subquotientHull_self⟩

omit [Add M] hS in
/-- A finite direct sum of members of a family has each of these members in its tensor hull. -/
private theorem exists_tensorPowRetractHull_biproduct {ι : Type*} [Finite ι] (g : ι → M) (i : ι) :
    ∃ W, tensorPowRetractHull (⨁ fun i ↦ S (g i)) W ∧ subquotientHull W (S (g i)) :=
  ⟨S (g i), (tensorPowRetractHull _).prop_of_retract
    ((biproduct.bicone fun i ↦ S (g i)).retract i) (tensorPowRetractHull_self _),
    subquotientHull_self⟩

/-- If a finite family `g` generates `M` under addition, the sum of the members `S (g i)` of a
Cartan family tensor-generates a right rigid category. If `M` has a zero, it suffices to generate
`M` as a monoid
(`TauCeti.IsCartanFamily.isTensorGenerator_biproduct_of_addSubmonoidClosure_eq_top`). -/
theorem isTensorGenerator_biproduct [RightRigidCategory C] {ι : Type*} [Finite ι] {g : ι → M}
    (hg : AddSubsemigroup.closure (Set.range g) = ⊤) : IsTensorGenerator (⨁ fun i ↦ S (g i)) :=
  hS.isTensorGenerator_of_closure_eq_top hg <|
    Set.forall_mem_range.2 (exists_tensorPowRetractHull_biproduct g)

/-- **A Cartan family with finitely generated index gives a tensor generator** of a right rigid
category, namely the sum of the members at finitely many generators
(`TauCeti.IsCartanFamily.isTensorGenerator_biproduct`). -/
theorem exists_isTensorGenerator [RightRigidCategory C] [IsAddFG M] :
    ∃ X : C, IsTensorGenerator X := by
  obtain ⟨T, hT⟩ := AddSemigroup.exists_of_isAddFG M
  exact ⟨_, hS.isTensorGenerator_biproduct (g := ((↑) : T → M)) (by simpa using hT)⟩

end Add

/-- If `S 0 ⊗ S ν` is isomorphic to `S 0`, then `ν = 0`: the constituent `S (0 + ν) = S ν` of this
simple object is isomorphic to it. -/
private theorem eq_zero_of_tensor_iso [AddZeroClass M] (hS : IsCartanFamily S) {ν : M}
    (i : S 0 ⊗ S ν ≅ S 0) : ν = 0 := by
  have := hS.simple
  have h : subquotientHull (S 0) (S (0 + ν)) := (hS.subquotientHull_tensor 0 ν).mono_left i.hom
  rw [zero_add] at h
  obtain ⟨f, hf⟩ := (IsSemisimpleObject.of_simple (S 0)).subquotientHull_iff_exists_ne_zero.1 h
  have := isIso_of_hom_simple hf
  exact hS.eq_of_iso (asIso f)

/-- **The member at zero is the unit**, if the unit is simple. -/
theorem nonempty_iso_tensorUnit [AddZeroClass M] (hS : IsCartanFamily S) [Simple (𝟙_ C)] :
    Nonempty (S 0 ≅ 𝟙_ C) := by
  obtain ⟨μ, ⟨e⟩⟩ := hS.exists_nonempty_iso (𝟙_ C)
  obtain rfl := hS.eq_zero_of_tensor_iso (whiskerLeftIso _ e ≪≫ ρ_ _)
  exact ⟨e⟩

/-- In a Cartan family the member at zero is a constituent of the unit, if the tensor product is
additive. -/
theorem subquotientHull_tensorUnit [AddZeroClass M] (hS : IsCartanFamily S)
    [MonoidalPreadditive C] : subquotientHull (𝟙_ C) (S 0) := by
  have := hS.simple
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct (𝟙_ C)
  -- `S 0` is isomorphic to `S 0 ⊗ 𝟙_ C`, so to one of the `S 0 ⊗ S (f k)`, and then `f k = 0`.
  obtain ⟨k, ⟨i⟩⟩ := ((ρ_ (S 0)).symm ≪≫ whiskerLeftIso _ e ≪≫
    leftDistributor _ _).exists_nonempty_iso_of_biproduct
  rw [← hS.eq_zero_of_tensor_iso i]
  exact (subquotientHull _).prop_of_mono (biproduct.ι (fun k ↦ S (f k)) k ≫ e.inv)
    subquotientHull_self

/-- **Tensor generators from generators of the monoid.** If a finite family `g` generates `M` as an
additive monoid, the sum of the members `S (g i)` of a Cartan family tensor-generates a right rigid
category. The member at zero is reached since the zeroth tensor power is the unit. -/
theorem isTensorGenerator_biproduct_of_addSubmonoidClosure_eq_top [AddZeroClass M]
    (hS : IsCartanFamily S) [RightRigidCategory C] {ι : Type*} [Finite ι] {g : ι → M}
    (hg : AddSubmonoid.closure (Set.range g) = ⊤) : IsTensorGenerator (⨁ fun i ↦ S (g i)) := by
  have := monoidalPreadditive_of_rightRigidCategory C
  refine hS.isTensorGenerator_of_closure_eq_top (T := insert 0 (Set.range g)) ?_ ?_
  · refine top_unique fun μ _ ↦ ?_
    have hμ : μ ∈ (AddSubmonoid.closure (Set.range g) : Set M) := by simp [hg]
    rw [AddSubmonoid.closure_eq_zero_union] at hμ
    obtain rfl | hμ := hμ
    · exact AddSubsemigroup.subset_closure (Set.mem_insert _ _)
    · exact AddSubsemigroup.closure_mono (Set.subset_insert _ _) hμ
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨𝟙_ C, ObjectProperty.prop_unit _, hS.subquotientHull_tensorUnit⟩
    · exact exists_tensorPowRetractHull_biproduct g i

/-- **Tensor-closed hulls are trivial.** Suppose that the unit is simple and that the multiples of
every nonzero `μ : M` are pairwise distinct. If the hull of an object `X` is closed under tensor
products, then `X` is a finite sum of units. -/
theorem isSumOfUnits_of_tensorLE [AddMonoid M] (hS : IsCartanFamily S) [Simple (𝟙_ C)]
    (hM : ∀ μ : M, μ ≠ 0 → Function.Injective fun n : ℕ ↦ n • μ) (X : C)
    [(subquotientHull X).TensorLE (subquotientHull X) (subquotientHull X)] : IsSumOfUnits X := by
  obtain ⟨e₀⟩ := hS.nonempty_iso_tensorUnit
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  suffices hf : ∀ k, f k = 0 from
    .mk (e ≪≫ biproduct.mapIso fun k ↦ eqToIso (congrArg S (hf k)) ≪≫ e₀)
  intro k
  by_contra hk
  have hX : subquotientHull X (S (f k)) := (subquotientHull X).prop_of_mono
    (biproduct.ι (fun k ↦ S (f k)) k ≫ e.inv) subquotientHull_self
  have := hS.isFiniteSemisimpleCategory
  have := hS.simple
  exact Set.infinite_of_injective_forall_mem ((hM _ hk).comp Nat.succ_injective)
    (fun n ↦ hX.nsmul hS.subquotientHull_tensor n.succ_ne_zero)
    ((IsFiniteSemisimpleCategory.isSemisimpleObject X).finite_setOf_subquotientHull hS.eq_of_iso)

end IsCartanFamily

end TauCeti
