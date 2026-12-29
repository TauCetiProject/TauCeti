/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Tensor.Generator
public import TauCeti.CategoryTheory.Monoidal.SubquotientHull
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import TauCeti.CategoryTheory.Semisimple.Multiplicity
import TauCeti.CategoryTheory.Semisimple.Object

/-!
# Families of simple objects closed under Cartan products

The irreducible representations of a split reductive group in characteristic zero are indexed by
the monoid of dominant weights, and the tensor product `V_μ ⊗ V_ν` contains `V_(μ + ν)`, the
*Cartan product* of `V_μ` and `V_ν`. This file isolates that structure in an arbitrary monoidal
category `C`. A *Cartan family* (`TauCeti.IsCartanFamily`) is a family `S : M → C` of pairwise
nonisomorphic simple objects, indexed by a type `M` with an addition, such that every object of `C`
is a finite direct sum of members and `S (μ + ν)` is a subquotient of a finite sum of copies of
`S μ ⊗ S ν`. Nothing is assumed about the other constituents of `S μ ⊗ S ν`, and the members need
not have scalar endomorphisms.

Two properties of the index `M` then control the tensor structure of `C`.

* If `M` is finitely generated, the sum of the `S g` over a finite set of generators
  tensor-generates `C` (`TauCeti.IsCartanFamily.exists_isTensorGenerator`).
* If the multiples of every nonzero `μ` are pairwise distinct, then a tensor-closed hull of a
  single object consists of sums of units (`TauCeti.IsCartanFamily.isSumOfUnits_of_tensorLE`). A
  hull containing `S μ` and closed under tensor products contains all the `S (n • μ)`, `n ≥ 1`, but
  the hull of one object contains only finitely many simple objects up to isomorphism.

For the representations of an affine group scheme these are the categorical forms of being of finite
type and of being connected (Deligne–Milne, Proposition 2.20 and Corollary 2.22).

The second statement needs the hypothesis on multiples: for the group `ℤ/2` the trivial and the sign
representation form a Cartan family indexed by `ℤ/2`, and the hull of the regular representation is
everything. It also needs the members to be nonisomorphic: the powers `sgn ^ n` are indexed by `ℕ`.

## Main definitions

* `TauCeti.IsCartanFamily`: a complete family of simple objects closed under Cartan products.

## Main results

* `TauCeti.IsCartanFamily.of_isFiniteSemisimpleCategory` and
  `TauCeti.IsSplitSimpleFamily.isCartanFamily`: Cartan families from the simple objects of a finite
  semisimple category, and from a split simple family.
* `TauCeti.isCartanFamily_obj_iff`: Cartan families correspond under a monoidal equivalence.
* `TauCeti.exists_isTensorGenerator_of_isAddFG`: tensor generation, without simplicity.
* `TauCeti.IsCartanFamily.nonempty_iso_tensorUnit`: the member at `0` is the unit.
* `TauCeti.IsCartanFamily.finite_setOf_subquotientHull`: a hull contains finitely many members.
* `TauCeti.IsCartanFamily.isSumOfUnits_of_tensorLE`: tensor-closed hulls are trivial.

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

section Definition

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

end Definition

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

section Transport

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [MonoidalCategory D] {M : Type*} [Add M] {S : M → C}

/-- A family isomorphic to a Cartan family is a Cartan family. -/
theorem IsCartanFamily.of_iso (hS : IsCartanFamily S) {T : M → C} (e : ∀ μ, S μ ≅ T μ) :
    IsCartanFamily T where
  simple μ := have := hS.simple μ; Simple.of_iso (e μ).symm
  eq_of_iso {μ ν} i := hS.eq_of_iso (e μ ≪≫ i ≪≫ (e ν).symm)
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, ⟨i⟩⟩ := hS.exists_iso_biproduct X
    exact ⟨κ, inferInstance, f, ⟨i ≪≫ biproduct.mapIso fun k ↦ e (f k)⟩⟩
  subquotientHull_tensor μ ν := subquotientHull_le_of_mem
    ((subquotientHull _).prop_of_iso (e μ ⊗ᵢ e ν).symm subquotientHull_self) _
    ((subquotientHull _).prop_of_iso (e (μ + ν)) (hS.subquotientHull_tensor μ ν))

/-- A monoidal equivalence sends Cartan families to Cartan families. -/
theorem IsCartanFamily.map_equivalence (hS : IsCartanFamily S) (E : C ≌ D) [E.functor.Monoidal] :
    IsCartanFamily fun μ ↦ E.functor.obj (S μ) where
  simple μ := have := hS.simple μ; simple_obj E.functor (S μ)
  eq_of_iso i := hS.eq_of_iso (E.functor.preimageIso i)
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, ⟨i⟩⟩ := hS.exists_iso_biproduct (E.inverse.obj X)
    exact ⟨κ, inferInstance, f,
      ⟨(E.counitIso.app X).symm ≪≫ E.functor.mapIso i ≪≫ E.functor.mapBiproduct _⟩⟩
  subquotientHull_tensor μ ν := subquotientHull_le_of_mem
    ((subquotientHull _).prop_of_iso (Functor.Monoidal.μIso E.functor _ _) subquotientHull_self) _
    ((E.subquotientHull_obj_iff _ _).2 (hS.subquotientHull_tensor μ ν))

/-- A monoidal equivalence preserves and reflects Cartan families. -/
@[simp]
theorem isCartanFamily_obj_iff (E : C ≌ D) [E.functor.Monoidal] :
    (IsCartanFamily fun μ ↦ E.functor.obj (S μ)) ↔ IsCartanFamily S := by
  let := E.inverseMonoidal
  exact ⟨fun h ↦ (h.map_equivalence E.symm).of_iso fun μ ↦ (E.unitIso.app (S μ)).symm,
    fun h ↦ h.map_equivalence E⟩

end Transport

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] {M : Type*} {S : M → C}

/-- **Tensor generators from generators of the index.** Let `S : M → C` be a family of objects of a
rigid abelian category, indexed by a type `M` with an addition, such that every object is a
subquotient of a finite direct sum of members and `S (μ + ν)` is a constituent of `S μ ⊗ S ν`. If
`M` is finitely generated, then `C` has a tensor generator, namely the sum of the `S g` over a
finite set of generators `g`. The members of `S` need not be simple. -/
theorem exists_isTensorGenerator_of_isAddFG [RigidCategory C] [Add M] [IsAddFG M]
    (hS : ∀ X : C, ∃ (κ : Type) (_ : Finite κ) (f : κ → M), subquotientHull (⨁ fun k ↦ S (f k)) X)
    (hadd : ∀ μ ν : M, subquotientHull (S μ ⊗ S ν) (S (μ + ν))) :
    ∃ X : C, IsTensorGenerator X := by
  -- Tensoring has adjoints on both sides, so it is additive.
  have := monoidalPreadditive_of_isLeftAdjoint C
  obtain ⟨T, hT⟩ := AddSemigroup.exists_of_isAddFG M
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin T
  let F (i : Fin n) : C := S (σ.symm i)
  have hSμ (μ : M) : ∃ W, tensorPowRetractHull (⨁ F) W ∧ subquotientHull W (S μ) := by
    have hμ : μ ∈ AddSubsemigroup.closure (T : Set M) := hT ▸ AddSubsemigroup.mem_top μ
    induction hμ using AddSubsemigroup.closure_induction with
    | mem g hg =>
      -- A generator is a summand of `⨁ F`.
      have hF : F (σ ⟨g, hg⟩) = S g := by simp [F]
      rw [← hF]
      exact ⟨_, (tensorPowRetractHull (⨁ F)).prop_of_retract
        ⟨biproduct.ι F _, biproduct.π F _, biproduct.ι_π_self F _⟩ (tensorPowRetractHull_self _),
        subquotientHull_self⟩
    | add μ ν _ _ hμ hν =>
      obtain ⟨V, hV, hVμ⟩ := hμ
      obtain ⟨W, hW, hWν⟩ := hν
      exact ⟨V ⊗ W, ObjectProperty.prop_tensor hV hW,
        subquotientHull_le_of_mem (hVμ.tensor hWν) _ (hadd μ ν)⟩
  refine ⟨⨁ F, .of_tensorPowRetractHull fun Y ↦ ?_⟩
  obtain ⟨κ, _, f, hf⟩ := hS Y
  choose W hW hWf using fun k ↦ hSμ (f k)
  refine ⟨⨁ W, tensorPowRetractHull_biproduct hW, subquotientHull_le_of_mem ?_ _ hf⟩
  exact subquotientHull_biproduct _ fun k ↦ subquotientHull_le_of_mem
    ((subquotientHull (⨁ W)).prop_of_mono (biproduct.ι W k) subquotientHull_self) _ (hWf k)

namespace IsCartanFamily

section Add

variable [Add M] (hS : IsCartanFamily S)
include hS

/-- A category with a Cartan family is finite semisimple. -/
theorem isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory C where
  isSemisimpleObject X := by
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
    exact IsSemisimpleObject.of_iso_biproduct (fun k ↦ hS.simple (f k)) e

/-- **A finitely generated Cartan family gives a tensor generator.** -/
theorem exists_isTensorGenerator [RigidCategory C] [IsAddFG M] :
    ∃ X : C, IsTensorGenerator X :=
  exists_isTensorGenerator_of_isAddFG (S := S) (fun X ↦ by
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
    exact ⟨κ, inferInstance, f, (subquotientHull _).prop_of_iso e.symm subquotientHull_self⟩)
    hS.subquotientHull_tensor

/-- Every simple object is isomorphic to a member of a Cartan family. -/
theorem exists_nonempty_iso (X : C) [Simple X] : ∃ μ, Nonempty (S μ ≅ X) := by
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  have hf (k : κ) := hS.simple (f k)
  obtain ⟨a, ha⟩ := exists_equiv_of_iso_biproduct_simples (fun _ : Unit ↦ X) _
    (biproductUniqueIso (fun _ : Unit ↦ X) ≪≫ e)
  exact ⟨f (a ()), (ha ()).map Iso.symm⟩

/-- The hull of an object contains only finitely many members of a Cartan family. -/
theorem finite_setOf_subquotientHull (X : C) : {μ | subquotientHull X (S μ)}.Finite := by
  have := hS.isFiniteSemisimpleCategory
  have := hS.simple
  -- The members in the hull of `X` are the simple objects of nonzero multiplicity in `X`.
  refine Set.Finite.of_injOn (f := fun μ ↦ SimpleClasses.classOf (S μ))
    (t := (simpleMultiplicities X).support) (fun μ hμ ↦ ?_) (fun μ _ ν _ h ↦ ?_)
    (Finset.finite_toSet _)
  · rw [Finset.mem_coe, Finsupp.mem_support_iff, simpleMultiplicities_apply_classOf_ne_zero_iff]
    exact (IsFiniteSemisimpleCategory.isSemisimpleObject X
      ).subquotientHull_iff_exists_ne_zero.1 hμ
  · obtain ⟨e⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).1 h
    exact hS.eq_of_iso e

end Add

section AddMonoid

variable [AddMonoid M] (hS : IsCartanFamily S)
include hS

/-- **The member at zero is the unit**, if the unit is simple. -/
theorem nonempty_iso_tensorUnit [Simple (𝟙_ C)] : Nonempty (S 0 ≅ 𝟙_ C) := by
  obtain ⟨μ, ⟨e⟩⟩ := hS.exists_nonempty_iso (𝟙_ C)
  have := hS.simple
  -- `S μ = S (0 + μ)` is a constituent of `S 0 ⊗ S μ ≅ S 0`, so it is isomorphic to `S 0`.
  have h : subquotientHull (S 0) (S (0 + μ)) := subquotientHull_le_of_mem
    ((subquotientHull (S 0)).prop_of_iso (whiskerLeftIso _ e ≪≫ ρ_ _).symm subquotientHull_self) _
    (hS.subquotientHull_tensor 0 μ)
  rw [zero_add] at h
  obtain ⟨f, hf⟩ := (IsSemisimpleObject.of_simple (S 0)).subquotientHull_iff_exists_ne_zero.1 h
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm ≪≫ e⟩

/-- A tensor-closed hull which contains `S μ` contains `S (n • μ)` for all `n ≠ 0`. -/
theorem subquotientHull_nsmul {X : C}
    [(subquotientHull X).TensorLE (subquotientHull X) (subquotientHull X)] {μ : M}
    (h : subquotientHull X (S μ)) {n : ℕ} (hn : n ≠ 0) : subquotientHull X (S (n • μ)) := by
  induction n, Nat.one_le_iff_ne_zero.2 hn using Nat.le_induction with
  | base => rwa [one_nsmul]
  | succ n hn ih =>
    rw [succ_nsmul]
    exact subquotientHull_le_of_mem (ObjectProperty.prop_tensor (ih (by lia)) h) _
      (hS.subquotientHull_tensor _ _)

/-- **Tensor-closed hulls are trivial.** Suppose that the unit is simple and that the multiples of
every nonzero `μ : M` are pairwise distinct. If the hull of an object `X` is closed under tensor
products, then `X` is a finite sum of units. -/
theorem isSumOfUnits_of_tensorLE [Simple (𝟙_ C)]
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
  exact Set.infinite_of_injective_forall_mem ((hM _ hk).comp Nat.succ_injective)
    (fun n ↦ hS.subquotientHull_nsmul hX n.succ_ne_zero) (hS.finite_setOf_subquotientHull X)

end AddMonoid

end IsCartanFamily

end TauCeti
