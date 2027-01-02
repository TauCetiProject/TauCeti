/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Algebra.Algebra

import TauCeti.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Sympathetic algebras

Let `C` be a normed field and `p` a natural number (in the intended application, `C` is the
completion of an algebraic closure of a `p`-adic field). Following Colmez, a commutative Banach
`C`-algebra `Λ` is *sympathetic* when

* its norm is spectral, that is power-multiplicative: `‖x ^ n‖ = ‖x‖ ^ n` for `n ≥ 1`;
* it is connected: `Λ` is nonzero and `0` and `1` are its only idempotents (equivalently, its
  spectrum is connected);
* every element of the open unit ball around `1` has a `p`-th root.

Colmez and Nizioł add two conditions, which make the category behave well when the residue field
of `C` is countable: the continuous `C`-algebra maps `Λ → C` (the `C`-valued points) separate
the elements of `Λ`, and `Λ` is of countable type, the span of a sequence being dense.

Sympathetic algebras with continuous `C`-algebra maps form the category
`TauCeti.SympatheticAlgebra p C`. Its covariant functors to `ℚ_p`-vector spaces are the
sympathetic Vector Spaces on which Banach–Colmez spaces are built. When `C` is complete and
algebraically closed and `p ≠ 0`, `C` itself is a sympathetic algebra
(`TauCeti.SympatheticAlgebra.point`), the
point at which those functors are evaluated to recover their `C`-points. It is an initial object
(`TauCeti.SympatheticAlgebra.isInitialPoint`): the structure map `C → Λ` is the only continuous
`C`-algebra map, so a natural transformation out of a constant functor on sympathetic algebras
is determined by its component at the point (`TauCeti.SympatheticVectorSpace.constHomLinearEquiv`).

## Main definitions

* `TauCeti.IsSympathetic p C Λ`: the normed `C`-algebra `Λ` is sympathetic.
* `TauCeti.SympatheticAlgebra p C`: the category of sympathetic Banach `C`-algebras, with
  continuous `C`-algebra homomorphisms as morphisms.
* `TauCeti.SympatheticAlgebra.point p C`: the field `C`, complete and algebraically closed, as a
  sympathetic algebra over itself, for `p ≠ 0`.

## Main results

* `TauCeti.SympatheticAlgebra.completeSpace_base`: a normed field which has a sympathetic algebra is
  complete.
* `TauCeti.SympatheticAlgebra.isInitialPoint`: for `C` complete and algebraically closed and
  `p ≠ 0`, the point is an initial sympathetic algebra.

## References

* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu 1 (2002), 331–439,
  §2.
* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §3.1.1 and footnote 6.
-/

public section

universe u v

open CategoryTheory Limits

namespace TauCeti

/-- A normed commutative `C`-algebra `Λ` is **sympathetic** (Colmez; with the two extra conditions
of Colmez–Nizioł) when its norm is power-multiplicative, it is connected, the `p`-th power map
hits every element at distance less than `1` from `1`, its `C`-valued points separate its
elements, and it is of countable type. Completeness is not part of this predicate; the objects of
`TauCeti.SympatheticAlgebra p C` are complete. -/
structure IsSympathetic (p : ℕ) (C : Type u) (Λ : Type v) [NormedField C] [NormedCommRing Λ]
    [NormedAlgebra C Λ] : Prop where
  /-- The norm is spectral: `‖x ^ n‖ = ‖x‖ ^ n` for `n ≥ 1`. -/
  isPowMul_norm : IsPowMul (norm : Λ → ℝ)
  /-- A connected algebra is nonzero. -/
  nontrivial : Nontrivial Λ
  /-- A connected algebra has no idempotents other than `0` and `1`. -/
  eq_zero_or_eq_one_of_isIdempotentElem : ∀ e : Λ, IsIdempotentElem e → e = 0 ∨ e = 1
  /-- Every element at distance less than `1` from `1` is a `p`-th power. -/
  exists_pow_eq : ∀ x : Λ, ‖x - 1‖ < 1 → ∃ y : Λ, y ^ p = x
  /-- The continuous `C`-algebra maps `Λ → C` separate the elements of `Λ`. -/
  exists_apply_ne_zero : ∀ x : Λ, x ≠ 0 → ∃ φ : Λ →A[C] C, φ x ≠ 0
  /-- `Λ` is of countable type: some sequence has dense `C`-linear span. -/
  exists_dense_span : ∃ v : ℕ → Λ, Dense (Submodule.span C (Set.range v) : Set Λ)

namespace IsSympathetic

variable {p : ℕ} {C : Type u} {Λ : Type v} [NormedField C] [NormedCommRing Λ] [NormedAlgebra C Λ]

/-- The `C`-valued points of a sympathetic algebra are jointly injective. -/
theorem eq_of_forall_apply_eq (h : IsSympathetic p C Λ) {x y : Λ}
    (hxy : ∀ φ : Λ →A[C] C, φ x = φ y) : x = y := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := h.exists_apply_ne_zero (x - y) (sub_ne_zero.mpr hne)
  exact hφ (by rw [map_sub, hxy φ, sub_self])

end IsSympathetic

variable (p : ℕ) (C : Type u) [NormedField C]

/-- An algebraically closed normed field `C` is a sympathetic algebra over itself, for every
`p ≠ 0`. -/
theorem isSympathetic_self [IsAlgClosed C] (hp : p ≠ 0) : IsSympathetic p C C where
  isPowMul_norm x n _ := _root_.norm_pow x n
  nontrivial := inferInstance
  eq_zero_or_eq_one_of_isIdempotentElem e he := IsIdempotentElem.iff_eq_zero_or_one.mp he
  exists_pow_eq x _ := IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hp)
  exists_apply_ne_zero x hx := ⟨ContinuousAlgHom.id C C, hx⟩
  exists_dense_span := ⟨fun _ => 1, by
    rw [Set.range_const, (Submodule.span_singleton_eq_top_iff C (1 : C)).mpr
      fun v => ⟨v, mul_one v⟩]
    exact dense_univ⟩

/-- **The category of sympathetic algebras** over `C`: complete normed commutative `C`-algebras
that are sympathetic (`TauCeti.IsSympathetic`). Its morphisms are the continuous `C`-algebra
homomorphisms. -/
structure SympatheticAlgebra where
  /-- The underlying Banach algebra. -/
  carrier : Type v
  [isNormedCommRing : NormedCommRing carrier]
  [isNormedAlgebra : NormedAlgebra C carrier]
  [isCompleteSpace : CompleteSpace carrier]
  /-- The algebra is sympathetic. -/
  isSympathetic : IsSympathetic p C carrier

namespace SympatheticAlgebra

attribute [instance] isNormedCommRing isNormedAlgebra isCompleteSpace

variable {p C}

instance : CoeSort (SympatheticAlgebra.{u, v} p C) (Type v) := ⟨carrier⟩

attribute [coe] carrier

instance (Λ : SympatheticAlgebra.{u, v} p C) : Nontrivial Λ := Λ.isSympathetic.nontrivial

instance (Λ : SympatheticAlgebra.{u, v} p C) : NormOneClass Λ :=
  Λ.isSympathetic.isPowMul_norm.normOneClass

/-- A normed field `C` which has a sympathetic algebra `Λ` is complete. -/
theorem completeSpace_base (Λ : SympatheticAlgebra.{u, v} p C) : CompleteSpace C := by
  -- A point `Λ → C` makes `C` a retract of `Λ`.
  obtain ⟨φ, -⟩ := Λ.isSympathetic.exists_apply_ne_zero 1 one_ne_zero
  exact .of_comp_eq_id φ (algebraMap C Λ) (funext fun c ↦ AlgHomClass.commutes φ c) φ.continuous
    (algebraMap_isometry C Λ).uniformContinuous

/-- The sympathetic algebra given by a complete sympathetic normed `C`-algebra. -/
abbrev of (Λ : Type v) [NormedCommRing Λ] [NormedAlgebra C Λ] [CompleteSpace Λ]
    (h : IsSympathetic p C Λ) : SympatheticAlgebra.{u, v} p C :=
  ⟨Λ, h⟩

variable {Λ Λ' Λ'' : SympatheticAlgebra.{u, v} p C}

/-- A morphism of sympathetic algebras: a continuous `C`-algebra homomorphism. -/
@[ext]
structure Hom (Λ Λ' : SympatheticAlgebra.{u, v} p C) where
  /-- The underlying continuous `C`-algebra homomorphism. -/
  hom : Λ →A[C] Λ'

instance : Category (SympatheticAlgebra.{u, v} p C) where
  Hom := Hom
  id Λ := ⟨ContinuousAlgHom.id C Λ⟩
  comp f g := ⟨g.hom.comp f.hom⟩

@[simp]
theorem hom_id : (𝟙 Λ : Λ ⟶ Λ).hom = ContinuousAlgHom.id C Λ :=
  (rfl)

@[simp]
theorem hom_comp (f : Λ ⟶ Λ') (g : Λ' ⟶ Λ'') : (f ≫ g).hom = g.hom.comp f.hom :=
  (rfl)

/-- Two morphisms of sympathetic algebras with the same underlying map are equal. -/
@[ext]
theorem hom_ext {f f' : Λ ⟶ Λ'} (h : f.hom = f'.hom) : f = f' :=
  Hom.ext h

/-- The morphism of sympathetic algebras given by a continuous `C`-algebra homomorphism. -/
abbrev ofHom (f : Λ →A[C] Λ') : Λ ⟶ Λ' :=
  ⟨f⟩

@[simp]
theorem hom_ofHom (f : Λ →A[C] Λ') : (ofHom f).hom = f :=
  (rfl)

@[simp]
theorem ofHom_hom (f : Λ ⟶ Λ') : ofHom f.hom = f :=
  (rfl)

variable (p C) in
/-- **The point**: a complete, algebraically closed normed field `C` as a sympathetic algebra
over itself, for `p ≠ 0`. Evaluating a sympathetic Vector Space here gives its `C`-points. -/
abbrev point [CompleteSpace C] [IsAlgClosed C] [NeZero p] : SympatheticAlgebra.{u, u} p C :=
  of C (isSympathetic_self p C (NeZero.ne p))

section Point

variable [CompleteSpace C] [IsAlgClosed C] [NeZero p]

variable (p C) in
/-- **The point is initial**: for every sympathetic algebra `Λ`, the structure map `C → Λ` is the
unique continuous `C`-algebra map. -/
def isInitialPoint : IsInitial (point p C) :=
  IsInitial.ofUniqueHom
    (fun Λ => ofHom { Algebra.ofId C Λ with cont := continuous_algebraMap C Λ })
    fun _ _ => hom_ext <| ContinuousAlgHom.coe_inj.mp <| Subsingleton.elim _ _

/-- The unique morphism out of the point is the structure map `C → Λ`. -/
@[simp]
theorem isInitialPoint_to_hom_apply (Λ : SympatheticAlgebra.{u, u} p C) (c : C) :
    ((isInitialPoint p C).to Λ).hom c = algebraMap C Λ c :=
  (rfl)

instance : HasInitial (SympatheticAlgebra.{u, u} p C) :=
  (isInitialPoint p C).hasInitial

end Point

end SympatheticAlgebra

end TauCeti
