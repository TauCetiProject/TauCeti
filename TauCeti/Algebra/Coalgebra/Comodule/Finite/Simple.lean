/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
import TauCeti.Algebra.Coalgebra.Subcomodule.Finrank
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.RingTheory.Flat.Semisimple

/-!
# Simple objects of the category of finite comodules

Let `C` be a flat coalgebra over a Noetherian ring `R`, for example any coalgebra over a field. A
finitely generated comodule `M` is a simple object of the category `TauCeti.FGComoduleCat` exactly
when it is simple as a comodule, that is, when its lattice of subcomodules is a simple order. This
translates classifications of simple comodules into classifications of simple objects. Both
directions are instances.

## Main results

* `TauCeti.FGComoduleCat.simple_iff_isSimpleOrder`: the comparison of the two notions.
* `TauCeti.FGComoduleCat.simple_of_isSimpleOrder`,
  `TauCeti.FGComoduleCat.isSimpleOrder_of_simple`: its two directions, as instances.
* `TauCeti.FGComoduleCat.simple_tensorUnit`: over a field, the trivial one-dimensional comodule is
  simple.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Type v} [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [Module.Flat R C]

/-- **Simple objects are simple comodules.** Over a Noetherian ring and for a flat coalgebra, a
finitely generated comodule is a simple object of the category of finitely generated comodules
exactly when it is nonzero and has no subcomodules other than zero and itself. -/
theorem simple_iff_isSimpleOrder (M : FGComoduleCat.{u, v, w} R C) :
    Simple M ↔ IsSimpleOrder (Subcomodule R C M) := by
  constructor
  · intro hM
    have hne : (⊥ : Subcomodule R C M) ≠ ⊤ := fun h ↦ id_ne_zero M <|
      ConcreteCategory.hom_ext _ _ fun m ↦ by
        rw [ConcreteCategory.id_apply, zero_apply]
        exact Subcomodule.mem_bot.mp (h ▸ Subcomodule.mem_top m)
    refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun W ↦ ?_ }
    let _ : Module.Finite R W := W.finite
    let i : of (R := R) (C := C) W ⟶ M := ofHom W.subtype
    have hi (y : W) : i y = y := (ofHom_apply W.subtype y).trans (Subcomodule.subtype_apply W y)
    have hr : LinearMap.range W.subtype.toLinearMap = W.toSubmodule := W.range_subtype_toLinearMap
    have : Mono i := ConcreteCategory.mono_of_injective i W.subtype_injective
    by_cases h0 : i = 0
    · refine .inl (Subcomodule.toSubmodule_eq_bot.mp ?_)
      rw [← hr, LinearMap.range_eq_bot]
      refine LinearMap.ext fun y ↦ ?_
      rw [Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply, ← hi y, h0, zero_apply,
        LinearMap.zero_apply]
    · have : IsIso i := isIso_of_mono_of_ne_zero h0
      refine .inr (Subcomodule.toSubmodule_eq_top.mp ?_)
      rw [← hr, LinearMap.range_eq_top]
      intro x
      obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso i).2 x
      exact ⟨y, by rw [Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply, ← hi y, hy]⟩
  · intro hM
    refine ⟨fun {Y} f hf ↦ ⟨fun hiso h0 ↦ ?_, fun h0 ↦ ?_⟩⟩
    · refine bot_ne_top (α := Subcomodule R C M)
        (eq_bot_iff.mpr fun x _ ↦ Subcomodule.mem_bot.mpr ?_).symm
      obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso f).2 x
      rw [h0, zero_apply]
    · have hr : Comodule.Hom.range f.hom = ⊤ :=
        Comodule.Hom.range_eq_top_of_ne_zero fun h ↦ h0 (ObjectProperty.hom_ext _ h)
      have hs : Function.Surjective f := fun x ↦
        Comodule.Hom.mem_range.mp (hr ▸ Subcomodule.mem_top x)
      have : Epi f := ConcreteCategory.epi_of_surjective f hs
      exact isIso_of_mono_of_epi f

/-- A finitely generated simple comodule is a simple object of the category of finitely generated
comodules. -/
instance simple_of_isSimpleOrder (M : FGComoduleCat.{u, v, w} R C)
    [IsSimpleOrder (Subcomodule R C M)] : Simple M :=
  (simple_iff_isSimpleOrder M).mpr ‹_›

/-- A simple object of the category of finitely generated comodules is a simple comodule. -/
instance isSimpleOrder_of_simple (M : FGComoduleCat.{u, v, w} R C) [Simple M] :
    IsSimpleOrder (Subcomodule R C M) :=
  (simple_iff_isSimpleOrder M).mp ‹_›

/-- The tensor unit of the finite comodules over a bialgebra over a field is simple, being
one-dimensional. -/
instance simple_tensorUnit {K : Type u} [Field K] {H : Type v} [Semiring H] [Bialgebra K H] :
    Simple (𝟙_ (FGComoduleCat.{u, v, u} K H)) :=
  have : Module.Flat K H := .of_isSemisimpleRing
  -- The module underlying the tensor unit is `K`.
  (simple_iff_isSimpleOrder _).2 (Subcomodule.isSimpleOrder_of_finrank_eq_one
    (Module.finrank_self K))

end TauCeti.FGComoduleCat
