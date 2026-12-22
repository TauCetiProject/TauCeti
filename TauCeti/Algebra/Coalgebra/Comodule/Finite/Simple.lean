/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian

/-!
# Simple objects of the category of finite comodules

Over a field, a finite-dimensional comodule `M` is a simple object of the category
`TauCeti.FGComoduleCat` exactly when it is simple as a comodule, that is, when its lattice of
subcomodules is a simple order. This translates classifications of simple comodules into
classifications of simple objects.

## Main results

* `TauCeti.FGComoduleCat.simple_iff_isSimpleOrder`: the comparison of the two notions.
* `TauCeti.FGComoduleCat.isoOfBijective`: a bijective comodule morphism is an isomorphism.
* `TauCeti.FGComoduleCat.nonempty_iso_iff_exists_hom_bijective`: two finite comodules are
  isomorphic objects exactly when there is a bijective comodule morphism between them.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w

section Iso

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- A bijective morphism of finitely generated comodules, as an isomorphism of
`TauCeti.FGComoduleCat`. -/
noncomputable def isoOfBijective {M N : FGComoduleCat.{u, v, w} R C} (f : Comodule.Hom R C M N)
    (hf : Function.Bijective f) : M ≅ N :=
  isoOfLinearEquiv (LinearEquiv.ofBijective f.toLinearMap hf) f.map_coact

/-- The forward morphism of `FGComoduleCat.isoOfBijective` is the given one. -/
@[simp]
theorem isoOfBijective_hom {M N : FGComoduleCat.{u, v, w} R C} (f : Comodule.Hom R C M N)
    (hf : Function.Bijective f) : (isoOfBijective f hf).hom = ofHom f := by
  ext m
  exact LinearMap.congr_fun
    (isoOfLinearEquiv_hom_toLinearMap (LinearEquiv.ofBijective f.toLinearMap hf) f.map_coact) m

/-- Two finitely generated comodules are isomorphic objects exactly when there is a bijective
comodule morphism between them. -/
theorem nonempty_iso_iff_exists_hom_bijective {M N : FGComoduleCat.{u, v, w} R C} :
    Nonempty (M ≅ N) ↔ ∃ f : Comodule.Hom R C M N, Function.Bijective f :=
  ⟨fun ⟨e⟩ ↦ ⟨e.hom.hom, ConcreteCategory.bijective_of_isIso e.hom⟩,
    fun ⟨f, hf⟩ ↦ ⟨isoOfBijective f hf⟩⟩

end Iso

variable {k : Type u} [Field k] {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- **Simple objects are simple comodules.** Over a field, a finite-dimensional comodule is a simple
object of the category of finite-dimensional comodules exactly when it is nonzero and has no
subcomodules other than zero and itself. -/
theorem simple_iff_isSimpleOrder (M : FGComoduleCat.{u, v, w} k C) :
    Simple M ↔ IsSimpleOrder (Subcomodule k C M) := by
  let _ : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  constructor
  · intro hM
    have hne : (⊥ : Subcomodule k C M) ≠ ⊤ := fun h ↦ id_ne_zero M <| by
      ext m
      have hm : m ∈ (⊥ : Subcomodule k C M) := h ▸ Subcomodule.mem_top m
      exact Subcomodule.mem_bot.mp hm
    refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun W ↦ ?_ }
    let _ : Module.Finite k W := W.finite
    let i : of (R := k) (C := C) W ⟶ M := ofHom W.subtype
    have hi : Mono i := ConcreteCategory.mono_of_injective i W.subtype_injective
    by_cases h0 : i = 0
    · refine .inl (eq_bot_iff.mpr fun x hx ↦ Subcomodule.mem_bot.mpr ?_)
      have h : W.subtype ⟨x, hx⟩ = 0 := congrArg (fun f : of (R := k) (C := C) W ⟶ M ↦ f ⟨x, hx⟩) h0
      rwa [Subcomodule.subtype_apply] at h
    · have : IsIso i := isIso_of_mono_of_ne_zero h0
      refine .inr (eq_top_iff.mpr fun x _ ↦ ?_)
      obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso i).2 x
      have h : W.subtype y = x := hy
      rw [← h, Subcomodule.subtype_apply]
      exact y.property
  · intro hM
    refine ⟨fun {Y} f hf ↦ ⟨fun hiso h0 ↦ ?_, fun h0 ↦ ?_⟩⟩
    · refine bot_ne_top (α := Subcomodule k C M)
        (eq_bot_iff.mpr fun x _ ↦ Subcomodule.mem_bot.mpr ?_).symm
      obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso f).2 x
      rw [h0]
      exact zero_apply y
    · have hr : Comodule.Hom.range f.hom = ⊤ := (eq_bot_or_eq_top _).resolve_left fun hb ↦ h0 <| by
        ext y
        exact Subcomodule.mem_bot.mp (hb ▸ Comodule.Hom.mem_range_self f.hom y)
      have hs : Function.Surjective f := fun x ↦
        Comodule.Hom.mem_range.mp (hr ▸ Subcomodule.mem_top x)
      have : Epi f := ConcreteCategory.epi_of_surjective f hs
      exact isIso_of_mono_of_epi f

end TauCeti.FGComoduleCat
