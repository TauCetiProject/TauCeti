/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Noetherian.Defs

import TauCeti.CategoryTheory.Endomorphism
import TauCeti.CategoryTheory.Preadditive.ModCat.EndNilpotent
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Nil subsets of the endomorphism ring of an Artinian or Noetherian module

Let `M` be an Artinian or Noetherian module over a ring `R`. A subset `I` of `Module.End R M`
that is closed under multiplication and consists of nilpotent endomorphisms is nilpotent: all
products of some fixed number of members of `I` vanish
(`Module.End.exists_prod_eq_zero_of_isNilpotent`). For nil subrings this is Fisher's
theorem for Artinian modules and Small's theorem for Noetherian modules
[Fisher 1972, Thms. 1.5 and 2.1]; in particular nil one-sided ideals of `Module.End R M` are
nilpotent [AF, Thm. 29.2].

This is the case of the one-object category `SingleObj Rᵐᵒᵖ` of the statement for modules over a
preadditive category, `TauCeti.ModCat.exists_prod_eq_zero_of_isNilpotent`. The equivalence
`TauCeti.moduleCatEquivModCat R` carries `M` to a module over `SingleObj Rᵐᵒᵖ` that is Artinian
or Noetherian with `M`, and its functor embeds `Module.End R M` into the endomorphism ring of
that module.

## References

* J. W. Fisher, *Nil subrings of endomorphism rings of modules*, Proc. Amer. Math. Soc. 34
  (1972), 75–78, Theorems 1.5 and 2.1.
* [AF] F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics 13, Springer (1992), §29, Theorem 29.2.
-/

public section

open CategoryTheory TauCeti

universe u v

/-- **Multiplicatively closed nil sets of endomorphisms of an Artinian or Noetherian module are
nilpotent.** If `M` is Artinian or Noetherian and `I ⊆ Module.End R M` is closed under
multiplication and consists of nilpotent endomorphisms, then all products of some fixed number of
members of `I` vanish. For nil subrings this is due to Fisher (Artinian case) and Small
(Noetherian case) [Fisher 1972, Thms. 1.5 and 2.1]. -/
theorem Module.End.exists_prod_eq_zero_of_isNilpotent {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (hM : IsArtinian R M ∨ IsNoetherian R M)
    (I : Set (Module.End R M)) (hI : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I)
    (hnil : ∀ a ∈ I, IsNilpotent a) :
    ∃ n : ℕ, ∀ a : Fin n → Module.End R M, (∀ i, a i ∈ I) → (List.ofFn a).prod = 0 := by
  let e := moduleCatEquivModCat R
  -- The ring embedding `Module.End R M → End (e.functor.obj M)`.
  let φ : Module.End R M →+* CategoryTheory.End (e.functor.obj (ModuleCat.of R M)) :=
    (e.functor.mapEndRingHom _).comp (ModuleCat.endRingEquiv (ModuleCat.of R M)).symm.toRingHom
  have hφ : Function.Injective φ := by
    have h : Function.Injective (e.functor.mapEndRingHom (ModuleCat.of R M)) := by
      rw [Functor.coe_mapEndRingHom, Functor.mapEnd_injective_iff]
      exact e.functor.map_injective
    exact h.comp (ModuleCat.endRingEquiv _).symm.injective
  have hF : IsArtinianObject (e.functor.obj (ModuleCat.of R M)) ∨
      IsNoetherianObject (e.functor.obj (ModuleCat.of R M)) := by
    rwa [ModuleCat.isArtinianObject_moduleCatEquivModCat_iff,
      ModuleCat.isNoetherianObject_moduleCatEquivModCat_iff]
  obtain ⟨n, hn⟩ := ModCat.exists_prod_eq_zero_of_isNilpotent hF (φ '' I)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b, hI a ha b hb, map_mul φ a b⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact (hnil a ha).map φ)
  refine ⟨n, fun a ha ↦ hφ ?_⟩
  rw [map_list_prod, List.map_ofFn, map_zero]
  exact hn _ fun i ↦ ⟨a i, ha i, rfl⟩
