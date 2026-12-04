/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Cover
public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Basic
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic

import Mathlib.Order.Radical

/-!
# Nakayama's lemma for finitely generated modules over a preadditive category

For a preadditive category `C` and a module `M : ModCat C`, the radical `J(C)` of the category
acts on `M` inside each maximal submodule; in particular it acts by zero on simple modules.
Hence `J(C) · M` is superfluous in every module whose submodule lattice is coatomic, in every
value universe, and in particular in every finitely generated module `M : ModCat.{v} C`, where
`v` is the universe of the morphisms of `C`. No T-nilpotence hypothesis is needed.
Consequently, on a projective module an endomorphism that is the identity modulo a superfluous
submodule is invertible; this applies to `J(C) · M` for a finitely generated projective module
`M : ModCat.{v} C`.

The form of Nakayama's lemma for all modules, over a T-nilpotent left ideal, is in
`TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.TNilpotent`.

## Main results

* `IsCoatom.jacobson_smul_le`: `J(C) · M` lies in every maximal submodule of `M`, for modules in
  every value universe.
* `TauCeti.ModCat.jacobson_smul_eq_bot_of_simple`: `J(C)` acts by zero on every simple module.
* `TauCeti.ModCat.isSuperfluous_jacobson_smul`: `J(C) · M` is superfluous in every module `M`
  whose submodule lattice is coatomic, in every value universe.
* `TauCeti.ModCat.isSuperfluous_jacobson_smul_of_isFinitelyGeneratedFunctor`: `J(C) · M` is
  superfluous in every finitely generated module `M : ModCat.{v} C`.
* `TauCeti.ModCat.Submodule.isEssentialEpi_cokernel_π_ι_iff`: the quotient map by a submodule
  is an essential epimorphism exactly when the submodule is superfluous.
* `TauCeti.ModCat.isIso_of_range_sub_id_le_of_isSuperfluous`: an endomorphism of a projective
  module that is the identity modulo a superfluous submodule is an isomorphism, in every value
  universe.
* `TauCeti.ModCat.isIso_of_range_sub_id_le_jacobson_smul`: an endomorphism of a finitely generated
  projective module `M : ModCat.{v} C` that is the identity modulo `J(C) · M` is an isomorphism.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), p. 473, the remark that `B = NB` forces `B = 0` for finitely
  generated `B`, and Lemma 1.2.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), §5, for covariant functors, applied here to `Cᵒᵖ`.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The action `J(C) · M` of the radical of the category lies in every maximal submodule of
`M`. -/
theorem _root_.IsCoatom.jacobson_smul_le {M : ModCat.{w} C} {N : ModCat.Submodule M}
    (hN : IsCoatom N) : (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul M ≤ N := by
  -- Let `g : Y ⟶ X` be an arrow of `Cᵒᵖ` with `g.unop` in the radical. If `M(g)(y) ∉ N`, then
  -- `y = n + M(h)(M(g)(y))` with `n ∈ N` for some `h : X ⟶ Y`. The automorphism
  -- `u = 𝟙 Y.unop - h.unop ≫ g.unop` of `Y.unop`, congruent to the identity modulo the radical,
  -- satisfies `M(u.op)(y) = n ∈ N`, so `y`, hence `M(g)(y)`, lies in `N`.
  refine (LeftMorphismIdeal.smul_le_iff _ M).2 fun X Y g hg y ↦ ?_
  by_contra hgy
  have htop : N ⊔ ModCat.Submodule.spanSingleton (M.obj.map g y) = ⊤ :=
    hN.2 _ (left_lt_sup.2 fun h ↦ hgy (ModCat.Submodule.spanSingleton_le_iff.1 h))
  have hy : y ∈ (N ⊔ ModCat.Submodule.spanSingleton (M.obj.map g y)).carrier Y :=
    htop ▸ ModCat.Submodule.mem_top y
  obtain ⟨n, hn, _, hs, hny⟩ := ModCat.Submodule.mem_sup.1 hy
  obtain ⟨h, rfl⟩ := ModCat.Submodule.mem_spanSingleton.1 hs
  have hg' : g.unop ∈ jacobsonRadical X.unop Y.unop := by
    simpa [MorphismIdeal.toLeftMorphismIdeal_hom] using hg
  let u := 𝟙 Y.unop - h.unop ≫ g.unop
  have : IsIso u := mem_jacobsonRadical_iff_isIso_id_sub_comp_left.1 hg' h.unop
  have hu : M.obj.map u.op y ∈ N.carrier Y := by
    have hmap : M.obj.map u.op y = y - M.obj.map h (M.obj.map g y) := by simp [u]
    rw [hmap, sub_eq_of_eq_add hny.symm]
    exact hn
  -- The map `M((inv u).op)` undoes `M(u.op)`.
  have hinv : M.obj.map (inv u).op (M.obj.map u.op y) = y := by
    rw [← Functor.map_comp_apply, ← op_comp, IsIso.inv_hom_id, op_id, Functor.map_id_apply]
  exact hgy (N.map_mem g (hinv ▸ N.map_mem (inv u).op hu))

namespace ModCat

/-- The radical of the category acts by zero on every simple module: `J(C) · S = 0`. -/
theorem jacobson_smul_eq_bot_of_simple (S : ModCat.{w} C) [Simple S] :
    (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul S = ⊥ :=
  have := (Submodule.orderIsoSubobject S).isSimpleOrder
  le_bot_iff.1 isCoatom_bot.jacobson_smul_le

/-- **Nakayama's lemma for coatomic modules.** If the submodule lattice of `M` is coatomic, then
the submodule `J(C) · M` given by the radical of the category is superfluous in `M`. The module
values may lie in any universe. -/
theorem isSuperfluous_jacobson_smul (M : ModCat.{w} C) [IsCoatomic (Submodule M)] :
    IsSuperfluous ((jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul M) := by
  -- `J(C) · M` lies below every coatom, hence below the radical of the submodule lattice.
  have hle : (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul M ≤ Order.radical (Submodule M) :=
    le_iInf₂ fun _ hK ↦ hK.jacobson_smul_le
  exact isSuperfluous_iff.2 fun N hN ↦ Order.radical_nongenerating <| top_le_iff.1 <|
    hN.ge.trans (sup_le (hle.trans le_sup_right) le_sup_left)

/-- **Nakayama's lemma for finitely generated modules.** For every finitely generated module
`M : ModCat.{v} C`, with values in the universe of the morphisms of `C`, the submodule `J(C) · M`
given by the radical of the category is superfluous in `M`. -/
theorem isSuperfluous_jacobson_smul_of_isFinitelyGeneratedFunctor {M : ModCat.{v} C}
    (hM : IsFinitelyGeneratedFunctor M.obj) :
    IsSuperfluous ((jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul M) :=
  have := Submodule.isCoatomic_of_isFinitelyGeneratedFunctor hM
  isSuperfluous_jacobson_smul M

/-- The projection of a module onto its quotient by a submodule `S` is an essential epimorphism
exactly when `S` is superfluous. -/
theorem Submodule.isEssentialEpi_cokernel_π_ι_iff {M : ModCat.{w} C} (S : Submodule M) :
    IsEssentialEpi (cokernel.π S.ι) ↔ IsSuperfluous S := by
  rw [isEssentialEpi_cokernel_π_iff, ← orderIsoSubobject_apply, OrderIso.isSuperfluous_iff]

/-- **Rigidity modulo a superfluous submodule.** An endomorphism `u` of a projective module `M`
that agrees with the identity modulo a superfluous submodule `S` is an isomorphism: the quotient
map `M ⟶ M ⧸ S` is an essential epimorphism and `u` commutes with it. The module values may lie
in any universe. -/
theorem isIso_of_range_sub_id_le_of_isSuperfluous {M : ModCat.{w} C} [Projective M]
    {S : Submodule M} (hS : IsSuperfluous S) {u : M ⟶ M}
    (hu : Submodule.range (u - 𝟙 M) ≤ S) : IsIso u := by
  have hq : IsEssentialEpi (cokernel.π S.ι) := (S.isEssentialEpi_cokernel_π_ι_iff).2 hS
  have h : (u - 𝟙 M) ≫ cokernel.π S.ι = 0 := by
    rw [← S.lift_ι _ hu, Category.assoc, cokernel.condition, comp_zero]
  rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h
  exact hq.isIso_of_comp_eq hq h

/-- **Rigidity modulo the radical.** An endomorphism `u` of a finitely generated projective module
`M : ModCat.{v} C`, with values in the universe of the morphisms of `C`, that agrees with the
identity modulo `J(C) · M` is an isomorphism. -/
theorem isIso_of_range_sub_id_le_jacobson_smul {M : ModCat.{v} C} [Projective M]
    (hM : IsFinitelyGeneratedFunctor M.obj) {u : M ⟶ M}
    (hu : Submodule.range (u - 𝟙 M) ≤ (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul M) :
    IsIso u :=
  isIso_of_range_sub_id_le_of_isSuperfluous
    (isSuperfluous_jacobson_smul_of_isFinitelyGeneratedFunctor hM) hu

end ModCat

end TauCeti
