/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Tower.SixTerm
public import TauCeti.CategoryTheory.Filtration.TowerLimOne.Basic
import Mathlib.CategoryTheory.Filtered.Final
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Completeness of a filtration through `lim¹` of its steps

Let `F` be a decreasing filtration of an object `X` of an abelian category with countable products,
indexed by `ℤᵒᵖ`, with step tower `n ↦ F^n X` (`n : ℕ`). A complete filtration is separated and has
`lim¹_n F^n X = 0` (`CategoryTheory.FilteredObject.IsComplete.isZero_towerLimOne_stepTower`). We
prove the converse when countable products are exact (`CountableAB4Star`): a separated filtration
with `lim¹_n F^n X = 0` is complete.

The levelwise short exact sequences `0 ⟶ F^n X ⟶ X ⟶ X / F^n X ⟶ 0` form a short exact sequence of
towers, with the constant tower on `X` in the middle, whose `lim` is `X`. Its six-term sequence
(`CategoryTheory.ShortComplex.ShortExact.towerLim_sixTerm_exact`) begins
`0 ⟶ lim_n F^n X ⟶ X ⟶ lim_n X / F^n X ⟶ lim¹_n F^n X`. The limit of the steps vanishes for a
separated filtration, since a morphism into it factors through every step; so `X ⟶ lim_n X / F^n X`
is a monomorphism, and an epimorphism when `lim¹_n F^n X = 0`. The indices `n ≥ 0` are cofinal in
`ℤ`, so this makes `X` the limit of all the quotients `X / F^p X`.

## Main declarations

* `CategoryTheory.FilteredObject.stepTowerShortComplex`,
  `CategoryTheory.FilteredObject.stepTowerShortComplex_shortExact`: the short exact sequence of
  towers `0 ⟶ (n ↦ F^n X) ⟶ X ⟶ (n ↦ X / F^n X) ⟶ 0`.
* `CategoryTheory.FilteredObject.IsSeparated.isZero_towerLim_stepTower`: a separated filtration has
  `lim_n F^n X = 0`.
* `CategoryTheory.FilteredObject.isComplete_of_isSeparated_of_isZero_towerLimOne`,
  `CategoryTheory.FilteredObject.isComplete_iff_isSeparated_and_isZero_towerLimOne`: under
  `CountableAB4Star`, a filtration is complete exactly when it is separated and
  `lim¹_n F^n X = 0`.

## References

* G. O. Helle and J. Rognes, *Boardman's whole-plane obstruction group for Cartan–Eilenberg
  systems*, Documenta Math. 24 (2019), Lemma 2.6.
-/

public section

noncomputable section

namespace CategoryTheory.FilteredObject

open Limits Opposite

variable {C : Type*} [Category* C] [Abelian C] (F : FilteredObject C ℤᵒᵖ)

/-- The inclusions `F^n X ⟶ X`, as a morphism from the step tower to the constant tower. -/
@[expose, simps]
def stepTowerConstι : F.stepTower ⟶ (Functor.const ℕᵒᵖ).obj F.X where
  app n := F.stepι (op (n.unop : ℤ))
  naturality _ _ f := by
    rw [← stepTowerι_eq, ← stepTowerι_eq]
    exact (F.stepTower_map_stepTowerι (leOfHom f.unop)).trans (Category.comp_id _).symm

/-- The projections `X ⟶ X / F^n X`, as a morphism from the constant tower to the quotient
tower. -/
@[expose, simps]
def constQuotientTowerπ : (Functor.const ℕᵒᵖ).obj F.X ⟶ F.quotientTower where
  app n := cokernel.π (F.stepι (op (n.unop : ℤ)))
  naturality _ _ f :=
    (Category.id_comp _).trans
      (F.cokernel_π_quotientDiagram_map (homOfLE (Int.ofNat_le.2 (leOfHom f.unop))).op).symm

/-- The short complex of towers `(n ↦ F^n X) ⟶ X ⟶ (n ↦ X / F^n X)`. -/
@[expose, simps]
def stepTowerShortComplex : ShortComplex (ℕᵒᵖ ⥤ C) where
  f := F.stepTowerConstι
  g := F.constQuotientTowerπ
  zero := by
    ext n
    exact cokernel.condition (F.stepι (op ((unop n : ℕ) : ℤ)))

/-- The sequence of towers `0 ⟶ (n ↦ F^n X) ⟶ X ⟶ (n ↦ X / F^n X) ⟶ 0` is short exact. -/
theorem stepTowerShortComplex_shortExact : F.stepTowerShortComplex.ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun n ↦
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (F.stepι (op ((unop n : ℕ) : ℤ))))
      (inferInstanceAs (Mono (F.stepι _))) coequalizer.π_epi

variable {F}

/-- **The limit of the steps of a separated filtration vanishes.** A separated filtration has
`lim_n F^n X = 0`; no exactness of products is needed. -/
theorem IsSeparated.isZero_towerLim_stepTower [HasCountableProducts C] (hF : F.IsSeparated) :
    IsZero F.stepTower.towerLim := by
  set k := kernel.ι F.stepTower.towerDifference
  have hc := (F.stepTower.comp_towerDifference_eq_zero_iff k).1 (kernel.condition _)
  -- The composites `k ≫ πₙ ≫ ιₙ : lim ⟶ X` do not depend on `n`.
  have hk (n : ℕ) : k ≫ Pi.π _ n ≫ F.stepTowerι n = k ≫ Pi.π _ 0 ≫ F.stepTowerι 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← F.stepTower_map_stepTowerι (Nat.le_add_right n 1), reassoc_of% (hc n)]
  set g := k ≫ Pi.π _ 0 ≫ F.stepTowerι 0
  -- Its image lies in every step.
  have himage : imageSubobject g = ⊥ := (F.isSeparated_iff.1 hF) _ fun i ↦
    le_trans (imageSubobject_le_mk (F.stepι (op (i.unop.toNat : ℤ))) g
        (k ≫ Pi.π _ i.unop.toNat) (by
          rw [← hk i.unop.toNat, stepTowerι_eq]
          exact Category.assoc _ _ _))
      ((F.mk_stepι _).trans_le (F.step_le_step_of_hom (homOfLE (Int.self_le_toNat i.unop)).op))
  have harrow : (imageSubobject g).arrow = 0 :=
    Subobject.mk_eq_bot_iff_zero.1 (by rw [Subobject.mk_arrow]; exact himage)
  have hzero : g = 0 := by
    rw [← imageSubobject_arrow_comp g, harrow, comp_zero]
  have hk0 : k = 0 := Pi.hom_ext _ _ fun n ↦ by
    rw [zero_comp, ← cancel_mono (F.stepTowerι n), zero_comp, Category.assoc, hk, hzero]
  exact IsZero.of_mono_eq_zero k hk0

variable [HasCountableProducts C] [CountableAB4Star C]

/-- The projections `X ⟶ X / F^n X` identify `X` with `lim_n X / F^n X` when the filtration is
separated and `lim¹_n F^n X = 0`. -/
private theorem isIso_towerLimMap_constQuotientTowerπ (hF : F.IsSeparated)
    (h : IsZero F.stepTower.towerLimOne) : IsIso (Functor.towerLimMap F.constQuotientTowerπ) := by
  have hS := F.stepTowerShortComplex_shortExact
  have : Mono (Functor.towerLimMap F.stepTowerShortComplex.g) :=
    hS.towerLim_exact.mono_g (hF.isZero_towerLim_stepTower.eq_of_src _ _)
  have : Epi (Functor.towerLimMap F.stepTowerShortComplex.g) :=
    hS.epi_towerLimMap_of_isZero_towerLimOne h
  exact isIso_of_mono_of_epi (Functor.towerLimMap F.stepTowerShortComplex.g)

/-- **Separated filtrations with vanishing `lim¹` of their steps are complete**, when countable
products are exact. -/
theorem isComplete_of_isSeparated_of_isZero_towerLimOne (hF : F.IsSeparated)
    (h : IsZero F.stepTower.towerLimOne) : F.IsComplete := by
  have := isIso_towerLimMap_constQuotientTowerπ hF h
  -- The cone of the projections `X ⟶ X / F^n X`, for `n : ℕ`, is a limit cone.
  let e : F.quotientCone.whisker (Monotone.functor (Nat.mono_cast (α := ℤ))).op ≅
      F.quotientTower.towerLimCone :=
    Cone.ext ((Functor.towerLimConstIso F.X).symm ≪≫
      asIso (Functor.towerLimMap F.constQuotientTowerπ)) fun ⟨n⟩ ↦ by
      -- The whiskered cone is a cone over `(Monotone.functor _).op ⋙ F.quotientDiagram` and the
      -- tower-limit cone one over `F.quotientTower`, which agree only after unfolding
      -- `quotientTower`; the goal is therefore not type-correct at the transparency of `rw` and
      -- `simp`, so `change` restates both legs as morphisms of `C`.
      change cokernel.π (F.stepι (op (n : ℤ))) =
        ((Functor.towerLimConstIso F.X).inv ≫ Functor.towerLimMap F.constQuotientTowerπ) ≫
          kernel.ι F.quotientTower.towerDifference ≫ Pi.π _ n
      rw [Category.assoc, Functor.towerLimMap_ι_π, Functor.towerLimConstIso_inv_ι_π_assoc,
        constQuotientTowerπ_app]
  have : (Monotone.functor (Nat.mono_cast (α := ℤ))).Final :=
    Nat.mono_cast.final_functor_iff.mpr fun p ↦ ⟨p.toNat, Int.self_le_toNat p⟩
  exact .mk ((Functor.Initial.isLimitWhiskerEquiv _ _)
    ((F.quotientTower.isLimitTowerLimCone).ofIsoLimit e.symm))

/-- **Completeness through `lim¹`.** When countable products are exact, a decreasing filtration
is complete exactly when it is separated and the steps `F^n X` (`n : ℕ`) have `lim¹ = 0`. -/
theorem isComplete_iff_isSeparated_and_isZero_towerLimOne :
    F.IsComplete ↔ F.IsSeparated ∧ IsZero F.stepTower.towerLimOne :=
  ⟨fun hF ↦ ⟨hF.isSeparated, hF.isZero_towerLimOne_stepTower⟩,
    fun h ↦ isComplete_of_isSeparated_of_isZero_towerLimOne h.1 h.2⟩

end CategoryTheory.FilteredObject
