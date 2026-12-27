/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Separating families and morphisms in the derived category

Let `C` be an abelian category. This file has two criteria on morphisms `S[-n] ⟶ X` in `D(C)` from
an object `S` of `C` placed in degree `n`.

## Main results

* `DerivedCategory.isZero_homologyFunctor_obj_of_isSeparating`: if all these morphisms are zero for
  the objects `S` of a separating family, then `Hⁿ(X) = 0`.
* `DerivedCategory.singleFunctor_hom_eq_zero_of_hasProjectiveDimensionLT`: if `S` has projective
  dimension `< d` and `X` is concentrated in degree `p ≤ n - d`, then all these morphisms are zero.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- **A separating family detects cohomology.** If every morphism `S[-n] ⟶ X` with `S` in the
separating family `P` is zero, then `Hⁿ(X) = 0`. -/
theorem isZero_homologyFunctor_obj_of_isSeparating {P : ObjectProperty C} (hP : P.IsSeparating)
    {X : DerivedCategory C} {n : ℤ}
    (h : ∀ S, P S → ∀ f : (singleFunctor C n).obj S ⟶ X, f = 0) :
    IsZero ((homologyFunctor C n).obj X) := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  suffices hπ : K.homologyπ n = 0 by
    have : IsZero (K.homology n) := (IsZero.iff_id_eq_zero _).2 <| by
      rw [← cancel_epi (K.homologyπ n), hπ, zero_comp, zero_comp]
    exact this.of_iso ((homologyFunctor C n).mapIso e.symm ≪≫ (homologyFunctorFactors C n).app K)
  refine hP _ _ fun S hS c ↦ ?_
  -- A cocycle `c : S ⟶ Zⁿ(K)` is a morphism of complexes `S[-n] ⟶ K`.
  let g : (single C (.up ℤ) n).obj S ⟶ K := mkHomFromSingle (c ≫ K.iCycles n) (by simp)
  have hg : Q.map g = 0 := by
    have := h S hS ((singleFunctorIsoCompQ C n).hom.app S ≫ Q.map g ≫ e.hom)
    rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at this
  have hgn : homologyMap g n = 0 := by
    rw [← cancel_epi ((homologyFunctorFactors C n).hom.app _),
      ← homologyFunctorFactors_hom_naturality, hg]
    simp
  have hc : (singleObjCyclesSelfIso (.up ℤ) n S).inv ≫ cyclesMap g n = c := by
    simp [← cancel_mono (K.iCycles n), g]
  rw [← hc, Category.assoc, ← homologyπ_naturality, hgn]
  simp

/-- If `S` has projective dimension `< d` and `X` is concentrated in degree `p` with `p + d ≤ n`,
then every morphism from `S` placed in degree `n` to `X` is zero. -/
theorem singleFunctor_hom_eq_zero_of_hasProjectiveDimensionLT (S : C) (d : ℕ)
    [HasProjectiveDimensionLT S d] {X : DerivedCategory C} {n p : ℤ} [X.IsGE p] [X.IsLE p]
    (hn : p + d ≤ n) (f : (singleFunctor C n).obj S ⟶ X) : f = 0 := by
  let := HasExt.standard C
  obtain ⟨Y, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE p
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = p + i := ⟨(n - p).toNat, by lia⟩
  have : Subsingleton (Abelian.Ext S Y i) :=
    HasProjectiveDimensionLT.subsingleton S d i (by lia) Y
  have := (Abelian.Ext.homEquiv (X := S) (Y := Y) (n := i)).symm.subsingleton
  -- After the shift by `p + i`, the morphism `f` is a class in `Extⁱ(S, Y)`.
  let e₁ := ((singleFunctors C).shiftIso (p + i) 0 (p + i) (by lia)).app S
  let e₂ := ((singleFunctors C).shiftIso (p + i) (-i) p (by lia)).app Y ≪≫
    (((singleFunctors C).shiftIso (i : ℤ) (-i) 0 (by lia)).app Y).symm
  refine (shiftFunctor _ (p + i : ℤ)).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono ((shiftFunctor _ (p + i : ℤ)).map e.hom),
    ← cancel_mono e₂.hom, ← cancel_epi e₁.inv]
  exact Subsingleton.elim (α := ShiftedHom _ _ (i : ℤ)) _ _

end DerivedCategory
