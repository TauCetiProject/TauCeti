/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.HighestWeight.Vector
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.WeightSpace
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.LinearAlgebra.Exact

/-!
# `Ext¹` from the duals of the binary forms to the binary forms vanishes

Let `k` be a field, let `R_d` be the representation of `SL₂` on the binary forms of degree `d` over
`k`, and let `R_d*` be its dual. In the highest weight category of the finite-dimensional
representations of `SL₂`, the `R_d*` are the standard objects `Δ(d)` and the `R_d` the costandard
objects `∇(d)`. This file proves `Ext¹(R_a*, R_b) = 0` for all `a` and `b`, in every characteristic.

Let `0 → R_b → E → R_a* → 0` be an extension. Its weights are at most `max a b`.
* If `b ≤ a`, then a vector of weight `a` in `E` over the generator of `R_a*` has the largest
  possible weight, so it is the image of the generator under a morphism `R_a* → E`
  (`TauCeti.SpecialLinear.exists_hom_dual_binaryForms_apply_eq`), which is a section.
* If `a ≤ b`, then a functional of weight `b` on `E` which restricts to the coefficient of `xᵇ` on
  `R_b` comes from a morphism `E → R_b` (`TauCeti.SpecialLinear.exists_hom_binaryForms_coeff_eq`),
  which is a retraction.

## Main results

* `TauCeti.SpecialLinear.ext_one_dual_binaryForms_binaryForms_eq_zero`: `Ext¹(R_a*, R_b) = 0`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.4.13.
-/

public section

open CategoryTheory CategoryTheory.Abelian Module

namespace TauCeti.SpecialLinear

universe u w

attribute [local instance] polynomialComodule Comodule.dual

variable {k : Type u} [Field k]

section Extension

variable {E : Type*} [AddCommGroup E] [Module k E] [Comodule k (coordinateHopfAlgebra k 2) E]
  {a b : ℕ}
  {f : Comodule.Hom k (coordinateHopfAlgebra k 2) (binaryForms k b) E}
  {g : Comodule.Hom k (coordinateHopfAlgebra k 2) E (Dual k (binaryForms k a))}

/-- The weights of an extension of `R_a*` by `R_b` have absolute value at most `max a b`. -/
private theorem weight_extension (hfg : Function.Exact f g) {n : ℤ}
    (hn : (max a b : ℤ) < |n|) : torusWeightSpace (R := k) E n = ⊥ :=
  torusWeightSpace_eq_bot_of_exact hfg
    (torusWeightSpace_binaryForms_eq_bot ((le_max_right _ _).trans_lt hn))
    (torusWeightSpace_dual_eq_bot_iff.mpr
      (torusWeightSpace_binaryForms_eq_bot (by simpa using ((le_max_left _ _).trans_lt hn))))

/-- An extension of `R_a*` by `R_b` has a section if `b ≤ a`. -/
private theorem exists_section_of_le (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hba : b ≤ a) :
    ∃ s : Comodule.Hom k (coordinateHopfAlgebra k 2) (Dual k (binaryForms k a)) E,
      g.comp s = Comodule.Hom.id k _ _ := by
  have hδ := lcoeff_comp_subtype_mem_torusWeightSpace (R := k) a
  rw [torusWeightSpace_eq_map_of_surjective hg] at hδ
  obtain ⟨v, hv, hgv⟩ := hδ
  rw [Comodule.Hom.coe_toLinearMap] at hgv
  obtain ⟨s, hs⟩ := exists_hom_dual_binaryForms_apply_eq hv fun n hn ↦
    weight_extension hfg (by rw [max_eq_left (mod_cast hba)]; exact hn.trans_le (le_abs_self n))
  exact ⟨s, dual_binaryForms_hom_ext (by
    rw [Comodule.Hom.comp_apply, hs, Comodule.Hom.id_apply, hgv])⟩

/-- An extension of `R_a*` by `R_b` has a retraction if `a ≤ b`. -/
private theorem exists_retraction_of_le (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hab : a ≤ b) :
    ∃ r : Comodule.Hom k (coordinateHopfAlgebra k 2) E (binaryForms k b),
      r.comp f = Comodule.Hom.id k _ _ := by
  have : FiniteDimensional k E :=
    Module.Finite.of_exact (P := LinearMap.range g.toLinearMap) (f := f.toLinearMap)
      (g := g.toLinearMap.rangeRestrict)
      (Function.Exact.rangeRestrict (f := f.toLinearMap) (g := g.toLinearMap) hfg)
      g.toLinearMap.surjective_rangeRestrict
  have hδ := lcoeff_comp_subtype_mem_torusWeightSpace (R := k) b
  have hf' : Function.Surjective f.dualMap := by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.Hom.dualMap_toLinearMap]
    exact LinearMap.dualMap_surjective_of_injective hf
  rw [torusWeightSpace_eq_map_of_surjective hf'] at hδ
  obtain ⟨φ, hφ, hfφ⟩ := hδ
  obtain ⟨r, hr⟩ := exists_hom_binaryForms_coeff_eq hφ fun n hn ↦
    torusWeightSpace_dual_eq_bot_iff.mpr <| weight_extension hfg (by
      rw [max_eq_right (mod_cast hab), abs_neg]; exact hn.trans_le (le_abs_self n))
  refine ⟨r, binaryForms_hom_ext fun x ↦ ?_⟩
  rw [Comodule.Hom.comp_apply, Comodule.Hom.id_apply, hr]
  rw [Comodule.Hom.coe_toLinearMap] at hfφ
  simpa using LinearMap.congr_fun hfφ x

end Extension

variable (k) in
/-- **`Ext¹` from the duals of the binary forms to the binary forms vanishes.** Over every field
`k`, every extension of the dual `R_a*` of the binary forms of degree `a` by the binary forms `R_b`
of degree `b`, in the category of finite-dimensional representations of `SL₂`, splits. -/
theorem ext_one_dual_binaryForms_binaryForms_eq_zero
    [HasExt.{w} (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))] (a b : ℕ)
    (x : Ext.{w} (FGComoduleCat.of (Dual k (binaryForms k a)) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))
      (FGComoduleCat.of (binaryForms k b)) 1) : x = 0 := by
  obtain ⟨E, i, p, hip, hT, rfl⟩ := x.exists_extClass_eq
  rw [hT.extClass_eq_zero_iff_exists_section]
  -- The comodule morphisms `i.hom` and `p.hom` have the same values as `i` and `p`, by definition.
  have hf : Function.Injective i.hom := have := hT.mono_f; FGComoduleCat.injective_of_mono i
  have hg : Function.Surjective p.hom := have := hT.epi_g; FGComoduleCat.surjective_of_epi p
  -- The forgetful functor to `k`-modules does not change the underlying functions, so exactness of
  -- its image is by definition exactness of the functions `i` and `p`.
  have hfg : Function.Exact i.hom p.hom :=
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _ |>.mp
      (hT.map_of_exact (forget₂ (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))
        (ModuleCat.{u} k))).exact
  rcases le_total b a with h | h
  · obtain ⟨s, hs⟩ := exists_section_of_le hfg hg h
    have hs' (y) : p.hom (s y) = y := by
      rw [← Comodule.Hom.comp_apply, hs, Comodule.Hom.id_apply]
    exact ⟨FGComoduleCat.ofHom s, ConcreteCategory.hom_ext _ _ fun y ↦
      (ConcreteCategory.comp_apply _ _ y).trans <|
        (congrArg p (FGComoduleCat.ofHom_apply s y)).trans <|
          (hs' y).trans (ConcreteCategory.id_apply y).symm⟩
  · obtain ⟨r, hr⟩ := exists_retraction_of_le hf hfg h
    have hr' (y) : r (i.hom y) = y := by
      rw [← Comodule.Hom.comp_apply, hr, Comodule.Hom.id_apply]
    let sp := ShortComplex.Splitting.ofExactOfRetraction _ hT.exact (FGComoduleCat.ofHom r)
      (ConcreteCategory.hom_ext _ _ fun y ↦
        (ConcreteCategory.comp_apply _ _ y).trans <|
          (FGComoduleCat.ofHom_apply r (i y)).trans <|
            (hr' y).trans (ConcreteCategory.id_apply y).symm) hT.epi_g
    exact ⟨sp.s, sp.s_g⟩

end TauCeti.SpecialLinear
