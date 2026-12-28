/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.HighestWeight.Vector
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.WeightSpace
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.LinearAlgebra.Exact

/-!
# `Ext¹` from the duals of the binary forms to the binary forms vanishes

Let `R` be a commutative Noetherian ring, let `R_d` be the representation of `SL₂` on the binary
forms of degree `d` over `R`, and let `R_d*` be its dual. This file proves `Ext¹(R_a*, R_b) = 0` for
all `a` and `b`, in the category of the representations of `SL₂` on finitely generated `R`-modules.
If `R` is a field, of any characteristic, then the `R_d*` are the standard objects `Δ(d)` and the
`R_d` the costandard objects `∇(d)` of the highest weight category of the finite-dimensional
representations.

Let `0 → R_b → E → R_a* → 0` be an extension. The module `R_a*` is projective, so `E` is the direct
sum of `R_b` and `R_a*` as a module, and it is finitely generated and projective. The weights of `E`
are at most `max a b`.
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

/-- The weights of an extension of `R_a*` by `R_b` have absolute value at most `max a b`, over every
commutative ring. -/
private theorem weight_extension {R : Type u} [CommRing R] {E : Type*} [AddCommMonoid E]
    [Module R E] [Comodule R (coordinateHopfAlgebra R 2) E] {a b : ℕ}
    {f : Comodule.Hom R (coordinateHopfAlgebra R 2) (binaryForms R b) E}
    {g : Comodule.Hom R (coordinateHopfAlgebra R 2) E (Dual R (binaryForms R a))}
    (hfg : Function.Exact f g) {n : ℤ} (hn : (max a b : ℤ) < |n|) :
    torusWeightSpace (R := R) E n = ⊥ :=
  torusWeightSpace_eq_bot_of_exact hfg
    (torusWeightSpace_binaryForms_eq_bot ((le_max_right _ _).trans_lt hn))
    (torusWeightSpace_dual_eq_bot_iff.mpr
      (torusWeightSpace_binaryForms_eq_bot (by simpa using ((le_max_left _ _).trans_lt hn))))

section Extension

variable {R : Type u} [CommRing R] {E : Type*} [AddCommGroup E] [Module R E]
  [Comodule R (coordinateHopfAlgebra R 2) E] {a b : ℕ}
  {f : Comodule.Hom R (coordinateHopfAlgebra R 2) (binaryForms R b) E}
  {g : Comodule.Hom R (coordinateHopfAlgebra R 2) E (Dual R (binaryForms R a))}

/-- The module underlying an extension of `R_a*` by `R_b` is finitely generated and projective. -/
private theorem finite_and_projective_extension (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Module.Finite R E ∧ Module.Projective R E := by
  obtain ⟨e, -⟩ := Function.Exact.exists_linearEquiv_prod_of_projective
    (f := f.toLinearMap) (g := g.toLinearMap) hfg hf hg
  exact ⟨.equiv e.symm, .of_equiv e.symm⟩

/-- An extension of `R_a*` by `R_b` has a section if `b ≤ a`, over every commutative ring. -/
private theorem exists_section_of_le (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hba : b ≤ a) :
    ∃ s : Comodule.Hom R (coordinateHopfAlgebra R 2) (Dual R (binaryForms R a)) E,
      g.comp s = Comodule.Hom.id R _ _ := by
  obtain ⟨_, _⟩ := finite_and_projective_extension hf hfg hg
  have hδ := lcoeff_comp_subtype_mem_torusWeightSpace (R := R) a
  rw [torusWeightSpace_eq_map_of_surjective hg] at hδ
  obtain ⟨v, hv, hgv⟩ := hδ
  rw [Comodule.Hom.coe_toLinearMap] at hgv
  obtain ⟨s, hs⟩ := exists_hom_dual_binaryForms_apply_eq hv fun n hn ↦
    weight_extension hfg (by rw [max_eq_left (mod_cast hba)]; exact hn.trans_le (le_abs_self n))
  exact ⟨s, dual_binaryForms_hom_ext (by
    rw [Comodule.Hom.comp_apply, hs, Comodule.Hom.id_apply, hgv])⟩

/-- An extension of `R_a*` by `R_b` has a retraction if `a ≤ b`, over every commutative ring. -/
private theorem exists_retraction_of_le (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hab : a ≤ b) :
    ∃ r : Comodule.Hom R (coordinateHopfAlgebra R 2) E (binaryForms R b),
      r.comp f = Comodule.Hom.id R _ _ := by
  obtain ⟨_, _⟩ := finite_and_projective_extension hf hfg hg
  have hδ := lcoeff_comp_subtype_mem_torusWeightSpace (R := R) b
  -- Functionals extend along `f`, because `R_a*` is projective over `R`.
  have hf' : Function.Surjective f.dualMap := by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.Hom.dualMap_toLinearMap,
      LinearMap.dualMap_eq_lcomp]
    exact LinearMap.lcomp_surjective_of_exact_of_projective (f := f.toLinearMap)
      (g := g.toLinearMap) R hf hfg hg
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

variable (R : Type u) [CommRing R] [IsNoetherianRing R]

/-- **`Ext¹` from the duals of the binary forms to the binary forms vanishes.** Over every
commutative Noetherian ring `R`, for example over a field, every extension of the dual `R_a*` of the
binary forms of degree `a` by the binary forms `R_b` of degree `b`, in the category of the
representations of `SL₂` on finitely generated `R`-modules, splits. -/
theorem ext_one_dual_binaryForms_binaryForms_eq_zero
    [HasExt.{w} (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))] (a b : ℕ)
    (x : Ext.{w} (FGComoduleCat.of (Dual R (binaryForms R a)) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))
      (FGComoduleCat.of (binaryForms R b)) 1) : x = 0 := by
  obtain ⟨E, i, p, hip, hT, rfl⟩ := x.exists_extClass_eq
  rw [hT.extClass_eq_zero_iff_exists_section]
  -- The comodule morphisms `i.hom` and `p.hom` have the same values as `i` and `p`, by definition.
  have hf : Function.Injective i.hom := have := hT.mono_f; FGComoduleCat.injective_of_mono i
  have hg : Function.Surjective p.hom := have := hT.epi_g; FGComoduleCat.surjective_of_epi p
  -- The forgetful functor to `R`-modules does not change the underlying functions, so exactness of
  -- its image is by definition exactness of the functions `i` and `p`.
  have hfg : Function.Exact i.hom p.hom :=
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _ |>.mp
      (hT.map_of_exact (forget₂ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))
        (ModuleCat.{u} R))).exact
  -- Composition and identities of finite comodules are those of comodule morphisms, by definition,
  -- so the equations for `s` and `r` below are equations in the category.
  rcases le_total b a with h | h
  · obtain ⟨s, hs⟩ := exists_section_of_le hf hfg hg h
    exact ⟨FGComoduleCat.ofHom s, ObjectProperty.hom_ext _ hs⟩
  · obtain ⟨r, hr⟩ := exists_retraction_of_le hf hfg hg h
    let sp := ShortComplex.Splitting.ofExactOfRetraction _ hT.exact (FGComoduleCat.ofHom r)
      (ObjectProperty.hom_ext _ hr) hT.epi_g
    exact ⟨sp.s, sp.s_g⟩

end TauCeti.SpecialLinear
