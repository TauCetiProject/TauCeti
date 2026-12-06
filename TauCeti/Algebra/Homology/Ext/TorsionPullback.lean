/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.EquivFor
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Torsion annihilation and surjectivity of pullbacks on Ext and TotalExt

For an abelian category `C`, an object `M : C` killed by `ℓ : ℕ` (`ℓ • 𝟙 M = 0`), and an object
`N : C` with `Mono (ℓ • 𝟙 N)`, we prove that `ℓ` annihilates `Extⁿ(N, M)` and `TotalExt N M`, that
pullback along `cokernel.π (ℓ • 𝟙 N) : N ⟶ cokernel (ℓ • 𝟙 N)` is surjective on both `Extⁿ(-, M)`
and `TotalExt (-, M)`, and that any morphism `f : N ⟶ L` factoring after postcomposition through
`q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j` with `IsExtEquivFor M q`, `Mono (ℓ • 𝟙 R)`, and `IsExtEquivFor M j`
induces surjective pullbacks on `Extⁿ(-, M)` and `TotalExt (-, M)`:

* `CategoryTheory.Abelian.Ext.nsmul_eq_zero_of_nsmul_id_eq_zero` and
  `CategoryTheory.Abelian.TotalExt.nsmul_eq_zero_of_nsmul_id_eq_zero`
* `CategoryTheory.Abelian.Ext.precomp_cokernel_π_nsmul_surjective` and
  `CategoryTheory.Abelian.TotalExt.precomp_cokernel_π_nsmul_surjective`
* `CategoryTheory.Abelian.Ext.precomp_surjective_of_comp_eq_cokernel_π` and
  `CategoryTheory.Abelian.TotalExt.precomp_surjective_of_comp_eq_cokernel_π`

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/Cohomology/TorsionTheories.lean` (`New.Variety.TorsionCoeff.nsmul_totalH_eq_zero`,
  `New.Variety.TorsionCoeff.pullbackAlong_abCoker_pi_surjective`,
  `New.Variety.TorsionCoeff.pullbackAlong_oneLocConst_surjective`), generalized from
  `ℓ`-torsion functor coefficients on `C ⥤ AddCommGrpCat` to arbitrary abelian categories.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- If `ℓ • 𝟙 M = 0`, then `ℓ` annihilates `Extⁿ(N, M)` for every `N` and `n`. -/
theorem Ext.nsmul_eq_zero_of_nsmul_id_eq_zero {N M : C} {ℓ n : ℕ} (hM : ℓ • 𝟙 M = 0)
    (y : Ext.{w} N M n) : ℓ • y = 0 := by
  have h1 : ℓ • y = y.comp (Ext.mk₀ (ℓ • 𝟙 M)) (add_zero n) := by
    rw [← Ext.addEquiv₀_symm_apply, map_nsmul, Ext.addEquiv₀_symm_apply,
      ← Ext.bilinearComp_apply_apply, map_nsmul, Ext.bilinearComp_apply_apply, Ext.comp_mk₀_id]
  rw [h1, hM, ← Ext.addEquiv₀_symm_apply, map_zero, Ext.comp_zero]

/-- If `ℓ • 𝟙 M = 0`, then `ℓ` annihilates `TotalExt N M` for every `N`. -/
theorem TotalExt.nsmul_eq_zero_of_nsmul_id_eq_zero {N M : C} {ℓ : ℕ} (hM : ℓ • 𝟙 M = 0)
    (y : TotalExt.{w} N M) : ℓ • y = 0 := by
  ext n
  simp only [DirectSum.smul_apply, DirectSum.zero_apply]
  exact Ext.nsmul_eq_zero_of_nsmul_id_eq_zero hM (y n)

/-- If `ℓ • 𝟙 N` is a monomorphism and `ℓ • 𝟙 M = 0`, then pullback along
`cokernel.π (ℓ • 𝟙 N) : N ⟶ cokernel (ℓ • 𝟙 N)` is surjective on `Extⁿ(-, M)`. -/
theorem Ext.precomp_cokernel_π_nsmul_surjective {N M : C} {ℓ : ℕ} [Mono (ℓ • 𝟙 N)]
    (hM : ℓ • 𝟙 M = 0) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (cokernel.π (ℓ • 𝟙 N))).precomp M (zero_add n)) := by
  have hS : (ShortComplex.mk (ℓ • 𝟙 N) (cokernel.π (ℓ • 𝟙 N)) (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      inferInstance inferInstance
  intro y
  have hy : (Ext.mk₀ (ℓ • 𝟙 N)).comp y (zero_add n) = 0 := by
    rw [← Ext.addEquiv₀_symm_apply, map_nsmul, Ext.addEquiv₀_symm_apply,
      ← Ext.bilinearComp_apply_apply, map_nsmul, AddMonoidHom.nsmul_apply,
      Ext.bilinearComp_apply_apply, Ext.mk₀_id_comp]
    exact Ext.nsmul_eq_zero_of_nsmul_id_eq_zero hM y
  exact Ext.contravariant_sequence_exact₂ hS M y hy

/-- If `ℓ • 𝟙 N` is a monomorphism and `ℓ • 𝟙 M = 0`, then pullback along
`cokernel.π (ℓ • 𝟙 N) : N ⟶ cokernel (ℓ • 𝟙 N)` is surjective on `TotalExt (-, M)`. -/
theorem TotalExt.precomp_cokernel_π_nsmul_surjective {N M : C} {ℓ : ℕ} [Mono (ℓ • 𝟙 N)]
    (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ (cokernel.π (ℓ • 𝟙 N)))) := by
  have hS : (ShortComplex.mk (ℓ • 𝟙 N) (cokernel.π (ℓ • 𝟙 N)) (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      inferInstance inferInstance
  obtain ⟨hmid, -, -⟩ := TotalExt.exact_triangle hS M
  intro y
  refine (hmid y).mp ?_
  have h1 : TotalExt.comp (TotalExt.mk₀ (ℓ • 𝟙 N)) y = ℓ • y := by
    rw [TotalExt.mk₀, ← Ext.addEquiv₀_symm_apply, map_nsmul, map_nsmul,
      Ext.addEquiv₀_symm_apply, map_nsmul, AddMonoidHom.nsmul_apply, TotalExt.mk₀_id_comp]
  rw [h1]
  exact TotalExt.nsmul_eq_zero_of_nsmul_id_eq_zero hM y

/-- If `f ≫ r = q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j` where `q` and `j` are `Ext`-equivalences for `M`,
`ℓ • 𝟙 R` is a monomorphism, and `ℓ • 𝟙 M = 0`, then pullback along `f` is surjective on
`Extⁿ(-, M)` in every degree `n`. -/
theorem Ext.precomp_surjective_of_comp_eq_cokernel_π {N L R Q M : C} {ℓ : ℕ}
    {f : N ⟶ L} {r : L ⟶ Q} {q : N ⟶ R} {j : cokernel (ℓ • 𝟙 R) ⟶ Q}
    (hfac : f ≫ r = q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j) [Mono (ℓ • 𝟙 R)]
    (hq : IsExtEquivFor.{w} M q) (hj : IsExtEquivFor.{w} M j) (hM : ℓ • 𝟙 M = 0) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ f).precomp M (zero_add n)) := by
  have hcomp : Function.Surjective
      (((Ext.mk₀ q).precomp M (zero_add n)) ∘
        ((Ext.mk₀ (cokernel.π (ℓ • 𝟙 R))).precomp M (zero_add n)) ∘
        ((Ext.mk₀ j).precomp M (zero_add n))) :=
    (hq.bijective n).surjective.comp
      ((Ext.precomp_cokernel_π_nsmul_surjective hM n).comp (hj.bijective n).surjective)
  intro y
  obtain ⟨z, hz⟩ := hcomp y
  refine ⟨(Ext.mk₀ r).precomp M (zero_add n) z, ?_⟩
  simpa only [Function.comp_apply, Ext.precomp, Ext.bilinearComp_apply_apply,
    Ext.mk₀_comp_mk₀_assoc, hfac, Category.assoc] using hz

/-- If `f ≫ r = q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j` where `q` and `j` are `Ext`-equivalences for `M`,
`ℓ • 𝟙 R` is a monomorphism, and `ℓ • 𝟙 M = 0`, then pullback along `f` is surjective on
`TotalExt (-, M)`. -/
theorem TotalExt.precomp_surjective_of_comp_eq_cokernel_π {N L R Q M : C} {ℓ : ℕ}
    {f : N ⟶ L} {r : L ⟶ Q} {q : N ⟶ R} {j : cokernel (ℓ • 𝟙 R) ⟶ Q}
    (hfac : f ≫ r = q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j) [Mono (ℓ • 𝟙 R)]
    (hq : IsExtEquivFor.{w} M q) (hj : IsExtEquivFor.{w} M j) (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ f)) := by
  have hbij {A B : C} (α : A ⟶ B) (hα : IsExtEquivFor.{w} M α) :
      Function.Bijective (TotalExt.comp (Z := M) (TotalExt.mk₀ α)) := by
    have hfun : ⇑(TotalExt.comp (Z := M) (TotalExt.mk₀ α)) =
        ⇑(DirectSum.map fun n ↦ (Ext.mk₀ α).precomp M (zero_add n)) :=
      funext (TotalExt.mk₀_comp α)
    rw [hfun]
    exact ⟨(DirectSum.map_injective _).mpr fun n ↦ (hα.bijective n).injective,
      (DirectSum.map_surjective _).mpr fun n ↦ (hα.bijective n).surjective⟩
  have hcomp : Function.Surjective
      (TotalExt.comp (Z := M) (TotalExt.mk₀ q) ∘
        TotalExt.comp (Z := M) (TotalExt.mk₀ (cokernel.π (ℓ • 𝟙 R))) ∘
        TotalExt.comp (Z := M) (TotalExt.mk₀ j)) :=
    (hbij q hq).surjective.comp
      ((TotalExt.precomp_cokernel_π_nsmul_surjective hM).comp (hbij j hj).surjective)
  intro y
  obtain ⟨z, hz⟩ := hcomp y
  refine ⟨TotalExt.comp (TotalExt.mk₀ r) z, ?_⟩
  simpa only [Function.comp_apply, ← TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀, hfac,
    Category.assoc] using hz

end CategoryTheory.Abelian
