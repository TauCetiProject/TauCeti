/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import TauCeti.Algebra.Category.CommAlgCat.PowerSeries
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.StructureSheaf

/-!
# Power series and Laurent series are fpqc sheaves in the coefficients

For a commutative ring `k`, the presheaves `R ↦ R⟦X⟧` and `R ↦ R⸨X⸩` on the affine site of
commutative `k`-algebras are sheaves for the fpqc topology `TauCeti.CommAlgCat.fpqcTopology k`.

The coefficients of a compatible family of series glue one by one, because `R ↦ R` is an fpqc sheaf
(`TauCeti.CommAlgCat.isSheaf_forget_fpqcTopology`). This proves the claim for power series. For
Laurent series one needs in addition a bound on the pole of the glued series, and it exists because
a covering sieve of the fpqc topology contains a finite family `R ⟶ Rᵢ` with faithfully flat, hence
injective, product `R → ∏ Rᵢ`: a coefficient of the glued series that is not zero is not zero in
some `Rᵢ`, and the finitely many series over the `Rᵢ` have a common bound on their poles. Arbitrary
infinite families need not have such a bound: for an infinite family of nontrivial rings the map
`(∏ Rᵢ)⸨X⸩ → ∏ Rᵢ⸨X⸩` is not surjective, by
`TauCeti.LaurentSeries.surjective_mapRingHom_evalRingHom_iff`.

The overlaps of a covering `R ⟶ S` contribute `(S ⊗[R] S)⸨X⸩`, and not a tensor product of `S⸨X⸩`
over `R⸨X⸩`: these are sheaves in the coefficient algebra, on all commutative `k`-algebras.

## Main results

* `TauCeti.CommAlgCat.isSheaf_powerSeries_fpqcTopology`: `R ↦ R⟦X⟧` is an fpqc sheaf.
* `TauCeti.CommAlgCat.isSheaf_laurentSeries_fpqcTopology`: `R ↦ R⸨X⸩` is an fpqc sheaf.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  Theorem 3.11, the corresponding descent of finite projective `R((t))`-modules in `R`.
-/

public section

open CategoryTheory Opposite PowerSeries LaurentSeries

universe u

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CommAlgCat

variable (k : Type u) [CommRing k]

/-- **Power series form an fpqc sheaf in the coefficients.** The presheaf `R ↦ R⟦X⟧` on the affine
site of commutative `k`-algebras is a sheaf for the fpqc topology. -/
theorem isSheaf_powerSeries_fpqcTopology :
    Presheaf.IsSheaf (fpqcTopology k)
      ((unopUnop _ ⋙ _root_.CommAlgCat.powerSeries.{u, u} k) ⋙ forget (_root_.CommAlgCat k)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  -- The family `x`, as a family of series.
  let y ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (hf : S f) : Y.unop⟦X⟧ := x f hf
  obtain ⟨c, hc, huniq⟩ := existsUnique_unop_apply_eq_of_mem_fpqcTopology hS
    (fun Y f hf n ↦ (y f hf).coeff n)
    fun Y Z f g hf n ↦ (congrArg (PowerSeries.coeff n)
      ((Presieve.compatible_iff_sieveCompatible x).mp hx f g hf)).trans
        (PowerSeries.coeff_map _ _ _)
  refine ⟨PowerSeries.mk c, fun Y f hf ↦ PowerSeries.ext fun n ↦ ?_, fun z hz ↦ ?_⟩
  · exact (PowerSeries.coeff_map _ _ _).trans
      ((congrArg f.unop (PowerSeries.coeff_mk _ _)).trans (hc f hf n))
  · refine PowerSeries.ext fun n ↦ Eq.trans ?_ (PowerSeries.coeff_mk _ _).symm
    exact congrFun (huniq (fun n ↦ PowerSeries.coeff n (z : X.unop⟦X⟧)) fun Y f hf n ↦
      (PowerSeries.coeff_map _ _ _).symm.trans (congrArg (PowerSeries.coeff n) (hz f hf))) n

/-- **Laurent series form an fpqc sheaf in the coefficients.** The presheaf `R ↦ R⸨X⸩` on the affine
site of commutative `k`-algebras is a sheaf for the fpqc topology. -/
theorem isSheaf_laurentSeries_fpqcTopology :
    Presheaf.IsSheaf (fpqcTopology k)
      ((unopUnop _ ⋙ _root_.CommAlgCat.laurentSeries.{u, u} k) ⋙
        forget (_root_.CommAlgCat k)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  -- The family `x`, as a family of series.
  let y ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (hf : S f) : Y.unop⸨X⸩ := x f hf
  obtain ⟨c, hc, huniq⟩ := existsUnique_unop_apply_eq_of_mem_fpqcTopology hS
    (fun Y f hf n ↦ (y f hf).coeff n)
    fun Y Z f g hf n ↦ (congrArg (fun s : Z.unop⸨X⸩ ↦ s.coeff n)
      ((Presieve.compatible_iff_sieveCompatible x).mp hx f g hf)).trans
        (HahnSeries.coeff_mapAlgHom _ _ _)
  -- The support of `c` is contained in the support of the series over the product of a finite
  -- covering family.
  have hsupp : (Function.support c).IsPWO := by
    obtain ⟨n, B, f, hff, hf⟩ := mem_fpqcTopology_iff.mp hS
    let s : (∀ i, B i)⸨X⸩ :=
      (HahnSeries.piAlgEquiv k (A := fun i ↦ B i)).symm fun i ↦ y (f i).op (hf i)
    refine s.isPWO_support.mono fun m hm hm' ↦
      hm (hff.injective ((funext fun i ↦ ?_).trans (map_zero _).symm))
    exact (hc (f i).op (hf i) m).trans
      ((HahnSeries.coeff_piAlgEquiv_symm_apply k _ m i).symm.trans (congrFun hm' i))
  refine ⟨(⟨c, hsupp⟩ : X.unop⸨X⸩), fun Y f hf ↦ HahnSeries.ext (funext fun n ↦
      (HahnSeries.coeff_mapAlgHom _ _ _).trans (hc f hf n)),
    fun z hz ↦ HahnSeries.ext (huniq (z : X.unop⸨X⸩).coeff fun Y f hf n ↦ ?_)⟩
  exact (HahnSeries.coeff_mapAlgHom _ _ _).symm.trans
    (congrArg (fun s : Y.unop⸨X⸩ ↦ s.coeff n) (hz f hf))

end TauCeti.CommAlgCat
