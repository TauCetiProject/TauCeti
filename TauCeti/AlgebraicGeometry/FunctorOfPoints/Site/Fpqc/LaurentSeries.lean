/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import TauCeti.Algebra.Category.CommAlgCat.PowerSeries
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import TauCeti.Algebra.Category.CommAlgCat.PolynomialPresentation
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Fpqc.Basic

/-!
# Power series and Laurent series are fpqc sheaves in the coefficients

For a commutative ring `k`, the presheaves `R ↦ R`, `R ↦ R⟦X⟧` and `R ↦ R⸨X⸩` on the affine site
of commutative `k`-algebras are sheaves for the fpqc topology `TauCeti.CommAlgCat.fpqcTopology k`.

The first is representable, by the affine line, and the topology is subcanonical. For the other two,
the coefficients of a compatible family of series glue one by one. This proves the claim for power
series. For Laurent series one needs in addition a bound on the pole of the glued series, and it
exists because a covering sieve of the fpqc topology contains a finite family `R ⟶ Rᵢ` with
faithfully flat, hence injective, product `R → ∏ Rᵢ`: a coefficient of the glued series that is not
zero is not zero in some `Rᵢ`, and the finitely many series over the `Rᵢ` have a common bound on
their poles. Infinite families have no such bound: for an infinite family of nontrivial rings the
map `(∏ Rᵢ)⸨X⸩ → ∏ Rᵢ⸨X⸩` is not surjective, by
`TauCeti.LaurentSeries.surjective_mapRingHom_evalRingHom_iff`.

The overlaps of a covering `R ⟶ S` contribute `(S ⊗[R] S)⸨X⸩`, and not a tensor product of `S⸨X⸩`
over `R⸨X⸩`: these are sheaves in the coefficient algebra, on all commutative `k`-algebras.

## Main results

* `TauCeti.CommAlgCat.isSheaf_forget_fpqcTopology`: `R ↦ R` is an fpqc sheaf.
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

/-- **The structure presheaf is an fpqc sheaf.** The presheaf `R ↦ R` on the affine site of
commutative `k`-algebras is a sheaf for the fpqc topology: it is represented by the affine line. -/
theorem isSheaf_forget_fpqcTopology :
    Presheaf.IsSheaf (fpqcTopology k) (unopUnop _ ⋙ forget (_root_.CommAlgCat.{u} k)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  -- An algebra map `k[T] → R` is an element of `R`.
  exact Presieve.isSheaf_of_nat_equiv
    (P₁ := yoneda.obj (op (_root_.CommAlgCat.of k (MvPolynomial PUnit.{u + 1} k))))
    (fun X ↦ (opEquiv X _).trans (_root_.CommAlgCat.forgetCorepresentableBy.{u, u} k).homEquiv)
    (fun X Y f x ↦ (_root_.CommAlgCat.forgetCorepresentableBy.{u, u} k).homEquiv_comp f.unop x.unop)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

variable {k} in
/-- **Compatible sequences glue.** For an fpqc covering sieve of `R`, a family of functions
`a f : ι → R'`, one for each `f : R ⟶ R'` in the sieve, comes from a unique function `ι → R` when
it is compatible at each index. -/
private theorem existsUnique_forall_map_eq {X : (_root_.CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X}
    (hS : S ∈ fpqcTopology k X) {ι : Type*}
    (a : ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f → ι → Y.unop)
    (ha : ∀ ⦃Y Z : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : S f) (i : ι),
      a (g ≫ f) (S.downward_closed hf g) i = g.unop (a f hf i)) :
    ∃! c : ι → X.unop, ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (hf : S f) (i : ι),
      f.unop (c i) = a f hf i := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_forget_fpqcTopology k) S hS
  choose c hc huniq using fun i ↦ h (fun Y f hf ↦ a f hf i)
    ((Presieve.compatible_iff_sieveCompatible _).mpr fun Y Z f g hf ↦ ha f g hf i)
  exact ⟨c, fun Y f hf i ↦ hc i f hf,
    fun d hd ↦ funext fun i ↦ huniq i (d i) fun Y f hf ↦ hd f hf i⟩

/-- **Power series form an fpqc sheaf in the coefficients.** The presheaf `R ↦ R⟦X⟧` on the affine
site of commutative `k`-algebras is a sheaf for the fpqc topology. -/
theorem isSheaf_powerSeries_fpqcTopology :
    Presheaf.IsSheaf (fpqcTopology k)
      ((unopUnop _ ⋙ _root_.CommAlgCat.powerSeries.{u, u} k) ⋙ forget (_root_.CommAlgCat k)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  -- The family `x`, as a family of series.
  let y ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (hf : S f) : Y.unop⟦X⟧ := x f hf
  obtain ⟨c, hc, huniq⟩ := existsUnique_forall_map_eq hS (fun Y f hf n ↦ (y f hf).coeff n)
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
  obtain ⟨c, hc, huniq⟩ := existsUnique_forall_map_eq hS (fun Y f hf n ↦ (y f hf).coeff n)
    fun Y Z f g hf n ↦ (congrArg (fun s : Z.unop⸨X⸩ ↦ s.coeff n)
      ((Presieve.compatible_iff_sieveCompatible x).mp hx f g hf)).trans
        (HahnSeries.coeff_mapAlgHom _ _ _)
  -- The support of `c` is contained in the union of the supports over a finite covering family.
  have hsupp : (Function.support c).IsPWO := by
    obtain ⟨n, B, f, hff, hf⟩ := mem_fpqcTopology_iff.mp hS
    refine ((Finset.isPWO_bUnion Finset.univ).mpr fun i _ ↦
      (y (f i).op (hf i)).isPWO_support).mono fun m hm ↦ ?_
    by_contra hm'
    refine hm (hff.injective ((funext fun i ↦ ?_).trans (map_zero _).symm))
    refine (hc (f i).op (hf i) m).trans (not_not.mp fun h ↦ hm' ?_)
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ i)) h
  refine ⟨(⟨c, hsupp⟩ : X.unop⸨X⸩), fun Y f hf ↦ HahnSeries.ext (funext fun n ↦
      (HahnSeries.coeff_mapAlgHom _ _ _).trans (hc f hf n)),
    fun z hz ↦ HahnSeries.ext (huniq (z : X.unop⸨X⸩).coeff fun Y f hf n ↦ ?_)⟩
  exact (HahnSeries.coeff_mapAlgHom _ _ _).symm.trans
    (congrArg (fun s : Y.unop⸨X⸩ ↦ s.coeff n) (hz f hf))

end TauCeti.CommAlgCat
