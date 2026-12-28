/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import TauCeti.Algebra.Category.CommAlgCat.PolynomialPresentation
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Subcanonical
import TauCeti.CategoryTheory.Yoneda

/-!
# The structure presheaf of the affine fpqc site is a sheaf

For a commutative ring `k`, the presheaf `R ↦ R` on the affine site of commutative `k`-algebras is
a sheaf for the fpqc topology `TauCeti.CommAlgCat.fpqcTopology k`: it is represented by the affine
line, and the topology is subcanonical.

Hence families of elements, indexed by an arbitrary type, glue along an fpqc covering sieve. This is
the form in which the sheaf condition applies to the coefficients of a power series or of a Laurent
series, in `TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.LaurentSeries`.

## Main results

* `TauCeti.CommAlgCat.isSheaf_forget_fpqcTopology`: `R ↦ R` is an fpqc sheaf.
* `TauCeti.CommAlgCat.existsUnique_unop_apply_eq_of_mem_fpqcTopology`: compatible families of
  elements glue uniquely along an fpqc covering sieve.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CommAlgCat

/-- **The structure presheaf is an fpqc sheaf.** The presheaf `R ↦ R` on the affine site of
commutative `k`-algebras is a sheaf for the fpqc topology: it is represented by the affine line. -/
theorem isSheaf_forget_fpqcTopology (k : Type u) [CommRing k] :
    Presheaf.IsSheaf (fpqcTopology k) (unopUnop _ ⋙ forget (_root_.CommAlgCat.{u} k)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  have := (_root_.CommAlgCat.forgetCorepresentableBy.{u, u} k).unopUnop.isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- **Compatible families of elements glue.** For an fpqc covering sieve of `R`, a family of
functions `a f : ι → R'`, one for each `f : R ⟶ R'` in the sieve, comes from a unique function
`ι → R` when it is compatible at each index. -/
theorem existsUnique_unop_apply_eq_of_mem_fpqcTopology {k : Type u} [CommRing k]
    {X : (_root_.CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X} (hS : S ∈ fpqcTopology k X) {ι : Type*}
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

end TauCeti.CommAlgCat
