/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Yoneda
public import TauCeti.CategoryTheory.Sites.VTopology
import TauCeti.Topology.Spectral.CompactOpenCovered

/-!
# Descent of continuous maps

Let `F : C ⥤ TopCat` be a functor, which gives an underlying space to each object of `C`, and let
`T` be a topological space. This file shows that the presheaf `X ↦ C(F X, T)`, which is Mathlib's
`ContinuousMap.yonedaPresheaf F T`, is a sheaf for a Grothendieck topology whose covering sieves
induce quotient maps, and in particular for the v-topology. For perfectoid spaces, this is the
v-sheaf attached to the topological space `T`.

Mathlib's `equalizerCondition_yonedaPresheaf` treats covers by a single map and assumes that `F`
preserves the pullbacks. Here covers are arbitrary, and points only have to lift to pullbacks.

## Main results

* `ContinuousMap.isSheaf_yonedaPresheaf`: the presheaf is a sheaf for `J`, if each `J`-covering
  sieve on `X` induces a quotient map to `F X` from the disjoint union of the spaces of its arrows,
  and if two points with the same image in `F X` come from a point over both.
* `ContinuousMap.isSheaf_vTopology_yonedaPresheaf`: the presheaf is a sheaf for the v-topology, if
  all underlying spaces are locally spectral, all underlying maps are locally spectral and
  generalizing, points lift as above, and v-covers have pullbacks and are stable under base change.

## References

* P. Scholze, *Étale cohomology of diamonds*, §10, the paragraph before Definition 10.12.
-/

public section

universe w w'

open CategoryTheory Topology TauCeti

namespace ContinuousMap

variable {C : Type*} [Category* C] {F : C ⥤ TopCat.{w}}

/-- **Descent of continuous maps.** Let `J` be a Grothendieck topology on a category `C` with an
underlying space functor `F : C ⥤ TopCat`. Suppose that for each `J`-covering sieve on `X`, the map
to `F X` from the disjoint union of the underlying spaces of its arrows is a quotient map. Suppose
also that points `y` of `F Y` and `z` of `F Z` with the same image in `F X` come from a point of an
object over `Y` and `Z`, for example of the pullback. Then `X ↦ C(F X, T)` is a `J`-sheaf for every
topological space `T`. -/
theorem isSheaf_yonedaPresheaf {J : GrothendieckTopology C}
    (hquot : ∀ ⦃X : C⦄, ∀ S ∈ J X,
      IsQuotientMap fun y : Σ f : S.arrows.uncurry, F.obj f.val.1 ↦ F.map y.1.val.2 y.2)
    (hlift : ∀ ⦃X Y Z : C⦄ (f : Y ⟶ X) (g : Z ⟶ X) (y : F.obj Y) (z : F.obj Z),
      F.map f y = F.map g z → ∃ (W : C) (p : W ⟶ Y) (q : W ⟶ Z) (t : F.obj W),
        p ≫ f = q ≫ g ∧ F.map p t = y ∧ F.map q t = z)
    (T : Type w') [TopologicalSpace T] :
    Presheaf.IsSheaf J (yonedaPresheaf F T) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  let a (f : S.arrows.uncurry) : C(F.obj f.val.1, T) := x f.val.2 f.property
  let π : C(Σ f : S.arrows.uncurry, F.obj f.val.1, F.obj X) := .sigma fun f ↦ (F.map f.val.2).hom
  have hπ : IsQuotientMap π := hquot S hS
  have ha : Function.FactorsThrough (ContinuousMap.sigma a) π := by
    rintro ⟨f, y⟩ ⟨g, z⟩ hyz
    obtain ⟨W, p, q, t, hpq, rfl, rfl⟩ := hlift f.val.2 g.val.2 y z hyz
    exact ContinuousMap.congr_fun (hx p q f.property g.property hpq) t
  refine ⟨hπ.lift (.sigma a) ha, fun Y f hf ↦ ContinuousMap.ext fun y ↦ ?_, fun b hb ↦ ?_⟩
  · exact ContinuousMap.congr_fun (hπ.lift_comp (.sigma a) ha) ⟨⟨⟨Y, f⟩, hf⟩, y⟩
  · apply (ContinuousMap.cancel_right hπ.surjective).1
    refine .trans ?_ (hπ.lift_comp (.sigma a) ha).symm
    exact ContinuousMap.ext fun ⟨f, y⟩ ↦ ContinuousMap.congr_fun (hb f.val.2 f.property) y

/-- **Continuous maps form a v-sheaf.** Let `C` be a category with an underlying space functor
`F : C ⥤ TopCat`, such that all underlying spaces are locally spectral and all underlying maps are
locally spectral and generalizing. Suppose that v-covers have pullbacks and are stable under base
change, and that points `y` of `F Y` and `z` of `F Z` with the same image in `F X` come from a point
of an object over `Y` and `Z`. Then `X ↦ C(F X, T)` is a sheaf for the v-topology, for every
topological space `T`. -/
theorem isSheaf_vTopology_yonedaPresheaf [F.vPrecoverage.HasPullbacks]
    [F.vPrecoverage.IsStableUnderBaseChange] (hF : ∀ X, IsLocallySpectralSpace (F.obj X))
    (hmap : ∀ ⦃X Y : C⦄ (f : Y ⟶ X), IsLocallySpectralMap (F.map f))
    (hgen : ∀ ⦃X Y : C⦄ (f : Y ⟶ X), GeneralizingMap (F.map f))
    (hlift : ∀ ⦃X Y Z : C⦄ (f : Y ⟶ X) (g : Z ⟶ X) (y : F.obj Y) (z : F.obj Z),
      F.map f y = F.map g z → ∃ (W : C) (p : W ⟶ Y) (q : W ⟶ Z) (t : F.obj W),
        p ≫ f = q ≫ g ∧ F.map p t = y ∧ F.map q t = z)
    (T : Type w') [TopologicalSpace T] :
    Presheaf.IsSheaf F.vTopology (yonedaPresheaf F T) :=
  isSheaf_yonedaPresheaf (fun X _ hS ↦
    isQuotientMap_sigma_of_isCompactOpenCovered (hF X) (fun _ ↦ hF _) (fun _ ↦ hmap _)
      (fun _ ↦ hgen _) fun U hUo hUc ↦
        Functor.mem_vPrecoverage_iff.1 (Functor.mem_vTopology_iff.1 hS) ⟨U, hUo⟩ hUc) hlift T

end ContinuousMap
