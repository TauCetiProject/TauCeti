/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Presheaf

/-!
# Reduction of descent data of finite projective modules

Let `ρ : R ⟶ R'` be a morphism of presheaves of commutative rings on a category `C`, let `D` be a
descent datum of finite projective modules over `R` along a family `f i : X i ⟶ S`, and let `N` be a
finite projective module over `R'(S)` which descends the reduction of `D`. For all `q : Y ⟶ S` which
factor as `u ≫ f i`, the reduction of the module `u^* (D i)` is then identified with `q^* N`. The
composite `u^* (D i) → q^* N` is the semilinear map `toReduction`.

This map is compatible with the transition morphisms of `D` and with restriction. So the reductions
of elements over different members of the family can be compared in the one module `q^* N`.

## Main definitions

* `TauCeti.finiteProjectiveOver.toReduction`: the semilinear map `u^* (D i) → q^* N`.

## Main statements

* `TauCeti.finiteProjectiveOver.toReduction_hom`: `toReduction` is invariant under the transition
  morphisms of `D`.
* `TauCeti.finiteProjectiveOver.toReduction_restrict`: it is compatible with restriction.
* `TauCeti.finiteProjectiveOver.exists_eq_smul_of_toReduction_eq_zero`: its kernel.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, file
  `Algebra/Category/ModuleCat/FiniteProjective/Descent/Reduction.lean` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1.
-/

public section

open CategoryTheory.Functor (finiteProjectiveOver)

open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor (mapCompIso)
open CategoryTheory.Pseudofunctor.DescentData (mapObjHom mapObjHom_comm)

universe u v w t

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} {ι : Type t} {S : C}
  {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The transition morphisms of a descent datum are compatible with the restriction maps. -/
theorem linearMap_hom_restrict (D : (finiteProjectiveOver R).DescentData f) {Y Z : C} (q : Y ⟶ S)
    {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q) (g : Z ⟶ Y)
    {gq : Z ⟶ S} {gu : Z ⟶ X i} {gv : Z ⟶ X j} (hgu : g ≫ u = gu)
    (hgv : g ≫ v = gv) (hu' : gu ≫ f i = gq) (hv' : gv ≫ f j = gq) (y) :
    linearMap (D.hom gq gu gv hu' hv') (restrict u g gu hgu _ y) =
      restrict v g gv hgv _ (linearMap (D.hom q u v hu hv) y) := by
  rw [← D.pullHom_hom g q gq (by rw [← hu, ← Category.assoc, hgu, hu']) u v hu hv
    gu gv hgu hgv, linearMap_pullHom]

variable {D : (finiteProjectiveOver R).DescentData f} (ρ : R ⟶ R') {N : Fiber R' S}
  (e : ((finiteProjectiveOver R').toDescentData f).obj N ≅ ((mapRing ρ).mapDescentData f).obj D)

/-- For a descent datum `D` over `R` whose reduction along `ρ : R ⟶ R'` is descended by `N`, the
semilinear map `u^* (D i) → q^* N` for morphisms with `u ≫ f i = q`: the reduction, followed by the
isomorphism with the restriction of `N`. -/
noncomputable def toReduction {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) :
    carrier (pullbackObj u (D.obj i)) →ₛₗ[(ρ.app (op Y)).hom] carrier (pullbackObj q N) :=
  (linearMap (pullbackMap u (mapObjHom (mapRing ρ) e i) ≫
    (mapCompIso (finiteProjectiveOver R') (f i) u q hu N).inv)).comp (reduceMap ρ u (D.obj i))

private theorem toReduction_apply {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q)
    (y) : toReduction ρ e q u hu y = linearMap (pullbackMap u (mapObjHom (mapRing ρ) e i) ≫
      (mapCompIso (finiteProjectiveOver R') (f i) u q hu N).inv) (reduceMap ρ u (D.obj i) y) := by
  rw [toReduction, LinearMap.comp_apply]

@[simp]
theorem toReduction_oneTmul {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q)
    (x : carrier (D.obj i)) : toReduction ρ e q u hu (oneTmul u _ x) =
      restrict (f i) u q hu N (linearMap (mapObjHom (mapRing ρ) e i) (reduce ρ _ x)) := by
  rw [toReduction_apply, reduceMap_oneTmul, linearMap_comp_apply, linearMap_map_oneTmul,
    restrict_apply]

/-- The map `toReduction` is invariant under the transition morphisms of the descent datum. -/
theorem toReduction_hom {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (y) :
    toReduction ρ e q v hv (linearMap (D.hom q u v hu hv) y) = toReduction ρ e q u hu y := by
  have h : linearMap (pullbackMap u (mapObjHom (mapRing ρ) e i) ≫
      (mapCompIso (finiteProjectiveOver R') (f i) u q hu N).inv ≫
        (mapCompIso (finiteProjectiveOver R') (f j) v q hv N).hom) (reduceMap ρ u _ y) =
      linearMap (pullbackMap v (mapObjHom (mapRing ρ) e j))
        (reduceMap ρ v _ (linearMap (D.hom q u v hu hv) y)) := by
    rw [mapObjHom_comm (mapRing ρ) e q u v hu hv, linearMap_comp_apply, linearMap_mapPullHom]
  rw [toReduction_apply, toReduction_apply, linearMap_comp_apply, ← h, ← linearMap_comp_apply,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The map `toReduction` is compatible with the restriction maps. -/
theorem toReduction_restrict {Y Z : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q)
    (g : Z ⟶ Y) (gq : Z ⟶ S) (hq : g ≫ q = gq) (gu : Z ⟶ X i) (hgu : g ≫ u = gu)
    (hu' : gu ≫ f i = gq) (y) :
    toReduction ρ e gq gu hu' (restrict u g gu hgu _ y) =
      restrict q g gq hq N (toReduction ρ e q u hu y) :=
  comp_ext (restrict u g gu hgu _) (toReduction ρ e gq gu hu') (toReduction ρ e q u hu)
    (restrict q g gq hq N) (congrArg CommRingCat.Hom.hom (ρ.naturality g.op))
    (fun x ↦ by rw [restrict_oneTmul, toReduction_oneTmul, toReduction_oneTmul,
      restrict_restrict _ _ _ hu _ _ hgu]) y

/-- If the elements of the kernel of `R(Y) → R'(Y)` are multiples of `r`, then so are the elements
of the kernel of `toReduction`. -/
theorem exists_eq_smul_of_toReduction_eq_zero {Y : C} {r : R.obj (op Y)}
    (hr : ∀ a, (ρ.app (op Y)).hom a = 0 → r ∣ a) (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i)
    (hu : u ≫ f i = q) {y} (hy : toReduction ρ e q u hu y = 0) : ∃ z, y = r • z := by
  rw [toReduction_apply] at hy
  exact exists_eq_smul_of_reduceMap_eq_zero ρ hr u
    ((map_eq_zero_iff _ (linearMap_injective_of_isIso _)).mp hy)

/-- If `R(X i) → R'(X i)` is surjective, then every element of the restriction of `N` to `X i` is
the reduction of an element of `D i`. -/
theorem exists_mapObjHom_reduce_eq {i : ι} (hρ : Function.Surjective (ρ.app (op (X i))).hom) (y) :
    ∃ x, linearMap (mapObjHom (mapRing ρ) e i) (reduce ρ (D.obj i) x) = y := by
  obtain ⟨x, hx⟩ := reduce_surjective ρ hρ _ (linearMap (inv (mapObjHom (mapRing ρ) e i)) y)
  exact ⟨x, by rw [hx, ← linearMap_comp_apply, IsIso.inv_hom_id, linearMap_id_apply]⟩

end TauCeti.finiteProjectiveOver
