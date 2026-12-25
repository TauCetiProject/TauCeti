/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Incidence
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Product
import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Classified

/-!
# The flag bundle and the vanishing of the universal incidence maps

Let `E` be a quasi-coherent sheaf on a scheme `X`, let `q : Fin n → ℕ` be a list of quotient ranks,
and let `P` be the product over `X` of the relative Grassmannians `G(q i, E)`, with structure
morphism `π : P ⟶ X`. The projections of `P` classify the universal quotients `π^* E ⟶ Q i`. Let
`K i` be the kernel of the `i`th one. The *universal incidence maps*
`AlgebraicGeometry.Scheme.Modules.grassmannianProductIncidenceMap` are the composites
`K i ⟶ π^* E ⟶ Q j`.

This file shows that a morphism `t : T ⟶ P` factors through the closed immersion of the flag bundle
`E.flagBundle q` into `P`, necessarily uniquely, if and only if the pullbacks along `t` of the maps
`K i ⟶ Q j` vanish for all `i < j`. It suffices that they vanish for consecutive `i` and `j`. The
scheme `T` is arbitrary. For nonreduced `T` the vanishing can be stronger than vanishing at every
point.

For `E` finite locally free of rank `N`, the kernel `K i` is a subbundle `F i` of rank `N - q i`,
and `K i ⟶ Q j` is the map `F i ⟶ E / F j`. The kernels of a flag increase with `i`, so the maps for
`i < j` vanish on the flag bundle and those for `i > j` need not. The list of ranks may be empty or
have repeated entries.

The theorems concern morphisms to `P`. The ideal sheaf of the flag bundle in `P` is described on
charts in `TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Product`. Its description by the
universal incidence maps is not treated here.

## Main results

* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_flagBundleToGrassmannianProduct_eq_iff`:
  a morphism factors through the flag bundle if and only if the pullbacks of the incidence maps for
  `i < j` vanish.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_flagBundleToGrassmannianProduct_eq_iff_covBy`:
  the same criterion with consecutive steps only.
* `Modules.pullback_flagBundleToGrassmannianProduct_map_grassmannianProductIncidenceMap_eq_zero`:
  the incidence maps for `i ≤ j` vanish on the flag bundle.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), Proposition
  9.9.3 and Lemme 9.9.3.2, which uses consecutive steps. There the kernels decrease along the list,
  so the quotient ranks run in the opposite order.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

open Modules

variable {X T : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {n : ℕ} {q : Fin n → ℕ}

namespace Hom

/-- **The flag bundle is cut out by the universal incidence maps, on points.** A morphism `t` to the
product of the relative Grassmannians `G(q i, E)` factors through the flag bundle, necessarily
uniquely, if and only if the pullback along `t` of the universal incidence map `K i ⟶ Q j` vanishes
for all `i < j`. -/
theorem existsUnique_comp_flagBundleToGrassmannianProduct_eq_iff
    (t : T ⟶ (E.grassmannianProduct q).left) :
    (∃! F : T ⟶ E.flagBundle q, F ≫ E.flagBundleToGrassmannianProduct q = t) ↔
      ∀ i j, i < j → (Modules.pullback t).map (E.grassmannianProductIncidenceMap q i j) = 0 := by
  let g := t ≫ (E.grassmannianProduct q).hom
  let p (i : Fin n) :=
    g.grassmannianClassifiedQuotientπ (t ≫ E.grassmannianProductπ q i) (by simp [g])
  have hF (F : T ⟶ E.flagBundle q) : F ≫ E.flagBundleToGrassmannianProduct q = t ↔
      F ≫ E.flagBundleToBase q = g ∧ ∀ i, F ≫ E.flagBundleπ q i =
        (p i).grassmannianClassifyingHom (g.rank_grassmannianClassifiedQuotient _ _) := by
    simp only [p, Modules.Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ]
    refine ⟨by rintro rfl; simp [g], fun ⟨h, hπ⟩ ↦ grassmannianProduct_hom_ext ?_ fun i ↦ ?_⟩
    · rw [Category.assoc, flagBundleToGrassmannianProduct_hom, h]
    · rw [Category.assoc, flagBundleToGrassmannianProduct_grassmannianProductπ, hπ]
  simp only [hF, pullback_map_grassmannianProductIncidenceMap_eq_zero_iff]
  rw [existsUnique_flagBundle_hom_iff]
  refine ⟨fun h i j hij ↦ h i j hij.le, fun h i j hij ↦ ?_⟩
  obtain rfl | hij := hij.eq_or_lt
  · exact ⟨𝟙 _, Category.comp_id _⟩
  · exact h i j hij

/-- A morphism `t` to the product of the relative Grassmannians `G(q i, E)` factors through the flag
bundle, necessarily uniquely, if and only if the pullbacks along `t` of the universal incidence maps
`K i ⟶ Q j` vanish for consecutive `i` and `j`. -/
theorem existsUnique_comp_flagBundleToGrassmannianProduct_eq_iff_covBy
    (t : T ⟶ (E.grassmannianProduct q).left) :
    (∃! F : T ⟶ E.flagBundle q, F ≫ E.flagBundleToGrassmannianProduct q = t) ↔
      ∀ i j, i ⋖ j → (Modules.pullback t).map (E.grassmannianProductIncidenceMap q i j) = 0 := by
  rw [existsUnique_comp_flagBundleToGrassmannianProduct_eq_iff]
  refine ⟨fun h i j hij ↦ h i j hij.lt, fun h i j hij ↦ ?_⟩
  simp only [pullback_map_grassmannianProductIncidenceMap_eq_zero_iff] at h ⊢
  replace hij := le_iff_reflTransGen_covBy.1 hij.le
  induction hij with
  | refl => exact ⟨𝟙 _, Category.comp_id _⟩
  | tail _ hjk ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := h _ _ hjk
    exact ⟨r ≫ s, by rw [reassoc_of% hr, hs]⟩

end Hom

namespace Modules

/-- The universal incidence maps `K i ⟶ Q j` with `i ≤ j` vanish on the flag bundle. -/
@[simp]
theorem pullback_flagBundleToGrassmannianProduct_map_grassmannianProductIncidenceMap_eq_zero
    {i j : Fin n} (h : i ≤ j) :
    (pullback (E.flagBundleToGrassmannianProduct q)).map
      (E.grassmannianProductIncidenceMap q i j) = 0 := by
  obtain rfl | h := h.eq_or_lt
  · simp
  · exact (Hom.existsUnique_comp_flagBundleToGrassmannianProduct_eq_iff _).1
      ⟨𝟙 _, Category.id_comp _, fun F hF ↦ (cancel_mono_id _).1 hF⟩ i j h

end Modules

end AlgebraicGeometry.Scheme
