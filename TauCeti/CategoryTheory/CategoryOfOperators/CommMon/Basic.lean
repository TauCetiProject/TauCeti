/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
public import TauCeti.CategoryTheory.CategoryOfOperators.SymmetricMonoidal

/-!
# The section of the category of operators given by a commutative monoid object

Let `M` be a commutative monoid object of a symmetric monoidal category `C`. The functor
`TauCeti.CategoryOfOperators.ofCommMon M : Fin_* ⥤ C^⊗` sends `⟨n⟩` to the family `(M, …, M)` of
`n` copies of `M`, and a map `f : ⟨m⟩ ⟶ ⟨n⟩` to the map whose component at `j` multiplies the
factors over the fiber of `f` over `j` (`TauCeti.listTensorMul`). It is a section of
`C^⊗ ⥤ Fin_*`, and it sends inert maps, whose fibers over the elements other than the basepoint
are singletons, to strongly coCartesian morphisms
(`TauCeti.CategoryOfOperators.isStronglyCocartesian_ofCommMon_map`).

Its value on the active map `⟨n⟩ ⟶ ⟨1⟩` is the multiplication of `n` factors
(`TauCeti.CategoryOfOperators.listTensorPermIso_hom_ofCommMon_map_fold_app`). For the cartesian
monoidal category of types and an ordinary commutative monoid, the value on `⟨2⟩ ⟶ ⟨1⟩` is the
multiplication of the monoid
(`TauCeti.CategoryOfOperators.listTensorPermIso_hom_ofCommMon_map_fold_two_app_apply`).

The resulting commutative algebra object of the symmetric monoidal quasicategory of `C` is in
`TauCeti.CategoryTheory.CategoryOfOperators.CommMon.Quasicategory`.

## References

* J. Lurie, *Higher Algebra*, Construction 2.0.0.1 and Example 2.1.3.5.
-/

public section

open CategoryTheory MonoidalCategory MonObj

universe w v u

namespace TauCeti.CategoryOfOperators

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (M : C) [MonObj M] [IsCommMonObj M]

/-- **The section of the category of operators given by a commutative monoid object.** The
functor `Fin_* ⥤ C^⊗` sending `⟨n⟩` to the family of `n` copies of `M`, and `f : ⟨m⟩ ⟶ ⟨n⟩` to the
morphism over `f` whose component at `j` multiplies the factors over the fiber of `f` over `j`. The
body is exposed so that the objects and the underlying maps of finite pointed sets can be read off
by unfolding, as for `TauCeti.CategoryOfOperators.toFinPointed`. -/
@[expose, implicit_reducible]
noncomputable def ofCommMon : FinPointed.{w} ⥤ CategoryOfOperators.{w} C where
  obj n := ⟨n, fun _ ↦ M⟩
  map f := (⟨f, fun j ↦ listTensorMul M (f.fiber j)⟩ : Hom _ _)
  map_id n := hom_ext rfl fun j ↦ by
    rw [id_app, listTensorPermIso_hom_listTensorPermIso_hom_assoc, ← listTensorMul_singleton M j,
      listTensorPermIso_hom_listTensorMul]
  map_comp f g := hom_ext rfl fun l ↦ by
    rw [comp_app]
    dsimp only
    rw [listTensorFlatMapIso_hom_listTensorMul, listTensorPermIso_hom_listTensorPermIso_hom_assoc,
      listTensorPermIso_hom_listTensorMul]

@[simp]
lemma ofCommMon_obj (n : FinPointed.{w}) : (ofCommMon.{w} M).obj n = ⟨n, fun _ ↦ M⟩ :=
  (rfl)

@[simp]
lemma ofCommMon_map_base {m n : FinPointed.{w}} (f : m ⟶ n) :
    ((ofCommMon.{w} M).map f).base = f :=
  (rfl)

@[simp]
lemma ofCommMon_map_app {m n : FinPointed.{w}} (f : m ⟶ n) (j : Fin n.len) :
    ((ofCommMon.{w} M).map f).app j = listTensorMul M (f.fiber j) :=
  (rfl)

/-- The functor `ofCommMon M` is a section of `C^⊗ ⥤ Fin_*`. -/
@[simp]
lemma ofCommMon_comp_toFinPointed : ofCommMon.{w} M ⋙ toFinPointed C = 𝟭 _ :=
  (rfl)

/-- The section given by a commutative monoid object sends inert maps to strongly coCartesian
morphisms: over an inert map the fibers over the elements other than the basepoint are
singletons, so the components are isomorphisms. -/
lemma isStronglyCocartesian_ofCommMon_map {m n : FinPointed.{w}} {f : m ⟶ n} (hf : f.IsInert) :
    (toFinPointed C).IsStronglyCocartesian f ((ofCommMon.{w} M).map f) := by
  have h := isStronglyCocartesian_of_isIso_app ((ofCommMon.{w} M).map f) fun j ↦ by
    obtain ⟨i, hi⟩ := hf.exists_fiber_eq_singleton j
    rw [ofCommMon_map_app]
    -- The goal's morphism type still mentions the fiber of `((ofCommMon M).map f).base`, so
    -- `rw [hi]` would give an ill-typed motive. The `show` restates it over `f.fiber j`, where
    -- the source is `listTensor (fun _ ↦ M) (f.fiber j)` and the fiber can be rewritten.
    exact (show IsIso (listTensorMul M (f.fiber j)) by
      rw [hi, listTensorMul_singleton]
      infer_instance)
  rwa [ofCommMon_map_base] at h

/-- The component of the image of the active map `⟨n⟩ ⟶ ⟨1⟩` multiplies all `n` factors, after
identifying its fiber with the list of all elements of `⟨n⟩` other than the basepoint. -/
lemma listTensorPermIso_hom_ofCommMon_map_fold_app (n : FinPointed.{w}) :
    (listTensorPermIso (fun _ ↦ M) (.of_eq (FinPointed.fiber_fold n 0).symm)).hom ≫
      ((ofCommMon M).map (FinPointed.fold n)).app (0 : Fin 1) =
        listTensorMul M (List.finRange n.len) :=
  listTensorPermIso_hom_listTensorMul M _

end TauCeti.CategoryOfOperators

/-! ### Commutative monoids -/

namespace TauCeti.CategoryOfOperators

open CommMonTypeEquivalenceCommMon

variable (M : Type u) [CommMonoid M]

/-- **The value of the section of a commutative monoid on `⟨2⟩ ⟶ ⟨1⟩`.** For an ordinary
commutative monoid `M`, a commutative monoid object of the cartesian monoidal category of types,
the image of the active map `⟨2⟩ ⟶ ⟨1⟩` under the section `ofCommMon M` sends a pair `(x, y)` to
`x * y`, after identifying the fiber over `1` with the list `[0, 1]`. -/
lemma listTensorPermIso_hom_ofCommMon_map_fold_two_app_apply (x y : M) :
    ConcreteCategory.hom ((listTensorPermIso (fun _ ↦ (inverse.obj (CommMonCat.of M)).X)
      (.of_eq (by simp [List.finRange_succ] :
        ([0, 1] : List (Fin 2)) = (FinPointed.fold (FinPointed.mk.{u + 1} 2)).fiber 0))).hom ≫
      ((ofCommMon (inverse.obj (CommMonCat.of M)).X).map (FinPointed.fold (FinPointed.mk 2))).app
        (0 : Fin 1)) (x, y, PUnit.unit) = x * y := by
  refine (ConcreteCategory.congr_hom
    (listTensorPermIso_hom_listTensorMul (inverse.obj (CommMonCat.of M)).X _) _).trans ?_
  -- The multiplication of the monoid object of a monoid is its multiplication, by definition.
  exact (ConcreteCategory.congr_hom
    (listTensorMul_pair (inverse.obj (CommMonCat.of M)).X (0 : Fin 2) 1) _).trans rfl

end TauCeti.CategoryOfOperators
