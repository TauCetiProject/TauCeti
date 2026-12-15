/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
public import TauCeti.CategoryTheory.CategoryOfOperators.Quasicategory
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve

/-!
# Commutative monoid objects as commutative algebra objects

Let `M` be a commutative monoid object of a symmetric monoidal category `C`. The functor
`TauCeti.CategoryOfOperators.ofCommMon M : Fin_* ⥤ C^⊗` sends `⟨n⟩` to the family `(M, …, M)` of
`n` copies of `M`, and a map `f : ⟨m⟩ ⟶ ⟨n⟩` to the map whose component at `j` multiplies the
factors over the fiber of `f` over `j` (`TauCeti.listTensorMul`). It is a section of
`C^⊗ ⥤ Fin_*`, and it sends inert maps, whose fibers are singletons, to strongly coCartesian
morphisms (`TauCeti.CategoryOfOperators.isStronglyCocartesian_ofCommMon_map`).

Its nerve is therefore a map of `∞`-operads from the commutative `∞`-operad to the symmetric
monoidal quasicategory `N(C^⊗) ⟶ N(Fin_*)`, that is a commutative algebra object
(`TauCeti.CategoryOfOperators.commAlgebraOfCommMon`). Its underlying object is `M`
(`TauCeti.CategoryOfOperators.nerveFiberOneIso_hom_forget_commAlgebraOfCommMon`), and its value
on the active map `⟨n⟩ ⟶ ⟨1⟩` is the multiplication of `n` factors
(`TauCeti.CategoryOfOperators.map_edgeMk_commAlgebraOfCommMon`,
`TauCeti.CategoryOfOperators.listTensorPermIso_hom_ofCommMon_map_fold_app`). For the cartesian
monoidal category of types and an ordinary commutative monoid, the value on `⟨2⟩ ⟶ ⟨1⟩` is the
multiplication of the monoid
(`TauCeti.CategoryOfOperators.listTensorPermIso_hom_ofCommMon_map_fold_two_app_apply`).

## References

* J. Lurie, *Higher Algebra*, Construction 2.0.0.1, Definition 2.1.3.1 and Example 2.1.3.5.
-/

public section

open CategoryTheory MonoidalCategory MonObj SSet Simplicial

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
lemma ofCommMon_comp_toFinPointed : ofCommMon.{w} M ⋙ toFinPointed C = 𝟭 _ :=
  (rfl)

/-- The section given by a commutative monoid object sends inert maps to strongly coCartesian
morphisms: over an inert map the fibers are singletons, so the components are isomorphisms. -/
lemma isStronglyCocartesian_ofCommMon_map {m n : FinPointed.{w}} {f : m ⟶ n} (hf : f.IsInert) :
    (toFinPointed C).IsStronglyCocartesian f ((ofCommMon.{w} M).map f) := by
  let φ : (fun j ↦ listTensor (fun _ ↦ M) (f.fiber j) : Fin n.len → C) ⟶ fun _ ↦ M :=
    fun j ↦ listTensorMul M (f.fiber j)
  have : IsIso φ := (isIso_pi_iff _).2 fun j ↦ by
    obtain ⟨i, hi⟩ := hf.exists_fiber_eq_singleton j
    have key : ∀ l, l = [i] → IsIso (listTensorMul M l) := by
      rintro _ rfl
      rw [listTensorMul_singleton]
      infer_instance
    exact key _ hi
  have : (toFinPointed C).IsHomLift (𝟙 n) ((ι C n).map φ) := isHomLift_iff.2 rfl
  -- The morphism is the coCartesian lift of `f` followed by the multiplications on the fibers.
  have h : (ofCommMon.{w} M).map f = (mk m fun _ ↦ M).toPushforward f ≫ (ι C n).map φ :=
    hom_ext (Category.comp_id f).symm fun (j : Fin n.len) ↦ by
      dsimp only [ofCommMon]
      -- The map `(ι C n).map φ` is `Hom.ofFamily _ φ` by definition.
      erw [comp_ofFamily_app]
      rw [toPushforward_app, Category.id_comp]
      simp only [φ, listTensorPermIso_hom_listTensorMul]
      exact (listTensorPermIso_hom_listTensorMul M _).symm
  rw [h]
  exact Functor.IsStronglyCocartesian.comp (p := toFinPointed C) (f := f) (g := 𝟙 n)
    (φ := (mk m fun _ ↦ M).toPushforward f) (ψ := (ι C n).map φ)

/-- The component of the image of the active map `⟨n⟩ ⟶ ⟨1⟩` multiplies all `n` factors, after
identifying its fiber with the list of all elements of `⟨n⟩` other than the basepoint. -/
lemma listTensorPermIso_hom_ofCommMon_map_fold_app (n : FinPointed.{w}) :
    (listTensorPermIso (fun _ ↦ M) (.of_eq (FinPointed.fiber_fold n 0).symm)).hom ≫
      ((ofCommMon M).map (FinPointed.fold n)).app (0 : Fin 1) =
        listTensorMul M (List.finRange n.len) :=
  listTensorPermIso_hom_listTensorMul M _

/-! ### The commutative algebra object -/

/-- The nerve of the section `ofCommMon M`, as a map of `∞`-operads from the commutative
`∞`-operad to the symmetric monoidal quasicategory of `C`. -/
noncomputable def infinityOperadHomOfCommMon :
    InfinityOperad.Hom (𝟙 (nerve FinPointed.{max u v})) (nerveMap (toFinPointed.{max u v} C)) where
  hom := nerveMap (ofCommMon.{max u v} M)
  hom_comp := (rfl : nerveMap (ofCommMon.{max u v} M ⋙ toFinPointed C) = _)
  isCoCartesian_map {x y} e _ hinert := by
    have := isStronglyCocartesian_ofCommMon_map M (f := e.edge.hom) (by simpa using hinert)
    refine (nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian (toFinPointed C) e.edge.hom
      ((ofCommMon M).map e.edge.hom)).of_edge_eq ?_
    rw [Edge.map_edge, nerve.edgeMk_edge, ← nerveMap_app_mk₁]
    exact congrArg _ (ComposableArrows.mk₁_hom _)

@[simp]
lemma infinityOperadHomOfCommMon_hom :
    (infinityOperadHomOfCommMon M).hom = nerveMap (ofCommMon.{max u v} M) :=
  (rfl)

/-- **The commutative algebra object of a commutative monoid object** `M` of `C`, as a vertex of
the commutative algebra objects of the symmetric monoidal quasicategory of `C`. -/
noncomputable def commAlgebraOfCommMon :
    (InfinityOperad.commAlgebras.{max u v} (nerveMap (toFinPointed.{max u v} C)) : SSet) _⦋0⦌ :=
  InfinityOperad.functors.obj₀Equiv.symm (infinityOperadHomOfCommMon M)

@[simp]
lemma obj₀Equiv_commAlgebraOfCommMon :
    dsimp% InfinityOperad.functors.obj₀Equiv (commAlgebraOfCommMon M) =
      infinityOperadHomOfCommMon M :=
  Equiv.apply_symm_apply _ _

/-- The underlying object of the commutative algebra object of `M` is the family `M` over `⟨1⟩`. -/
lemma coe_forget_app_commAlgebraOfCommMon :
    dsimp% ((InfinityOperad.commAlgebras.forget.{max u v} _).app _ (commAlgebraOfCommMon M)).val =
      nerveEquiv.symm (⟨FinPointed.mk 1, fun _ ↦ M⟩ : CategoryOfOperators.{max u v} C) := by
  rw [InfinityOperad.commAlgebras.coe_forget_app, obj₀Equiv_commAlgebraOfCommMon,
    infinityOperadHomOfCommMon_hom]
  exact ComposableArrows.ext₀ rfl

/-- **The underlying object of the commutative algebra object of `M` is `M`**, under the
identification of the fiber over `⟨1⟩` with the nerve of `C`. -/
lemma nerveFiberOneIso_hom_forget_commAlgebraOfCommMon :
    (nerveFiberOneIso C).hom.app _
        ((InfinityOperad.commAlgebras.forget.{max u v} _).app _ (commAlgebraOfCommMon M)) =
      nerveEquiv.symm M := by
  have h : (InfinityOperad.commAlgebras.forget.{max u v} _).app _ (commAlgebraOfCommMon M) =
      (nerveFiberIso C (FinPointed.mk 1)).hom.app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (fun _ ↦ M : Fin (FinPointed.mk.{max u v} 1).len → C)) :=
    Subtype.ext ((coe_forget_app_commAlgebraOfCommMon M).trans ((ComposableArrows.ext₀ rfl :
      nerveEquiv.symm (⟨FinPointed.mk 1, fun _ ↦ M⟩ : CategoryOfOperators.{max u v} C) =
        nerveEquiv.symm (fun _ ↦ M : Fin (FinPointed.mk.{max u v} 1).len → C) ⋙ ι C _).trans
      (nerveFiberIso_hom_app_coe C (FinPointed.mk 1) (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (fun _ ↦ M : Fin (FinPointed.mk.{max u v} 1).len → C))).symm))
  rw [h, nerveFiberOneIso_hom]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (nerveFiberIso_hom_eval C (FinPointed.mk 1) 0) (Opposite.op ⦋0⦌)) _).trans
    (ComposableArrows.ext₀ rfl)

/-- The commutative algebra object of `M` sends the edge of a map `f` of `Fin_*` to the edge of
the morphism `(ofCommMon M).map f` of `C^⊗`, whose components multiply the factors over the
fibers of `f`. -/
lemma map_edgeMk_commAlgebraOfCommMon {m n : FinPointed.{max u v}} (f : m ⟶ n) :
    ((nerve.edgeMk f).map (InfinityOperad.functors.obj₀Equiv (commAlgebraOfCommMon M)).hom).edge =
      (nerve.edgeMk ((ofCommMon M).map f)).edge := by
  rw [obj₀Equiv_commAlgebraOfCommMon, infinityOperadHomOfCommMon_hom]
  exact nerveMap_app_mk₁ _ f

end TauCeti.CategoryOfOperators

/-! ### Commutative monoids -/

namespace TauCeti.CategoryOfOperators

open CommMonTypeEquivalenceCommMon

variable (M : Type u) [CommMonoid M]

/-- **The value of the commutative algebra object of a commutative monoid on `⟨2⟩ ⟶ ⟨1⟩`.** For
an ordinary commutative monoid `M`, a commutative monoid object of the cartesian monoidal category
of types, the image of the active map `⟨2⟩ ⟶ ⟨1⟩` under the section `ofCommMon M` sends a pair
`(x, y)` to `x * y`, after identifying the fiber over `1` with the list `[0, 1]`. By
`TauCeti.CategoryOfOperators.map_edgeMk_commAlgebraOfCommMon` this is the value of the commutative
algebra object `commAlgebraOfCommMon M` on that map. -/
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

/-- **The underlying object of the commutative algebra object of a commutative monoid** `M` is `M`,
under the identification of the fiber over `⟨1⟩` with the nerve of the category of types. -/
lemma nerveFiberOneIso_hom_forget_commAlgebraOfCommMon_commMonoid :
    (nerveFiberOneIso (Type u)).hom.app _
        ((InfinityOperad.commAlgebras.forget.{u + 1} _).app _
          (commAlgebraOfCommMon (inverse.obj (CommMonCat.of M)).X)) =
      nerveEquiv.symm M :=
  nerveFiberOneIso_hom_forget_commAlgebraOfCommMon _

end TauCeti.CategoryOfOperators
