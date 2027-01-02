/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Window
public import TauCeti.AlgebraicTopology.CyclicObject.Connes
public import TauCeti.CategoryTheory.Monoidal.Braided.OrderedFibers
public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The cyclic bar construction of a monoid object

Let `A` be a monoid object of a symmetric monoidal category `C`. Its cyclic bar construction is the
cyclic object of `C` with `n`-simplices the tensor power `A^{⊗ (n + 1)}`, in which the faces
multiply two cyclically neighbouring factors, the degeneracies insert the unit of `A`, and the
cyclic operator moves the last factor to the front.

For a monoid in the category of sets this is the set of `(n + 1)`-tuples, treated in
`TauCeti.AlgebraicTopology.CyclicObject.Bar.Monoid`. The present construction applies to categories
whose symmetry is not a mere exchange of entries. The main example is the category of cochain
complexes, in which the symmetry introduces the Koszul signs of the cyclic operator on the tensor
powers of a differential graded algebra; see `TauCeti.AlgebraicTopology.CyclicObject.Bar.DG`.

The structure maps are defined for all morphisms of Connes' cyclic category `Λ` at once: a morphism
acts by multiplication along its windows (`TauCeti.ParacyclicCategory.window`), lists of factors
which together contain every factor once. In this way the cyclic identities are instances of
functoriality, and the coherence of the symmetry enters only through
`TauCeti.tensorPowMulFibers_comp`.

## Main definitions

* `TauCeti.monObjCyclicBar A`: the cyclic bar construction.
* `TauCeti.monObjCyclicBarMap f`: the morphism induced by a homomorphism of monoid objects;
  `TauCeti.monObjCyclicBarFunctor` is the resulting functor on monoid objects.
* `TauCeti.monObjCyclicBarAugmentation A`: for commutative `A`, the map to the constant cyclic
  object `A` multiplying all factors.
* `TauCeti.monObjCyclicBarUnitIso`: for the unit object it is the constant cyclic object.

## Main results

* `TauCeti.monObjCyclicBar.map_τ`: the cyclic operator.
* `TauCeti.monObjCyclicBar.map_δ_zero`, `TauCeti.monObjCyclicBar.map_δ_succ`,
  `TauCeti.monObjCyclicBar.map_δ_last`: the faces.
* `TauCeti.monObjCyclicBar.map_σ_zero`, `TauCeti.monObjCyclicBar.map_σ_succ`: the degeneracies.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  §III.2 and Appendix B.
* J.-L. Loday, *Cyclic homology*, 2nd ed., Grundlehren der mathematischen Wissenschaften 301,
  Springer, 1998, Chapters 2 and 6.
-/

public section

open CategoryTheory MonoidalCategory MonObj Opposite

universe v u

namespace TauCeti

open ParacyclicCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section

variable (A : C) [MonObj A]

/-- The cyclic bar construction of a monoid object `A` of a symmetric monoidal category: the cyclic
object with `n`-simplices `tensorPow A (n + 1)`, on which the morphisms of Connes' cyclic category
act by multiplication along their windows. -/
-- The body is exposed so that the structure maps below can be stated between tensor powers.
@[expose]
noncomputable def monObjCyclicBar : ConnesCyclicObject C :=
  .ofParacyclic
    { obj a := tensorPow A (a.unop.len + 1)
      map f := tensorPowMulFibers A (window f.unop) (perm_flatMap_window f.unop)
      map_id a := by
        rw [unop_id, tensorPowMulFibers_congr A (funext window_id), tensorPowMulFibers_singleton]
      map_comp f g := by
        rw [unop_comp, tensorPowMulFibers_comp,
          tensorPowMulFibers_congr A (funext (window_comp g.unop f.unop))] }
    fun _ _ _ _ h ↦ tensorPowMulFibers_congr A (window_eq_of_homRel h) _

/-- The `n`-simplices of the cyclic bar construction are the tensor power `tensorPow A (n + 1)`. -/
@[simp]
lemma monObjCyclicBar_obj (a : CyclicCategoryᵒᵖ) :
    (monObjCyclicBar A).obj a = tensorPow A (a.unop.len + 1) :=
  rfl

namespace monObjCyclicBar

variable {n : ℕ}

/-- A morphism of `Λ` acts through the windows of any morphism of `Λ_∞` representing it. -/
@[simp]
lemma map_toCyclic_map {a b : ParacyclicCategory} (f : a ⟶ b) :
    (monObjCyclicBar A).map (toCyclic.map f).op =
      tensorPowMulFibers A (window f) (perm_flatMap_window f) :=
  (rfl)

/-- If the windows of `f` and `g` are in increasing order, the first window of `f` has one element,
and its other windows have the lengths of the windows of `g`, then `f` acts as `g` on the last
factors. -/
private lemma map_toCyclic_map_eq_whiskerLeft {m : ℕ}
    {f : ParacyclicCategory.mk (m + 1) ⟶ ParacyclicCategory.mk (n + 1)}
    {g : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n}
    (hf : List.finRange (n + 2) = (List.finRange (m + 2)).flatMap (window f))
    (hg : List.finRange (n + 1) = (List.finRange (m + 1)).flatMap (window g))
    (h₀ : (window f 0).length = 1)
    (h : ∀ j : Fin (m + 1), (window f j.succ).length = (window g j).length) :
    (monObjCyclicBar A).map (toCyclic.map f).op =
      A ◁ (monObjCyclicBar A).map (toCyclic.map g).op := by
  rw [map_toCyclic_map, map_toCyclic_map]
  exact tensorPowMulFibers_succ A hf hg h₀ h

/-- The cyclic operator moves the last factor to the front: it is the inverse of the cyclic shift
`tensorPowShiftIso A n`. -/
@[simp]
lemma map_τ : (monObjCyclicBar A).map (CyclicCategory.τ n).op = (tensorPowShiftIso A n).inv :=
  -- `CyclicCategory.τ n` is `toCyclic.map (ParacyclicCategory.τ n)` by definition. The lemma
  -- `toCyclic_map_τ` cannot be used to rewrite, as the objects agree only up to unfolding.
  (map_toCyclic_map A (ParacyclicCategory.τ n)).trans <|
    tensorPowMulFibers_rotate A window_τ_zero window_τ_succ _

/-- The zeroth face multiplies the first two factors. -/
@[simp]
lemma map_δ_zero :
    (monObjCyclicBar A).map
        (CyclicCategory.fromSimplex.map (SimplexCategory.δ (0 : Fin (n + 2)))).op =
      (α_ A A (tensorPow A n)).inv ≫ μ ▷ tensorPow A n :=
  -- `CyclicCategory.fromSimplex` is `ParacyclicCategory.fromSimplex ⋙ toCyclic` by definition; see
  -- `map_τ` for why this is not a rewrite.
  (map_toCyclic_map A (ParacyclicCategory.fromSimplex.map (SimplexCategory.δ 0))).trans <|
    tensorPowMulFibers_of_length_eq_two A (finRange_eq_flatMap_window_δ 0) (length_window_δ 0 0)
      fun j ↦ (length_window_δ 0 j.succ).trans (ite_eq_right (Fin.succ_ne_zero j))

/-- The face `d_{i + 1}`, if it is not the last one, is the face `dᵢ` of the last factors. -/
@[simp]
lemma map_δ_succ (i : Fin (n + 1)) :
    (monObjCyclicBar A).map
        (CyclicCategory.fromSimplex.map (SimplexCategory.δ i.castSucc.succ)).op =
      A ◁ (monObjCyclicBar A).map
        (CyclicCategory.fromSimplex.map (SimplexCategory.δ i.castSucc)).op := by
  rw [← Fin.castSucc_succ]
  -- See `map_δ_zero` for the unfolding of `CyclicCategory.fromSimplex`.
  exact map_toCyclic_map_eq_whiskerLeft A (finRange_eq_flatMap_window_δ i.succ)
    (finRange_eq_flatMap_window_δ i)
    ((length_window_δ i.succ 0).trans (ite_eq_right (Fin.succ_ne_zero i).symm))
    fun j ↦ (length_window_δ i.succ j.succ).trans
      ((if_congr Fin.succ_inj rfl rfl).trans (length_window_δ i j).symm)

/-- The last face moves the last factor to the front and multiplies it with the first one. -/
@[simp]
lemma map_δ_last :
    (monObjCyclicBar A).map
        (CyclicCategory.fromSimplex.map (SimplexCategory.δ (Fin.last (n + 1)))).op =
      (tensorPowShiftIso A (n + 1)).inv ≫ (α_ A A (tensorPow A n)).inv ≫ μ ▷ tensorPow A n := by
  rw [← map_τ, ← map_δ_zero]
  -- `(f ≫ g).op` is `g.op ≫ f.op` by definition. The lemmas `op_comp` and `Functor.map_comp` cannot
  -- be used to rewrite, as `fromSimplex.obj ⦋n + 1⦌` is the source of `τ (n + 1)` only up to
  -- unfolding.
  exact (congrArg (fun f ↦ (monObjCyclicBar A).map f.op)
    (CyclicCategory.δ_zero_comp_τ n).symm).trans ((monObjCyclicBar A).map_comp _ _)

/-- The zeroth degeneracy inserts the unit of `A` after the first factor. -/
@[simp]
lemma map_σ_zero :
    (monObjCyclicBar A).map
        (CyclicCategory.fromSimplex.map (SimplexCategory.σ (0 : Fin (n + 1)))).op =
      A ◁ ((λ_ (tensorPow A n)).inv ≫ η ▷ tensorPow A n) := by
  let L : Fin (n + 1) → List (Fin n) := Fin.cases [] ([·])
  have hL : List.finRange n = (List.finRange (n + 1)).flatMap L := by
    simp [List.finRange_succ, List.flatMap_map, L]
  rw [← tensorPowMulFibers_of_length_eq_zero A hL (by simp [L]) fun _ ↦ by simp [L]]
  -- See `map_δ_zero` for the unfolding of `CyclicCategory.fromSimplex`.
  refine (map_toCyclic_map A (ParacyclicCategory.fromSimplex.map (SimplexCategory.σ 0))).trans
    (tensorPowMulFibers_succ A (finRange_eq_flatMap_window_σ 0) hL (length_window_σ 0 0) fun j ↦
      (length_window_σ 0 j.succ).trans ?_)
  cases j using Fin.cases with
  | zero => simp [L]
  | succ j => exact (ite_eq_right fun h ↦ Fin.succ_ne_zero j (Fin.succ_inj.1 h)).trans (by simp [L])

/-- The degeneracy `s_{i + 1}` is the degeneracy `sᵢ` of the last factors. -/
@[simp]
lemma map_σ_succ (i : Fin (n + 1)) :
    (monObjCyclicBar A).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ i.succ)).op =
      A ◁ (monObjCyclicBar A).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op :=
  -- See `map_δ_zero` for the unfolding of `CyclicCategory.fromSimplex`.
  map_toCyclic_map_eq_whiskerLeft A (finRange_eq_flatMap_window_σ i.succ)
    (finRange_eq_flatMap_window_σ i)
    ((length_window_σ i.succ 0).trans (ite_eq_right (Fin.succ_ne_zero _).symm))
    fun j ↦ (length_window_σ i.succ j.succ).trans
      ((if_congr Fin.succ_inj rfl rfl).trans (length_window_σ i j).symm)

end monObjCyclicBar

end

/-! ### Functoriality -/

section Map

variable {A B D : C} [MonObj A] [MonObj B] [MonObj D]

/-- The morphism of cyclic objects induced by a homomorphism of monoid objects, applying it to every
factor. -/
noncomputable def monObjCyclicBarMap (f : A ⟶ B) [IsMonHom f] :
    monObjCyclicBar A ⟶ monObjCyclicBar B :=
  ConnesCyclicObject.homMk (fun a ↦ tensorPowMap f (a.unop.len + 1)) fun _ _ g ↦ by
    rw [monObjCyclicBar.map_toCyclic_map, monObjCyclicBar.map_toCyclic_map]
    exact (tensorPowMulFibers_naturality f (window g) (perm_flatMap_window g)).symm

@[simp]
lemma monObjCyclicBarMap_app (f : A ⟶ B) [IsMonHom f] (a : CyclicCategoryᵒᵖ) :
    (monObjCyclicBarMap f).app a = tensorPowMap f (a.unop.len + 1) :=
  (rfl)

@[simp]
lemma monObjCyclicBarMap_id : monObjCyclicBarMap (𝟙 A) = 𝟙 (monObjCyclicBar A) := by
  ext a
  simp

@[simp, reassoc]
lemma monObjCyclicBarMap_comp (f : A ⟶ B) (g : B ⟶ D) [IsMonHom f] [IsMonHom g] :
    monObjCyclicBarMap (f ≫ g) = monObjCyclicBarMap f ≫ monObjCyclicBarMap g := by
  ext a
  simp

variable (C) in
/-- The cyclic bar construction, as a functor on the category of monoid objects. -/
@[expose, simps]
noncomputable def monObjCyclicBarFunctor : Mon C ⥤ ConnesCyclicObject C where
  obj A := monObjCyclicBar A.X
  map f := monObjCyclicBarMap f.hom

end Map

/-! ### Commutative monoid objects -/

section Comm

/-- The augmentation of the cyclic bar construction of a commutative monoid object `A`, onto the
constant cyclic object: it multiplies all factors. -/
noncomputable def monObjCyclicBarAugmentation (A : C) [MonObj A] [IsCommMonObj A] :
    monObjCyclicBar A ⟶ (Functor.const _).obj A :=
  ConnesCyclicObject.homMk (fun a ↦ tensorPowLift (𝟙 A) (a.unop.len + 1)) fun _ _ g ↦ by
    rw [monObjCyclicBar.map_toCyclic_map, Functor.const_obj_map]
    -- `Category.comp_id` cannot be used to rewrite, as the objects `toCyclic.obj a` and `a` have
    -- the same length only up to unfolding.
    exact (tensorPowMulFibers_tensorPowLift_id A (window g) (perm_flatMap_window g)).trans
      (Category.comp_id _).symm

@[simp]
lemma monObjCyclicBarAugmentation_app (A : C) [MonObj A] [IsCommMonObj A] (a : CyclicCategoryᵒᵖ) :
    (monObjCyclicBarAugmentation A).app a = tensorPowLift (𝟙 A) (a.unop.len + 1) :=
  (rfl)

/-- The augmentation is natural in the commutative monoid object: homomorphisms commute with the
multiplication of all factors. -/
@[reassoc]
lemma monObjCyclicBarAugmentation_naturality {A B : C} [MonObj A] [MonObj B] [IsCommMonObj A]
    [IsCommMonObj B] (f : A ⟶ B) [IsMonHom f] :
    monObjCyclicBarMap f ≫ monObjCyclicBarAugmentation B =
      monObjCyclicBarAugmentation A ≫ (Functor.const _).map f := by
  ext a
  simp

/-- The cyclic bar construction of the unit object is the constant cyclic object on it. -/
noncomputable def monObjCyclicBarUnitIso :
    monObjCyclicBar (𝟙_ C) ≅ (Functor.const _).obj (𝟙_ C) :=
  ConnesCyclicObject.isoMk (fun a ↦ tensorPowUnitIso (a.unop.len + 1)) fun _ _ g ↦ by
    simpa only [monObjCyclicBarAugmentation_app, tensorPowLift_id_tensorUnit] using
      (monObjCyclicBarAugmentation (𝟙_ C)).naturality (toCyclic.map g).op

@[simp]
lemma monObjCyclicBarUnitIso_hom_app (a : CyclicCategoryᵒᵖ) :
    (monObjCyclicBarUnitIso (C := C)).hom.app a = (tensorPowUnitIso (a.unop.len + 1)).hom :=
  (rfl)

@[simp]
lemma monObjCyclicBarUnitIso_inv_app (a : CyclicCategoryᵒᵖ) :
    (monObjCyclicBarUnitIso (C := C)).inv.app a = (tensorPowUnitIso (a.unop.len + 1)).inv :=
  (rfl)

end Comm

end TauCeti
