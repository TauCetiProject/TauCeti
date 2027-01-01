/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic

/-!
# The category of classical pseudodifferential operators between vector bundles

Let `M` be a manifold modelled on `ℝⁿ`. The smooth complex vector bundles of finite rank over `M`
are the objects of a `ℂ`-linear category `TauCeti.PseudodifferentialCat n M`, whose morphisms from
`E` to `F` are the finite sums `Ψ^ℝ(E, F)` of classical pseudodifferential operators of real orders
from the smooth sections of `E` to those of `F`
(`TauCeti.sectionClassicalPseudodifferentialRealOrderOperators`).

* **Sections.** Sending a bundle to its smooth sections is a faithful linear functor to complex
  vector spaces (`TauCeti.PseudodifferentialCat.sectionFunctor`).
* **Orders.** The operators of order `m` form a submodule `Ψ^m(E, F)` of the morphisms
  (`TauCeti.PseudodifferentialCat.homOfOrder`). Identities have order `0`, composition adds orders,
  `Ψ^(m - k)(E, F) ⊆ Ψ^m(E, F)` for `k ∈ ℕ`, and the `Ψ^m(E, F)` span the morphisms.
* **The smoothing ideal.** The operators of order `-∞` form a two-sided ideal of the category
  (`TauCeti.PseudodifferentialCat.smoothingIdeal`).
* **One bundle.** The endomorphism algebra of `E` is the algebra `Ψ^ℝ(E)`
  (`TauCeti.PseudodifferentialCat.endAlgEquiv`).

The base `M` need not be compact: classical operators here are properly supported, so they compose.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3 (the filtered algebra of
  pseudodifferential operators on a manifold).
-/

public section

noncomputable section

open Bundle CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

universe u v w

/-- The objects of the **category of classical pseudodifferential operators** over a manifold `M`
modelled on `ℝⁿ`: the smooth complex vector bundles of finite rank over `M`, with a fixed model
fibre. The morphisms are the finite sums of classical pseudodifferential operators of real orders
between their smooth sections. -/
structure PseudodifferentialCat (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (CoordinateSpace n) M] : Type (max u (v + 1) (w + 1)) where
  /-- The model fibre of the bundle. -/
  ModelFiber : Type v
  /-- The fibres of the bundle. -/
  Fiber : M → Type w
  [normedAddCommGroupModelFiber : NormedAddCommGroup ModelFiber]
  [normedSpaceModelFiber : NormedSpace ℂ ModelFiber]
  [finiteDimensionalModelFiber : FiniteDimensional ℂ ModelFiber]
  [topologicalSpaceTotalSpace : TopologicalSpace (TotalSpace ModelFiber Fiber)]
  [addCommGroupFiber : ∀ x, AddCommGroup (Fiber x)]
  [realModuleFiber : ∀ x, Module ℝ (Fiber x)]
  [complexModuleFiber : ∀ x, Module ℂ (Fiber x)]
  [topologicalSpaceFiber : ∀ x, TopologicalSpace (Fiber x)]
  [fiberBundle : FiberBundle ModelFiber Fiber]
  [realVectorBundle : VectorBundle ℝ ModelFiber Fiber]
  [complexVectorBundle : VectorBundle ℂ ModelFiber Fiber]
  [contMDiffVectorBundle : ContMDiffVectorBundle ∞ ModelFiber Fiber 𝓘(ℝ, CoordinateSpace n)]

namespace PseudodifferentialCat

attribute [instance] normedAddCommGroupModelFiber normedSpaceModelFiber
  finiteDimensionalModelFiber topologicalSpaceTotalSpace addCommGroupFiber realModuleFiber
  complexModuleFiber topologicalSpaceFiber fiberBundle realVectorBundle complexVectorBundle
  contMDiffVectorBundle

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

variable (n) in
/-- A smooth complex vector bundle of finite rank, as an object of the category of classical
pseudodifferential operators. -/
abbrev of (V : Type v) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (E : M → Type w) [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
    [VectorBundle ℝ V E] [VectorBundle ℂ V E]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] : PseudodifferentialCat.{u, v, w} n M :=
  ⟨V, E⟩

/-- The smooth sections of a bundle. -/
abbrev Sections (X : PseudodifferentialCat.{u, v, w} n M) : Type _ :=
  Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X.ModelFiber, X.Fiber⟯

variable [T2Space M]

/-- The morphisms of the category of classical pseudodifferential operators: the finite sums of
classical operators of real orders between the smooth sections. -/
@[ext]
structure Hom (X Y : PseudodifferentialCat.{u, v, w} n M) where
  /-- The underlying linear map between the smooth sections. -/
  toLinearMap : X.Sections →ₗ[ℂ] Y.Sections
  /-- The underlying linear map is a finite sum of classical operators of real orders. -/
  toLinearMap_mem : toLinearMap ∈ sectionClassicalPseudodifferentialRealOrderOperators

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {X Y Z : PseudodifferentialCat.{u, v, w} n M}

instance : Category (PseudodifferentialCat.{u, v, w} n M) where
  Hom X Y := Hom X Y
  id _ := ⟨LinearMap.id, id_mem_sectionClassicalPseudodifferentialRealOrderOperators⟩
  comp f g :=
    ⟨g.toLinearMap ∘ₗ f.toLinearMap, comp_mem_sectionClassicalPseudodifferentialRealOrderOperators
      g.toLinearMap_mem f.toLinearMap_mem⟩

/-- Two morphisms with the same action on smooth sections are equal. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Hom.ext h

@[simp]
theorem toLinearMap_id (X : PseudodifferentialCat.{u, v, w} n M) :
    (𝟙 X : X ⟶ X).toLinearMap = LinearMap.id :=
  (rfl)

@[simp]
theorem toLinearMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap :=
  (rfl)

/-! ### The linear structure -/

/-- The morphisms `X ⟶ Y` are the elements of `Ψ^ℝ(X, Y)`. -/
def homEquiv (X Y : PseudodifferentialCat.{u, v, w} n M) : (X ⟶ Y) ≃
    sectionClassicalPseudodifferentialRealOrderOperators (n := n) (M := M) (V := X.ModelFiber)
      (E := X.Fiber) (W := Y.ModelFiber) (F := Y.Fiber) where
  toFun f := ⟨f.toLinearMap, f.toLinearMap_mem⟩
  invFun P := ⟨P.val, P.property⟩

@[simp]
theorem coe_homEquiv_apply (f : X ⟶ Y) : (homEquiv X Y f).val = f.toLinearMap :=
  (rfl)

@[simp]
theorem toLinearMap_homEquiv_symm_apply
    (P : sectionClassicalPseudodifferentialRealOrderOperators (n := n) (M := M)
      (V := X.ModelFiber) (E := X.Fiber) (W := Y.ModelFiber) (F := Y.Fiber)) :
    ((homEquiv X Y).symm P).toLinearMap = P.val :=
  (rfl)

instance : AddCommGroup (X ⟶ Y) := (homEquiv X Y).addCommGroup

instance : Module ℂ (X ⟶ Y) := (homEquiv X Y).addEquiv.module ℂ

variable (X Y) in
/-- The action of the morphisms `X ⟶ Y` on smooth sections, as a linear map. -/
def toLinearMapLM : (X ⟶ Y) →ₗ[ℂ] X.Sections →ₗ[ℂ] Y.Sections where
  toFun f := f.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toLinearMapLM_apply (f : X ⟶ Y) : toLinearMapLM X Y f = f.toLinearMap :=
  (rfl)

@[simp]
theorem toLinearMap_zero : (0 : X ⟶ Y).toLinearMap = 0 :=
  (toLinearMapLM X Y).map_zero

@[simp]
theorem toLinearMap_add (f g : X ⟶ Y) : (f + g).toLinearMap = f.toLinearMap + g.toLinearMap :=
  (toLinearMapLM X Y).map_add f g

@[simp]
theorem toLinearMap_neg (f : X ⟶ Y) : (-f).toLinearMap = -f.toLinearMap :=
  (toLinearMapLM X Y).map_neg f

@[simp]
theorem toLinearMap_sub (f g : X ⟶ Y) : (f - g).toLinearMap = f.toLinearMap - g.toLinearMap :=
  (toLinearMapLM X Y).map_sub f g

@[simp]
theorem toLinearMap_smul (c : ℂ) (f : X ⟶ Y) : (c • f).toLinearMap = c • f.toLinearMap :=
  (toLinearMapLM X Y).map_smul c f

@[simp]
theorem toLinearMap_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).toLinearMap = ∑ i ∈ s, (f i).toLinearMap :=
  map_sum (toLinearMapLM X Y) f s

instance : Preadditive (PseudodifferentialCat.{u, v, w} n M) where
  add_comp _ _ _ _ _ _ := hom_ext <| by simp [LinearMap.comp_add]
  comp_add _ _ _ _ _ _ := hom_ext <| by simp [LinearMap.add_comp]

instance : Linear ℂ (PseudodifferentialCat.{u, v, w} n M) where
  smul_comp _ _ _ _ _ _ := hom_ext <| by simp [LinearMap.comp_smul]
  comp_smul _ _ _ _ _ _ := hom_ext <| by simp [LinearMap.smul_comp]

variable (n M) in
/-- The functor sending a bundle to the complex vector space of its smooth sections, on which the
pseudodifferential operators act. -/
@[expose, simps]
def sectionFunctor : PseudodifferentialCat.{u, v, w} n M ⥤ ModuleCat.{max u w} ℂ where
  obj X := ModuleCat.of ℂ X.Sections
  map f := ModuleCat.ofHom f.toLinearMap

instance : (sectionFunctor.{u, v, w} n M).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

instance : (sectionFunctor.{u, v, w} n M).Additive where

instance : (sectionFunctor.{u, v, w} n M).Linear ℂ where

/-! ### Orders -/

variable {m m' : ℝ}

/-- The morphisms of **order `m`**: the classical pseudodifferential operators of real order `m`
from the smooth sections of `X` to those of `Y`. -/
def homOfOrder (m : ℝ) (X Y : PseudodifferentialCat.{u, v, w} n M) : Submodule ℂ (X ⟶ Y) :=
  (sectionClassicalPseudodifferentialOperators m).comap (toLinearMapLM X Y)

@[simp]
theorem mem_homOfOrder_iff {f : X ⟶ Y} :
    f ∈ homOfOrder m X Y ↔ f.toLinearMap ∈ sectionClassicalPseudodifferentialOperators m :=
  Iff.rfl

variable (X) in
/-- Identities have order `0`. -/
theorem id_mem_homOfOrder : 𝟙 X ∈ homOfOrder 0 X X :=
  id_mem_sectionClassicalPseudodifferentialOperators

/-- **Composition adds orders.** -/
theorem comp_mem_homOfOrder {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ∈ homOfOrder m X Y)
    (hg : g ∈ homOfOrder m' Y Z) : f ≫ g ∈ homOfOrder (m + m') X Z := by
  rw [add_comm]
  exact comp_mem_sectionClassicalPseudodifferentialOperators hg hf

/-- Operators of order `m - k`, `k ∈ ℕ`, have order `m`. -/
theorem homOfOrder_le (k : ℕ) (hk : m' = m - k) : homOfOrder m' X Y ≤ homOfOrder m X Y :=
  Submodule.comap_mono (sectionClassicalPseudodifferentialOperators_le k hk)

/-- **Every morphism is a finite sum of classical operators of real orders.** -/
theorem iSup_homOfOrder : ⨆ m, homOfOrder m X Y = ⊤ := by
  refine eq_top_iff.2 fun ⟨P, hP⟩ _ ↦ ?_
  induction hP using sectionClassicalPseudodifferentialRealOrderOperators_induction with
  | mem m P hP => exact Submodule.mem_iSup_of_mem m hP
  | add P Q hP hQ hP' hQ' => exact add_mem (hP' trivial) (hQ' trivial)

/-! ### The ideal of operators of order `-∞` -/

variable (n M) in
/-- The **smoothing ideal**: the operators of order `-∞` form a two-sided ideal of the category of
classical pseudodifferential operators. -/
def smoothingIdeal : MorphismIdeal (PseudodifferentialCat.{u, v, w} n M) where
  hom X Y :=
    (sectionSmoothingPseudodifferentialOperators.comap (toLinearMapLM X Y)).toAddSubgroup
  comp_mem_left f _ hg :=
    comp_mem_sectionSmoothingPseudodifferentialOperators_of_left_of_mem_realOrder hg
      f.toLinearMap_mem
  comp_mem_right g hf :=
    comp_mem_sectionSmoothingPseudodifferentialOperators_of_right_of_mem_realOrder
      g.toLinearMap_mem hf

@[simp]
theorem mem_smoothingIdeal_hom_iff {f : X ⟶ Y} :
    f ∈ (smoothingIdeal n M).hom X Y ↔
      f.toLinearMap ∈ sectionSmoothingPseudodifferentialOperators :=
  Iff.rfl

/-- An operator has order `-∞` exactly when it has every real order. -/
theorem mem_smoothingIdeal_hom_iff_forall_mem_homOfOrder {f : X ⟶ Y} :
    f ∈ (smoothingIdeal n M).hom X Y ↔ ∀ m, f ∈ homOfOrder m X Y :=
  mem_sectionSmoothingPseudodifferentialOperators_iff

/-! ### The endomorphisms of one bundle -/

/-- **The endomorphism algebra of a bundle `X` is the algebra `Ψ^ℝ(X)`** of finite sums of classical
pseudodifferential operators of real orders on its smooth sections. -/
def endAlgEquiv (X : PseudodifferentialCat.{u, v, w} n M) :
    End X ≃ₐ[ℂ] sectionClassicalPseudodifferentialRealOrderAlgebra n M X.ModelFiber X.Fiber where
  toFun f := ⟨f.asHom.toLinearMap,
    mem_sectionClassicalPseudodifferentialRealOrderAlgebra_iff.2 f.asHom.toLinearMap_mem⟩
  invFun P := End.of
    ⟨P.val, mem_sectionClassicalPseudodifferentialRealOrderAlgebra_iff.1 P.property⟩
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_endAlgEquiv_apply (f : End X) : (endAlgEquiv X f).val = f.asHom.toLinearMap :=
  (rfl)

@[simp]
theorem toLinearMap_asHom_endAlgEquiv_symm_apply
    (P : sectionClassicalPseudodifferentialRealOrderAlgebra n M X.ModelFiber X.Fiber) :
    ((endAlgEquiv X).symm P).asHom.toLinearMap = P.val :=
  (rfl)

end PseudodifferentialCat

end TauCeti
