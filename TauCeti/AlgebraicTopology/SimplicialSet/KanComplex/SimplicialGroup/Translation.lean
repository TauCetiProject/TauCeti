/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Vertex translation of simplicial groups

Right multiplication by the degeneracies of a fixed vertex defines an automorphism of the
underlying simplicial set. For simplicial modules, translation sends zero to the chosen vertex
and commutes with linear maps, so weak equivalences can be checked at the zero basepoint.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

section Group

variable {X : SSet.{u}} [∀ n, Group (X.obj n)]
  (hX : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (f : m ⟶ n) (a b : X.obj m),
    X.map f (a * b) = X.map f a * X.map f b)

/-- Right multiplication by a vertex, using its totally degenerate simplex in each degree. -/
def mulVertexTranslation (x : X _⦋0⦌) : X ≅ X :=
  NatIso.ofComponents
    (fun Δ ↦ (Equiv.divRight (X.map (Δ.unop.const ⦋0⦌ 0).op x)).symm.toIso)
    (by
      intro Δ Δ' θ
      ext a
      exact ((hX θ a _).trans
        (congrArg (X.map θ a * ·) (map_map_const_zero X θ.unop x))).symm)

/-- The forward component of multiplicative vertex translation multiplies on the right. -/
@[simp]
theorem mulVertexTranslation_hom_app_apply (x : X _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (a : X.obj Δ) :
    (mulVertexTranslation hX x).hom.app Δ a = a * X.map (Δ.unop.const ⦋0⦌ 0).op x := by
  rfl

/-- The inverse component of multiplicative vertex translation divides on the right. -/
@[simp]
theorem mulVertexTranslation_inv_app_apply (x : X _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (a : X.obj Δ) :
    (mulVertexTranslation hX x).inv.app Δ a = a / X.map (Δ.unop.const ⦋0⦌ 0).op x := by
  rfl

end Group

section AddGroup

variable {X : SSet.{u}} [∀ n, AddGroup (X.obj n)]
  (hX : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (f : m ⟶ n) (a b : X.obj m),
    X.map f (a + b) = X.map f a + X.map f b)

/-- Right addition by a vertex, using its totally degenerate simplex in each degree. -/
def addVertexTranslation (x : X _⦋0⦌) : X ≅ X :=
  letI (n : SimplexCategoryᵒᵖ) : Group (X.obj n) :=
    inferInstanceAs (Group (Multiplicative (X.obj n)))
  mulVertexTranslation (fun _ _ f a b ↦ hX f a b) x

/-- The forward component of additive vertex translation adds on the right. -/
@[simp]
theorem addVertexTranslation_hom_app_apply (x : X _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (a : X.obj Δ) :
    (addVertexTranslation hX x).hom.app Δ a = a + X.map (Δ.unop.const ⦋0⦌ 0).op x := by
  rfl

/-- The inverse component of additive vertex translation subtracts on the right. -/
@[simp]
theorem addVertexTranslation_inv_app_apply (x : X _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (a : X.obj Δ) :
    (addVertexTranslation hX x).inv.app Δ a = a - X.map (Δ.unop.const ⦋0⦌ 0).op x := by
  rfl

end AddGroup

end SSet

namespace CategoryTheory.SimplicialObject

variable {R : Type*} [Ring R]

/-- Translation by a vertex on the underlying simplicial set of a simplicial module. -/
def vertexTranslation (M : SimplicialObject (ModuleCat.{u} R)) (x : M _⦋0⦌) :
    (M ⋙ forget (ModuleCat R) : SSet) ≅ (M ⋙ forget (ModuleCat R) : SSet) :=
  letI (n : SimplexCategoryᵒᵖ) : AddGroup ((M ⋙ forget (ModuleCat R)).obj n) :=
    inferInstanceAs (AddGroup (M.obj n))
  SSet.addVertexTranslation (X := M ⋙ forget (ModuleCat R))
    (fun _ _ f a b ↦ map_add (M.map f).hom a b) x

/-- Translation adds the degeneracy of the translating vertex in each simplex degree. -/
@[simp]
theorem vertexTranslation_hom_app_apply (M : SimplicialObject (ModuleCat.{u} R))
    (x : M _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (a : M.obj Δ) :
    (dsimp% only [Functor.comp_obj] (M.vertexTranslation x).hom.app Δ a) =
      a + M.map (Δ.unop.const ⦋0⦌ 0).op x := by
  rfl

/-- Inverse translation subtracts the degeneracy of the translating vertex. -/
@[simp]
theorem vertexTranslation_inv_app_apply (M : SimplicialObject (ModuleCat.{u} R))
    (x : M _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (a : M.obj Δ) :
    (dsimp% only [Functor.comp_obj] (M.vertexTranslation x).inv.app Δ a) =
      a - M.map (Δ.unop.const ⦋0⦌ 0).op x := by
  rfl

/-- Translation sends the zero vertex to the translating vertex. -/
theorem vertexTranslation_hom_app_zero (M : SimplicialObject (ModuleCat.{u} R)) (x : M _⦋0⦌) :
    (M.vertexTranslation x).hom.app _ (0 : M _⦋0⦌) = x := by
  rw [vertexTranslation_hom_app_apply]
  simp [SimplexCategory.const_eq_id]

/-- Vertex translation commutes with maps of simplicial modules. -/
theorem vertexTranslation_hom_naturality {M N : SimplicialObject (ModuleCat.{u} R)}
    (f : M ⟶ N) (x : M _⦋0⦌) :
    (M.vertexTranslation x).hom ≫ Functor.whiskerRight f (forget (ModuleCat R)) =
      Functor.whiskerRight f (forget (ModuleCat R)) ≫ (N.vertexTranslation (f.app _ x)).hom := by
  ext Δ a
  -- Evaluate the compositions in the underlying simplicial sets.
  change f.app Δ ((M.vertexTranslation x).hom.app Δ a) =
    (N.vertexTranslation (f.app _ x)).hom.app Δ (f.app Δ a)
  rw [vertexTranslation_hom_app_apply, vertexTranslation_hom_app_apply, map_add, add_right_inj]
  exact ConcreteCategory.congr_hom (f.naturality (Δ.unop.const ⦋0⦌ 0).op) x

open SSet SSet.KanComplex in
/-- A map of simplicial modules that is bijective on homotopy classes of pointed simplices
at zero in degree `n` is bijective in that degree at every vertex. -/
theorem bijective_π_map_of_bijective_π_map_zero
    {M N : SimplicialObject (ModuleCat.{u} R)} (g : M ⟶ N) {n : ℕ}
    (hπ : Function.Bijective (π.map (n := n) (Functor.whiskerRight g (forget (ModuleCat R)))
      (map_zero (g.app (Opposite.op ⦋0⦌)).hom))) (x : M _⦋0⦌) :
    Function.Bijective (π.map (n := n) (Functor.whiskerRight g (forget (ModuleCat R)))
      (x := x) rfl) := by
  let g' := Functor.whiskerRight g (forget (ModuleCat R))
  have hzero : g'.app (Opposite.op ⦋0⦌) (0 : M _⦋0⦌) = (0 : N _⦋0⦌) :=
    map_zero (g.app (Opposite.op ⦋0⦌)).hom
  -- Conjugate the map at `x` by the two translations from zero.
  let tx := (M.vertexTranslation x).hom
  let ty := (N.vertexTranslation (g'.app _ x)).hom
  have hx : tx.app _ (0 : M _⦋0⦌) = x := M.vertexTranslation_hom_app_zero x
  have hy : ty.app _ (0 : N _⦋0⦌) = g'.app _ x := N.vertexTranslation_hom_app_zero (g.app _ x)
  have htx := π.bijective_map_of_isWeakHomotopyEquivalence (n := n) tx (0 : M _⦋0⦌) hx
  have hty := π.bijective_map_of_isWeakHomotopyEquivalence (n := n) ty (0 : N _⦋0⦌) hy
  rw [← Function.Bijective.of_comp_iff _ htx]
  have hleft : (tx ≫ g').app (Opposite.op ⦋0⦌) (0 : M _⦋0⦌) = g'.app (Opposite.op ⦋0⦌) x := by
    rw [SSet.comp_app, types_comp_apply, hx]
  have hright : (g' ≫ ty).app (Opposite.op ⦋0⦌) (0 : M _⦋0⦌) = g'.app (Opposite.op ⦋0⦌) x := by
    rw [SSet.comp_app, types_comp_apply, hzero, hy]
  have he := π.bijective_map_congr (n := n)
    (vertexTranslation_hom_naturality g x) hleft hright
  rw [← π.map_comp tx hx g' rfl hleft, he]
  exact (π.map_comp g' hzero ty hy hright).symm ▸ hty.comp hπ

open SSet SSet.KanComplex in
/-- For a map of simplicial modules, bijectivity on homotopy groups at zero implies a weak
homotopy equivalence. Translation transports bijectivity to any other basepoint. -/
theorem isWeakHomotopyEquivalence_of_bijective_π_map_zero
    {M N : SimplicialObject (ModuleCat.{u} R)} (g : M ⟶ N)
    (hπ : ∀ n, Function.Bijective (π.map (n := n) (Functor.whiskerRight g (forget (ModuleCat R)))
      (map_zero (g.app (Opposite.op ⦋0⦌)).hom))) :
    IsWeakHomotopyEquivalence (Functor.whiskerRight g (forget (ModuleCat R))) := by
  let g' := Functor.whiskerRight g (forget (ModuleCat R))
  refine (isWeakHomotopyEquivalence_iff_bijective_mapπ₀_and_bijective_π_map g').2 ⟨?_, ?_⟩
  · convert ((π.zeroEquiv _ _).bijective.comp (hπ 0)).comp (π.zeroEquiv _ _).symm.bijective
    ext a
    rw [Function.comp_apply, Function.comp_apply, π.zeroEquiv_map, Equiv.apply_symm_apply]
  · exact fun x n ↦ bijective_π_map_of_bijective_π_map_zero g (hπ (n + 1)) x

end CategoryTheory.SimplicialObject
