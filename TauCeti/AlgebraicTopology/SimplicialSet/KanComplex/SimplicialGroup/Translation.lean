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
underlying simplicial set. Translation sends the identity to the chosen vertex and commutes
with group homomorphisms, so weak equivalences can be checked at the identity basepoint.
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

/-- Translation sends the identity vertex to the translating vertex. -/
theorem mulVertexTranslation_hom_app_one (x : X _⦋0⦌) :
    (mulVertexTranslation hX x).hom.app _ 1 = x := by
  simp [SimplexCategory.const_eq_id]

variable {Y : SSet.{u}} [∀ n, Group (Y.obj n)]
  (hY : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (f : m ⟶ n) (a b : Y.obj m),
    Y.map f (a * b) = Y.map f a * Y.map f b)
  (g : X ⟶ Y) (hg : ∀ n (a b : X.obj n), g.app n (a * b) = g.app n a * g.app n b)

include hg in
/-- Vertex translation commutes with degreewise multiplicative maps. -/
theorem mulVertexTranslation_hom_naturality (x : X _⦋0⦌) :
    (mulVertexTranslation hX x).hom ≫ g =
      g ≫ (mulVertexTranslation hY (g.app _ x)).hom := by
  ext Δ a
  -- Evaluate the two composites as functions on simplices.
  change g.app Δ ((mulVertexTranslation hX x).hom.app Δ a) =
    (mulVertexTranslation hY (g.app _ x)).hom.app Δ (g.app Δ a)
  rw [mulVertexTranslation_hom_app_apply, mulVertexTranslation_hom_app_apply, hg]
  exact congrArg (g.app Δ a * ·)
    (ConcreteCategory.congr_hom (g.naturality (Δ.unop.const ⦋0⦌ 0).op) x)

include hX hY in
open KanComplex in
/-- A degreewise multiplicative map of simplicial groups that is bijective on homotopy classes
of pointed simplices at the identity in degree `n` is bijective in that degree at every vertex. -/
theorem bijective_π_map_of_bijective_π_map_one {n : ℕ}
    (hπ : Function.Bijective (π.map (n := n) g
      (map_one (MonoidHom.mk' (g.app (Opposite.op ⦋0⦌)) (hg _)))))
    (x : X _⦋0⦌) : Function.Bijective (π.map (n := n) g (x := x) rfl) := by
  let := kanComplex_of_group hX
  let := kanComplex_of_group hY
  have hone : g.app (Opposite.op ⦋0⦌) 1 = 1 :=
    map_one (MonoidHom.mk' (g.app (Opposite.op ⦋0⦌)) (hg _))
  -- Conjugate the map at `x` by the two translations from the identity.
  let tx := (mulVertexTranslation hX x).hom
  let ty := (mulVertexTranslation hY (g.app _ x)).hom
  have hx : tx.app _ 1 = x := mulVertexTranslation_hom_app_one hX x
  have hy : ty.app _ 1 = g.app _ x := mulVertexTranslation_hom_app_one hY (g.app _ x)
  have htx := π.bijective_map_of_isWeakHomotopyEquivalence (n := n) tx 1 hx
  have hty := π.bijective_map_of_isWeakHomotopyEquivalence (n := n) ty 1 hy
  rw [← Function.Bijective.of_comp_iff _ htx]
  have hleft : (tx ≫ g).app (Opposite.op ⦋0⦌) 1 = g.app (Opposite.op ⦋0⦌) x := by
    rw [SSet.comp_app, types_comp_apply, hx]
  have hright : (g ≫ ty).app (Opposite.op ⦋0⦌) 1 = g.app (Opposite.op ⦋0⦌) x := by
    rw [SSet.comp_app, types_comp_apply, hone, hy]
  have he := π.bijective_map_congr (n := n)
    (mulVertexTranslation_hom_naturality hX hY g hg x) hleft hright
  rw [← π.map_comp tx hx g rfl hleft, he]
  exact (π.map_comp g hone ty hy hright).symm ▸ hty.comp hπ

include hX hY in
open KanComplex in
/-- For a degreewise multiplicative map of simplicial groups, bijectivity on homotopy groups
at the identity implies a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_bijective_π_map_one
    (hπ : ∀ n, Function.Bijective (π.map (n := n) g
      (map_one (MonoidHom.mk' (g.app (Opposite.op ⦋0⦌)) (hg _))))) :
    IsWeakHomotopyEquivalence g := by
  let := kanComplex_of_group hX
  let := kanComplex_of_group hY
  refine (isWeakHomotopyEquivalence_iff_bijective_mapπ₀_and_bijective_π_map g).2 ⟨?_, ?_⟩
  · convert ((π.zeroEquiv _ _).bijective.comp (hπ 0)).comp (π.zeroEquiv _ _).symm.bijective
    ext a
    have hone : g.app (Opposite.op ⦋0⦌) 1 = 1 :=
      map_one (MonoidHom.mk' (g.app (Opposite.op ⦋0⦌)) (hg _))
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (π.zeroEquiv_map g hone ((π.zeroEquiv X 1).symm a)).symm
  · exact fun x n ↦ bijective_π_map_of_bijective_π_map_one hX hY g hg (hπ (n + 1)) x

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

include hX in
open KanComplex in
/-- For a degreewise additive map of simplicial groups, bijectivity on homotopy groups
at zero implies a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_bijective_π_map_zero
    {Y : SSet.{u}} [∀ n, AddGroup (Y.obj n)]
    (hY : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (f : m ⟶ n) (a b : Y.obj m),
      Y.map f (a + b) = Y.map f a + Y.map f b)
    (g : X ⟶ Y) (hg : ∀ n (a b : X.obj n), g.app n (a + b) = g.app n a + g.app n b)
    (hπ : ∀ n, Function.Bijective (π.map (n := n) g
      (map_zero (AddMonoidHom.mk' (g.app (Opposite.op ⦋0⦌)) (hg _))))) :
    IsWeakHomotopyEquivalence g :=
  letI (n : SimplexCategoryᵒᵖ) : Group (X.obj n) :=
    inferInstanceAs (Group (Multiplicative (X.obj n)))
  letI (n : SimplexCategoryᵒᵖ) : Group (Y.obj n) :=
    inferInstanceAs (Group (Multiplicative (Y.obj n)))
  isWeakHomotopyEquivalence_of_bijective_π_map_one
    (fun _ _ f a b ↦ hX f a b) (fun _ _ f a b ↦ hY f a b) g hg hπ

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

end CategoryTheory.SimplicialObject
