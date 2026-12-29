/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.Whitehead
import TauCeti.CategoryTheory.Monoidal.Grp.FunctorCategory

/-!
# Vertex translation of simplicial groups

Right multiplication by the degeneracies of a fixed vertex defines an automorphism of the
underlying simplicial set. Translation sends the identity to the chosen vertex and commutes
with group homomorphisms, so weak equivalences can be checked at the identity basepoint.
This is the vertex action described by Goerss and Jardine, *Simplicial Homotopy Theory*,
Chapter III, §2, following Corollary 2.7.
-/

public section

open CategoryTheory Simplicial
open scoped MonoidalCategory

universe u

namespace SSet

section Group

variable {X : SSet.{u}} [∀ n, Group (X.obj n)]
  (hX : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (f : m ⟶ n) (a b : X.obj m),
    X.map f (a * b) = X.map f a * X.map f b)

private def groupDiagram : SimplexCategoryᵒᵖ ⥤ GrpCat.{u} where
  obj Δ := GrpCat.of (X.obj Δ)
  map f := GrpCat.ofHom (MonoidHom.mk' (X.map f) (hX f))
  map_id Δ := by
    ext a
    exact ConcreteCategory.congr_hom (X.map_id Δ) a
  map_comp f g := by
    ext a
    exact ConcreteCategory.congr_hom (X.map_comp f g) a

private noncomputable abbrev vertexRightMul (x : X _⦋0⦌) : X ≅ X :=
  let G := (groupDiagram hX).toGrpObject
  GrpObj.mulRight (A := G.X) (SSet.const (X := 𝟙_ SSet.{u}) x)

variable {Y : SSet.{u}} [∀ n, Group (Y.obj n)]
  (hY : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (f : m ⟶ n) (a b : Y.obj m),
    Y.map f (a * b) = Y.map f a * Y.map f b)
  (g : X ⟶ Y) (hg : ∀ n (a b : X.obj n), g.app n (a * b) = g.app n a * g.app n b)

include hg in
private theorem vertexRightMul_naturality (x : X _⦋0⦌) :
    (vertexRightMul hX x).hom ≫ g = g ≫ (vertexRightMul hY (g.app _ x)).hom := by
  have hc := SSet.const_comp (X := 𝟙_ SSet.{u}) x g
  ext Δ a
  have hv := ConcreteCategory.congr_hom (congrArg (fun k ↦ k.app Δ) hc) PUnit.unit
  -- Evaluate the group-object multiplication on the simplex and the constant vertex.
  change g.app Δ (a * X.map (Δ.unop.const ⦋0⦌ 0).op x) =
    g.app Δ a * Y.map (Δ.unop.const ⦋0⦌ 0).op (g.app _ x)
  rw [hg]
  exact congrArg (g.app Δ a * ·) hv

private theorem vertexRightMul_one (x : X _⦋0⦌) :
    (vertexRightMul hX x).hom.app _ 1 = x := by
  -- In degree zero the constant vertex is evaluated along the identity simplex operator.
  change 1 * X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  simp [SimplexCategory.const_eq_id]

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
  let tx := (vertexRightMul hX x).hom
  let ty := (vertexRightMul hY (g.app _ x)).hom
  have hx : tx.app _ 1 = x := vertexRightMul_one hX x
  have hy : ty.app _ 1 = g.app _ x := vertexRightMul_one hY (g.app _ x)
  have htx := π.bijective_map_of_isWeakHomotopyEquivalence (n := n) tx 1 hx
  have hty := π.bijective_map_of_isWeakHomotopyEquivalence (n := n) ty 1 hy
  rw [← Function.Bijective.of_comp_iff _ htx]
  have hleft : (tx ≫ g).app (Opposite.op ⦋0⦌) 1 = g.app (Opposite.op ⦋0⦌) x := by
    rw [SSet.comp_app, types_comp_apply, hx]
  have hright : (g ≫ ty).app (Opposite.op ⦋0⦌) 1 = g.app (Opposite.op ⦋0⦌) x := by
    rw [SSet.comp_app, types_comp_apply, hone, hy]
  have he := π.bijective_map_congr (n := n)
    (vertexRightMul_naturality hX hY g hg x) hleft hright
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
