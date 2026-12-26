/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Interval

/-!
# The simplicial set of correspondences

A simplex of `SSet.corr C E` is a diagram in `C` indexed by the nonempty intervals in a
finite ordinal, ordered by reverse inclusion. Increasing the lower endpoint gives edges
in `E`. Varying the two endpoints independently gives pullback squares. Restriction of
diagrams along any monotone map preserves both conditions, since the coordinate rectangles
include those of zero width or height.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, §2.2.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

variable {C D B : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)} {G : Set (B _⦋1⦌)}

/-- A morphism of geometric setups carries admissible edges to admissible edges and
preserves pullbacks along admissible edges. -/
structure IsGeometricSetupHom (E : Set (C _⦋1⦌)) (F : Set (D _⦋1⦌)) (f : C ⟶ D) : Prop where
  /-- Admissibility is preserved. -/
  mapsTo : Set.MapsTo (f.app (op ⦋1⦌)) E F
  /-- Pullbacks of admissible edges are preserved. -/
  isPullbackSquare {s : Δ[1] ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    (he : (square.edgeFst s 1).edge ∈ E) : IsPullbackSquare (s ≫ f)

lemma IsGeometricSetupHom.id (E : Set (C _⦋1⦌)) : IsGeometricSetupHom E E (𝟙 C) where
  mapsTo _ h := h
  isPullbackSquare hs _ := by simpa

lemma IsGeometricSetupHom.comp {f : C ⟶ D} {g : D ⟶ B}
    (hf : IsGeometricSetupHom E F f) (hg : IsGeometricSetupHom F G g) :
    IsGeometricSetupHom E G (f ≫ g) where
  mapsTo := hg.mapsTo.comp hf.mapsTo
  isPullbackSquare hs he := by
    rw [← Category.assoc]
    apply hg.isPullbackSquare (hf.isPullbackSquare hs he)
    rw [square.edgeFst_edge] at he ⊢
    exact hf.mapsTo he

namespace corr

variable {n m : SimplexCategory}

/-- The two conditions on an interval diagram defining a simplex of correspondences. -/
structure IsSimplex (E : Set (C _⦋1⦌)) (s : shape.obj n ⟶ C) : Prop where
  /-- The edges which increase the lower endpoint are admissible. -/
  mem (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (h : a.toOrderHom 1 ≤ j) :
    yonedaEquiv (horizontal a j h ≫ s) ∈ E
  /-- Every coordinate rectangle is Cartesian. -/
  cartesian (a b : ⦋1⦌ ⟶ n) (h : a.toOrderHom 1 ≤ b.toOrderHom 0) :
    IsPullbackSquare (rect a b h ≫ s)

lemma IsSimplex.precomp {s : shape.obj n ⟶ C} (hs : IsSimplex E s) (θ : m ⟶ n) :
    IsSimplex E (shape.map θ ≫ s) where
  mem a j h := hs.mem (a ≫ θ) (θ.toOrderHom j) (θ.toOrderHom.monotone h)
  cartesian a b h := hs.cartesian (a ≫ θ) (b ≫ θ) (θ.toOrderHom.monotone h)

lemma IsSimplex.postcomp {s : shape.obj n ⟶ C} (hs : IsSimplex E s) {f : C ⟶ D}
    (hf : IsGeometricSetupHom E F f) : IsSimplex F (s ≫ f) where
  mem a j h := hf.mapsTo (hs.mem a j h)
  cartesian a b h := by
    rw [← Category.assoc]
    apply hf.isPullbackSquare (hs.cartesian a b h)
    rw [square.edgeFst_edge]
    exact hs.mem a (b.toOrderHom 0) h

end corr

/-- The simplicial set of correspondences with admissible right legs. -/
def corr (C : SSet.{u}) (E : Set (C _⦋1⦌)) : SSet.{u} where
  obj n := {s : corr.shape.obj n.unop ⟶ C // corr.IsSimplex E s}
  map θ := ↾fun s ↦ ⟨_, s.property.precomp θ.unop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace corr

/-- The map of simplicial sets of correspondences induced by a morphism of setups. -/
def map {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) : corr C E ⟶ corr D F where
  app _ := ↾fun s ↦ ⟨_, s.property.postcomp hf⟩
  naturality _ _ _ := rfl

@[simp]
lemma map_id (E : Set (C _⦋1⦌)) : map (.id E) = 𝟙 (corr C E) := rfl

@[simp]
lemma map_comp {f : C ⟶ D} {g : D ⟶ B}
    (hf : IsGeometricSetupHom E F f) (hg : IsGeometricSetupHom F G g) :
    map (hf.comp hg) = map hf ≫ map hg := rfl

end corr

end SSet
