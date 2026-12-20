/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Image

/-!
# Maps of linear relations

A pair of linear maps takes one relation to another if it takes related inputs
and outputs to related inputs and outputs. The two maps may be different, as
when passing along a word through different vertex spaces.

Maps of relations compose, preserve relational images and pass to inverse and
composite relations. For graphs this condition says that a square commutes.
-/

public section

namespace Submodule

variable {R M N P M' N' P' : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [AddCommMonoid M'] [Module R M']
  [AddCommMonoid N'] [Module R N'] [AddCommMonoid P'] [Module R P']

/-- The linear maps on inputs and outputs take every pair in `C` to a pair in `D`. -/
def RelMapsTo (C : Submodule R (M × N)) (D : Submodule R (M' × N'))
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') : Prop :=
  ∀ ⦃x y⦄, (x, y) ∈ C → (f x, g y) ∈ D

variable {C : Submodule R (M × N)} {D : Submodule R (M' × N')}
  {f : M →ₗ[R] M'} {g : N →ₗ[R] N'}

/-- A map of linear relations is characterised by its action on related pairs. -/
theorem relMapsTo_iff :
    C.RelMapsTo D f g ↔ ∀ ⦃x y⦄, (x, y) ∈ C → (f x, g y) ∈ D := (Iff.rfl)

namespace RelMapsTo

/-- The identity on each coordinate preserves a relation. -/
@[simp]
theorem id (C : Submodule R (M × N)) : C.RelMapsTo C LinearMap.id LinearMap.id :=
  fun _ _ h ↦ h

/-- Zero maps take any relation to any other relation. -/
@[simp]
theorem zero (C : Submodule R (M × N)) (D : Submodule R (M' × N')) :
    C.RelMapsTo D 0 0 :=
  fun _ _ _ ↦ D.zero_mem

/-- A sum of two maps of relations is a map of relations. -/
theorem add {f' : M →ₗ[R] M'} {g' : N →ₗ[R] N'}
    (h : C.RelMapsTo D f g) (h' : C.RelMapsTo D f' g') :
    C.RelMapsTo D (f + f') (g + g') :=
  fun _ _ hxy ↦ D.add_mem (h hxy) (h' hxy)

/-- Scalar multiples of maps of relations preserve the relations when scalar
multiplication on the target modules is linear. -/
theorem smul [SMulCommClass R R M'] [SMulCommClass R R N']
    (h : C.RelMapsTo D f g) (r : R) : C.RelMapsTo D (r • f) (r • g) :=
  fun _ _ hxy ↦ D.smul_mem r (h hxy)

/-- Maps of relations compose by composing both coordinate maps. -/
theorem comp {E : Submodule R (P × P')} {u : M' →ₗ[R] P} {v : N' →ₗ[R] P'}
    (h' : D.RelMapsTo E u v) (h : C.RelMapsTo D f g) :
    C.RelMapsTo E (u.comp f) (v.comp g) :=
  fun _ _ hxy ↦ h' (h hxy)

/-- Interchanging the maps preserves the inverse relations. -/
theorem relInv (h : C.RelMapsTo D f g) : C.relInv.RelMapsTo D.relInv g f :=
  fun _ _ hxy ↦ mem_relInv.mpr (h (mem_relInv.mp hxy))

/-- If the maps on the intermediate module agree, the outer maps preserve the
composite relations. -/
theorem relComp {A : Submodule R (N × P)} {B : Submodule R (N' × P')}
    {k : P →ₗ[R] P'} (h : C.RelMapsTo D f g) (h' : A.RelMapsTo B g k) :
    (C.relComp A).RelMapsTo (D.relComp B) f k := by
  intro x z hxz
  obtain ⟨y, hxy, hyz⟩ := mem_relComp.mp hxz
  exact mem_relComp.mpr ⟨g y, h hxy, h' hyz⟩

/-- If the input map takes one submodule into another, the output map takes
their respective relational images into one another. -/
theorem relImage_le_comap {U : Submodule R M} {V : Submodule R M'}
    (h : C.RelMapsTo D f g) (hUV : U ≤ V.comap f) :
    C.relImage U ≤ (D.relImage V).comap g := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_relImage.mp hy
  exact mem_relImage.mpr ⟨f x, hUV hx, h hxy⟩

end RelMapsTo

/-- A pair of maps preserves the graphs of two linear maps exactly when the
corresponding square commutes. -/
theorem _root_.LinearMap.relMapsTo_graph_iff (a : M →ₗ[R] N) (b : M' →ₗ[R] N')
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    a.graph.RelMapsTo b.graph f g ↔ g.comp a = b.comp f := by
  constructor
  · intro h
    ext x
    exact (b.mem_graph_iff _).mp (h ((a.mem_graph_iff (x, a x)).mpr rfl))
  · intro h x y hxy
    simp only [LinearMap.mem_graph_iff] at hxy ⊢
    subst y
    exact DFunLike.congr_fun h x

end Submodule
