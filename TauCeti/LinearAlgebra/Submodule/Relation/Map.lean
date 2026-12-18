/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Regular

/-!
# Maps of linear relations and their regular quotients

A pair of linear maps takes one relation to another if it takes related inputs
and outputs to related inputs and outputs. The two maps may be different, as
when passing along a word through different vertex spaces.

For a relation from a module to itself, applying the same map to both coordinates
preserves the finite and infinite chains defining C♯ and C♭. The induced map
on C♯/C♭ intertwines the regular automorphisms. This gives the action on maps
for the periodic filtration subquotient of W. Crawley-Boevey, *Classification
of modules for infinite-dimensional string algebras*, §§4, 6.
-/

public section

namespace Submodule

section Maps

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

end Maps

namespace RelMapsTo

variable {R M N : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {C : Submodule R (M × M)} {D : Submodule R (N × N)} {f : M →ₗ[R] N}

/-- Applying the map to a finite chain from zero gives a finite chain from zero. -/
theorem mem_relFiniteChain (h : C.RelMapsTo D f f) {x : M}
    (hx : x ∈ C.relFiniteChain) : f x ∈ D.relFiniteChain := by
  apply C.relFiniteChain_le (U := D.relFiniteChain.comap f) _ hx
  simpa only [relImage_relFiniteChain] using h.relImage_le_comap (V := D.relFiniteChain) le_rfl

/-- Applying the map termwise preserves an infinite backward chain. -/
theorem mem_relInfiniteChain (h : C.RelMapsTo D f f) {x : M}
    (hx : x ∈ C.relInfiniteChain) : f x ∈ D.relInfiniteChain := by
  obtain ⟨u, rfl, hu⟩ := C.mem_relInfiniteChain.mp hx
  exact D.mem_relInfiniteChain.mpr ⟨f ∘ u, rfl, fun n ↦ h (hu n)⟩

/-- A map of relations sends C♯ to D♯. -/
theorem mem_relSharp (h : C.RelMapsTo D f f) {x : M}
    (hx : x ∈ C.relSharp) : f x ∈ D.relSharp := by
  obtain ⟨hx₁, hx₂⟩ := C.mem_relSharp.mp hx
  exact D.mem_relSharp.mpr ⟨h.mem_relInfiniteChain hx₁, h.relInv.mem_relInfiniteChain hx₂⟩

/-- A map of relations sends C♭ to D♭. -/
theorem mem_relFlat (h : C.RelMapsTo D f f) {x : M}
    (hx : x ∈ C.relFlat) : f x ∈ D.relFlat := by
  obtain ⟨a, ha, b, hb, rfl⟩ := C.mem_relFlat.mp hx
  obtain ⟨ha₁, ha₂⟩ := mem_inf.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_inf.mp hb
  exact D.mem_relFlat.mpr ⟨f a, mem_inf.mpr
    ⟨h.mem_relInfiniteChain ha₁, h.relInv.mem_relFiniteChain ha₂⟩, f b,
    mem_inf.mpr ⟨h.mem_relFiniteChain hb₁, h.relInv.mem_relInfiniteChain hb₂⟩,
    (map_add f a b).symm⟩

end RelMapsTo

variable {R M N P : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
  (C : Submodule R (M × M)) (D : Submodule R (N × N))
  (f : M →ₗ[R] N) (h : C.RelMapsTo D f f)

/-- The map of regular quotients induced by a map of linear relations. -/
def relRegularMap : C.RelRegular →ₗ[R] D.RelRegular :=
  (C.relFlat.submoduleOf C.relSharp).mapQ (D.relFlat.submoduleOf D.relSharp)
    (f.restrict fun _ hx ↦ h.mem_relSharp hx) (fun _ hx ↦ h.mem_relFlat hx)

/-- The induced map on the regular quotient applies the given map to representatives. -/
@[simp]
theorem relRegularMap_apply_mk (x : C.relSharp) :
    C.relRegularMap D f h (Quotient.mk x) =
      Quotient.mk (⟨f x, h.mem_relSharp x.property⟩ : D.relSharp) := by
  exact mapQ_apply _ _ _ _

/-- Identity maps induce identity maps on regular quotients. -/
@[simp]
theorem relRegularMap_id : C.relRegularMap C LinearMap.id (RelMapsTo.id C) = LinearMap.id := by
  ext x
  simp

/-- The zero map induces the zero map on regular quotients. -/
@[simp]
theorem relRegularMap_zero : C.relRegularMap D 0 (RelMapsTo.zero C D) = 0 := by
  ext x
  simp

/-- The regular quotient map respects composition. -/
theorem relRegularMap_comp {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {E : Submodule R (P × P)} {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : D.RelMapsTo E g g) (hf : C.RelMapsTo D f f) :
    C.relRegularMap E (g.comp f) (hg.comp hf) =
      (D.relRegularMap E g hg).comp (C.relRegularMap D f hf) := by
  ext x
  simp

/-- The regular quotient map respects addition. -/
theorem relRegularMap_add {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {f g : M →ₗ[R] N} (hf : C.RelMapsTo D f f) (hg : C.RelMapsTo D g g) :
    C.relRegularMap D (f + g) (hf.add hg) =
      C.relRegularMap D f hf + C.relRegularMap D g hg := by
  ext x
  simp only [LinearMap.comp_apply, mkQ_apply, relRegularMap_apply_mk, LinearMap.add_apply,
    ← Quotient.mk_add]
  apply congrArg Quotient.mk
  apply Subtype.ext
  rw [Submodule.coe_add]

/-- The regular quotient map respects scalar multiplication when the scalar
action on the target is linear. -/
theorem relRegularMap_smul [SMulCommClass R R N] (r : R) :
    C.relRegularMap D (r • f) (h.smul r) = r • C.relRegularMap D f h := by
  ext x
  simp only [LinearMap.comp_apply, mkQ_apply, relRegularMap_apply_mk, LinearMap.smul_apply,
    ← Quotient.mk_smul]
  apply congrArg Quotient.mk
  apply Subtype.ext
  rw [Submodule.coe_smul]

/-- Two maps induce the same map precisely when their difference sends C♯ into D♭. -/
theorem relRegularMap_eq_iff {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {f g : M →ₗ[R] N} (hf : C.RelMapsTo D f f) (hg : C.RelMapsTo D g g) :
    C.relRegularMap D f hf = C.relRegularMap D g hg ↔
      ∀ x ∈ C.relSharp, f x - g x ∈ D.relFlat := by
  constructor
  · intro he x hx
    have e := DFunLike.congr_fun he (Quotient.mk (⟨x, hx⟩ : C.relSharp))
    rw [relRegularMap_apply_mk, relRegularMap_apply_mk, Quotient.eq, mem_submoduleOf,
      Submodule.coe_sub] at e
    exact e
  · intro he
    ext x
    simp only [LinearMap.comp_apply, mkQ_apply, relRegularMap_apply_mk, Quotient.eq,
      mem_submoduleOf, Submodule.coe_sub]
    exact he x x.property

/-- A map induces zero precisely when it takes C♯ into D♭. -/
theorem relRegularMap_eq_zero_iff :
    C.relRegularMap D f h = 0 ↔ C.relSharp ≤ D.relFlat.comap f := by
  rw [← C.relRegularMap_zero D, relRegularMap_eq_iff]
  simp only [LinearMap.zero_apply, sub_zero]
  exact ⟨fun H _ hx ↦ H _ hx, fun H _ hx ↦ H hx⟩

/-- The induced map intertwines the regular automorphisms. -/
theorem relRegularMap_relRegularEquiv (z : C.RelRegular) :
    C.relRegularMap D f h (C.relRegularEquiv z) =
      D.relRegularEquiv (C.relRegularMap D f h z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, hxy⟩ := C.exists_relSharp_succ x.property
  rw [C.relRegularEquiv_apply_mk (y := ⟨y, hy⟩) hxy, relRegularMap_apply_mk,
    relRegularMap_apply_mk]
  exact (D.relRegularEquiv_apply_mk (h hxy)).symm

/-- The comparison with the inverse relation is natural in maps of relations. -/
theorem relInvRegularEquiv_relRegularMap (z : C.relInv.RelRegular) :
    D.relInvRegularEquiv (C.relInv.relRegularMap D.relInv f h.relInv z) =
      C.relRegularMap D f h (C.relInvRegularEquiv z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  simp

end Submodule
