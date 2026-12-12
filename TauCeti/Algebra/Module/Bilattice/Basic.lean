/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Algebra.Algebra.Operations
public import TauCeti.Algebra.Module.Filtration.Basic

/-!
# Bilattices and strict morphisms

A bilattice is a pair of full lattices in one vector space. Its morphisms preserve both
lattices. A morphism is strict if each lattice maps onto the intersection of the target
lattice with the image vector space. Strictness is the additional condition needed to
pass from vector-space exactness to exactness on the lattices. We use
`LinearMap.IsStrict` on the underlying `R`-linear map and the two lattice families.

The lattices are indexed by `Fin 2`, so statements about both lattices use the same API.
We use Mathlib's `Submodule.IsFullLattice`; when `R` is a PID embedded in `K`, these
lattices are finite free. Completeness and discrete valuation are not needed for this interface.

The conventions follow S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge
structures I*, §§3.1–3.2, <https://arxiv.org/abs/2308.11065>.
-/

public section

open Submodule

namespace TauCeti

variable (R K V : Type*) [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- Two full `R`-lattices in the same `K`-vector space. When `R` is a PID embedded in `K`,
they are finite free. -/
structure Bilattice where
  /-- The two lattices. -/
  lattice : Fin 2 → Submodule R V
  /-- Each lattice spans the ambient vector space. -/
  isFullLattice : ∀ i, (lattice i).IsFullLattice K

attribute [instance] Bilattice.isFullLattice

namespace Bilattice

variable {R K V}
variable {W U : Type*}
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
  [AddCommGroup U] [Module R U] [Module K U] [IsScalarTower R K U]

/-- Construct a bilattice from two full lattices. -/
def ofLattices (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K] :
    Bilattice R K V where
  lattice := ![L, M]
  isFullLattice i := by fin_cases i <;> dsimp <;> infer_instance

@[simp]
theorem ofLattices_lattice_zero (L M : Submodule R V) [L.IsFullLattice K]
    [M.IsFullLattice K] : (ofLattices (K := K) L M).lattice 0 = L := (rfl)

@[simp]
theorem ofLattices_lattice_one (L M : Submodule R V) [L.IsFullLattice K]
    [M.IsFullLattice K] : (ofLattices (K := K) L M).lattice 1 = M := (rfl)

@[ext]
theorem ext {B C : Bilattice R K V} (h : ∀ i, B.lattice i = C.lattice i) : B = C := by
  cases B
  cases C
  simp_all [mk.injEq, funext_iff]

variable (R K) in
/-- The standard rank-one bilattice, with both lattices the image of `R` in `K`. -/
def standard [FaithfulSMul R K] : Bilattice R K K where
  lattice _ := 1
  isFullLattice _ := by
    simpa [Submodule.one_eq_span] using
      (IsFullLattice.span_range_basis (R := R) K (Module.Basis.singleton Unit K))

@[simp]
theorem standard_lattice [FaithfulSMul R K] (i : Fin 2) :
    (standard R K).lattice i = (1 : Submodule R K) := (rfl)

/-- A linear map preserving each of the two lattices. -/
structure Hom (B : Bilattice R K V) (C : Bilattice R K W) where
  /-- The underlying map of vector spaces. -/
  toLinearMap : V →ₗ[K] W
  /-- Both lattices are preserved. -/
  map_mem : ∀ i, ∀ x ∈ B.lattice i, toLinearMap x ∈ C.lattice i

namespace Hom

variable {B : Bilattice R K V} {C : Bilattice R K W} {D : Bilattice R K U}

instance : FunLike (Hom B C) V W where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; simp_all only [mk.injEq, DFunLike.ext'_iff]

instance : LinearMapClass (Hom B C) K V W where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp]
theorem coe_toLinearMap (f : Hom B C) : (f.toLinearMap : V → W) = f := (rfl)

@[simp]
theorem coe_mk (f : V →ₗ[K] W) (h : ∀ i, ∀ x ∈ B.lattice i, f x ∈ C.lattice i) :
    ⇑(⟨f, h⟩ : Hom B C) = ⇑f := (rfl)

@[ext]
theorem ext {f g : Hom B C} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

/-- The restriction of a bilattice morphism to its `i`-th lattice. -/
def onLattice (f : Hom B C) (i : Fin 2) : B.lattice i →ₗ[R] C.lattice i :=
  (f.toLinearMap.restrictScalars R).restrict (f.map_mem i)

@[simp]
theorem coe_onLattice (f : Hom B C) (i : Fin 2) (x : B.lattice i) :
    (f.onLattice i x : W) = f x := (rfl)

/-- The identity morphism of a bilattice. -/
def id (B : Bilattice R K V) : Hom B B where
  toLinearMap := LinearMap.id
  map_mem _ _ hx := hx

@[simp]
theorem toLinearMap_id (B : Bilattice R K V) : (id B).toLinearMap = LinearMap.id := (rfl)

@[simp]
theorem id_apply (B : Bilattice R K V) (x : V) : id B x = x := (rfl)

/-- Composition of lattice-preserving linear maps. -/
def comp (g : Hom C D) (f : Hom B C) : Hom B D where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_mem i x hx := g.map_mem i _ (f.map_mem i x hx)

@[simp]
theorem toLinearMap_comp (g : Hom C D) (f : Hom B C) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := (rfl)

@[simp]
theorem comp_apply (g : Hom C D) (f : Hom B C) (x : V) : g.comp f x = g (f x) := (rfl)

@[simp]
theorem onLattice_comp (g : Hom C D) (f : Hom B C) (i : Fin 2) :
    (g.comp f).onLattice i = (g.onLattice i).comp (f.onLattice i) := (rfl)

@[simp]
theorem onLattice_id (B : Bilattice R K V) (i : Fin 2) :
    (id B).onLattice i = LinearMap.id := (rfl)

@[simp]
theorem comp_id (f : Hom B C) : f.comp (id B) = f := by ext; simp

@[simp]
theorem id_comp (f : Hom B C) : (id C).comp f = f := by ext; simp

/-- Composition of bilattice morphisms is associative. -/
theorem comp_assoc {X : Type*} [AddCommGroup X] [Module R X] [Module K X]
    [IsScalarTower R K X] {E : Bilattice R K X} (h : Hom D E) (g : Hom C D) (f : Hom B C) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; simp

/-- Multiplication by a scalar of the lattice ring preserves both lattices. -/
def scalar (B : Bilattice R K V) (r : R) : Hom B B where
  toLinearMap := algebraMap R K r • LinearMap.id
  map_mem i x hx := by simpa [algebraMap_smul] using (B.lattice i).smul_mem r hx

@[simp]
theorem toLinearMap_scalar (B : Bilattice R K V) (r : R) :
    (scalar B r).toLinearMap = algebraMap R K r • LinearMap.id := (rfl)

@[simp]
theorem coe_scalar (B : Bilattice R K V) (r : R) :
    (scalar B r : V → V) = fun x ↦ r • x := by
  rw [← coe_toLinearMap]
  ext x
  simp [scalar, algebraMap_smul]

@[simp]
theorem onLattice_scalar (B : Bilattice R K V) (r : R) (i : Fin 2) :
    (scalar B r).onLattice i = r • LinearMap.id := by
  ext x
  simp

/-- A nonzero scalar in the ambient field gives a bijective ambient map, whether or not
it is a unit of the lattice ring. -/
theorem bijective_scalar (B : Bilattice R K V) {r : R} (hr : algebraMap R K r ≠ 0) :
    Function.Bijective (scalar B r) := by
  simpa [algebraMap_smul] using (isUnit_iff_ne_zero.mpr hr).smul_bijective (β := V)

/-- Strictness means that a target lattice vector in the vector-space image has a
preimage in the corresponding source lattice. -/
theorem isStrict_iff (f : Hom B C) :
    (f.toLinearMap.restrictScalars R).IsStrict B.lattice C.lattice ↔
      ∀ i, ∀ y ∈ C.lattice i, (∃ x, f x = y) → ∃ x ∈ B.lattice i, f x = y := by
  rw [LinearMap.isStrict_iff_range_inf_le (fun i ↦ f.map_mem i)]
  constructor
  · intro h i y hy hx
    exact h i ⟨hx, hy⟩
  · intro h i y hy
    exact h i y hy.2 hy.1

/-- For an injective ambient map, strictness says that each source lattice is exactly
the inverse image of the corresponding target lattice. -/
theorem isStrict_iff_comap_eq (f : Hom B C) (hf : Function.Injective f) :
    (f.toLinearMap.restrictScalars R).IsStrict B.lattice C.lattice ↔
      ∀ i, (C.lattice i).comap (f.toLinearMap.restrictScalars R) = B.lattice i := by
  rw [isStrict_iff]
  constructor
  · intro h i
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, he⟩ := h i (f x) hx ⟨x, rfl⟩
      exact hf he ▸ hz
    · exact f.map_mem i x
  · intro h i y hy hx
    obtain ⟨x, hx⟩ := hx
    refine ⟨x, ?_, hx⟩
    rw [← h i]
    simpa only [mem_comap, LinearMap.restrictScalars_apply, coe_toLinearMap, hx] using hy

/-- For a surjective ambient map, strictness is surjectivity on each lattice. -/
theorem isStrict_iff_surjective_onLattice (f : Hom B C) (hf : Function.Surjective f) :
    (f.toLinearMap.restrictScalars R).IsStrict B.lattice C.lattice ↔
      ∀ i, Function.Surjective (f.onLattice i) := by
  rw [isStrict_iff]
  constructor
  · intro h i y
    obtain ⟨x, hx, he⟩ := h i y y.property (hf y)
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  · intro h i y hy _
    obtain ⟨x, hx⟩ := h i ⟨y, hy⟩
    exact ⟨x, x.property, congrArg Subtype.val hx⟩

/-- On the standard rank-one bilattice, multiplication by a nonzero scalar is strict
exactly when the scalar is a unit of the lattice ring. In particular a uniformizer gives
an ambient isomorphism which is not strict. -/
theorem isStrict_scalar_standard_iff [FaithfulSMul R K] {r : R}
    (hr : algebraMap R K r ≠ 0) :
    ((scalar (standard R K) r).toLinearMap.restrictScalars R).IsStrict
      (standard R K).lattice (standard R K).lattice ↔ IsUnit r := by
  rw [isStrict_iff_surjective_onLattice _ (bijective_scalar _ hr).surjective]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h 0 ⟨1, by simp⟩
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp (by simpa using x.property)
    have he : algebraMap R K (r * a) = algebraMap R K 1 := by
      simpa [← ha, Algebra.smul_def] using congrArg Subtype.val hx
    exact isUnit_iff_exists_inv.mpr ⟨a, FaithfulSMul.algebraMap_injective R K he⟩
  · intro h i
    rw [onLattice_scalar]
    exact h.smul_bijective.surjective

end Hom
end Bilattice
end TauCeti
