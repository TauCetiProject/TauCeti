/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Basic

/-!
# Products of real Dolbeault complexes

The product of a family of real Dolbeault complexes `Aᵢ` is a real Dolbeault complex: a family of
vectors has type `(r, s)` when each of its coordinates has type `(r, s)`, and the conjugation and
the operators `∂` and `∂bar` act coordinatewise. The projections onto the factors and the
inclusions of the factors, by zero in the other coordinates, are morphisms of real Dolbeault
complexes. For a finite family the product is the direct sum; the complex-valued smooth forms on a
finite disjoint union of complex manifolds are the motivating example. The type decompositions of
finitely many factors give the type decomposition of their product
(`TauCeti.DirectSum.Decomposition.pi`).

## Main definitions

* `TauCeti.Hodge.DolbeaultComplex.pi`: the product of a family of real Dolbeault complexes.
* `TauCeti.Hodge.DolbeaultComplex.Hom.proj`: the projection of the product onto a factor.
* `TauCeti.Hodge.DolbeaultComplex.Hom.pi`: the morphism into the product with given components.
* `TauCeti.Hodge.DolbeaultComplex.Hom.single`: the inclusion of a factor into the product.

## Main results

* `TauCeti.Hodge.DolbeaultComplex.Hom.proj_comp_pi`: the components of the morphism into the
  product are the given morphisms.
* `TauCeti.Hodge.DolbeaultComplex.Hom.ext_pi` and
  `TauCeti.Hodge.DolbeaultComplex.Hom.pi_proj_comp`: a morphism into the product is determined by
  its components, so it is the morphism with those components.
* `TauCeti.Hodge.DolbeaultComplex.Hom.proj_comp_single`: the projection onto a factor after its
  inclusion is the identity.
-/

public section

namespace TauCeti.Hodge

namespace DolbeaultComplex

variable {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
  {𝒜 : ∀ i, ℤ × ℤ → Submodule ℂ (A i)}

/-- The product of a family of real Dolbeault complexes: a family of vectors has type `(r, s)` when
each of its coordinates has type `(r, s)`, and the conjugation and the operators `∂` and `∂bar` act
coordinatewise. -/
def pi (X : ∀ i, DolbeaultComplex (𝒜 i)) :
    DolbeaultComplex fun t ↦ Submodule.pi Set.univ fun i ↦ 𝒜 i t where
  conj := Conjugation.pi fun i ↦ (X i).conj
  conj_mem hx := Submodule.mem_pi.2 fun i _ ↦ by
    rw [Conjugation.pi_toEquiv_apply]
    exact (X i).conj_mem (Submodule.mem_pi.1 hx i trivial)
  del := LinearMap.piMap fun i ↦ (X i).del
  delBar := LinearMap.piMap fun i ↦ (X i).delBar
  del_mem hx := Submodule.mem_pi.2 fun i _ ↦ (X i).del_mem (Submodule.mem_pi.1 hx i trivial)
  delBar_mem hx := Submodule.mem_pi.2 fun i _ ↦ (X i).delBar_mem (Submodule.mem_pi.1 hx i trivial)
  del_del x := funext fun i ↦ (X i).del_del (x i)
  delBar_delBar x := funext fun i ↦ (X i).delBar_delBar (x i)
  del_delBar_add_delBar_del x := funext fun i ↦ (X i).del_delBar_add_delBar_del (x i)
  conj_del x := funext fun i ↦ by
    simpa only [Conjugation.pi_toEquiv_apply, LinearMap.coe_piMap, Pi.map_apply] using
      (X i).conj_del (x i)

variable (X : ∀ i, DolbeaultComplex (𝒜 i))

/-- The conjugation of a product of real Dolbeault complexes is the product of the
conjugations. -/
@[simp]
theorem pi_conj : (pi X).conj = Conjugation.pi fun i ↦ (X i).conj :=
  (rfl)

/-- The operator `∂` of a product of real Dolbeault complexes acts coordinatewise. -/
@[simp]
theorem pi_del_apply (x : ∀ i, A i) (i : ι) : (pi X).del x i = (X i).del (x i) :=
  (rfl)

/-- The operator `∂bar` of a product of real Dolbeault complexes acts coordinatewise. -/
@[simp]
theorem pi_delBar_apply (x : ∀ i, A i) (i : ι) : (pi X).delBar x i = (X i).delBar (x i) :=
  (rfl)

/-- The total differential of a product of real Dolbeault complexes acts coordinatewise. -/
@[simp]
theorem pi_d_apply (x : ∀ i, A i) (i : ι) : (pi X).d x i = (X i).d (x i) := by
  simp [d_apply]

namespace Hom

/-- The projection of the product of a family of real Dolbeault complexes onto a factor. -/
def proj (i : ι) : Hom (pi X) (X i) where
  toLinearMap := LinearMap.proj i
  map_mem' hx := Submodule.mem_pi.1 hx i trivial
  map_conj' x := Conjugation.pi_toEquiv_apply _ x i
  map_del' _ := rfl
  map_delBar' _ := rfl

/-- The projection onto a factor takes a family to its coordinate. -/
@[simp]
theorem proj_apply (i : ι) (x : ∀ i, A i) : proj X i x = x i :=
  (rfl)

section Pi

variable {X} {B : Type*} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  {Y : DolbeaultComplex ℬ}

/-- The morphism into the product of a family of real Dolbeault complexes whose components are a
given family of morphisms. -/
def pi (f : ∀ i, Hom Y (X i)) : Hom Y (DolbeaultComplex.pi X) where
  toLinearMap := LinearMap.pi fun i ↦ (f i).toLinearMap
  map_mem' hx := Submodule.mem_pi.2 fun i _ ↦ (f i).map_mem hx
  map_conj' y := funext fun i ↦ by
    rw [pi_conj, Conjugation.pi_toEquiv_apply]
    exact (f i).map_conj y
  map_del' y := funext fun i ↦ (f i).map_del y
  map_delBar' y := funext fun i ↦ (f i).map_delBar y

/-- The coordinates of the morphism into a product with given components are the components. -/
@[simp]
theorem pi_apply (f : ∀ i, Hom Y (X i)) (y : B) (i : ι) : Hom.pi f y i = f i y :=
  (rfl)

/-- The projection onto a factor after the morphism into the product with given components is the
corresponding component. -/
@[simp]
theorem proj_comp_pi (f : ∀ i, Hom Y (X i)) (i : ι) : (proj X i).comp (Hom.pi f) = f i := by
  ext y
  simp

/-- Morphisms into the product of a family of real Dolbeault complexes are determined by their
components. -/
theorem ext_pi {f g : Hom Y (DolbeaultComplex.pi X)}
    (h : ∀ i, (proj X i).comp f = (proj X i).comp g) : f = g := by
  ext y i
  simpa using DFunLike.congr_fun (h i) y

/-- A morphism into the product of a family of real Dolbeault complexes is the morphism with its
components. -/
@[simp]
theorem pi_proj_comp (g : Hom Y (DolbeaultComplex.pi X)) : Hom.pi (fun i ↦ (proj X i).comp g) = g :=
  ext_pi fun i ↦ proj_comp_pi _ i

end Pi

variable [DecidableEq ι]

/-- The inclusion of a factor into the product of a family of real Dolbeault complexes, by zero in
the other coordinates. -/
def single (i : ι) : Hom (X i) (DolbeaultComplex.pi X) where
  toLinearMap := LinearMap.single ℂ A i
  map_mem' hx := Submodule.le_comap_single_pi (I := Set.univ) _ hx
  map_conj' x := funext fun j ↦ by
    rw [pi_conj, Conjugation.pi_toEquiv_apply]
    exact (Pi.apply_single (fun j ↦ (X j).conj.toEquiv) (fun j ↦ map_zero _) i x j).symm
  map_del' x := funext fun j ↦
    (Pi.apply_single (fun j ↦ (X j).del) (fun j ↦ map_zero _) i x j).symm
  map_delBar' x := funext fun j ↦
    (Pi.apply_single (fun j ↦ (X j).delBar) (fun j ↦ map_zero _) i x j).symm

/-- The inclusion of a factor sends a vector to the family which is zero in the other
coordinates. -/
@[simp]
theorem single_apply (i : ι) (x : A i) : single X i x = Pi.single i x :=
  (rfl)

/-- The projection onto a factor after its inclusion is the identity. -/
@[simp]
theorem proj_comp_single (i : ι) : (proj X i).comp (single X i) = Hom.id (X i) := by
  ext x
  simp

end Hom

end DolbeaultComplex

end TauCeti.Hodge
