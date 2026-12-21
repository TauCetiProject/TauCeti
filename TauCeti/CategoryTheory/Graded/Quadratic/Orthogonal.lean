/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Map
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Quadratic relations of the reversed quiver

The convention follows `TauCeti.RelativeQuadraticAlgebra.orthogonal` in
`TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Dual.Basic`.
Restriction of the ordered pairing to a relation space `L` has kernel `L.quadraticOrthogonal`.
Thus the quotient by the dual relations is the dual of the original relations
whenever the restriction is onto. Finite projectivity of the last arrows, finite
middle support and projectivity of the relation quotient suffice. For locally finite
quivers over a field this holds for every relation space, including those mixing
several middle vertices.

Double orthogonality is expressed using the evaluation map on both arrows.
In particular there is no identification of a vector space with its bidual by definition.

## References

* Mazorchuk, Ovsienko and Stroppel, *Quadratic duals, Koszul dual functors, and applications*,
  §2, Definition 1 for the finiteness conditions and §4.1, equation (4.1) for the
  arrow-reversing pairing used here.
* Beilinson, Ginzburg and Soergel, *Koszul duality patterns in representation theory*,
  Definition 2.8.1 for the presentation by orthogonal relations.
-/

public section

open TensorProduct Module

open TauCeti.Quadratic TauCeti.Quadratic.Square

namespace Submodule

noncomputable section

section Semiring

variable {R : Type*} [CommSemiring R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]
  {i j : ι} (L : Submodule R (Square R V i j))

/-- Restrict a reversed path functional to the space of relations. -/
def quadraticDualRestrict : Square R (reverseDual R V) j i →ₗ[R] Dual R L :=
  L.dualRestrict ∘ₗ pairing R V i j

@[simp]
theorem quadraticDualRestrict_apply (z : Square R (reverseDual R V) j i) (r : L) :
    quadraticDualRestrict L z r = pairing R V i j z r := (rfl)

/-- The relations of the quadratic dual, with reversed endpoints. -/
def quadraticOrthogonal : Submodule R (Square R (reverseDual R V) j i) :=
  LinearMap.ker (quadraticDualRestrict L)

/-- The orthogonal relations are exactly the kernel of restriction. -/
theorem quadraticOrthogonal_eq_ker :
    quadraticOrthogonal L = LinearMap.ker (quadraticDualRestrict L) := (rfl)

@[simp]
theorem mem_quadraticOrthogonal_iff (z : Square R (reverseDual R V) j i) :
    z ∈ quadraticOrthogonal L ↔ ∀ r ∈ L, pairing R V i j z r = 0 := by
  rw [quadraticOrthogonal_eq_ker, LinearMap.mem_ker, LinearMap.ext_iff]
  exact Subtype.forall

theorem quadraticOrthogonal_eq_comap_dualAnnihilator :
    quadraticOrthogonal L = L.dualAnnihilator.comap (pairing R V i j) := by
  rw [quadraticOrthogonal_eq_ker, quadraticDualRestrict, LinearMap.ker_comp,
    dualRestrict_ker_eq_dualAnnihilator]

/-- Adding relations can only remove orthogonal tensors. -/
theorem quadraticOrthogonal_antitone :
    Antitone (quadraticOrthogonal (R := R) (V := V) (i := i) (j := j)) := by
  intro L L' h
  rw [quadraticOrthogonal_eq_comap_dualAnnihilator, quadraticOrthogonal_eq_comap_dualAnnihilator]
  exact Submodule.comap_mono (Submodule.dualAnnihilator_anti h)

/-- A map preserving relations dualizes to a map preserving the orthogonal relations. -/
theorem map_dualMap_quadraticOrthogonal_le {W : ι → ι → Type*}
    [∀ x y, AddCommMonoid (W x y)] [∀ x y, Module R (W x y)]
    (f : ∀ x y, V x y →ₗ[R] W x y) (N : Submodule R (Square R W i j))
    (h : L.map (Square.map f i j) ≤ N) :
    (quadraticOrthogonal N).map (Square.map (V := reverseDual R W) (W := reverseDual R V)
      (fun x y => (f y x).dualMap) j i) ≤ quadraticOrthogonal L := by
  rintro _ ⟨z, hz, rfl⟩
  apply (mem_quadraticOrthogonal_iff L _).2
  intro r hr
  rw [pairing_map_dualMap]
  exact (mem_quadraticOrthogonal_iff N z).1 hz _ (h (Submodule.mem_map_of_mem hr))

theorem mem_comap_quadraticOrthogonal_quadraticOrthogonal_iff (t : Square R V i j) :
    t ∈ (quadraticOrthogonal (quadraticOrthogonal L)).comap (evalMap R V i j) ↔
      ∀ z ∈ quadraticOrthogonal L, pairing R V i j z t = 0 := by
  simp only [Submodule.mem_comap, mem_quadraticOrthogonal_iff (quadraticOrthogonal L),
    pairing_evalMap]

theorem le_comap_quadraticOrthogonal_quadraticOrthogonal :
    L ≤ (quadraticOrthogonal (quadraticOrthogonal L)).comap (evalMap R V i j) := by
  intro t ht
  exact (mem_comap_quadraticOrthogonal_quadraticOrthogonal_iff L t).2 fun z hz =>
    (mem_quadraticOrthogonal_iff L z).1 hz t ht

/-- Under surjectivity of the comparison, double orthogonality reduces to
separation by the scalar dual of the quotient. -/
theorem comap_quadraticOrthogonal_quadraticOrthogonal_eq_dualCoannihilator
    (h : Function.Surjective (pairing R V i j)) :
    (quadraticOrthogonal (quadraticOrthogonal L)).comap (evalMap R V i j) =
      L.dualAnnihilator.dualCoannihilator := by
  ext t
  rw [mem_comap_quadraticOrthogonal_quadraticOrthogonal_iff, Submodule.mem_dualCoannihilator]
  simp only [quadraticOrthogonal_eq_comap_dualAnnihilator L, Submodule.mem_comap]
  exact (h.forall (p := fun φ => φ ∈ L.dualAnnihilator → φ t = 0)).symm

end Semiring

section Ring

variable {R : Type*} [CommRing R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
  {i j : ι} (L : Submodule R (Square R V i j))

/-- Degree two of the dual presentation when every functional on the relations
is represented by a reversed length-two tensor. -/
def quadraticQuotientEquivOfSurjective (h : Function.Surjective (quadraticDualRestrict L)) :
    (Square R (reverseDual R V) j i ⧸ quadraticOrthogonal L) ≃ₗ[R] Dual R L :=
  (quadraticDualRestrict L).quotKerEquivOfSurjective h

@[simp]
theorem quadraticQuotientEquivOfSurjective_mk (h : Function.Surjective (quadraticDualRestrict L))
    (z : Square R (reverseDual R V) j i) :
    quadraticQuotientEquivOfSurjective L h (Submodule.Quotient.mk z) = quadraticDualRestrict L z :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

variable [Projective R (Square R V i j ⧸ L)]
  [∀ x, Module.Finite R (V x j)] [∀ x, Projective R (V x j)]
  (h : {x | Nontrivial (V x j ⊗[R] V i x)}.Finite)

include h in
/-- A projective quotient lets every relation functional extend to the square.
Finite middle support and finite projectivity of the last arrows then represent
that extension by a reversed tensor. -/
theorem quadraticDualRestrict_surjective : Function.Surjective (quadraticDualRestrict L) :=
  dualRestrict_surjective_of_projective_quotient.comp (pairing_surjective h)

/-- With finite projective last arrows `V x j`, finite middle support and a projective
relation quotient, the dual presentation in degree two is the scalar dual of the relations.
Over a field projectivity is automatic, but both finiteness assumptions remain. -/
def quadraticQuotientEquiv :
    (Square R (reverseDual R V) j i ⧸ quadraticOrthogonal L) ≃ₗ[R] Dual R L :=
  quadraticQuotientEquivOfSurjective L (quadraticDualRestrict_surjective L h)

/-- Identify the projective comparison with the general restriction comparison. -/
theorem quadraticQuotientEquiv_def :
    quadraticQuotientEquiv L h =
      quadraticQuotientEquivOfSurjective L (quadraticDualRestrict_surjective L h) := (rfl)

@[simp]
theorem quadraticQuotientEquiv_mk (z : Square R (reverseDual R V) j i) :
    quadraticQuotientEquiv L h (Submodule.Quotient.mk z) = quadraticDualRestrict L z :=
  quadraticQuotientEquivOfSurjective_mk _ _ _

include h in
/-- Pulling the double orthogonal back along evaluation recovers the relations.
The projective quotient has separating dual. With finite middle support, only
the last arrows need to be finite projective. -/
theorem comap_quadraticOrthogonal_quadraticOrthogonal :
    (quadraticOrthogonal (quadraticOrthogonal L)).comap (evalMap R V i j) = L := by
  rw [comap_quadraticOrthogonal_quadraticOrthogonal_eq_dualCoannihilator L (pairing_surjective h),
    dualAnnihilator_dualCoannihilator_eq_of_projective_quotient]

include h in
/-- If the first arrows are also reflexive, evaluation is onto and the double
orthogonal is precisely the image of the original relations. -/
theorem quadraticOrthogonal_quadraticOrthogonal [∀ x, IsReflexive R (V i x)] :
    quadraticOrthogonal (quadraticOrthogonal L) = L.map (evalMap R V i j) := by
  conv => rhs; rw [← comap_quadraticOrthogonal_quadraticOrthogonal L h]
  exact (Submodule.map_comap_eq_of_surjective evalMap_bijective.2 _).symm

end Ring

end

end Submodule

namespace TauCeti.Quadratic.Square

/-- With projective multiplication cokernel, the dual relations are precisely
the pullbacks of the transposed multiplication. No generation assumption on
degree two or finiteness of the arrow spaces is needed. -/
theorem quadraticOrthogonal_relations {R : Type*} [CommRing R] {ι : Type*}
    {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
    {i j : ι} {P : Type*} [AddCommGroup P] [Module R P]
    (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P) [Projective R (P ⧸ LinearMap.range (lift m))] :
    (relations m).quadraticOrthogonal =
      (LinearMap.range (lift m).dualMap).comap (pairing R V i j) := by
  rw [Submodule.quadraticOrthogonal_eq_comap_dualAnnihilator, relations_eq_ker,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_subtype_range_surjective]
  rw [← Submodule.dualRestrict_def]
  exact Submodule.dualRestrict_surjective_of_projective_quotient

end TauCeti.Quadratic.Square
