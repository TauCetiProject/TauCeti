/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.CategoryTheory.Graded.Quadratic.Map

/-!
# Quadratic relations of the reversed quiver

The convention follows `TauCeti.RelativeQuadraticAlgebra.orthogonal` in
`TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Dual.Basic`.
Restriction of the ordered pairing to a relation space `L` has kernel `orthogonal L`.
Thus the quotient by the dual relations is the dual of the original relations
whenever the restriction is onto. For locally finite quivers over a field this
holds for every relation space, including relations across several middle vertices.

Double orthogonality is expressed using the evaluation map on both arrows.
In particular there is no identification of a vector space with its bidual by definition.
-/

public section

open TensorProduct Module

namespace TauCeti.Quadratic

noncomputable section

section Semiring

variable {R : Type*} [CommSemiring R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]
  {i j : ι} (L : Submodule R (Square R V i j))

/-- Restrict a reversed path functional to the space of relations. -/
def restrictDual : Square R (reverseDual R V) j i →ₗ[R] Dual R L :=
  L.dualRestrict ∘ₗ pairing R V i j

@[simp]
theorem restrictDual_apply (z : Square R (reverseDual R V) j i) (r : L) :
    restrictDual L z r = pairing R V i j z r := (rfl)

/-- The relations of the quadratic dual, with reversed endpoints. -/
def orthogonal : Submodule R (Square R (reverseDual R V) j i) :=
  LinearMap.ker (restrictDual L)

theorem mem_orthogonal_iff (z : Square R (reverseDual R V) j i) :
    z ∈ orthogonal L ↔ ∀ r ∈ L, pairing R V i j z r = 0 := by
  rw [orthogonal, LinearMap.mem_ker, LinearMap.ext_iff]
  exact Subtype.forall

theorem orthogonal_eq_comap_dualAnnihilator :
    orthogonal L = L.dualAnnihilator.comap (pairing R V i j) := by
  ext z
  rw [mem_orthogonal_iff, Submodule.mem_comap, Submodule.mem_dualAnnihilator]

theorem orthogonal_antitone :
    Antitone (orthogonal (R := R) (V := V) (i := i) (j := j)) := by
  intro L L' h z hz
  exact (mem_orthogonal_iff L z).2 fun r hr => (mem_orthogonal_iff L' z).1 hz r (h hr)

/-- A map preserving relations dualizes to a map preserving the orthogonal relations. -/
theorem map_dualMap_orthogonal_le {W : ι → ι → Type*}
    [∀ x y, AddCommMonoid (W x y)] [∀ x y, Module R (W x y)]
    (f : ∀ x y, V x y →ₗ[R] W x y) (N : Submodule R (Square R W i j))
    (h : L.map (map f i j) ≤ N) :
    (orthogonal N).map (map (V := reverseDual R W) (W := reverseDual R V)
      (fun x y => (f y x).dualMap) j i) ≤ orthogonal L := by
  rintro _ ⟨z, hz, rfl⟩
  apply (mem_orthogonal_iff L _).2
  intro r hr
  rw [pairing_map_dualMap]
  exact (mem_orthogonal_iff N z).1 hz _ (h (Submodule.mem_map_of_mem hr))

theorem mem_comap_orthogonal_orthogonal_iff (t : Square R V i j) :
    t ∈ (orthogonal (orthogonal L)).comap (evalMap R V i j) ↔
      ∀ z ∈ orthogonal L, pairing R V i j z t = 0 := by
  simp only [Submodule.mem_comap, mem_orthogonal_iff (orthogonal L), pairing_evalMap]

theorem le_comap_orthogonal_orthogonal :
    L ≤ (orthogonal (orthogonal L)).comap (evalMap R V i j) := by
  intro t ht
  exact (mem_comap_orthogonal_orthogonal_iff L t).2 fun z hz =>
    (mem_orthogonal_iff L z).1 hz t ht

/-- Under surjectivity of the comparison, double orthogonality reduces to
separation by the scalar dual of the quotient. -/
theorem comap_orthogonal_orthogonal_of_surjective
    (h : Function.Surjective (pairing R V i j)) :
    (orthogonal (orthogonal L)).comap (evalMap R V i j) =
      L.dualAnnihilator.dualCoannihilator := by
  ext t
  rw [mem_comap_orthogonal_orthogonal_iff, Submodule.mem_dualCoannihilator]
  simp only [orthogonal_eq_comap_dualAnnihilator L, Submodule.mem_comap]
  exact (h.forall (p := fun φ => φ ∈ L.dualAnnihilator → φ t = 0)).symm

end Semiring

section Ring

variable {R : Type*} [CommRing R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
  {i j : ι} (L : Submodule R (Square R V i j))

/-- Use the additive group of the direct sum of the dual tensor products.
The additive monoid of the dual is inferred before its group structure. -/
instance : AddCommGroup (Square R (reverseDual R V) j i) :=
  @DirectSum.instAddCommGroup ι (fun x => Dual R (V i x) ⊗[R] Dual R (V x j))
    fun _ => inferInstance

/-- Degree two of the dual presentation when every functional on the relations
is represented by a reversed length-two tensor. -/
def quotientEquivOfSurjective (h : Function.Surjective (restrictDual L)) :
    (Square R (reverseDual R V) j i ⧸ orthogonal L) ≃ₗ[R] Dual R L :=
  (restrictDual L).quotKerEquivOfSurjective h

@[simp]
theorem quotientEquivOfSurjective_mk (h : Function.Surjective (restrictDual L))
    (z : Square R (reverseDual R V) j i) :
    quotientEquivOfSurjective L h (Submodule.Quotient.mk z) = restrictDual L z :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

end Ring

section Field

variable {k : Type*} [Field k] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  {i j : ι} (L : Subspace k (Square k V i j))

/-- The dual relations are precisely the pullbacks of the transposed multiplication.
No generation assumption on degree two is needed. -/
theorem orthogonal_relations {P : Type*} [AddCommGroup P] [Module k P]
    (m : ∀ x, V x j →ₗ[k] V i x →ₗ[k] P) :
    orthogonal (relations m) = (LinearMap.range (lift m).dualMap).comap (pairing k V i j) := by
  rw [orthogonal_eq_comap_dualAnnihilator, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    relations_eq_ker]

variable [∀ x, FiniteDimensional k (V x j)]
  (h : {x | Nontrivial (V x j ⊗[k] V i x)}.Finite)

include h in
theorem restrictDual_surjective : Function.Surjective (restrictDual L) :=
  Subspace.dualRestrict_surjective.comp (pairing_surjective h)

/-- The quadratic dual in degree two computes the scalar dual of the relations. -/
def quotientEquiv :
    (Square k (reverseDual k V) j i ⧸ orthogonal L) ≃ₗ[k] Dual k L :=
  quotientEquivOfSurjective L (restrictDual_surjective L h)

@[simp]
theorem quotientEquiv_mk (z : Square k (reverseDual k V) j i) :
    quotientEquiv L h (Submodule.Quotient.mk z) = restrictDual L z :=
  quotientEquivOfSurjective_mk _ _ _

include h in
theorem comap_orthogonal_orthogonal :
    (orthogonal (orthogonal L)).comap (evalMap k V i j) = L := by
  rw [comap_orthogonal_orthogonal_of_surjective L (pairing_surjective h),
    Subspace.dualAnnihilator_dualCoannihilator_eq]

include h in
/-- Double orthogonality inside the square of the double dual quiver. -/
theorem orthogonal_orthogonal [∀ x, FiniteDimensional k (V i x)] :
    orthogonal (orthogonal L) = L.map (evalMap k V i j) := by
  conv => rhs; rw [← comap_orthogonal_orthogonal L h]
  exact (Submodule.map_comap_eq_of_surjective evalMap_bijective.2 _).symm

end Field

end

end TauCeti.Quadratic
