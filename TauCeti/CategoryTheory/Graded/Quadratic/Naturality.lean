/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Orthogonal

/-!
# Naturality of the degree-two comparison

An arrow map that sends relations to relations acts contravariantly on the
degree-two quotients of the quadratic duals. Restriction identifies this map
with pullback along the original map on relations.
-/

public section

open Module

namespace TauCeti.Quadratic

noncomputable section

variable {R : Type*} [CommRing R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
  {W : ι → ι → Type*} [∀ i j, AddCommGroup (W i j)] [∀ i j, Module R (W i j)]
  {i j : ι} {L : Submodule R (Square R V i j)} {N : Submodule R (Square R W i j)}
  (f : ∀ x y, V x y →ₗ[R] W x y) (hf : L.map (map f i j) ≤ N)

/-- The map of dual degree-two quotients induced by pulling back both arrows. -/
def dualQuotientMap :
    (Square R (reverseDual R W) j i ⧸ orthogonal N) →ₗ[R]
      (Square R (reverseDual R V) j i ⧸ orthogonal L) :=
  (orthogonal N).mapQ (orthogonal L) _
    (Submodule.map_le_iff_le_comap.mp (map_dualMap_orthogonal_le L f N hf))

@[simp]
theorem dualQuotientMap_mk (z : Square R (reverseDual R W) j i) :
    dualQuotientMap f hf (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (map (V := reverseDual R W) (W := reverseDual R V)
        (fun x y => (f y x).dualMap) j i z) :=
  Submodule.mapQ_apply _ _ _ _

/-- Under the restriction comparisons, the induced map is the dual of the
restriction to relations. -/
theorem quotientEquivOfSurjective_dualQuotientMap
    (hL : Function.Surjective (restrictDual L)) (hN : Function.Surjective (restrictDual N))
    (z : Square R (reverseDual R W) j i ⧸ orthogonal N) :
    quotientEquivOfSurjective L hL (dualQuotientMap f hf z) =
      ((map f i j).restrict (p := L) (q := N)
        (fun _ hx => hf (Submodule.mem_map_of_mem hx))).dualMap
          (quotientEquivOfSurjective N hN z) := by
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  ext r
  simp [pairing_map_dualMap, LinearMap.dualMap_apply]

@[simp]
theorem dualQuotientMap_id (h : L.map (map (fun x y => LinearMap.id (M := V x y)
    (R := R)) i j) ≤ L) :
    dualQuotientMap (fun x y => LinearMap.id (M := V x y) (R := R)) h = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [dualQuotientMap_mk, LinearMap.id_apply]
  exact congrArg Submodule.Quotient.mk
    (DFunLike.congr_fun (map_id (V := reverseDual R V) (R := R) j i) t)

theorem dualQuotientMap_comp {U : ι → ι → Type*}
    [∀ x y, AddCommGroup (U x y)] [∀ x y, Module R (U x y)]
    {P : Submodule R (Square R U i j)} (g : ∀ x y, W x y →ₗ[R] U x y)
    (hg : N.map (map g i j) ≤ P) :
    dualQuotientMap (fun x y => g x y ∘ₗ f x y)
        (L := L) (N := P) (by
          rw [map_comp, Submodule.map_comp]
          exact (Submodule.map_mono hf).trans hg) =
      dualQuotientMap f hf ∘ₗ dualQuotientMap g hg := by
  apply LinearMap.ext
  intro z
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.comp_apply, dualQuotientMap_mk, dualQuotientMap_mk, dualQuotientMap_mk]
  exact congrArg Submodule.Quotient.mk (DFunLike.congr_fun
    (map_comp (V := reverseDual R U) (W := reverseDual R W) (U := reverseDual R V)
      (fun x y => (g y x).dualMap) (fun x y => (f y x).dualMap) j i) t)

end

end TauCeti.Quadratic
