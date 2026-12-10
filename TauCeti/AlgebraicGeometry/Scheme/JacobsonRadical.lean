/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Points over the Jacobson radical of an affine base

Let `f : X → Spec R` be a closed map and `J` an ideal of `R` contained in its Jacobson radical.
Every point `x` of `X` specializes to a point whose image lies in `V(J)`
(`IsClosedMap.exists_specializes_le_asIdeal`): `f x` specializes to a closed point of `Spec R`,
a maximal ideal containing `J`, and a closed map lifts specializations.

Consequently, for a morphism of schemes `f : X ⟶ Spec R` that is a closed map, for instance a
universally closed one, an open subset of `X` containing the inverse image of `V(J)`, the image
of the base change `X ×_R (R ⧸ J) ⟶ X`, is all of `X`
(`TauCeti.AlgebraicGeometry.eq_top_of_forall_pullback_fst_mem`). For a local ring `R` and `J`
its maximal ideal, this inverse image is the closed fibre.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- **Specialization into the locus over the Jacobson radical.** Let `f : X → Spec R` be a closed
map and `J` an ideal of `R` contained in the Jacobson radical. Every point of `X` specializes to a
point whose image lies in `V(J)`. -/
theorem _root_.IsClosedMap.exists_specializes_le_asIdeal {R : Type*} [CommRing R] {X : Type*}
    [TopologicalSpace X] {f : X → PrimeSpectrum R} (hf : IsClosedMap f) {J : Ideal R}
    (hJ : J ≤ Ring.jacobson R) (x : X) : ∃ y, x ⤳ y ∧ J ≤ (f y).asIdeal := by
  obtain ⟨m, hm, hxm⟩ := (f x).asIdeal.exists_le_maximal (f x).isPrime.ne_top
  obtain ⟨y, hxy, hy⟩ := hf.specializingMap
    ((PrimeSpectrum.le_iff_specializes _ (⟨m, hm.isPrime⟩ : PrimeSpectrum R)).mp hxm)
  refine ⟨y, hxy, ?_⟩
  rw [hy]
  exact hJ.trans (Ring.jacobson_le_of_isMaximal m)

/-- **An open set containing the inverse image of `V(J)` is everything.** Let `f : X ⟶ Spec R` be
a closed map, for instance a universally closed morphism, and `J` an ideal of `R` contained in the
Jacobson radical. An open subset of `X` containing the image of the base change
`X ×_R (R ⧸ J) ⟶ X`, that is the inverse image of `V(J)`, is all of `X`. -/
theorem eq_top_of_forall_pullback_fst_mem {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (hf : IsClosedMap f) {J : Ideal R} (hJ : J ≤ Ring.jacobson R)
    (W : X.Opens)
    (hW : ∀ y, pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J)))) y ∈ W) :
    W = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨y, hxy, hy⟩ := hf.exists_specializes_le_asIdeal hJ x
  -- The point `y` lies over `V(J)`, the image of `Spec (R ⧸ J)`, so it comes from the base change.
  have hrange : f y ∈ Set.range (PrimeSpectrum.comap (algebraMap R (R ⧸ J))) := by
    rw [Ideal.Quotient.algebraMap_eq,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.mem_zeroLocus _ _).2 hy
  obtain ⟨z, rfl⟩ : y ∈ Set.range (pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J))))) := by
    rw [Scheme.Pullback.range_fst]
    exact hrange
  exact hxy.mem_open W.isOpen (hW z)

end TauCeti.AlgebraicGeometry
