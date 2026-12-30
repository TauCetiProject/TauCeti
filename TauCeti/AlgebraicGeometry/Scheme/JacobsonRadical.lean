/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Points over the Jacobson radical of an affine base

Let `J` be an ideal of `R` contained in its Jacobson radical. For a closed map
`f : X → Spec R`, every point `x` of `X` specializes to a point whose image lies in `V(J)`
(`IsClosedMap.exists_specializes_le_asIdeal`, in `TauCeti.RingTheory.Spectrum.Prime.Topology`).

Consequently, for a morphism of schemes `f : X ⟶ Spec R` that is a closed map, for instance a
universally closed one, an open subset of `X` containing the inverse image of `V(J)`, the image
of the base change `X ×_R (R ⧸ J) ⟶ X`, is all of `X`
(`TauCeti.AlgebraicGeometry.eq_top_of_forall_pullback_fst_mem`). For a local ring `R` and `J`
its maximal ideal, this inverse image is the closed fibre. In the same way, for an arbitrary ring
`R`, an open subset containing the fibres over all maximal ideals is all of `X`
(`TauCeti.AlgebraicGeometry.eq_top_of_forall_isMaximal_pullback_fst_mem`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

open Scheme.IdealSheafData in
/-- Under a closed map to an affine base, every point specializes into the inverse image of
the vanishing locus of an ideal contained in the Jacobson radical. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_specializes_mem_support_comap_ofIdealSpec
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (hf : IsClosedMap f) (J : Ideal R) (hJ : J ≤ Ring.jacobson R) (x : X) :
    ∃ y ∈ ((ofIdealSpec J).comap f).support, x ⤳ y := by
  obtain ⟨y, hxy, hy⟩ := hf.exists_specializes_le_asIdeal hJ x
  refine ⟨y, ?_, hxy⟩
  rw [support_comap]
  exact (mem_support_ofIdealSpec_iff (R := .of R) J (f y)).mpr hy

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

/-- **An open set containing the closed fibres is everything.** Let `f : X ⟶ Spec R` be a closed
map, for instance a universally closed morphism. An open subset of `X` containing the fibres of
`f` over all maximal ideals of `R` is all of `X`. -/
theorem eq_top_of_forall_isMaximal_pullback_fst_mem {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (hf : IsClosedMap f) (W : X.Opens)
    (hW : ∀ (m : Ideal R) [m.IsMaximal] (y),
      Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField))) y ∈ W) :
    W = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨m, hm, hle⟩ := (f x).asIdeal.exists_le_maximal (f x).isPrime.ne_top
  obtain ⟨y, hxy, hy⟩ := hf.specializingMap
    ((PrimeSpectrum.le_iff_specializes (f x) ⟨m, hm.isPrime⟩).1 hle)
  obtain ⟨z, rfl⟩ : y ∈ Set.range (Limits.pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField)))) := by
    rw [Scheme.Pullback.range_fst]
    exact (PrimeSpectrum.residueField_comap ⟨m, hm.isPrime⟩).ge hy
  exact hxy.mem_open W.isOpen (hW m z)

end TauCeti.AlgebraicGeometry
