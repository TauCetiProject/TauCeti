/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.CentralSimple.Degree` is imported publicly: `TauCeti.Algebra.deg` appears in the
-- statement of `TauCeti.Algebra.deg_moduleEnd`. It also re-exports `Mathlib.Algebra.Central.Basic`
-- and `Mathlib.RingTheory.SimpleRing.Basic`, hence `Algebra.IsCentral` and `IsSimpleRing`, which is
-- why neither is imported again here.
public import TauCeti.Algebra.CentralSimple.Degree
-- Public: Mathlib's `Algebra.IsCentral` instance for the endomorphisms of a free module is the
-- centrality half of "central simple", so it has to reach everywhere `Module.End K V` is asked for
-- as a central simple algebra. It also re-exports `Mathlib.Algebra.Module.LinearMap.End`, hence
-- `Module.End` itself, which is why that is not imported again here.
public import Mathlib.Algebra.Central.End
-- Public: `IsArtinianRing` occurs in the statement of `TauCeti.Algebra.isCentral_moduleEnd`.
public import Mathlib.RingTheory.Artinian.Defs
-- Non-public: Mathlib's instance that a simple Artinian ring is semisimple. With it, every nonzero
-- module over such a ring is a generator, and generators have the double centralizer property.
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.Module.Generator
-- Non-public: `TauCeti.centerToCenterEnd` supplies the central action in the proof of
-- `TauCeti.Algebra.isCentral_moduleEnd_of_bijective`.
import TauCeti.RingTheory.Semisimple.CentralCharacter
-- Non-public: the general simplicity theorem for endomorphism rings over simple Artinian rings is
-- used only to supply the field-specific instance below. The dimension count
-- `Module.finrank_linearMap` needs no import of its own: it arrives with
-- `TauCeti.Algebra.CentralSimple.Degree`.
import TauCeti.RingTheory.Semisimple.EndAlgebra
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Endomorphism algebras that are central simple

This file treats the endomorphism algebra of a finite-dimensional vector space, and the centre of
the endomorphism algebra of a module over a central simple algebra.

## Vector spaces

For a nonzero finite-dimensional vector space `V` over a field `K`, the algebra `Module.End K V` is
central simple over `K`: it is the untwisted, "split" central simple algebra of degree
`Module.finrank K V`. Centrality is already Mathlib's: its `Algebra.IsCentral` instance in
`Mathlib.Algebra.Central.End` covers the endomorphisms of any free module. This file supplies the
missing half, simplicity, as the instance typeclass inference needs, so that `Module.End K V` is
available wherever a central simple algebra is asked for, and computes the degree. The simplicity
theorem itself is the more general `IsSimpleRing.moduleEnd`, for finite modules over simple
Artinian rings; this file promotes its field specialization to an instance.

Simplicity is not reproved here. The general theorem presents an endomorphism ring as a matrix
algebra over the division ring supplied by Schur's lemma. The content of the declaration in this
file is that its field specialization is available to instance search.

Finite-dimensionality is essential for simplicity: on an infinite-dimensional `V` the endomorphisms
of finite rank form a proper nonzero two-sided ideal of `Module.End K V`. The centre, by contrast,
is the scalars in any dimension, which is why Mathlib's centrality instance carries no finiteness
hypothesis.

## Modules over a central simple algebra

Let `R` be a central `K`-algebra and `M` an `R`-module with the double centralizer property: the map
from `R` to the endomorphisms of `M` over `Module.End R M` is bijective. An element of the centre of
`Module.End R M` is linear over `Module.End R M`, so it is the action of an element of `R`, which is
central and hence a scalar. Thus `Module.End R M` is central over `K`. Every generator of the
category of `R`-modules has the double centralizer property, and every nonzero module over a simple
Artinian ring is a generator, so the result applies to each nonzero module over a
finite-dimensional central simple algebra; for the zero module it is immediate. If `R` is a simple
Artinian ring and `M` is nonzero and finite over `R`, then `Module.End R M` is also a simple ring,
by `IsSimpleRing.moduleEnd`.

## Main results

* `IsSimpleRing.moduleEnd_of_field`: `Module.End K V` is a simple ring, for `V` a nonzero
  finite-dimensional `K`-vector space, as an instance specialization of
  `IsSimpleRing.moduleEnd`.
* `TauCeti.Algebra.deg_moduleEnd`: the degree of `Module.End K V` is `Module.finrank K V`, for any
  finite-dimensional `V` -- nonzero or not, since the degree is defined for every algebra whose
  dimension is a square. Equivalently
  `Module.finrank K (Module.End K V) = (Module.finrank K V) ^ 2`, which is Mathlib's
  `Module.finrank_linearMap`; the point of stating it degree-side is that
  `TauCeti.Algebra.deg` is the invariant that composes, so a split algebra of degree `d` can be
  compared with a general central simple algebra of degree `d`.
* `TauCeti.Algebra.isCentral_moduleEnd_of_bijective`: `Module.End R M` is central over `K` if `R` is
  central over `K` and `M` has the double centralizer property.
* `TauCeti.Algebra.isCentral_moduleEnd`: `Module.End A M` is central over `K` for a module
  `M` over a simple Artinian central `K`-algebra `A`.

## References

* R. S. Pierce, *Associative Algebras*, Springer GTM 88 (1982), Chapter 12.
-/

public section

universe u v

variable (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

namespace IsSimpleRing

variable [Nontrivial V]

/-- **The endomorphism algebra of a nonzero finite-dimensional vector space is a simple ring.**

Finite-dimensionality cannot be dropped: on an infinite-dimensional `V` the finite-rank
endomorphisms are a proper nonzero two-sided ideal. This is the field specialization of
`IsSimpleRing.moduleEnd`. -/
instance moduleEnd_of_field : IsSimpleRing (Module.End K V) :=
  moduleEnd

end IsSimpleRing

namespace TauCeti

/-- The degree of the endomorphism algebra `Module.End K V` is the dimension of `V`. This is the
degree-side reading of `Module.finrank_linearMap`, and it needs no hypothesis beyond
finite-dimensionality: `TauCeti.Algebra.deg` is `Nat.sqrt` of the dimension, and the dimension of
`Module.End K V` is a square whether or not `V` is nonzero. It is the degree of a *split central
simple* algebra exactly when `V` is nonzero, which is the extra hypothesis
`IsSimpleRing.moduleEnd_of_field` carries; for `V = 0` the ring `Module.End K V` is trivial,
hence not simple, and both sides read `0`. -/
@[simp]
theorem Algebra.deg_moduleEnd : deg K (Module.End K V) = Module.finrank K V :=
  deg_eq_of_finrank_eq_sq (by rw [Module.finrank_linearMap, sq])

/-- **The double centralizer property gives a central endomorphism algebra.** Let `R` be a central
`K`-algebra and `M` an `R`-module such that the map from `R` to the endomorphisms of `M` over
`Module.End R M` is bijective. Then `Module.End R M` is central over `K`.

The hypothesis holds for a generator of the category of `R`-modules
(`TauCeti.toModuleEnd_moduleEnd_bijective_of_isGenerator`) and for a faithful semisimple module
which is finite over its endomorphism ring (`TauCeti.toModuleEnd_moduleEnd_bijective`). -/
theorem Algebra.isCentral_moduleEnd_of_bijective (K R M : Type*) [CommSemiring K] [Semiring R]
    [Algebra K R] [Algebra.IsCentral K R] [AddCommMonoid M] [Module K M] [Module R M]
    [IsScalarTower K R M]
    (h : Function.Bijective (Module.toModuleEnd (Module.End R M) M (S := R))) :
    Algebra.IsCentral K (Module.End R M) := by
  refine ⟨fun z hz ↦ ?_⟩
  -- The central element `z` is linear over `Module.End R M`, so it is the action of some `r : R`.
  let f := centerToCenterEnd K (Module.End R M) M ⟨z, hz⟩
  obtain ⟨r, hr⟩ := h.2 f.val
  have hr' (m : M) : r • m = z m := by simpa [f] using LinearMap.congr_fun hr m
  -- The action of `r` is central and the action of `R` on `M` is faithful, so `r` is central in
  -- `R`, hence a scalar.
  have hrc : r ∈ Subalgebra.center K R :=
    Set.preimage_center_subset h.1 (by rw [Set.mem_preimage, hr]; exact f.property)
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hrc)
  refine Algebra.mem_bot.mpr ⟨c, LinearMap.ext fun m ↦ ?_⟩
  rw [Module.algebraMap_end_apply, ← hr', ← hc, algebraMap_smul]

/-- The endomorphism algebra of a module `M` over a simple Artinian central `K`-algebra `A`
is central over `K`. In particular this holds if `A` is a finite-dimensional central simple algebra
over a field `K`. There is no finiteness hypothesis on `M`. -/
theorem Algebra.isCentral_moduleEnd (K A M : Type*) [CommSemiring K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [IsArtinianRing A] [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower K A M] : Algebra.IsCentral K (Module.End A M) := by
  cases subsingleton_or_nontrivial M
  · exact ⟨fun z _ ↦ Algebra.mem_bot.mpr ⟨0, Subsingleton.elim _ _⟩⟩
  · exact isCentral_moduleEnd_of_bijective K A M
      (toModuleEnd_moduleEnd_bijective_of_isGenerator A M)

end TauCeti
