/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Orbit closures and valuation rings

Let the affine monoid scheme `G = Spec H` act on `Spec A` from the right, by a comodule algebra
structure on `A`, and let `x` be a rational point of `Spec A`. The closure of the orbit of `x` is
the zero locus of the kernel of the orbit map `A → H`. This file proves the valuative description of
this closure: if it meets a closed subscheme `V(J)`, then a point of the orbit with values in a
field specializes to a point of `V(J)` along a valuation ring. The valuation can have any rank.

## Main results

* `AlgHom.exists_comp_eq_pointAct_and_forall_mem_maximalIdeal`: specializations in the closure of an
  orbit come from valuation rings and points of `G`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 2, §1.
-/

public section

open TauCeti TauCeti.ComoduleAlgebra WithConv

universe u v w

variable {k : Type u} {H : Type v} {A : Type w} [CommRing k] [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- **Specializations in the closure of an orbit.** Let the closed subscheme `V(J)` meet the closure
of the orbit of the rational point `x`. Then there are a valuation ring `V` with fraction field `K`
and a point `g` of `G` with values in `K` such that `x · g` extends to a point `p` with values in
`V`, and the reduction of `p` is in `V(J)`. -/
theorem AlgHom.exists_comp_eq_pointAct_and_forall_mem_maximalIdeal (x : A →ₐ[k] k) {J : Ideal A}
    (hJ : J ⊔ RingHom.ker (orbitAlgHom H x : A →+* H) ≠ ⊤) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra k K) (V : ValuationSubring K) (_ : Algebra k V)
      (_ : IsScalarTower k V K) (g : WithConv (H →ₐ[k] K)) (p : A →ₐ[k] V),
      (IsScalarTower.toAlgHom k V K).comp p = ((Algebra.ofId k K).comp x).pointAct g ∧
        ∀ a ∈ J, p a ∈ IsLocalRing.maximalIdeal V := by
  obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ hJ
  have := hP.isPrime
  -- The point `P` of the closure of the orbit is a specialization of the image of a prime of `H`.
  obtain ⟨q, -, hq, hqP⟩ := Ideal.exists_ideal_comap_le_prime (f := (orbitAlgHom H x : A →+* H)) P ⊥
    (le_sup_right.trans hJP)
  let g : H →ₐ[k] q.ResidueField := IsScalarTower.toAlgHom k H q.ResidueField
  let φ : A →ₐ[k] q.ResidueField := g.comp (orbitAlgHom H x)
  rw [← Ideal.ker_algebraMap_residueField q, RingHom.comap_ker] at hqP
  obtain ⟨V, hV, hVP⟩ :=
    RingHom.exists_valuationSubring_mem_and_mem_nonunits_iff (φ : A →+* q.ResidueField) P hqP
  let p : A →+* V := (φ : A →+* q.ResidueField).codRestrict V hV
  let : Algebra k V := (p.comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k V q.ResidueField := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  refine ⟨q.ResidueField, inferInstance, inferInstance, V, inferInstance, inferInstance, toConv g,
    { p with commutes' := fun _ ↦ rfl }, ?_, fun a ha ↦ ?_⟩
  · -- Both sides are `φ`: the point `p` is `φ` with values restricted to `V`.
    rw [← comp_orbitAlgHom]
    ext a
    simp [p, φ]
  · exact ValuationSubring.coe_mem_nonunits_iff.mp ((hVP a).mpr (hJP (Ideal.mem_sup_left ha)))
