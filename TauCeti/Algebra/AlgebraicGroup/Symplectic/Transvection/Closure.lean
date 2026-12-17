/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Transvection.Basic
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Closure
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints

/-!
# Scheme-theoretic closure of powers of a symplectic transvection

A regular function on a group pulls back along an additive one-parameter
subgroup to a polynomial. In characteristic zero, vanishing on the powers
of a nonzero step forces this polynomial to vanish identically.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.7, proof of Lemma 2.13.
-/

public section

open WithConv

namespace TauCeti

variable {k : Type*} [Field k] [CharZero k]

namespace Symplectic

/-- **Closure of powers of a transvection.** The vanishing Hopf ideal of the powers
of a transvection with a nonzero step is precisely the defining ideal of the
one-parameter subgroup. This also covers the zero direction. -/
theorem vanishingIdeal_zpowers_symplecticTransvection {m : ℕ} (v : Fin (m + m) → k)
    {r : k} (hr : r ≠ 0) :
    HopfIdeal.vanishingIdeal (Subgroup.zpowers
      ((pointsMulEquiv k m (A := k)).symm (GLSymplecticFin.symplecticTransvection v r))) =
      HopfIdeal.ker (transvectionCoordinateMap v).hom := by
  let q := (AdditiveGroup.gaPointsMulEquiv (R := k) (A := k)).symm (Multiplicative.ofAdd r)
  have he : AdditiveGroup.gaPointsMulEquiv q = Multiplicative.ofAdd r :=
    MulEquiv.apply_symm_apply _ _
  have h : BialgHom.mapDomain (transvectionCoordinateMap v).hom q =
      (pointsMulEquiv k m (A := k)).symm (GLSymplecticFin.symplecticTransvection v r) := by
    apply (pointsMulEquiv k m (A := k)).injective
    rw [mapDomain_transvectionCoordinateMap, pointsMulEquiv_transvectionPoints, he, toAdd_ofAdd,
      MulEquiv.apply_symm_apply, Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp]
  rw [← h]
  apply AdditiveGroup.vanishingIdeal_zpowers_mapDomain
  rwa [he, toAdd_ofAdd]

/-- A point of the scheme-theoretic closure over any algebra, even a nonreduced one,
is a transvection with a unique parameter when the direction is nonzero. -/
theorem mem_quotientPointsSubgroup_vanishingIdeal_zpowers_symplecticTransvection_iff
    {m : ℕ} {v : Fin (m + m) → k}
    (hv : v ≠ 0) {r : k} (hr : r ≠ 0) {A : Type*} [CommRing A] [Algebra k A]
    (p : WithConv (coordinateHopfAlgebra k m →ₐ[k] A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers
        ((pointsMulEquiv k m (A := k)).symm (GLSymplecticFin.symplecticTransvection v r))))
      (CommAlgCat.of k A) ↔
      ∃! a : A, pointsMulEquiv k m (A := A) p =
        GLSymplecticFin.symplecticTransvection (algebraMap k A ∘ v) a := by
  let f := (transvectionCoordinateMap v).hom
  let g := BialgHom.mapDomain (A := A) f
  let e := AdditiveGroup.gaPointsMulEquiv (R := k) (A := A)
  have hf : Function.Surjective f := transvectionCoordinateMap_surjective hv
  have he (q : WithConv (AdditiveGroup.coordinateHopfAlgebra k →ₐ[k] A)) :
      pointsMulEquiv k m (A := A) (g q) =
        GLSymplecticFin.symplecticTransvection (algebraMap k A ∘ v) (e q).toAdd := by
    dsimp only [g, f, e]
    rw [mapDomain_transvectionCoordinateMap, pointsMulEquiv_transvectionPoints]
  have hi (a : A) (ha : pointsMulEquiv k m (A := A) p =
      GLSymplecticFin.symplecticTransvection (algebraMap k A ∘ v) a) :
      g (e.symm (Multiplicative.ofAdd a)) = p := by
    apply (pointsMulEquiv k m (A := A)).injective
    rw [he, MulEquiv.apply_symm_apply, toAdd_ofAdd, ha]
  rw [vanishingIdeal_zpowers_symplecticTransvection v hr,
    ← HopfIdeal.kerOfSurjective_eq_ker f hf,
    HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range f hf (CommAlgCat.of k A)]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(e q).toAdd, hq ▸ he q, fun a ha ↦ ?_⟩
    have h := BialgHom.mapDomain_injective_of_surjective f hf ((hi a ha).trans hq.symm)
    exact congrArg Multiplicative.toAdd ((e.apply_symm_apply _).symm.trans (congrArg e h))
  · rintro ⟨a, ha, _⟩
    exact ⟨e.symm (Multiplicative.ofAdd a), hi a ha⟩

end Symplectic

end TauCeti
