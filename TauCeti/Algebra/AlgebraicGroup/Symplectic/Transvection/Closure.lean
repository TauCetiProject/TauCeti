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
of a nonzero step forces this polynomial to vanish identically. Consequently the
Zariski closure of any subgroup of rational points containing a nonzero power
`T_v^a` of a transvection contains the whole one-parameter subgroup `{T_v^t}`.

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
  have h := mapDomain_transvectionCoordinateMap_gaPointsMulEquiv_symm (m := m) v r
  rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at h
  rw [← h]
  apply AdditiveGroup.vanishingIdeal_zpowers_mapDomain
  rwa [MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- **Closure of a subgroup containing a transvection power.** In characteristic zero, if a
subgroup of rational points of the standard symplectic group contains `T_v^a` with `a ≠ 0`, then
the points of its Zariski closure over any algebra `A` contain the whole one-parameter subgroup
`{T_v^t : t ∈ A}`. -/
theorem symplecticTransvection_mem_quotientPointsSubgroup_vanishingIdeal {m : ℕ}
    {Γ : Subgroup (WithConv (coordinateHopfAlgebra k m →ₐ[k] k))} {v : Fin (m + m) → k}
    {a : k} (ha : a ≠ 0)
    (hΓ : (pointsMulEquiv k m (A := k)).symm (GLSymplecticFin.symplecticTransvection v a) ∈ Γ)
    {A : Type*} [CommRing A] [Algebra k A] (t : A) :
    (pointsMulEquiv k m (A := A)).symm
        (GLSymplecticFin.symplecticTransvection (algebraMap k A ∘ v) t) ∈
      CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of k (coordinateHopfAlgebra k m))
        (HopfIdeal.vanishingIdeal Γ) (CommAlgCat.of k A) := by
  have hle : HopfIdeal.vanishingIdeal Γ ≤ HopfIdeal.ker (transvectionCoordinateMap v).hom := by
    rw [← vanishingIdeal_zpowers_symplecticTransvection v ha]
    exact HopfIdeal.vanishingIdeal_antitone (Subgroup.zpowers_le.mpr hΓ)
  rw [← mapDomain_transvectionCoordinateMap_gaPointsMulEquiv_symm,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  rw [BialgHom.mapDomain_apply_apply, (HopfIdeal.mem_ker _).mp (hle hx), map_zero]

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
    rw [mapDomain_transvectionCoordinateMap_gaPointsMulEquiv_symm, ← ha,
      MulEquiv.symm_apply_apply]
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
