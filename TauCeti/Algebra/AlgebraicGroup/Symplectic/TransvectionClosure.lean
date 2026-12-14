/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Transvection
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne

/-!
# Scheme-theoretic closure of powers of a symplectic transvection

A regular function on a group pulls back along an additive one-parameter
subgroup to a polynomial. In characteristic zero, vanishing on the powers
of a nonzero step forces this polynomial to vanish identically.
-/

public section

open WithConv

namespace TauCeti

variable {k : Type*} [Field k] [CharZero k]

namespace AdditiveGroup

private theorem eq_zero_of_zpowers {q : WithConv (coordinateHopfAlgebra k →ₐ[k] k)}
    (hq : (gaPointsMulEquiv q).toAdd ≠ 0) {x : coordinateHopfAlgebra k}
    (hx : ∀ n : ℤ, (q ^ n).ofConv x = 0) : x = 0 := by
  let e := SymmetricAlgebra.equivPolynomial (R := k)
  apply e.injective
  rw [map_zero]
  let t (n : ℤ) := (n : k) * (gaPointsMulEquiv q).toAdd
  have hi : (Set.range t).Infinite :=
    Set.infinite_range_of_injective fun _ _ h ↦ Int.cast_injective (mul_right_cancel₀ hq h)
  apply Polynomial.eq_of_infinite_eval_eq
  apply hi.mono
  rintro _ ⟨n, rfl⟩
  have ht : t n = (q ^ n).ofConv (SymmetricAlgebra.ι k k 1) := by
    rw [← toAdd_gaPointsMulEquiv, map_zpow, toAdd_zpow, zsmul_eq_mul]
  change Polynomial.eval (t n) (e x) = Polynomial.eval (t n) 0
  rw [ht, Polynomial.eval_zero, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply,
    ← SymmetricAlgebra.equivPolynomial_symm_apply]
  exact (congrArg (q ^ n).ofConv (e.symm_apply_apply x)).trans (hx n)

/-- For a homomorphism from the additive group to any affine group over a field
of characteristic zero, the powers of the image of a nonzero parameter are
schematically dense in its image. -/
theorem vanishingIdeal_zpowers_mapDomain
    {H : Type*} [CommRing H] [_root_.HopfAlgebra k H] (f : H →ₐc[k] coordinateHopfAlgebra k)
    {q : WithConv (coordinateHopfAlgebra k →ₐ[k] k)} (hq : (gaPointsMulEquiv q).toAdd ≠ 0) :
    HopfIdeal.vanishingIdeal (Subgroup.zpowers (BialgHom.mapDomain f q)) = HopfIdeal.ker f := by
  ext x
  rw [HopfIdeal.mem_vanishingIdeal, HopfIdeal.mem_ker]
  constructor
  · intro hx
    apply eq_zero_of_zpowers hq
    intro n
    have h : ((BialgHom.mapDomain f q) ^ n).ofConv x = 0 :=
      hx ⟨_, Subgroup.zpow_mem_zpowers (BialgHom.mapDomain f q) n⟩
    rw [← map_zpow, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply] at h
    exact h
  · intro hx p
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp p.property
    rw [← hn, ← map_zpow, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
    change (q ^ n).ofConv (f x) = 0
    rw [hx, map_zero]

end AdditiveGroup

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
    rw [pointsMulEquiv_mapDomain_transvectionCoordinateMap, he, toAdd_ofAdd,
      MulEquiv.apply_symm_apply]
    rfl
  rw [← h]
  apply AdditiveGroup.vanishingIdeal_zpowers_mapDomain
  rwa [he, toAdd_ofAdd]

/-- A point of the scheme-theoretic closure over any algebra, even a nonreduced one,
is a transvection with a unique parameter when the direction is nonzero. -/
theorem mem_closure_zpowers_symplecticTransvection_iff {m : ℕ} {v : Fin (m + m) → k}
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
    exact pointsMulEquiv_mapDomain_transvectionCoordinateMap v q
  have hi (a : A) (ha : pointsMulEquiv k m (A := A) p =
      GLSymplecticFin.symplecticTransvection (algebraMap k A ∘ v) a) :
      g (e.symm (Multiplicative.ofAdd a)) = p := by
    apply (pointsMulEquiv k m (A := A)).injective
    rw [he, MulEquiv.apply_symm_apply, toAdd_ofAdd, ha]
  rw [vanishingIdeal_zpowers_symplecticTransvection v hr,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, HopfIdeal.ker_toIdeal]
  constructor
  · intro hp
    let q := toConv (AlgHom.liftOfSurjective f.toAlgHom hf p.ofConv hp)
    have hq : g q = p := by
      apply WithConv.ofConv_injective
      unfold g
      rw [BialgHom.mapDomain_apply, ofConv_toConv]
      exact AlgHom.liftOfSurjective_comp f.toAlgHom hf p.ofConv hp
    refine ⟨(e q).toAdd, hq ▸ he q, fun a ha ↦ ?_⟩
    have h := BialgHom.mapDomain_injective_of_surjective f hf ((hi a ha).trans hq.symm)
    exact congrArg Multiplicative.toAdd ((e.apply_symm_apply _).symm.trans (congrArg e h))
  · rintro ⟨a, ha, _⟩
    rw [← hi a ha]
    intro x hx
    apply RingHom.mem_ker.mpr
    unfold g
    rw [BialgHom.mapDomain_apply, ofConv_toConv]
    change (e.symm (Multiplicative.ofAdd a)).ofConv (f x) = 0
    have hz : f x = 0 := RingHom.mem_ker.mp hx
    rw [hz, map_zero]

end Symplectic

end TauCeti
