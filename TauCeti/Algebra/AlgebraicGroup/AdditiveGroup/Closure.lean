/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne

/-!
# Powers along an additive one-parameter subgroup

Over a field of characteristic zero, the integral multiples of a nonzero parameter
are infinite. A regular function vanishing on their images therefore pulls back
to the zero polynomial on the additive group.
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
  -- The infinite evaluation criterion leaves membership in its equalizer set.
  rw [Set.mem_ofPred_eq]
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
    rw [← map_zpow, BialgHom.mapDomain_apply_apply] at h
    exact h
  · intro hx p
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp p.property
    rw [← hn, ← map_zpow, BialgHom.mapDomain_apply_apply, hx, map_zero]

end AdditiveGroup

end TauCeti
