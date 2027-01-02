/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Norm
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.PrimeUnit
import TauCeti.Algebra.Algebra.Tower
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Topology

/-!
# Galois norms and character values

Character evaluation of a Galois norm of a cocharacter point is a product of
powers of conjugates of the parameter. For a group of multiplicative type over
the rationals, this tests prime units using integrality away from the given prime.
-/

public section

open scoped TensorProduct NumberField

namespace TauCeti.MultiplicativeType

/-- For a cocommutative Hopf algebra split by the finite Galois extension `L/k`, a
character on the base change of the Galois norm of a cocharacter point evaluates to
the product of the conjugate parameters, with the factor for `σ` raised to the pairing
of the cocharacter with `σ⁻¹ • χ`. -/
theorem characterValue_pointsBaseChange_galoisNorm_pointOfCocharacter
    {k L H : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L] [FiniteDimensional k L]
    [CommSemiring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H] (hsplit : SplitsOver k L H)
    (u : Lˣ) (ν : CocharacterGroup k L H) (χ : CharacterGroup k L H) :
    χ.characterValue L
        (AlgHom.pointsBaseChange L (galoisNorm k (pointOfCocharacter hsplit u (.ofAdd ν)))) =
      ∏ σ : Gal(L/k), (Units.map (σ : L →* L) u) ^ ν (.ofMul (σ⁻¹ • χ)) := by
  calc
    _ = splitPointsMulEquiv L hsplit
        (AlgHom.mapValue (Algebra.ofId k L) (galoisNorm k (pointOfCocharacter hsplit u (.ofAdd ν))))
        χ := by
      simp only [splitPointsMulEquiv_apply, AlgHom.pointsBaseChange_def, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom]
    _ = _ := by
      rw [← IsScalarTower.toAlgHom_eq_ofId k L, mapValue_galoisNorm, map_prod, _root_.prod_apply]
      apply Finset.prod_congr rfl
      intro σ _
      rw [AlgHom.restrictScalars_self, splitPointsMulEquiv_mapValue_algEquiv,
        MonoidHom.conjComp_apply_apply, MulDistribMulAction.toMulEquiv_symm_apply,
        splitPointsMulEquiv_pointOfCocharacter, MonoidHom.ofIntDual_apply_apply, map_zpow]
      -- The multiplicative tag on the cocharacter cancels.
      rfl

/-- Let a cocommutative Hopf algebra over `ℚ` split over the Galois number field `L`.
If `p` is prime and `u` is the image of an integer `a` of `L` dividing `p ^ n`, the Galois
norm of the cocharacter point with parameter `u` is a `p`-unit. -/
theorem isPrimeUnit_galoisNorm_pointOfCocharacter_of_dvd_natCast_pow_of_eq_algebraMap
    {L H : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    [CommRing H] [HopfAlgebra ℚ H] [Coalgebra.IsCocomm ℚ H]
    (hsplit : SplitsOver ℚ L H) (p : ℕ) [Fact p.Prime] {a : 𝓞 L} {n : ℕ}
    (ha : a ∣ (p : 𝓞 L) ^ n) (u : Lˣ) (hu : (u : L) = algebraMap (𝓞 L) L a)
    (ν : CocharacterGroup ℚ L H) :
    HopfAlgebra.IsPrimeUnit p (galoisNorm ℚ (pointOfCocharacter hsplit u (.ofAdd ν))) := by
  have hspan :=
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top (R := L) (C := L ⊗[ℚ] H)).2 hsplit
  rw [HopfAlgebra.isPrimeUnit_iff_forall_norm_characterValue hspan]
  intro q _ hq ι χ
  rw [characterValue_pointsBaseChange_galoisNorm_pointOfCocharacter hsplit]
  obtain ⟨b, hb⟩ := ha
  have hp : ‖(p : PadicAlgCl q)‖ = 1 :=
    norm_natCast_eq_one_of_not_dvd (p := q) fun h ↦
      hq ((Nat.prime_dvd_prime_iff_eq Fact.out (Fact.out : p.Prime)).1 h)
  have hnorm (σ : Gal(L/ℚ)) : ‖ι (σ (u : L))‖ = 1 := by
    let j := ι.comp σ.toAlgHom
    have hle (z : 𝓞 L) : ‖j (algebraMap (𝓞 L) L z)‖ ≤ 1 :=
      IsUltrametricDist.norm_le_one_of_isIntegral (fun y k _ ↦ norm_pow y k)
        (z.isIntegral_coe.map (j.restrictScalars ℤ))
    have hmul :
        j (algebraMap (𝓞 L) L a) * j (algebraMap (𝓞 L) L b) = (p : PadicAlgCl q) ^ n := by
      simpa only [map_mul, map_pow, map_natCast] using
        congrArg (fun z : 𝓞 L ↦ j (algebraMap (𝓞 L) L z)) hb.symm
    have hprod :
        ‖j (algebraMap (𝓞 L) L a)‖ * ‖j (algebraMap (𝓞 L) L b)‖ = 1 := by
      rw [← norm_mul, hmul, norm_pow, hp, one_pow]
    have hna : ‖j (algebraMap (𝓞 L) L a)‖ = 1 :=
      le_antisymm (hle a) (by nlinarith [hle b, norm_nonneg (j (algebraMap (𝓞 L) L a))])
    simpa [j, hu] using hna
  push_cast
  simp [norm_prod, norm_zpow, hnorm]

end TauCeti.MultiplicativeType
