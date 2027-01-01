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
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Galois norms and character values

Character evaluation of a Galois norm of a cocharacter point is a product of
powers of conjugates of the parameter. For rational tori this tests prime units
using the parameter's integrality away from the given prime.
-/

public section

open scoped TensorProduct NumberField

namespace TauCeti.MultiplicativeType

/-- The value of a split character on a rational point agrees with its evaluation
using the split point isomorphism. -/
theorem characterValue_pointsBaseChange_eq_splitPointsMulEquiv
    {k L H : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
    [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
    (hsplit : SplitsOver k L H) (χ : CharacterGroup k L H) (b : WithConv (H →ₐ[k] k)) :
    χ.characterValue L (AlgHom.pointsBaseChange L b) =
      splitPointsMulEquiv L hsplit (AlgHom.mapValue (Algebra.ofId k L) b) χ := by
  apply Units.ext
  rw [GroupLike.val_characterValue, val_splitPointsMulEquiv_apply]
  simp [AlgHom.pointsBaseChange_def]

/-- At a Galois norm of a cocharacter point, a split character evaluates to the product
of the conjugate parameters raised to the pairings with the conjugate characters. -/
theorem characterValue_pointsBaseChange_galoisNorm_pointOfCocharacter
    {k L H : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L] [FiniteDimensional k L]
    [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H] (hsplit : SplitsOver k L H)
    (u : Lˣ) (ν : CocharacterGroup k L H) (χ : CharacterGroup k L H) :
    χ.characterValue L
        (AlgHom.pointsBaseChange L (galoisNorm k (pointOfCocharacter hsplit u (.ofAdd ν)))) =
      ∏ σ : Gal(L/k), (Units.map (σ : L →* L) u) ^ ν (.ofMul (σ⁻¹ • χ)) := by
  have hmap : Algebra.ofId k L = IsScalarTower.toAlgHom k k L := AlgHom.ext fun _ ↦ rfl
  rw [characterValue_pointsBaseChange_eq_splitPointsMulEquiv hsplit, hmap, mapValue_galoisNorm,
    map_prod, _root_.prod_apply]
  apply Finset.prod_congr rfl
  intro σ _
  rw [show (σ : L →ₐ[k] L).restrictScalars k = (σ : L →ₐ[k] L) from
    AlgHom.ext fun _ ↦ rfl]
  rw [splitPointsMulEquiv_mapValue_apply hsplit (σ : L →ₐ[k] L) σ (fun a ↦ by simp),
    splitPointsMulEquiv_pointOfCocharacter, MonoidHom.ofIntDual_apply_apply, map_zpow]
  -- The restricted automorphism has the same underlying map on units.
  rfl

/-- The Galois norm of a cocharacter point is a prime unit if its parameter is an
algebraic integer dividing a power of the given prime. -/
theorem isPrimeUnit_galoisNorm_pointOfCocharacter_of_dvd_natCast_pow
    {L H : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    [CommRing H] [HopfAlgebra ℚ H] [Coalgebra.IsCocomm ℚ H]
    (hsplit : SplitsOver ℚ L H) (p : ℕ) [Fact p.Prime] {a : 𝓞 L} {n : ℕ}
    (ha : a ∣ (p : 𝓞 L) ^ n) (u : Lˣ) (hu : (u : L) = algebraMap (𝓞 L) L a)
    (ν : CocharacterGroup ℚ L H) :
    HopfAlgebra.IsPrimeUnit p (galoisNorm ℚ (pointOfCocharacter hsplit u (.ofAdd ν))) := by
  have hspan : Subcoalgebra.groupLikeSetSpan (R := L) (C := L ⊗[ℚ] H) Set.univ = ⊤ := by
    ext x
    have hs : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[ℚ] H))) = ⊤ :=
      hsplit
    simp [Subcoalgebra.mem_groupLikeSetSpan, hs]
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
    have hprod :
        ‖j (algebraMap (𝓞 L) L a)‖ * ‖j (algebraMap (𝓞 L) L b)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← map_mul, ← hb, map_pow, map_natCast, map_pow,
        map_natCast, norm_pow, hp, one_pow]
    -- The composed embedding evaluates the original parameter after conjugation.
    change ‖j (u : L)‖ = 1
    rw [hu]
    exact le_antisymm (hle a) (by nlinarith [hle b, norm_nonneg (j (algebraMap (𝓞 L) L a))])
  push_cast
  simp [norm_prod, norm_zpow, hnorm]

end TauCeti.MultiplicativeType
