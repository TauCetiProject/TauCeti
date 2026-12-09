/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FreeLevel.Basic
import TauCeti.GroupTheory.DoubleCoset.Reduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Orders of class stabilizers at integral unitary levels

If the class stabilizer becomes trivial at a principal level, reduction modulo that ideal is
faithful on the integral class stabilizer. For a positive-definite framed Hermitian space, a
nonzero modulus whose norm exceeds the trace bound therefore gives one finite group order that
clears all the stabilizer denominators in an integral-level class sum. For a product of distinct
primes one can use the product of the general linear group orders over their residue fields.

The reduction argument follows Minkowski's congruence method and the calculation of
`New.Data.card_classAut_dvd_chosenGroupOrder` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section

open IsDedekindDomain Matrix NumberField Module
open scoped BigOperators NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the stabilizer at the principal level of `I` is trivial, `Nat.card` of the stabilizer at
any integral level divides `Nat.card` of the general linear group modulo the completed ideal.
For `I ≠ ⊥` the reduction group and the stabilizer are finite, so this is divisibility of group
orders. At `I = ⊥` the statement uses the `Nat.card` convention that infinite types have card `0`.
-/
theorem natCard_mackeySubgroup_dvd_card_GL_quotient_completedIdeal
    {signs : ι → ℤˣ} (V : FramedHermitianSpace E signs) {I : Ideal (𝓞 E)}
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (g : finiteAdelicUnitaryGroup E ι)
    (hfree : mackeySubgroup g (principalUnitaryLevel E ι I) V.finiteRationalPoints = ⊥) :
    Nat.card (mackeySubgroup g J V.finiteRationalPoints) ∣
      Nat.card (GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E ⧸
        FiniteAdeleRing.completedIdeal E I)) := by
  let red := (integralAdelicUnitaryReduction E ι I).comp (Subgroup.inclusion hJ)
  have hker : red.ker = (principalUnitaryLevel E ι I).subgroupOf J := by
    dsimp only [red]
    rw [← MonoidHom.comap_ker, ker_integralAdelicUnitaryReduction,
      Subgroup.comap_inclusion_subgroupOf]
  exact natCard_mackeySubgroup_dvd_of_injective
    (injective_mackey_reduction_of_eq_bot hker.le hfree)

/-- If the stabilizer is trivial at the principal level of the nonzero intersection of a family
of ideals, its order at any integral level divides the product of the general linear group orders
modulo the individual ideals. The ideals need not be pairwise coprime. -/
theorem natCard_mackeySubgroup_dvd_prod_card_GL_of_eq_bot
    {signs : ι → ℤˣ} (V : FramedHermitianSpace E signs) {W : Type*} [Fintype W]
    (I : W → Ideal (𝓞 E)) (hne : (⨅ w, I w) ≠ ⊥)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (g : finiteAdelicUnitaryGroup E ι)
    (hfree : mackeySubgroup g (principalUnitaryLevel E ι (⨅ w, I w)) V.finiteRationalPoints = ⊥) :
    Nat.card (mackeySubgroup g J V.finiteRationalPoints) ∣ ∏ w, Nat.card (GL ι (𝓞 E ⧸ I w)) := by
  refine (V.natCard_mackeySubgroup_dvd_card_GL_quotient_completedIdeal hJ g hfree).trans ?_
  rw [← Nat.card_congr (GeneralLinearGroup.mapEquiv ι
    (FiniteAdeleRing.quotientEquivQuotientCompletedIdeal E hne)).toEquiv,
    ← Nat.card_pi, ← Nat.card_congr (GeneralLinearGroup.piEquiv _).toEquiv]
  exact Subgroup.card_dvd_of_injective _
    (GeneralLinearGroup.map_injective (Ideal.quotientInfToPiQuotient_inj I))

/-- For a positive-definite framed Hermitian space, if the norm of the intersection of a family
of ideals exceeds the trace bound, the product of their general linear group orders is a common
multiple of the stabilizer orders at every integral level. The ideals may repeat. -/
theorem natCard_mackeySubgroup_dvd_prod_card_GL
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) {W : Type*} [Fintype W] (I : W → Ideal (𝓞 E))
    (hI : (2 * Fintype.card ι) ^ finrank ℚ E < Ideal.absNorm (⨅ w, I w))
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (g : finiteAdelicUnitaryGroup E ι) :
    Nat.card (mackeySubgroup g J V.finiteRationalPoints) ∣ ∏ w, Nat.card (GL ι (𝓞 E ⧸ I w)) := by
  have hne : (⨅ w, I w) ≠ ⊥ := fun h ↦ by simp [h, Ideal.absNorm_bot] at hI
  exact V.natCard_mackeySubgroup_dvd_prod_card_GL_of_eq_bot I hne hJ g
    (V.mackeySubgroup_eq_bot_of_le_principalUnitaryLevel hI le_rfl g)

end TauCeti.FramedHermitianSpace
