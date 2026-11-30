/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FreeLevel
import TauCeti.GroupTheory.DoubleCoset.Reduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Orders of class stabilizers at integral unitary levels

If the class stabilizer becomes trivial at a principal level, reduction modulo that ideal is
faithful on the integral class stabilizer. A sufficiently deep nonzero modulus therefore gives
one finite group order that clears all the stabilizer denominators in an integral-level class sum.
For a product of distinct primes one can use the product of the general linear groups over their
residue fields.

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

/-- If the stabilizer at the principal level of `I` is trivial, the stabilizer at any integral
level has order dividing the cardinality of the general linear group modulo the completed ideal. -/
theorem natCard_mackeySubgroup_dvd_card_GL_quotient_completedIdeal
    {signs : ι → ℤˣ} (V : FramedHermitianSpace E signs) {I : Ideal (𝓞 E)}
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (g : finiteAdelicUnitaryGroup E ι)
    (hfree : mackeySubgroup g (principalUnitaryLevel E ι I) V.finiteRationalPoints = ⊥) :
    Nat.card (mackeySubgroup g J V.finiteRationalPoints) ∣
      Nat.card (GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E ⧸
        FiniteAdeleRing.completedIdeal E I)) := by
  let e := (integralAdelicUnitaryGroupEquiv E ι).symm.toMonoidHom.comp (Subgroup.inclusion hJ)
  let q := GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk (FiniteAdeleRing.completedIdeal E I))
  let red := q.comp ((unitarySubgroup _).subtype.comp e)
  have hred : red.ker ≤ (principalUnitaryLevel E ι I).subgroupOf J := by
    intro k hk
    have hq : (e k : GL ι _) ∈ q.ker := MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hk)
    refine mem_principalUnitaryLevel_iff.mpr ⟨e k, ?_, ?_⟩
    · rw [← coe_integralAdelicUnitaryGroupEquiv]
      simp only [e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      rfl
    · exact (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mp hq
  have hinj := injective_mackey_reduction_of_eq_bot hred hfree
  rw [← natCard_mackeySubgroup_inv_subgroupOf V.finiteRationalPoints J g,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe mackeySubgroup_le_right).toEquiv]
  exact Subgroup.card_dvd_of_injective _ hinj

/-- If the norm of the intersection of a family of ideals exceeds the trace bound, the product
of their general linear group orders is a common multiple of the stabilizer orders. The ideals
need not be pairwise coprime: the quotient by their intersection embeds in the product of the
individual quotients. -/
theorem natCard_mackeySubgroup_dvd_prod_card_GL
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) {W : Type*} [Fintype W] (I : W → Ideal (𝓞 E))
    (hI : (2 * Fintype.card ι) ^ finrank ℚ E < Ideal.absNorm (⨅ w, I w))
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (g : finiteAdelicUnitaryGroup E ι) :
    Nat.card (mackeySubgroup g J V.finiteRationalPoints) ∣ ∏ w, Nat.card (GL ι (𝓞 E ⧸ I w)) := by
  have hne : (⨅ w, I w) ≠ ⊥ := fun h ↦ by simp [h, Ideal.absNorm_bot] at hI
  refine (V.natCard_mackeySubgroup_dvd_card_GL_quotient_completedIdeal hJ g
    (V.mackeySubgroup_eq_bot_of_le_principalUnitaryLevel hI le_rfl g)).trans ?_
  rw [← Nat.card_congr (GeneralLinearGroup.mapEquiv ι
    (FiniteAdeleRing.quotientEquivQuotientCompletedIdeal E hne)).toEquiv,
    ← Nat.card_pi, ← Nat.card_congr (GeneralLinearGroup.piEquiv _).toEquiv]
  exact Subgroup.card_dvd_of_injective _
    (GeneralLinearGroup.map_injective (Ideal.quotientInfToPiQuotient_inj I))

end TauCeti.FramedHermitianSpace
