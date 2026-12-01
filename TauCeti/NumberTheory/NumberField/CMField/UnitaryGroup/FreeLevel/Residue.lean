/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.GroupTheory.DoubleCoset.Reduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceKernel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.Topology.Algebra.Group.FiniteType
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Free residue levels on definite unitary groups

At an unramified place of odd residue characteristic, reduction of integral matrices is
faithful on each class stabilizer. In particular a level that is trivial at that place has
no stabilizer denominators in its class sums. This uses the torsion-free congruence kernel
(Serre's lemma), rather than a bound on the archimedean size of traces.

The application to chosen levels is the one in `New.Data.classAut_eq_bot_of_le_levelOf_chosenPlace`
in `New/UpperBound/Objects/LiftChains.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section

open IsDedekindDomain IsLocalRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The projection at any single finite place is faithful on the rational points of a framed
Hermitian space. -/
theorem injOn_proj_finiteRationalPoints (V : FramedHermitianSpace E s)
    (w : HeightOneSpectrum (𝓞 E)) :
    Set.InjOn (finiteAdelicUnitaryGroup.proj E ι w) V.finiteRationalPoints := by
  intro a ha b hb hab
  rw [V.finiteRationalPoints_def] at ha hb
  obtain ⟨γ, rfl⟩ := ha
  obtain ⟨δ, rfl⟩ := hb
  let f : 𝔸ᶠ[E] →+* w.adicCompletion E := FiniteAdeleRing.proj E w
  have hcomp : f.comp (algebraMap E 𝔸ᶠ[E]) = algebraMap E (w.adicCompletion E) :=
    RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, f, RingHom.coe_coe, FiniteAdeleRing.proj_apply]
      exact FiniteAdeleRing.algebraMap_apply (𝓞 E) E x w
  have hproj (α : unitaryGroupOf V.gram) : finiteAdelicUnitaryGroup.proj E ι w
      (V.finiteRationalEmbedding α) =
      GeneralLinearGroup.map f V.frame.2⁻¹ *
        GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) (α : GL ι E) *
        GeneralLinearGroup.map f V.frame.2 := by
    have he := finiteAdelicUnitaryGroup.proj_eq_map w (V.finiteRationalEmbedding α)
    rw [coe_finiteRationalEmbedding] at he
    rw [he]
    simp only [map_mul, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp]
    rw [hcomp]
  rw [hproj, hproj] at hab
  have hγδ : (γ : GL ι E) = δ :=
    GeneralLinearGroup.map_injective (algebraMap E (w.adicCompletion E)).injective
      (mul_left_cancel (mul_right_cancel hab))
  exact congrArg V.finiteRationalEmbedding (Subtype.ext hγδ)

/-- At an odd unramified place, reduction is injective on the stabilizer in integral level
coordinates. -/
theorem injective_residueProj_mackeySubgroup [CompactSpace (infiniteAdelicUnitaryGroup E s)]
    (V : FramedHermitianSpace E s) (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) {p : ℕ} [Fact p.Prime]
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp : Odd p)
    (hw : w.asIdeal.ramificationIdx ℤ = 1) :
    Function.Injective ((integralAdelicUnitaryGroup.residueProj E ι w).comp
      (mackeyToK g⁻¹ V.finiteRationalPoints (integralAdelicUnitaryGroup E ι))) := by
  let K := integralAdelicUnitaryGroup E ι
  let R := w.adicCompletionIntegers E
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)},
    (Ideal.span_singleton_prime hp0).mpr (Nat.prime_iff_prime_int.mp Fact.out),
    Ideal.span_singleton_eq_bot.not.mpr hp0⟩
  have : w.asIdeal.LiesOver v.asIdeal := inferInstanceAs (w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
  have hv := v.intValuation_singleton hp0 (rfl : v.asIdeal = Ideal.span {(p : ℤ)})
  have hval := v.intValuation_liesOver w (p : ℤ)
  rw [hw, pow_one, hv, map_natCast] at hval
  have hr : maximalIdeal R = Ideal.span {(p : R)} := by
    symm
    refine (w.span_singleton_eq_maximalIdeal_pow (e := 1) ?_).trans (pow_one _)
    have hc : algebraMap R (w.adicCompletion E) (p : R) =
        algebraMap E (w.adicCompletion E) (algebraMap (𝓞 E) E (p : 𝓞 E)) := by
      simp only [map_natCast]
    rw [hc, w.algebraMap_adicCompletion (K := E), Function.comp_apply,
      Algebra.algebraMap_self_apply, w.valuedAdicCompletion_eq_valuation',
      w.valuation_of_algebraMap, ← hval]
    rfl
  let : IsHausdorff (Ideal.span {(p : R)}) R :=
    hr ▸ inferInstanceAs (IsHausdorff (maximalIdeal R) R)
  have := GeneralLinearGroup.isMulTorsionFree_ker_map (n := ι) (k := 1) (Fact.out : p.Prime)
    (by simpa using (Nat.Prime.odd_iff (Fact.out : p.Prime)).mp hp)
    (IsSMulRegular.of_ne_zero (show (p : R) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    inferInstance (residue R) (by rw [pow_one, ker_residue, hr])
  let := V.finiteRationalPoints.finite_mackeySubgroup_of_isCompact K
    (isCompact_integralAdelicUnitaryGroup E ι) g
  let S := mackeySubgroup g⁻¹ V.finiteRationalPoints K
  have : Finite (S.subgroupOf K) := Nat.finite_of_card_ne_zero (by
    rw [natCard_mackeySubgroup_inv_subgroupOf]; exact Nat.card_pos.ne')
  let := Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe (H := S) mackeySubgroup_le_right).toEquiv
  let t := mackeyToK g⁻¹ V.finiteRationalPoints K
  have hρ : (GeneralLinearGroup.map R.subtype).comp
      ((integralAdelicUnitaryGroup.integralProj E ι w).comp t) =
      (finiteAdelicUnitaryGroup.proj E ι w).domRestrict _ := by
    refine MonoidHom.ext fun z ↦ ?_
    simpa only [MonoidHom.comp_apply, MonoidHom.domRestrict_apply, t, coe_mackeyToK_apply] using
      integralAdelicUnitaryGroup.map_subtype_integralProj w (t z)
  have hinj := injective_mackey_reduction_of_isMulTorsionFree_ker
    (V.injOn_proj_finiteRationalPoints w) hρ (GeneralLinearGroup.map (residue R))
    isMulTorsion_of_finite
  intro a b hab
  apply hinj
  simpa only [MonoidHom.comp_apply, integralAdelicUnitaryGroup.residueProj_apply, t] using hab

/-- A residue level whose allowed residue tuples are trivial at one odd unramified place is
free, as is every subgroup of it. -/
theorem mackeySubgroup_eq_bot_of_le_residueLevel [CompactSpace (infiniteAdelicUnitaryGroup E s)]
    (V : FramedHermitianSpace E s) {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ)
    {p : ℕ} [Fact p.Prime] [(w i).asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp : Odd p)
    (hw : (w i).asIdeal.ramificationIdx ℤ = 1)
    {H : Subgroup (∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E)))}
    (hH : ∀ a ∈ H, a i = 1) {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ residueLevel E ι w H) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g J V.finiteRationalPoints = ⊥ := by
  refine mackeySubgroup_eq_bot_of_le_ker
    (hJ.trans (residueLevel_le_integralAdelicUnitaryGroup E ι w H))
    (V.injective_residueProj_mackeySubgroup g (w i) hp hw) fun a ha ↦ ?_
  apply MonoidHom.mem_ker.mpr
  simpa only [integralAdelicUnitaryGroup.residuePi_apply] using
    hH _ (coe_mem_residueLevel_iff.mp (hJ ha))

end TauCeti.FramedHermitianSpace
