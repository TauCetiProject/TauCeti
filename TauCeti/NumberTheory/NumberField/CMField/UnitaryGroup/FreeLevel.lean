/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.ResidueDegree
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceKernel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.Ideal.CompletionRamification
import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Free unitary levels at an unramified place

In a definite framed Hermitian space the class stabilizers at integral level are finite.
An identity congruence at one place unramified above an odd rational prime then kills the
stabilizer: local reduction has torsion-free kernel and the local projection detects rational
matrices in any frame. This removes the stabilizer denominators from class-sum pairings.

The free-level criterion is the one used in `New.Data.classAut_eq_bot_of_le_levelOf_chosenPlace`
of `New/UpperBound/Objects/LiftChains.lean` in [grh-lean][short-proof]; here the proof uses
Minkowski's torsion-free congruence kernel at a single place instead of coefficient bounds.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem proj_eq_one_of_mem_principalUnitaryLevel_of_isOfFinOrder [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (hp : Odd (rationalPrimeBelow w))
    (he : w.asIdeal.ramificationIdx ℤ = 1) {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ principalUnitaryLevel E ι w.asIdeal) (ht : IsOfFinOrder k) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E w).toRingHom (k : GL ι 𝔸ᶠ[E]) = 1 := by
  obtain ⟨a, ha, hac⟩ := mem_principalUnitaryLevel_iff.mp hk
  let O := w.adicCompletionIntegers E
  let m : Ideal O := IsLocalRing.maximalIdeal O
  let r : GL ι O →* GL ι (O ⧸ m) := GeneralLinearGroup.map (Ideal.Quotient.mk m)
  let b : GL ι O := GeneralLinearGroup.map (FiniteAdeleRing.integralProj E w) a
  have hspan : Ideal.span {(rationalPrimeBelow w : O)} = m := by
    simpa only [he, pow_one] using w.span_rationalPrimeBelow_adicCompletionIntegers
  have hproj : (GeneralLinearGroup.map (FiniteAdeleRing.proj E w).toRingHom)
      (k : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype b := by
    rw [← ha]
    ext i j
    simp [b, FiniteAdeleRing.integralGL_apply]
  have hb : IsOfFinOrder b := by
    have hinj := GeneralLinearGroup.map_injective (n := ι)
      (f := (w.adicCompletionIntegers E).subtype) Subtype.val_injective
    apply hinj.isOfFinOrder_iff.mp
    rw [← hproj]
    exact ((GeneralLinearGroup.map (FiniteAdeleRing.proj E w).toRingHom).comp
      (finiteAdelicUnitaryGroup E ι).subtype).isOfFinOrder ht
  have hbr : b ∈ r.ker := by
    apply (GeneralLinearGroup.mem_ker_map_quotientMk_iff m).mpr
    intro i j
    have hval := FiniteAdeleRing.valued_le_of_mem_completedIdeal
      (v := w) (k := 1) (by rw [pow_one]) (hac i j)
    have hm : FiniteAdeleRing.integralProj E w
        ((a : Matrix ι ι _) i j - (1 : Matrix ι ι _) i j) ∈ m ^ 1 :=
      w.mem_maximalIdeal_pow_iff.mpr (by
        simpa only [FiniteAdeleRing.coe_integralProj_apply] using hval)
    let f := FiniteAdeleRing.integralProj (R := 𝓞 E) E w
    have h1 : f ((1 : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j) =
        (1 : Matrix ι ι O) i j :=
      congrFun (congrFun (Matrix.map_one (n := ι) f (map_zero f) (map_one f)) i) j
    rw [map_sub, h1, pow_one] at hm
    exact hm
  have : IsMulTorsionFree r.ker := GeneralLinearGroup.isMulTorsionFree_ker_map
    (prime_rationalPrimeBelow w) hp
    (IsSMulRegular.of_ne_zero (by exact_mod_cast (prime_rationalPrimeBelow w).ne_zero))
    (.of_isDomain _ (hspan.trans_ne (IsLocalRing.maximalIdeal.isMaximal O).ne_top)) _
    (by rw [Ideal.mk_ker, hspan])
  have hb1 : b = 1 := congrArg Subtype.val
    ((Function.Injective.isOfFinOrder_iff (f := r.ker.subtype) Subtype.val_injective).mp hb :
      IsOfFinOrder (⟨b, hbr⟩ : r.ker)).eq_one'
  rw [hproj, hb1, map_one]

namespace FramedHermitianSpace

variable [IsCMField E] {s : ι → ℤˣ}

/-- A class stabilizer is trivial if the level is contained in the identity congruence at one
place above an odd rational prime of ramification index one. No rank bound or residue-degree
condition is needed. Discreteness of the finite rational points holds in particular when the
archimedean unitary group is compact. -/
theorem mackeySubgroup_eq_bot_of_unramified (V : FramedHermitianSpace E s)
    [DiscreteTopology V.finiteRationalPoints] (w : HeightOneSpectrum (𝓞 E))
    (hp : Odd (rationalPrimeBelow w))
    (he : w.asIdeal.ramificationIdx ℤ = 1) {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : K ≤ principalUnitaryLevel E ι w.asIdeal) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g K V.finiteRationalPoints = ⊥ := by
  let H := mackeySubgroup g (integralAdelicUnitaryGroup E ι) V.finiteRationalPoints
  have : Finite H := V.finiteRationalPoints.finite_mackeySubgroup_of_isCompact _
    (isCompact_integralAdelicUnitaryGroup E ι) g
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨hxr, hxk⟩ := mem_mackeySubgroup_iff.mp hx
  have hk := hK hxk
  have hxh : x ∈ H := mem_mackeySubgroup_iff.mpr
    ⟨hxr, principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι w.asIdeal hk⟩
  have ht := H.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨x, hxh⟩ : H))
  have ht' : IsOfFinOrder (g⁻¹ * x * g) := by
    simpa [MulAut.conj_apply] using (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ht
  have hlocal := proj_eq_one_of_mem_principalUnitaryLevel_of_isOfFinOrder w hp he hk ht'
  let π : finiteAdelicUnitaryGroup E ι →* GL ι (w.adicCompletion E) :=
    (GeneralLinearGroup.map (FiniteAdeleRing.proj E w).toRingHom).comp
      (finiteAdelicUnitaryGroup E ι).subtype
  have hx1 : π x = 1 := by
    have h : π (g⁻¹ * x * g) = 1 := hlocal
    simp only [map_mul, map_inv] at h
    exact (conj_eq_one_iff (a := (π g)⁻¹)).mp (by simpa only [inv_inv] using h)
  obtain ⟨γ, hγ⟩ := V.mem_finiteRationalPoints_iff.mp hxr
  have hrat : GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) (γ : GL ι E) = 1 := by
    have h := hx1
    simp only [π, MonoidHom.comp_apply, Subgroup.coe_subtype, ← hγ, map_mul, map_inv] at h
    have hcomp : (FiniteAdeleRing.proj E w).toRingHom.comp (algebraMap E 𝔸ᶠ[E]) =
        algebraMap E (w.adicCompletion E) :=
      RingHom.ext fun y ↦ (FiniteAdeleRing.proj E w).commutes y
    rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp, hcomp] at h
    exact (conj_eq_one_iff (a := _⁻¹)).mp (by simpa only [inv_inv] using h)
  have hγ1 : γ = 1 := by
    apply Subtype.ext
    apply GeneralLinearGroup.map_injective (algebraMap E (w.adicCompletion E)).injective
    simpa using hrat
  have hxr' : x = V.finiteRationalEmbedding γ := Subtype.ext
    (hγ.symm.trans (V.coe_finiteRationalEmbedding γ).symm)
  rw [hxr', hγ1, map_one]

end FramedHermitianSpace

end TauCeti
