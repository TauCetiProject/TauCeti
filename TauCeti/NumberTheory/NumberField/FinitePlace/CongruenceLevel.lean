/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.NumberTheory.NumberField.ResidueDegree
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceKernel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.Ideal.CompletionRamification

/-!
# Torsion in principal levels at a finite place

At a place above an odd rational prime, an element of finite order in the principal level of
the place to its ramification index projects to the identity. This is the local
Minkowski congruence-kernel theorem applied to reduction modulo the rational prime.
-/

public section

open Matrix NumberField TauCeti
open scoped NumberField.AdeleRing

namespace IsDedekindDomain.FiniteAdeleRing

/-- The completed ideal projects onto the extension of the original ideal to the local
integer ring. -/
theorem map_completedIdeal_integralProj {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (w : HeightOneSpectrum R) (I : Ideal R) :
    (completedIdeal K I).map (integralProj K w) =
      I.map (algebraMap R (w.adicCompletionIntegers K)) := by
  have hcomp : (integralProj K w).comp (algebraMap R (integralAdeles R K)) =
      algebraMap R (w.adicCompletionIntegers K) := by
    refine RingHom.ext fun x ↦ Subtype.val_injective ?_
    rw [RingHom.comp_apply, coe_integralProj_apply]
    exact w.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers x
  rw [completedIdeal_def, Ideal.map_map, hcomp]

private theorem map_mem_ker_quotientMk {R S ι : Type*} [CommRing R] [CommRing S]
    [Fintype ι] [DecidableEq ι] (f : R →+* S) {I : Ideal R} {J : Ideal S}
    (hle : I.map f ≤ J) {a : GL ι R} (ha : a ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker) :
    GeneralLinearGroup.map f a ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk J)).ker := by
  let q := Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hle)
  have hq : q.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp f :=
    Ideal.quotientMap_comp_mk _
  rw [MonoidHom.mem_ker] at ha ⊢
  rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp, ← hq, GeneralLinearGroup.map_comp,
    MonoidHom.comp_apply, ha, map_one]

private theorem map_proj_integralGL {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Fintype ι] [DecidableEq ι]
    (w : HeightOneSpectrum R) (a : GL ι (integralAdeles R K)) :
    GeneralLinearGroup.map (proj K w).toRingHom (integralGL K ι a) =
      GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype
        (GeneralLinearGroup.map (integralProj K w) a) := by
  have hcomp : (proj K w).toRingHom.comp (integralAdeles R K).val.toRingHom =
      (w.adicCompletionIntegers K).subtype.comp (integralProj K w) := by
    refine RingHom.ext fun x ↦ ?_
    change proj K w (x : FiniteAdeleRing R K) = (integralProj K w x : w.adicCompletion K)
    rw [proj_apply, coe_integralProj_apply]
  simpa only [integralGL_def, GeneralLinearGroup.map_comp, MonoidHom.comp_apply] using
    congrArg (fun e ↦ GeneralLinearGroup.map e a) hcomp

private theorem eq_one_of_mem_ker_rationalPrime {E ι : Type*} [Field E] [NumberField E]
    [Fintype ι] [DecidableEq ι] (w : HeightOneSpectrum (𝓞 E)) (hp : Odd (rationalPrimeBelow w))
    {b : GL ι (w.adicCompletionIntegers E)}
    (hb : b ∈ (GeneralLinearGroup.map
      (Ideal.Quotient.mk (Ideal.span {(rationalPrimeBelow w : w.adicCompletionIntegers E)}))).ker)
    (ht : IsOfFinOrder b) : b = 1 := by
  let O := w.adicCompletionIntegers E
  let m : Ideal O := Ideal.span {(rationalPrimeBelow w : O)}
  have hm_ne : m ≠ ⊤ := by
    rw [show m = _ from w.span_rationalPrimeBelow_adicCompletionIntegers]
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal O).ne_top
      (Ideal.pow_le_self (w.asIdeal.ramificationIdx_pos ℤ).ne')
  let r := GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk m)
  have : IsMulTorsionFree r.ker :=
    GeneralLinearGroup.isMulTorsionFree_ker_map (prime_rationalPrimeBelow w) hp
      (.of_ne_zero (Nat.cast_ne_zero.mpr (prime_rationalPrimeBelow w).ne_zero))
      (.of_isDomain _ hm_ne) _ (by rw [Ideal.mk_ker])
  have ht' : IsOfFinOrder (⟨b, hb⟩ : r.ker) :=
    (Function.Injective.isOfFinOrder_iff (f := r.ker.subtype) Subtype.val_injective).mp ht
  exact congrArg Subtype.val ht'.eq_one'

/-- At a place `w` over an odd rational prime, a finite-order matrix in the principal level of
`w` to its ramification index projects to `1` in `GL` over the completion at `w`. -/
theorem proj_eq_one_of_mem_principalLevel_of_isOfFinOrder {E : Type*} [Field E] [NumberField E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : HeightOneSpectrum (𝓞 E))
    (hp : Odd (rationalPrimeBelow w)) {k : GL ι 𝔸ᶠ[E]}
    (hk : k ∈ principalLevel E ι (w.asIdeal ^ w.asIdeal.ramificationIdx ℤ))
    (ht : IsOfFinOrder k) : GeneralLinearGroup.map (proj E w).toRingHom k = 1 := by
  rw [principalLevel_eq_map_ker, Subgroup.mem_map] at hk
  obtain ⟨a, ha, rfl⟩ := hk
  let O := w.adicCompletionIntegers E
  let m : Ideal O := Ideal.span {(rationalPrimeBelow w : O)}
  let f := integralProj E w
  let b := GeneralLinearGroup.map f a
  have hproj : GeneralLinearGroup.map (proj E w).toRingHom (integralGL E ι a) =
      GeneralLinearGroup.map O.subtype b := map_proj_integralGL w a
  have hb : IsOfFinOrder b := by
    have hinj := GeneralLinearGroup.map_injective (n := ι) (f := O.subtype) Subtype.val_injective
    apply hinj.isOfFinOrder_iff.mp
    rw [← hproj]
    exact (GeneralLinearGroup.map (proj E w).toRingHom).isOfFinOrder ht
  have hm : m = IsLocalRing.maximalIdeal O ^ w.asIdeal.ramificationIdx ℤ :=
    w.span_rationalPrimeBelow_adicCompletionIntegers
  let I := completedIdeal E (w.asIdeal ^ w.asIdeal.ramificationIdx ℤ)
  have hmap : I.map f = m := by
    dsimp only [I, f]
    rw [map_completedIdeal_integralProj, hm, Ideal.map_pow, w.map_asIdeal_adicCompletionIntegers]
  have hbr : b ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk m)).ker :=
    map_mem_ker_quotientMk f hmap.le ha
  rw [hproj, eq_one_of_mem_ker_rationalPrime w hp hbr hb, map_one]

end IsDedekindDomain.FiniteAdeleRing
