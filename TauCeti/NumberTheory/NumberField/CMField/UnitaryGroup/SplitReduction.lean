/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Simultaneous reduction at split places of a unitary group

At a set of split places disjoint from its conjugate, the integral matrices can be prescribed
independently. They extend to an integral finite adelic unitary matrix that is the identity
away from the selected pairs. In particular every tuple of invertible residue matrices is
realized by an element of the integral level group.

The lifting argument is the matrix analogue of Tau Ceti's
`IsDedekindDomain.HeightOneSpectrum.exists_unitary_integral_idele_reduction_eq` in
`TauCeti.NumberTheory.NumberField.CMField.SplitIdele`.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

open FiniteAdeleRing

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

private theorem proj_star_eq_one_of_conjPlace {a : GL ι 𝔸ᶠ[E]}
    {v : HeightOneSpectrum (𝓞 E)}
    (h : GeneralLinearGroup.map (proj E v.conjPlace).toRingHom a = 1) :
    GeneralLinearGroup.map (proj E v).toRingHom (star a) = 1 := by
  classical
  have hs (i j : ι) := congrArg (fun g : GL ι (v.conjPlace.adicCompletion E) ↦ g j i) h
  have hv : ∀ x, v.valuation E ((complexConj E).toRingEquiv x) =
      v.conjPlace.valuation E x := by
    intro x
    simpa only [HeightOneSpectrum.conjPlace_conjPlace, AlgEquiv.coe_toRingEquiv] using
      HeightOneSpectrum.valuation_conjPlace v.conjPlace x
  have hc := star_apply_eq_adicCompletionCongr hv
  apply GeneralLinearGroup.ext
  intro i j
  simp only [GeneralLinearGroup.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ContinuousAlgHom.coe_coe, proj_apply, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_apply] at hs ⊢
  rw [hc, hs i j]
  by_cases hji : j = i
  · simp [hji]
  · simp [hji, Ne.symm hji]

/-- Prescribe the integral components of a unitary matrix at a set of finite places disjoint
from its conjugate. At all places outside the set and its conjugate the matrix can be taken to
be the identity. -/
theorem exists_unitary_lift_split_components (S : Set (HeightOneSpectrum (𝓞 E)))
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (A : ∀ v : S, GL ι (v.val.adicCompletionIntegers E)) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      (∀ v : S, GeneralLinearGroup.map (proj E v.val).toRingHom
          ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
        GeneralLinearGroup.map (v.val.adicCompletionIntegers E).subtype (A v)) ∧
      ∀ v, v ∉ S → v.conjPlace ∉ S → GeneralLinearGroup.map (proj E v).toRingHom
        ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) = 1 := by
  classical
  let B (v : HeightOneSpectrum (𝓞 E)) : GL ι (v.adicCompletionIntegers E) :=
    if h : v ∈ S then A ⟨v, h⟩ else 1
  let b := (GeneralLinearGroup.piEquiv (fun v : HeightOneSpectrum (𝓞 E) ↦
    v.adicCompletionIntegers E)).symm B
  let f : (∀ v : HeightOneSpectrum (𝓞 E), v.adicCompletionIntegers E) →+*
      integralAdeles (𝓞 E) E :=
    (integralEmbedding (R := 𝓞 E) (K := E)).toRingHom.codRestrict _ fun x ↦
      mem_integralAdeles.mpr fun v ↦ by simp
  let u := GeneralLinearGroup.map f b
  let a := integralGL E ι u
  have ha (v : HeightOneSpectrum (𝓞 E)) : GeneralLinearGroup.map (proj E v).toRingHom a =
      GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype (B v) := by
    have hb := congrFun ((GeneralLinearGroup.piEquiv _).apply_symm_apply B) v
    rw [GeneralLinearGroup.piEquiv_apply_eq_map_eval] at hb
    apply GeneralLinearGroup.ext
    intro i j
    have hb' : b i j v = B v i j := by
      simpa only [GeneralLinearGroup.map_apply, Pi.evalRingHom_apply] using
        congrArg (fun g : GL ι (v.adicCompletionIntegers E) ↦ g i j) hb
    simp [a, u, f, GeneralLinearGroup.map_apply, proj_apply, hb']
  have hzero (v : HeightOneSpectrum (𝓞 E)) (hv : v ∉ S) :
      GeneralLinearGroup.map (proj E v).toRingHom a = 1 := by
    rw [ha v]
    simp only [B, dite_eq_right hv, map_one]
  let z := u * (star u)⁻¹
  have hz : integralGL E ι z = a * (star a)⁻¹ := by simp [z, a, integralGL_star]
  have hstar (v : HeightOneSpectrum (𝓞 E)) (hv : v.conjPlace ∉ S) :
      GeneralLinearGroup.map (proj E v).toRingHom (star a) = 1 :=
    proj_star_eq_one_of_conjPlace (hzero _ hv)
  have hcomm : Commute a (star a) := by
    apply FiniteAdeleRing.generalLinearGroup_ext
    intro v
    rw [map_mul, map_mul]
    by_cases hv : v ∈ S
    · rw [hstar v (hS v hv), mul_one, one_mul]
    · rw [hzero v hv, one_mul, mul_one]
  have hzU : z ∈ unitarySubgroup (GL ι (integralAdeles (𝓞 E) E)) := by
    apply integralGL_mem_finiteAdelicUnitaryGroup_iff.mp
    rw [hz, finiteAdelicUnitaryGroup, mem_unitarySubgroup_iff]
    exact (Unitary.mul_inv_mem_iff a (star a)).mpr (by simpa using hcomm.eq.symm)
  refine ⟨integralAdelicUnitaryGroupEquiv E ι ⟨z, hzU⟩, ?_, ?_⟩
  · intro v
    rw [coe_integralAdelicUnitaryGroupEquiv, hz, map_mul, map_inv,
      hstar v.val (hS v.val v.property), inv_one, mul_one, ha v.val]
    simp only [B, dite_eq_left v.property]
  · intro v hv hvc
    rw [coe_integralAdelicUnitaryGroupEquiv, hz, map_mul, map_inv,
      hzero v hv, hstar v hvc, inv_one, mul_one]

/-- Any tuple of invertible residue matrices on the selected side of split conjugate pairs
lifts to an integral adelic unitary matrix. The local lifts are invertible over the completed
integer rings, and the adelic lift is the identity away from the selected pairs. -/
theorem exists_unitary_lift_split_residues (S : Set (HeightOneSpectrum (𝓞 E)))
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (A : ∀ v : S, GL ι (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      (∀ v : S, ∃ b : GL ι (v.val.adicCompletionIntegers E),
        GeneralLinearGroup.map (IsLocalRing.residue _) b = A v ∧
        GeneralLinearGroup.map (v.val.adicCompletionIntegers E).subtype b =
          GeneralLinearGroup.map (proj E v.val).toRingHom
            ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E])) ∧
      ∀ v, v ∉ S → v.conjPlace ∉ S → GeneralLinearGroup.map (proj E v).toRingHom
        ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) = 1 := by
  choose B hB using fun v ↦ GeneralLinearGroup.map_surjective (IsLocalRing.residue _)
    IsLocalRing.residue_surjective (A v)
  obtain ⟨g, hg, hout⟩ := exists_unitary_lift_split_components S hS B
  exact ⟨g, fun v ↦ ⟨B v, hB v, (hg v).symm⟩, hout⟩

end TauCeti
