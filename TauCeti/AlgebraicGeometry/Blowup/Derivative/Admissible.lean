/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Derivative
public import TauCeti.AlgebraicGeometry.Blowup.Smooth.Center
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.Quotient
import TauCeti.RingTheory.Ideal.AssociatedGraded.Domain
import TauCeti.AlgebraicGeometry.IdealSheaf.Regular.Stalk

/-!
# Exceptional divisibility along smooth centers

The order threshold along a smooth center implies containment in the corresponding power
of its ideal. This supplies the divisibility required for the controlled transform.
-/

public section

open CategoryTheory IsLocalRing TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {k : Type u} [Field k]

/-- If every point of a smooth center has order at least `n` for `I`, then `I` is contained
scheme-theoretically in the `n`th power of the ideal of that center. -/
theorem le_pow_of_support_subset_cosupport {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [Smooth f] (P I : X.IdealSheafData) [Smooth (P.subschemeι ≫ f)] (n : ℕ)
    (hP : (P.support : Set X) ⊆ I.cosupport n) : I ≤ P ^ n := by
  refine le_iff_forall_stalkIdeal_le.mpr fun x ↦ ?_
  rw [P.stalkIdeal_pow]
  by_cases hx : x ∈ P.support
  · let R := X.presheaf.stalk x
    let J := P.stalkIdeal x
    have : IsRegularLocalRing R := isRegularLocalRing_stalk_of_smooth f x
    have hQR : IsRegularLocalRing (R ⧸ J) :=
      P.isRegularLocalRing_quotient_stalkIdeal_of_smooth f hx
    have : IsDomain (R ⧸ J) := TauCeti.IsRegularLocalRing.isDomain
    have hp : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
    let p : Spec R := ⟨J, hp⟩
    obtain ⟨rs, hrs, hr⟩ := Ideal.exists_isRegular_ofList_eq_of_isRegularLocalRing_quotient J
    have : NoZeroDivisors J.AssociatedGraded :=
      hr.toIsWeaklyRegular.noZeroDivisors_associatedGraded hrs
    let ψ := X.fromSpecStalk x
    let S := Localization.AtPrime J
    let e := (Spec.stalkIso R p).symm.commRingCatIsoToRingEquiv
    have hmax : (J.map (algebraMap R S)).map e.toRingHom =
        maximalIdeal ((Spec R).presheaf.stalk p) := by
      rw [Localization.AtPrime.map_eq_maximalIdeal]
      exact map_ringEquiv_maximalIdeal e
    have hψ : (P.comap ψ).stalkIdeal p = maximalIdeal ((Spec R).presheaf.stalk p) :=
      (P.stalkIdeal_comap_fromSpecStalk x p).trans hmax
    have h1' := ((P.comap ψ).natCast_le_stalkOrder_iff p 1).2 (by rw [pow_one, hψ])
    have h1 : (1 : ℕ∞) ≤ (P.comap ψ).stalkOrder p := by simpa only [Nat.cast_one] using h1'
    have hpX : ψ p ∈ P.support := by
      have hpZ := ((P.comap ψ).one_le_stalkOrder_iff p).mp h1
      rwa [support_comap] at hpZ
    have ho : (n : ℕ∞) ≤ (I.comap ψ).stalkOrder p := by
      rw [I.stalkOrder_comap_of_isIso_stalkMap ψ p]
      exact (I.mem_cosupport_iff n (ψ p)).mp (hP hpX)
    have hpow : ((J ^ n).map (algebraMap R S)).map e.toRingHom =
        maximalIdeal ((Spec R).presheaf.stalk p) ^ n := by
      rw [Ideal.map_pow, Ideal.map_pow, hmax]
    have hl : ((I.stalkIdeal x).map (algebraMap R S)).map e.toRingHom ≤
        ((J ^ n).map (algebraMap R S)).map e.toRingHom := by
      have hSrc : (I.comap ψ).stalkIdeal p =
          ((I.stalkIdeal x).map (algebraMap R S)).map e.toRingHom :=
        I.stalkIdeal_comap_fromSpecStalk x p
      rw [hpow, ← hSrc]
      exact ((I.comap ψ).natCast_le_stalkOrder_iff p n).mp ho
    have hinv (L : Ideal S) : (L.map e.toRingHom).map e.symm.toRingHom = L := by
      have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id S :=
        RingHom.ext fun r ↦ e.symm_apply_apply r
      rw [Ideal.map_map, he, Ideal.map_id]
    have hl' := Ideal.map_mono (f := e.symm.toRingHom) hl
    rw [hinv, hinv] at hl'
    have hle := Ideal.map_le_iff_le_comap.mp hl'
    rw [J.comap_map_pow_eq_of_isLocalization (M := J.primeCompl) (fun _ ha ↦ ha) n] at hle
    exact hle
  · rw [P.stalkIdeal_eq_top_of_notMem_support hx, Ideal.top_pow]
    exact le_top

end AlgebraicGeometry.Scheme.IdealSheafData
