/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.NumberField.CMField.SplitIdele

/-!
# Split tame reduction on the norm-one torus

At a finite set of places disjoint from its conjugate, the integral norm-one ideles reduce
onto the product of the residue-field unit groups. Thus a character trivial on the integral
congruence kernel has a unique tame residue expansion on these places. The disjointness
condition is important: at conjugate places the two reductions of a norm-one idele are not
independent.

The tame convention is that of `New.AutChar.HasWeight` and `New.AutChar.tameChars` in
lsernau/grh-lean (`72fead1`, `grh/src/Lib/ClassField/HeckeCharacter/Basic.lean`). The local
lifts used here are the split-place lifts of `exists_unitary_integral_idele_reduction_eq`.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing
open scoped AdeleGaloisAction NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {E : Type} [Field E] [NumberField E]

/-- Norm-one ideles with an everywhere-integral finite part, with no restriction at infinity. -/
noncomputable def cmNormOneIntegralIdeles (E : Type) [Field E] [NumberField E] :
    Subgroup (cmNormOneIdeles E) :=
  (integralUnits (𝓞 E) E).comap ((IdeleGroup.toFiniteIdele (𝓞 E) E).comp
    (cmNormOneIdeles E).subtype)

/-- Membership in the integral subgroup tests only the finite part of the idele. -/
@[simp]
theorem mem_cmNormOneIntegralIdeles {x : cmNormOneIdeles E} :
    x ∈ cmNormOneIntegralIdeles E ↔
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E := (Iff.rfl)

/-- Simultaneous reduction of the integral norm-one ideles at the places in `Q`. -/
noncomputable def cmNormOneResidueReduction (Q : Finset (HeightOneSpectrum (𝓞 E))) :
    cmNormOneIntegralIdeles E →*
      ((w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ) :=
  MonoidHom.pi fun w : Q ↦ w.val.integralUnitsReduction.comp
    (((IdeleGroup.toFiniteIdele (𝓞 E) E).comp ((cmNormOneIdeles E).subtype.comp
      (cmNormOneIntegralIdeles E).subtype)).codRestrict _ fun x ↦ x.property)

/-- The coordinate of simultaneous reduction at `w` is the ordinary local reduction at `w`. -/
@[simp]
theorem cmNormOneResidueReduction_apply (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (x : cmNormOneIntegralIdeles E) (w : Q) :
    cmNormOneResidueReduction Q x w = w.val.integralUnitsReduction
      ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val.val, mem_cmNormOneIntegralIdeles.mp x.property⟩ :=
  (rfl)

variable [IsCMField E]

/-- At places with no conjugate pair (including no conjugation-fixed place), every tuple of
residue-field units lifts to an integral norm-one idele. -/
theorem surjective_split_unitary_residue_reduction (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (hQ : ∀ w ∈ Q, w.conjPlace ∉ Q) : Function.Surjective (cmNormOneResidueReduction Q) := by
  classical
  intro r
  have hlift (w : Q) : ∃ x : cmNormOneIntegralIdeles E,
      cmNormOneResidueReduction Q x = Pi.mulSingle w (r w) := by
    have hw : w.val.conjPlace ≠ w.val := fun h ↦ hQ w.val w.property (h.symm ▸ w.property)
    obtain ⟨z, hz, hs, hr⟩ := w.val.exists_unitary_integral_idele_reduction_eq hw (r w)
    -- Extend by `1` at infinity; the finite unitary equation gives relative norm one.
    have hc : Units.map (finiteAdeleGaloisAction (maximalRealSubfield E) E (complexConj E) : _ →* _)
        (z : (𝔸ᶠ[E])ˣ) = star (z : (𝔸ᶠ[E])ˣ) := by
      apply Units.ext
      rw [Units.coe_map, Units.coe_star, ← finiteAdeleConj_apply, finiteAdeleConj_def]
      exact finiteAdeleGaloisAction_apply (maximalRealSubfield E) E (complexConj E) _
    have hn : IdeleGroup.ofFiniteIdele (𝓞 E) E z ∈ cmNormOneIdeles E := by
      rw [mem_cmNormOneIdeles_iff, ← ofFiniteIdele_map_finiteAdeleGaloisAction, hc, ← map_mul,
        (Unitary.mem_iff.mp hz).2, map_one]
    let x : cmNormOneIdeles E := ⟨_, hn⟩
    have hx : x ∈ cmNormOneIntegralIdeles E := by
      simp [x, z.property]
    have hfin : (⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val,
        mem_cmNormOneIntegralIdeles.mp hx⟩ : integralUnits (𝓞 E) E) = z := by
      exact Subtype.ext (IdeleGroup.toFiniteIdele_ofFiniteIdele _ _ _)
    refine ⟨⟨x, hx⟩, funext fun v ↦ ?_⟩
    rw [cmNormOneResidueReduction_apply, hfin]
    obtain rfl | hv := eq_or_ne v w
    · simpa using hr
    · rw [Pi.mulSingle_eq_of_ne hv]
      simpa using v.val.integralUnitsReduction_eq_of_unitsProj_eq z 1
        (hs _ (fun h ↦ hv (Subtype.ext h)) (fun h ↦ hQ _ w.property (h ▸ v.property)))
  choose x hx using hlift
  exact ⟨∏ w, x w, by rw [map_prod]; simp only [hx, Finset.univ_prod_mulSingle]⟩

/-- An integral norm-one character trivial on the congruence kernel at a conjugate-disjoint
set of places is a product of uniquely determined residue characters. Conversely, every
such product is trivial on the congruence kernel. -/
theorem existsUnique_residueCharacter_iff {C : Type*} [CommGroup C]
    (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (hQ : ∀ w ∈ Q, w.conjPlace ∉ Q) (χ : cmNormOneIntegralIdeles E →* C) :
    (∃! ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* C,
      ∀ x, χ x = ∏ w, ψ w (cmNormOneResidueReduction Q x w)) ↔
    (cmNormOneResidueReduction Q).ker ≤ χ.ker := by
  classical
  let R := cmNormOneResidueReduction Q
  have hR := surjective_split_unitary_residue_reduction Q hQ
  constructor
  · rintro ⟨ψ, hψ, _⟩ x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [hψ x, hx]
    simp
  · intro hχ
    let φ := R.liftOfSurjective hR ⟨χ, hχ⟩
    have hφ (x : cmNormOneIntegralIdeles E) : φ (R x) = χ x :=
      R.liftOfRightInverse_comp_apply _ _ _ x
    let ψ (w : Q) := φ.comp (MonoidHom.mulSingle _ w)
    refine ⟨ψ, fun x ↦ ?_, fun ψ' hψ' ↦ ?_⟩
    · calc
        χ x = φ (R x) := (hφ x).symm
        _ = φ (∏ w, Pi.mulSingle w (R x w)) := by rw [Finset.univ_prod_mulSingle]
        _ = ∏ w, ψ w (R x w) := map_prod _ _ _
    · funext w
      apply MonoidHom.ext
      intro u
      obtain ⟨x, hx⟩ := hR (Pi.mulSingle w u)
      have hx' := hψ' x
      rw [hx, Finset.prod_eq_single w (fun v _ hv ↦ by simp [Pi.mulSingle_eq_of_ne hv])
        (by simp), Pi.mulSingle_eq_same] at hx'
      simpa only [ψ, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, ← hx] using
        hx'.symm.trans (hφ x).symm

/-- At a fixed conjugate-disjoint modulus, the global norm-one character determines its tame
part. This does not identify presentations at different moduli. -/
theorem NormOneTameCharacter.toContinuousMonoidHom_injective
    {Q : Finset (HeightOneSpectrum (𝓞 E))} (hQ : ∀ w ∈ Q, w.conjPlace ∉ Q) :
    Function.Injective (NormOneTameCharacter.toContinuousMonoidHom (K := maximalRealSubfield E)
      (L := E) (Q := Q)) := by
  intro ξ η h
  let incl := ((cmNormOneIdeles E).subtype.comp (cmNormOneIntegralIdeles E).subtype).codRestrict
    (ideleNormMap (maximalRealSubfield E) E).toMonoidHom.ker fun x ↦
      MonoidHom.mem_ker.mpr (mem_cmNormOneIdeles_iff_ideleNormMap_eq_one.mp x.val.property)
  let χ := ξ.toContinuousMonoidHom.toMonoidHom.comp incl
  have hprofile (ζ : NormOneTameCharacter (maximalRealSubfield E) E Q)
      (hζ : ξ.toContinuousMonoidHom = ζ.toContinuousMonoidHom) (x : cmNormOneIntegralIdeles E) :
      χ x = ∏ w, ζ.residueCharacter w (cmNormOneResidueReduction Q x w) := by
    calc
      χ x = ζ.toContinuousMonoidHom (incl x) := DFunLike.congr_fun hζ (incl x)
      _ = _ := by
        simpa only [cmNormOneResidueReduction_apply, incl, MonoidHom.codRestrict_apply,
          MonoidHom.comp_apply, Subgroup.coe_subtype] using
          ζ.apply_integral (incl x) (mem_cmNormOneIntegralIdeles.mp x.property)
  have hker : (cmNormOneResidueReduction Q).ker ≤ χ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [hprofile ξ rfl x, hx]
    simp
  obtain ⟨_, _, hu⟩ := (existsUnique_residueCharacter_iff Q hQ χ).mpr hker
  exact NormOneTameCharacter.ext h ((hu _ (hprofile ξ rfl)).trans (hu _ (hprofile η h)).symm)

end TauCeti.GlobalNumberFields
