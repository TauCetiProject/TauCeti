/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.CMField.SplitIdele
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# Residue reduction of integral norm-one ideles

For an extension `L / K` of number fields and a finite set `Q` of finite places of `L`, the
norm-one ideles of `L` with everywhere-integral finite part reduce to the product of the
residue-field unit groups at the places of `Q`.

For a CM field `L` over its maximal real subfield, this reduction is surjective as soon as `Q` is
disjoint from its complex conjugate. A character of the integral norm-one ideles is then a
product of uniquely determined residue characters exactly when it kills the kernel of the
reduction. Disjointness matters: at a conjugation-fixed place, or at a pair of conjugate places
both in `Q`, the reductions of a norm-one idele are not independent.

## Main definitions

* `TauCeti.GlobalNumberFields.normOneIntegralIdeles K L`: the norm-one ideles with
  everywhere-integral finite part.
* `TauCeti.GlobalNumberFields.normOneResidueReduction K L Q`: simultaneous reduction at the places
  of `Q`.

## Main results

* `TauCeti.GlobalNumberFields.normOneResidueReduction_surjective`: surjectivity at a set of places
  disjoint from its complex conjugate.
* `TauCeti.GlobalNumberFields.existsUnique_residueCharacter_iff`: the residue factorization of a
  character of the integral norm-one ideles.

## Provenance

Adapted from `New.integralU1 ∅`, `New.reduceU1` and `New.AutChar.exists_mem_tameChars` in
[grh-lean’s Hecke character basics at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/Basic.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC), following the earlier Tau Ceti port
TauCetiProject/TauCeti#49684 by sqrt-of-2.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The norm-one ideles whose finite part is everywhere integral, with no condition at the
infinite places. -/
noncomputable def normOneIntegralIdeles : Subgroup (normOneIdeles K L) :=
  (integralUnits (𝓞 L) L).comap
    ((IdeleGroup.toFiniteIdele (𝓞 L) L).comp (normOneIdeles K L).subtype)

/-- Simultaneous reduction of the integral norm-one ideles at the places of `Q`. -/
noncomputable def normOneResidueReduction (Q : Finset (HeightOneSpectrum (𝓞 L))) :
    normOneIntegralIdeles K L →*
      ((w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))ˣ) :=
  MonoidHom.pi fun w ↦ w.val.integralUnitsReduction.comp
    (((IdeleGroup.toFiniteIdele (𝓞 L) L).comp (normOneIdeles K L).subtype).subgroupComap _)

variable {K L}

/-- Membership in `normOneIntegralIdeles` only tests the finite part. -/
@[simp]
theorem mem_normOneIntegralIdeles {x : normOneIdeles K L} :
    x ∈ normOneIntegralIdeles K L ↔
      IdeleGroup.toFiniteIdele (𝓞 L) L x.val ∈ integralUnits (𝓞 L) L := (Iff.rfl)

/-- The coordinate of `normOneResidueReduction` at `w` is the local reduction at `w`. -/
@[simp]
theorem normOneResidueReduction_apply (Q : Finset (HeightOneSpectrum (𝓞 L)))
    (x : normOneIntegralIdeles K L) (w : Q) :
    normOneResidueReduction K L Q x w = w.val.integralUnitsReduction
      ⟨IdeleGroup.toFiniteIdele (𝓞 L) L x.val.val, mem_normOneIntegralIdeles.mp x.property⟩ :=
      (rfl)

section CM

variable [IsCMField L] {Q : Finset (HeightOneSpectrum (𝓞 L))}

/-- At a set of places disjoint from its complex conjugate, every tuple of residue-field units is
the reduction of an integral norm-one idele. -/
theorem normOneResidueReduction_surjective
    (hQ : Disjoint (Q : Set (HeightOneSpectrum (𝓞 L)))
      (complexConj L • (Q : Set (HeightOneSpectrum (𝓞 L))))) :
    Function.Surjective (normOneResidueReduction (maximalRealSubfield L) L Q) := by
  classical
  intro r
  have hlift (w : Q) : ∃ x, normOneResidueReduction (maximalRealSubfield L) L Q x =
      Pi.mulSingle w (r w) := by
    -- The conjugate of a place of `Q` is not in `Q`.
    have hc (v : HeightOneSpectrum (𝓞 L)) (hv : v ∈ Q) : v.conjPlace ∉ Q := fun h ↦
      Set.disjoint_left.mp hQ h <| by
        rw [show v.conjPlace = complexConj L • v from
          HeightOneSpectrum.ext (by rw [HeightOneSpectrum.asIdeal_conjPlace,
            HeightOneSpectrum.asIdeal_smul])]
        exact Set.smul_mem_smul_set hv
    have hw : w.val.conjPlace ≠ w.val := fun h ↦ hc _ w.property (by rw [h]; exact w.property)
    obtain ⟨z, hz, hs, hr⟩ := w.val.exists_unitary_integral_idele_reduction_eq hw (r w)
    have hfin : IdeleGroup.toFiniteIdele (𝓞 L) L (IdeleGroup.ofFiniteIdele (𝓞 L) L z) = z :=
      IdeleGroup.toFiniteIdele_ofFiniteIdele _ _ _
    let x : normOneIdeles (maximalRealSubfield L) L :=
      ⟨_, mem_normOneIdeles_iff.mpr
        (MonoidHom.mem_ker.mp (ofFiniteIdele_mem_ker_ideleNormMap (Unitary.mem_iff.mp hz).2))⟩
    refine ⟨⟨x, mem_normOneIntegralIdeles.mpr (hfin ▸ z.property)⟩, funext fun v ↦ ?_⟩
    rw [normOneResidueReduction_apply, show (⟨IdeleGroup.toFiniteIdele (𝓞 L) L x.val, _⟩ :
      integralUnits (𝓞 L) L) = z from Subtype.ext hfin]
    obtain rfl | hv := eq_or_ne v w
    · simpa using hr
    · rw [Pi.mulSingle_eq_of_ne hv]
      simpa using v.val.integralUnitsReduction_eq_of_unitsProj_eq z 1
        (hs _ (fun h ↦ hv (Subtype.ext h))
          fun h ↦ hc w.val w.property (by rw [← h]; exact v.property))
  choose x hx using hlift
  exact ⟨∏ w, x w, by rw [map_prod]; simp only [hx, Finset.univ_prod_mulSingle]⟩

/-- At a set of places disjoint from its complex conjugate, a character of the integral norm-one
ideles is a product of uniquely determined residue characters exactly when it kills the kernel of
the residue reduction. -/
theorem existsUnique_residueCharacter_iff {C : Type*} [CommMonoid C]
    (hQ : Disjoint (Q : Set (HeightOneSpectrum (𝓞 L)))
      (complexConj L • (Q : Set (HeightOneSpectrum (𝓞 L)))))
    (χ : normOneIntegralIdeles (maximalRealSubfield L) L →* C) :
    (∃! ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))ˣ →* C,
      ∀ x, χ x = ∏ w, ψ w (normOneResidueReduction (maximalRealSubfield L) L Q x w)) ↔
      (normOneResidueReduction (maximalRealSubfield L) L Q).ker ≤ χ.ker :=
  MonoidHom.existsUnique_forall_eq_prod_iff_ker_le χ _
    (normOneResidueReduction_surjective hQ)

end CM

end TauCeti.GlobalNumberFields
