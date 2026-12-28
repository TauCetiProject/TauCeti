/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.AwayFromLevel

import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Hecke operators on images of residue group algebra elements

At split, pairwise nonconjugate places, an element of the product of the residue general
linear groups has an integral lift supported on just those places and their conjugates.
A spherical operator supported away from these pairs therefore commutes with the residue
action on the principal level. In particular it acts on the image of a good-label idempotent,
so traces on these images can be compared using the same simultaneous Hecke algebra.

This is the commutation and restriction in `New.Data.commute_heckeAlgebra_principalRep` and
`New.Data.heckeOnGood` in `New/Spanning/Multiplicities/HeckeEigensystems.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open IsDedekindDomain IsLocalRing Matrix NumberField NumberField.IsCMField Representation

namespace TauCeti

open finiteAdelicUnitaryGroup integralAdelicUnitaryGroup

variable {E I σ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype I] [DecidableEq I]
  {w : σ → HeightOneSpectrum (𝓞 E)}
  {R κ : Type*} [CommRing R] {V : κ → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module R (V i)] (ρ : ∀ i, Representation R (finiteAdelicUnitaryGroup E I) (V i)) {j : κ}
  (τ : Representation R (∀ i, GL I (ResidueField ((w i).adicCompletionIntegers E)))
    (invariants ((ρ j).comp (residueLevel E I w ⊥).subtype)))
  (hτ : ∀ (g : integralAdelicUnitaryGroup E I),
    (g : finiteAdelicUnitaryGroup E I) ∈ supportedOn E I (⋃ i, {w i, (w i).conjPlace}) →
    ∀ v : invariants ((ρ j).comp (residueLevel E I w ⊥).subtype),
    (τ (residuePi E I w g) v : V j) = ρ j (g : finiteAdelicUnitaryGroup E I) v)
  (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)

include hτ hw hconj in
/-- The simultaneous Hecke operators supported off the chosen conjugate pairs commute on
principal-level vectors with the residue group algebra action. The latter is identified by its
values on integral lifts supported on those pairs. -/
theorem commute_heckeAlgebraAwayFromLevel_residue_asAlgebraHom
    (T : (residueLevel E I w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E I (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ)
    (e : MonoidAlgebra R (∀ i, GL I (ResidueField ((w i).adicCompletionIntegers E)))) :
    Commute (T.val j) (τ.asAlgebraHom e) := by
  obtain ⟨a, ha⟩ := Subgroup.mem_heckeAlgebraAwayFromLevel_iff.mp T.property
  rw [← ha j]
  apply commute_asAlgebraHom_of_forall_commute τ
  intro s
  obtain ⟨g, hg, rfl⟩ := exists_mem_supportedOn_residuePi_eq hw hconj s
  have hpres : ∀ v ∈ invariants ((ρ j).comp (residueLevel E I w ⊥).subtype),
      ρ j (g : finiteAdelicUnitaryGroup E I) v ∈
        invariants ((ρ j).comp (residueLevel E I w ⊥).subtype) := by
    intro v hv
    rw [← hτ g hg ⟨v, hv⟩]
    exact (τ (residuePi E I w g) ⟨v, hv⟩).property
  have hact : (ρ j (g : finiteAdelicUnitaryGroup E I)).restrict hpres = τ (residuePi E I w g) :=
    LinearMap.ext fun v ↦ Subtype.ext (hτ g hg v).symm
  rw [← hact]
  refine ((ρ j).commute_restrict_sphericalAction hpres (fun d ↦ ?_) a).symm
  exact (commute_of_mem_supportedOn_of_disjoint disjoint_compl_right hg d.property).map (ρ j)

include hτ hw hconj in
/-- The image of a residue group algebra element is stable under the simultaneous Hecke algebra
away from the chosen places. -/
theorem heckeAlgebraAwayFromLevel_apply_mem_range
    (e : MonoidAlgebra R (∀ i, GL I (ResidueField ((w i).adicCompletionIntegers E))))
    (T : (residueLevel E I w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E I (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ)
    {y : invariants ((ρ j).comp (residueLevel E I w ⊥).subtype)}
    (hy : y ∈ LinearMap.range (τ.asAlgebraHom e)) :
    T.val j y ∈ LinearMap.range (τ.asAlgebraHom e) := by
  obtain ⟨v, rfl⟩ := hy
  rw [(commute_heckeAlgebraAwayFromLevel_residue_asAlgebraHom ρ τ hτ hw hconj T e).apply_apply]
  exact LinearMap.mem_range_self _ _

/-- The restriction of the simultaneous Hecke algebra to the image of a residue group algebra
element on one of the level spaces. For a good-label idempotent, this acts on the good forms. -/
noncomputable def heckeAlgebraAwayFromLevelOnResidueImage
    (e : MonoidAlgebra R (∀ i, GL I (ResidueField ((w i).adicCompletionIntegers E)))) :
    (residueLevel E I w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E I (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ →ₐ[R]
      Module.End R (LinearMap.range (τ.asAlgebraHom e)) :=
  ((Pi.evalAlgHom R (fun i ↦ Module.End R
    (invariants ((ρ i).comp (residueLevel E I w ⊥).subtype))) j).comp
    ((residueLevel E I w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E I (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ).val).restrictEnd
    (LinearMap.range (τ.asAlgebraHom e)) fun T _ hx ↦ by
      simp only [AlgHom.comp_apply, Pi.evalAlgHom_apply, Subalgebra.val_apply]
      exact heckeAlgebraAwayFromLevel_apply_mem_range ρ τ hτ hw hconj e T hx

/-- The Hecke action on the image agrees with the action on the ambient level space. -/
@[simp] theorem coe_heckeAlgebraAwayFromLevelOnResidueImage_apply
    (e : MonoidAlgebra R (∀ i, GL I (ResidueField ((w i).adicCompletionIntegers E))))
    (T : (residueLevel E I w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E I (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ)
    (v : LinearMap.range (τ.asAlgebraHom e)) :
    (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T v :
      invariants ((ρ j).comp (residueLevel E I w ⊥).subtype)) = T.val j v := by
  simp only [heckeAlgebraAwayFromLevelOnResidueImage, AlgHom.coe_restrictEnd_apply,
    AlgHom.comp_apply, Pi.evalAlgHom_apply, Subalgebra.val_apply]

end TauCeti
