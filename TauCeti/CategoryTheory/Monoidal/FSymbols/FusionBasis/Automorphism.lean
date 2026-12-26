/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Coboundary
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Extraction
import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# Fusion bases, automorphisms of the family and coboundaries

A fusion basis `φ` of a family of objects `S` is changed by automorphisms of the objects `S a`
(`TauCeti.FusionBasis.congrIso`) and by normalized gauges. This file compares the two changes. The
endomorphisms of each `S a` are scalars, because the fusion space `S u ⊗ S a ⟶ S a` is free of rank
one. So automorphisms of the objects are given by a family of units, written `(η a)⁻¹`. If they
keep the identification of the tensor unit, then `η u = 1` and they change `φ` by the coboundary of
`η` (`TauCeti.FusionRules.gaugeGroup.coboundary`). Other gauges do not come from automorphisms.

## Main results

* `TauCeti.FusionBasis.congrIso_eq_coboundary_smul`: transport of a fusion basis along the
  automorphisms `(η a)⁻¹` of the objects is the gauge transformation by the coboundary of `η`.
* `TauCeti.FusionBasis.exists_congrIso_eq_smul_iff`: the coboundaries are exactly the gauges that
  come from automorphisms of the objects.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, eq. (242), p. 90.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u v w z

namespace TauCeti.FusionBasis

variable {ι : Type u} {R : Type v} [CommSemiring R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C]
  {S : ι → C} (φ : FusionBasis R S N)

/-- **Coboundaries come from scalar automorphisms of the family.** Transport of a fusion basis
along the automorphisms `(η a)⁻¹` of the objects `S a`, where `η N.unit = 1`, is the gauge
transformation by the coboundary of `η`. -/
theorem congrIso_eq_coboundary_smul (η : (Pi.evalMonoidHom (fun _ : ι ↦ Rˣ) N.unit).ker)
    (e : ∀ a, S a ≅ S a) (he : ∀ a, (e a).inv = (η.val a : R) • 𝟙 (S a)) :
    φ.congrIso e = FusionRules.gaugeGroup.coboundary η • φ := by
  have he' (a : ι) : (e a).hom = (((η.val a)⁻¹ : Rˣ) : R) • 𝟙 (S a) := by
    rw [← cancel_mono (e a).inv, Iso.hom_inv_id, he, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, smul_smul, Units.mul_inv, one_smul]
  refine FusionBasis.ext (Iso.ext ?_) (funext fun a ↦ funext fun b ↦ funext fun c ↦
    Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  · have hη : η.val N.unit = 1 := η.property
    rw [congrIso_unitIso, smul_unitIso, Iso.trans_hom, he', hη, inv_one, Units.val_one, one_smul,
      Category.comp_id]
  · simp only [congrIso_basis, smul_basis, FusionRules.gaugeGroup.coboundary_val_apply, he, he',
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply, ite_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Units.val_mul, smul_tensorHom,
      tensorHom_smul, id_tensorHom_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id, smul_smul]
    congr 1
    ring

/-- The automorphisms of a member of a family with a fusion basis are the units of `R`. -/
private def unitsEquivAut (a : ι) : Rˣ ≃* Aut (S a) :=
  (Units.mapEquiv (RingEquiv.ofBijective _ (φ.bijective_algebraMap a)).toMulEquiv).trans
    (Aut.unitsEndEquivAut (S a))

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The automorphism that corresponds to a unit `u` is multiplication by `u`, so its inverse is
multiplication by `u⁻¹`. -/
private theorem unitsEquivAut_inv (a : ι) (u : Rˣ) :
    (φ.unitsEquivAut a u).asIso.inv = ((u⁻¹ : Rˣ) : R) • 𝟙 (S a) := by
  rw [← Iso.symm_hom, ← Aut.inv_asIso, ← map_inv]
  -- By definition the automorphism of a unit has the image under `algebraMap` as its morphism.
  exact End.algebraMap_asHom _

/-- **The coboundaries are the gauges that come from automorphisms of the family.** The gauge
transformation of a fusion basis by `g` is its transport along some automorphisms of the objects if
and only if `g` is a coboundary. -/
theorem exists_congrIso_eq_smul_iff (g : N.gaugeGroup R) :
    (∃ e : ∀ a, S a ≅ S a, φ.congrIso e = g • φ) ↔
      g ∈ (FusionRules.gaugeGroup.coboundary (N := N) (R := R)).range := by
  constructor
  · rintro ⟨e, he⟩
    have hu : e N.unit = Iso.refl _ := by
      have h := congrArg (fun ψ : FusionBasis R S N ↦ ψ.unitIso.hom) he
      simp only [congrIso_unitIso, smul_unitIso, Iso.trans_hom] at h
      refine Iso.ext ?_
      rw [← cancel_epi φ.unitIso.hom, h, Iso.refl_hom, Category.comp_id]
    let η (a : ι) : Rˣ := ((φ.unitsEquivAut a).symm (.of (e a)))⁻¹
    have hη : η N.unit = 1 := by
      rw [inv_eq_one, MulEquiv.map_eq_one_iff, hu]
      exact Aut.ext (Aut.one_asIso _).symm
    refine ⟨⟨η, hη⟩, φ.smul_left_injective ?_⟩
    refine (φ.congrIso_eq_coboundary_smul ⟨η, hη⟩ e fun a ↦ ?_).symm.trans he
    have h := φ.unitsEquivAut_inv a ((φ.unitsEquivAut a).symm (.of (e a)))
    rwa [MulEquiv.apply_symm_apply] at h
  · rintro ⟨η, rfl⟩
    refine ⟨fun a ↦ (φ.unitsEquivAut a (η.val a)⁻¹).asIso,
      φ.congrIso_eq_coboundary_smul η _ fun a ↦ ?_⟩
    rw [unitsEquivAut_inv, inv_inv]

end TauCeti.FusionBasis
