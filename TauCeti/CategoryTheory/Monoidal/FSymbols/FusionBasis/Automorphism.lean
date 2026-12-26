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
one. So automorphisms of the objects are a family of units `η`, and if they keep the identification
of the tensor unit, then `η u = 1` and they change `φ` by the coboundary of `η`
(`TauCeti.FusionRules.gaugeGroup.coboundary`). Other gauges do not come from automorphisms.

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

/-- **The coboundaries are the gauges that come from automorphisms of the family.** The gauge
transformation of a fusion basis by `g` is its transport along some automorphisms of the objects if
and only if `g` is a coboundary. The endomorphisms of the objects are scalars by
`TauCeti.FusionBasis.bijective_algebraMap`. -/
theorem exists_congrIso_eq_smul_iff (g : N.gaugeGroup R) :
    (∃ e : ∀ a, S a ≅ S a, φ.congrIso e = g • φ) ↔
      g ∈ (FusionRules.gaugeGroup.coboundary (N := N) (R := R)).range := by
  constructor
  · rintro ⟨e, he⟩
    -- The scalar of an endomorphism of `S a`.
    let r (a : ι) (f : S a ⟶ S a) : R :=
      homPairingOfBijective (φ.bijective_algebraMap a) (S a) (𝟙 _) f
    have hr (a : ι) (f : S a ⟶ S a) : r a f • 𝟙 (S a) = f := by
      rw [homPairingOfBijective_smul_id, Category.id_comp]
    have hr' (a : ι) (f : S a ⟶ S a) (c : R) (h : f = c • 𝟙 (S a)) : r a f = c :=
      (homPairingOfBijective_eq_iff _ _ _).2 (by rw [Category.id_comp, h])
    have hmul (a : ι) (f h : S a ⟶ S a) (hfh : f ≫ h = 𝟙 _) : r a f * r a h = 1 := by
      rw [← hr' a (f ≫ h) 1 (by rw [hfh, one_smul])]
      refine (hr' a _ _ ?_).symm
      nth_rw 1 [← hr a f, ← hr a h]
      rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    let η (a : ι) : Rˣ := ⟨r a (e a).inv, r a (e a).hom, hmul a _ _ (e a).inv_hom_id,
      hmul a _ _ (e a).hom_inv_id⟩
    have hu : (e N.unit).inv = 𝟙 _ := by
      have h := congrArg (fun ψ : FusionBasis R S N ↦ ψ.unitIso.inv) he
      simp only [congrIso_unitIso, smul_unitIso, Iso.trans_inv] at h
      rw [← cancel_mono φ.unitIso.inv, h, Category.id_comp]
    have hη : η N.unit = 1 := Units.ext (hr' _ _ _ (by rw [hu, Units.val_one, one_smul]))
    refine ⟨⟨η, hη⟩, φ.smul_left_injective ?_⟩
    exact (φ.congrIso_eq_coboundary_smul ⟨η, hη⟩ e fun a ↦ (hr a _).symm).symm.trans he
  · rintro ⟨η, rfl⟩
    exact ⟨fun a ↦ ⟨(((η.val a)⁻¹ : Rˣ) : R) • 𝟙 (S a), (η.val a : R) • 𝟙 (S a),
      by simp [smul_smul], by simp [smul_smul]⟩, φ.congrIso_eq_coboundary_smul η _ fun _ ↦ rfl⟩

end TauCeti.FusionBasis
