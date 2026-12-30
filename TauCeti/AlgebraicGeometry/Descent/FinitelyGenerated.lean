/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.AlgebraicGeometry.Quotient.Affine
import TauCeti.AlgebraicGeometry.Descent.FixedField
import TauCeti.AlgebraicGeometry.Scheme.Sections.BaseChange
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.RepresentationTheory.GaloisDescent.FinitelyGenerated

/-!
# Effective descent of affine schemes from a finitely generated extension

Let `E` be a field of characteristic zero and `Ω` an algebraically closed extension of `E` of
infinite transcendence degree. A *semilinear system* on a scheme `P` over `Ω` consists of an
endomorphism `σ g` of `P` for every automorphism `g` of `Ω / E`, lying over the endomorphism
`specComap Ω Gal(Ω/E) g` of `Spec Ω`, with `σ (g * h) = σ g ≫ σ h`. The base change to `Ω` of a
scheme `X` over `E` has a canonical semilinear system, and one asks which systems are of this form.
There must then be a model of `P` over a finitely generated extension `L` of `E`, namely `X_L`,
whose projection is invariant under `σ g` for all `g` fixing `L`. This file proves the converse for
affine schemes: if a semilinear system on `P` is split by an affine model `X₀` over some finitely
generated extension `L` of `E`, then `P` is the base change of an affine scheme `X` over `E`,
compatibly with the semilinear system, and `X₀` is the base change of `X` to `L`.

Descent data for `Ω / E` in the sense of faithfully flat descent live on `Spec (Ω ⊗[E] Ω)`, and a
family of automorphisms indexed by `Gal(Ω/E)` does not give one directly when `Ω / E` is
transcendental. The model over `L` is a continuity condition which replaces the open stabilizers of
infinite Galois descent, and without it a semilinear system need not come from a scheme over `E`.

The model `X` is unique up to a unique isomorphism compatible with the projections from `P`, by
`AlgebraicGeometry.Scheme.existsUnique_iso_comp_eq_and_comp_eq_comp_of_isInvariant`.

## Main results

* `AlgebraicGeometry.Scheme.exists_isPullback_of_isPullback_of_fg`: effectivity of a semilinear
  system on an affine scheme which is split over a finitely generated extension.

## References

* J. S. Milne, *Descent for Shimura varieties*, Michigan Math. J. 46 (1999), 203–208, Theorem 1.1
  and Corollary 1.2, for quasi-projective varieties, and Remark 1.3 for a system which is not
  effective.
-/

public section

open Cardinal CategoryTheory Limits TauCeti.AffineInvariantQuotient TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

section SectionsAction

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω] {P : Scheme.{u}}
  {s : P ⟶ Spec (.of Ω)} {σ : Gal(Ω/E) → (P ⟶ P)}

/-- Pullback of global functions along `σ g` is semilinear over `Ω`. -/
private theorem appTop_algebraMap (hσs : ∀ g, σ g ≫ s = s ≫ specComap Ω Gal(Ω/E) g)
    (g : Gal(Ω/E)) (a : Ω) :
    letI : P.Over (Spec (.of Ω)) := ⟨s⟩
    letI := P.algebraOfOver Ω ⊤
    (σ g).appTop (algebraMap Ω Γ(P, ⊤) a) = algebraMap Ω Γ(P, ⊤) (g a) := by
  let : P.Over (Spec (.of Ω)) := ⟨s⟩
  have hs : σ g ≫ (P ↘ Spec (.of Ω)) = (P ↘ Spec (.of Ω)) ≫
      Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom Gal(Ω/E) Ω g)) := by
    rw [← specComap_def]
    -- The local `Over` instance takes `s` as the structure morphism of `P`.
    exact hσs g
  have h := Hom.appTop_baseRingToGlobalSections_of_comp_eq hs a
  rw [MulSemiringAction.toRingHom_apply, AlgEquiv.smul_def] at h
  rwa [algebraMap_eq_baseRingToStructurePresheaf_app, baseRingToStructurePresheaf_app_top]

/-- The action of `Gal(Ω/E)` on the global functions of a scheme over `Ω` given by a semilinear
system. -/
private theorem exists_sectionsAction (hσ1 : σ 1 = 𝟙 P) (hσmul : ∀ g h, σ (g * h) = σ g ≫ σ h)
    (hσs : ∀ g, σ g ≫ s = s ≫ specComap Ω Gal(Ω/E) g) :
    letI : P.Over (Spec (.of Ω)) := ⟨s⟩
    letI := P.algebraOfOver Ω ⊤
    letI := Algebra.compHom Γ(P, ⊤) (algebraMap E Ω)
    ∃ act : Gal(Ω/E) →* (Γ(P, ⊤) ≃ₐ[E] Γ(P, ⊤)), ∀ g x, act g x = (σ g).appTop x := by
  have hact := appTop_algebraMap hσs
  let : P.Over (Spec (.of Ω)) := ⟨s⟩
  let : Algebra Ω Γ(P, ⊤) := P.algebraOfOver Ω ⊤
  let : Algebra E Γ(P, ⊤) := Algebra.compHom Γ(P, ⊤) (algebraMap E Ω)
  -- The `E`-algebra structure is by definition restricted from `Ω`.
  have : IsScalarTower E Ω Γ(P, ⊤) := .of_algebraMap_eq' rfl
  let φ (g : Gal(Ω/E)) : Γ(P, ⊤) →ₐ[E] Γ(P, ⊤) := AlgHom.mk' (σ g).appTop.hom fun c x ↦ by
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply E Ω Γ(P, ⊤), hact, g.commutes,
      ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  have hφ (g x) : φ g x = (σ g).appTop x := congrFun (AlgHom.coe_mk' _ _) x
  let act₀ : Gal(Ω/E) →* (Γ(P, ⊤) →ₐ[E] Γ(P, ⊤)) :=
    { toFun := φ
      map_one' := AlgHom.ext fun x ↦ by
        rw [hφ, hσ1, Hom.id_appTop, CommRingCat.id_apply, AlgHom.one_apply]
      map_mul' g h := AlgHom.ext fun x ↦ by
        rw [AlgHom.mul_apply, hφ, hφ, hφ, hσmul, Hom.comp_appTop, CommRingCat.comp_apply] }
  refine ⟨(AlgEquiv.algHomUnitsEquiv E Γ(P, ⊤)).toMonoidHom.comp act₀.toHomUnits, fun g x ↦ ?_⟩
  rw [← hφ]
  simp [act₀]

end SectionsAction

/-- **Effective descent of affine schemes from a finitely generated extension.** Let `E` be a field
of characteristic zero and `Ω` an algebraically closed extension of `E` of infinite transcendence
degree. Let `P` be a scheme over `Ω` with a semilinear system `σ`, that is, endomorphisms `σ g` over
the automorphisms `g` of `Ω / E` with `σ (g * h) = σ g ≫ σ h`. Suppose that, for some finitely
generated extension `L` of `E` in `Ω`, the scheme `P` is the base change of an affine scheme `X₀`
over `L`, with projection invariant under `σ g` for all `g` fixing `L`. Then `P` is the base change
of an affine scheme `X` over `E`, with projection invariant under all `σ g`, and `X₀` is the base
change of `X` to `L`, compatibly with the projections from `P`. -/
theorem exists_isPullback_of_isPullback_of_fg {E Ω : Type u} [Field E] [CharZero E] [Field Ω]
    [IsAlgClosed Ω] [Algebra E Ω] (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω) {P : Scheme.{u}}
    {s : P ⟶ Spec (.of Ω)} {σ : Gal(Ω/E) → (P ⟶ P)} (hσmul : ∀ g h, σ (g * h) = σ g ≫ σ h)
    (hσs : ∀ g, σ g ≫ s = s ≫ specComap Ω Gal(Ω/E) g)
    {L : IntermediateField E Ω} (hL : L.FG) {X₀ : Scheme.{u}} [IsAffine X₀]
    {f₀ : X₀ ⟶ Spec (.of L)} {π₀ : P ⟶ X₀} (hP₀ : IsPullback π₀ s f₀ (Spec.algebraMap L Ω))
    (hσπ₀ : ∀ g ∈ L.fixingSubgroup, σ g ≫ π₀ = π₀) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of E)) (π : P ⟶ X) (q : X₀ ⟶ X), IsAffine X ∧
      IsPullback π s f (Spec.algebraMap E Ω) ∧ (∀ g, σ g ≫ π = π) ∧
      π₀ ≫ q = π ∧ IsPullback q f₀ f (Spec.algebraMap E L) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  suffices h : ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of E)) (π : P ⟶ X), IsAffine X ∧
      IsPullback π s f (Spec.algebraMap E Ω) ∧ ∀ g, σ g ≫ π = π by
    obtain ⟨X, f, π, hX, hP, hσπ⟩ := h
    have hσs' (g : Gal(Ω/L)) :
        σ (g.restrictScalars E) ≫ s = s ≫ specComap Ω Gal(Ω/L) g := by
      have hg : (g.restrictScalars E : Ω →+* Ω) = (g : Ω →+* Ω) :=
        RingHom.ext fun a ↦ by simp only [RingHom.coe_coe, AlgEquiv.restrictScalars_apply]
      rw [hσs, specComap_algEquiv, specComap_algEquiv, hg]
    obtain ⟨q, hq, -⟩ := existsUnique_comp_eq_and_isPullback_of_isInvariant hσs' hP₀
      (fun g ↦ hσπ₀ _ (L.restrictScalars_mem_fixingSubgroup g)) hP fun g ↦ hσπ _
    exact ⟨X, f, π, q, hX, hP, hσπ, hq⟩
  have : IsAffine P := .of_isPullback hP₀
  have hσ1 : σ 1 = 𝟙 P := by
    refine hP₀.hom_ext ?_ ?_
    · rw [hσπ₀ 1 (one_mem _), Category.id_comp]
    · rw [hσs, specComap_one, Category.comp_id, Category.id_comp]
  have hspan := span_range_appTop_eq_top_of_isPullback hP₀
  have hsemi := appTop_algebraMap hσs
  obtain ⟨act, hact⟩ := exists_sectionsAction hσ1 hσmul hσs
  let : P.Over (Spec (.of Ω)) := ⟨s⟩
  let : Algebra Ω Γ(P, ⊤) := P.algebraOfOver Ω ⊤
  let : Algebra E Γ(P, ⊤) := Algebra.compHom Γ(P, ⊤) (algebraMap E Ω)
  have : IsScalarTower E Ω Γ(P, ⊤) := .of_algebraMap_eq' rfl
  -- The model is the spectrum of the ring of invariant global functions.
  let : MulSemiringAction Gal(Ω/E) Γ(P, ⊤) := .compHom _ act
  have : SMulCommClass Gal(Ω/E) E Γ(P, ⊤) := ⟨fun g ↦ map_smul (act g)⟩
  let S := FixedPoints.subalgebra E Γ(P, ⊤) Gal(Ω/E)
  have hS (x) : x ∈ S ↔ ∀ g, act g x = x := FixedPoints.mem_subalgebra
  refine ⟨_, _, _, inferInstance, isPullback_isoSpec_hom_SpecMap_of_isBaseChange s S.val
    (act.isBaseChange_fixedSubalgebra_of_fg hΩ (fun g a x ↦ ?_) hL ?_ S hS), fun g ↦ ?_⟩
  · rw [hact, hact, Algebra.smul_def, map_mul, hsemi, ← Algebra.smul_def]
  · rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro _ ⟨b, rfl⟩ g hg
    rw [hact, ← CommRingCat.comp_apply, ← Hom.comp_appTop, hσπ₀ g hg]
  · rw [← Scheme.isoSpec_hom_naturality_assoc, ← Spec.map_comp]
    congr 2
    ext x
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, RingHom.coe_coe,
      Subalgebra.coe_val, ← hact] using (hS x).1 x.property g

end AlgebraicGeometry.Scheme
