/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.AlgebraicGeometry.Quotient.Affine
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.AlgebraicGeometry.Descent.FixedField
import TauCeti.AlgebraicGeometry.GroupAction.GlobalSections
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

/-- The construction of the model `X` in `exists_isPullback_of_isPullback_of_fg`: it is the spectrum
of the ring of invariant global functions on `P`. -/
private theorem exists_isPullback_of_isPullback_of_fg_aux {E Ω : Type u} [Field E] [CharZero E]
    [Field Ω] [IsAlgClosed Ω] [Algebra E Ω] (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω) {P : Scheme.{u}}
    {s : P ⟶ Spec (.of Ω)} {σ : Gal(Ω/E) → (P ⟶ P)} (hσmul : ∀ g h, σ (g * h) = σ g ≫ σ h)
    (hσs : ∀ g, σ g ≫ s = s ≫ specComap Ω Gal(Ω/E) g)
    {L : IntermediateField E Ω} (hL : L.FG) {X₀ : Scheme.{u}} [IsAffine X₀]
    {f₀ : X₀ ⟶ Spec (.of L)} {π₀ : P ⟶ X₀} (hP₀ : IsPullback π₀ s f₀ (Spec.algebraMap L Ω))
    (hσπ₀ : ∀ g ∈ L.fixingSubgroup, σ g ≫ π₀ = π₀) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of E)) (π : P ⟶ X), IsAffine X ∧
      IsPullback π s f (Spec.algebraMap E Ω) ∧ ∀ g, σ g ≫ π = π := by
  have : IsAffine P := .of_isPullback hP₀
  have hσ1 : σ 1 = 𝟙 P := by
    refine hP₀.hom_ext ?_ ?_
    · rw [hσπ₀ 1 (one_mem _), Category.id_comp]
    · rw [hσs, specComap_one, Category.comp_id, Category.id_comp]
  have hspan := span_range_appTop_eq_top_of_isPullback hP₀
  -- As `σ` reverses the composition of automorphisms, `g ↦ σ g⁻¹` is an action on `P`.
  let act : Gal(Ω/E) →* Aut P := (Aut.unitsEndEquivAut P).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun g := End.of (σ g⁻¹)
      map_one' := End.ext (by rw [inv_one, hσ1, End.one_asHom])
      map_mul' g h := End.ext (by rw [mul_inv_rev, hσmul, End.mul_asHom]) }
  -- `Aut.unitsEndEquivAut` and `MonoidHom.toHomUnits` keep the underlying morphism, by definition.
  have hact (g) : (act g).asIso.hom = σ g⁻¹ := rfl
  let : P.Over (Spec (.of Ω)) := ⟨s⟩
  let : Algebra Ω Γ(P, ⊤) := P.algebraOfOver Ω ⊤
  let : Algebra E Γ(P, ⊤) := Algebra.compHom Γ(P, ⊤) (algebraMap E Ω)
  -- The `E`-algebra structure is by definition restricted from `Ω`.
  have : IsScalarTower E Ω Γ(P, ⊤) := .of_algebraMap_eq' rfl
  let : MulSemiringAction Gal(Ω/E) Γ(P, ⊤) := globalSectionsMulSemiringAction act
  have hsmul (g : Gal(Ω/E)) (x : Γ(P, ⊤)) : g • x = (σ g).appTop x := by
    rw [globalSectionsMulSemiringAction_smul_def, hact, inv_inv]
  have : SMulDistribClass Gal(Ω/E) Ω Γ(P, ⊤) := ⟨fun g a x ↦ by
    refine globalSectionsMulSemiringAction_smul_distrib_smul (σ := act) (fun g ↦ ?_) g a x
    rw [hact, specAction_asIso_hom]
    -- The local `Over` instance takes `s` as the structure morphism of `P`.
    exact hσs g⁻¹⟩
  have : SMulCommClass Gal(Ω/E) E Γ(P, ⊤) :=
    TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass E Ω Gal(Ω/E) Γ(P, ⊤)
  let ψ := MulSemiringAction.toAlgAut Gal(Ω/E) E Γ(P, ⊤)
  have hψ (g : Gal(Ω/E)) (x : Γ(P, ⊤)) : ψ g x = g • x := by
    rw [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply]
  have hsemi (g : Gal(Ω/E)) (a : Ω) (x : Γ(P, ⊤)) : ψ g (a • x) = g a • ψ g x := by
    rw [hψ, hψ, ← AlgEquiv.smul_def, ← smul_distrib_smul]
  let S := FixedPoints.subalgebra E Γ(P, ⊤) Gal(Ω/E)
  have hfix : Submodule.span Ω {x | ∀ g ∈ L.fixingSubgroup, ψ g x = x} = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro _ ⟨b, rfl⟩ g hg
    rw [hψ, hsmul, ← CommRingCat.comp_apply, ← Hom.comp_appTop, hσπ₀ g hg]
  have hP := isPullback_isoSpec_hom_SpecMap_of_isBaseChange s S.val <|
    ψ.isBaseChange_fixedSubalgebra_of_fg hΩ hsemi hL hfix S fun x ↦ by
      simp only [hψ, S, FixedPoints.mem_subalgebra]
  -- The fixed subalgebra and the fixed subring have the same elements and operations by definition.
  have hproj : Spec.map (CommRingCat.ofHom (S.val : S →+* Γ(P, ⊤))) =
      projection Γ(P, ⊤) Gal(Ω/E) := (projection_def _ _).symm
  rw [isoSpec_hom, hproj] at hP
  refine ⟨_, _, _, inferInstance, hP, fun g ↦ ?_⟩
  have h := toSpecΓ_equivariant_assoc act g⁻¹ (projection Γ(P, ⊤) Gal(Ω/E))
  rwa [hact, specAction_asIso_hom, inv_inv, specComap_projection] at h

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
  obtain ⟨X, f, π, hX, hP, hσπ⟩ :=
    exists_isPullback_of_isPullback_of_fg_aux hΩ hσmul hσs hL hP₀ hσπ₀
  have hσs' (g : Gal(Ω/L)) :
      σ (g.restrictScalars E) ≫ s = s ≫ specComap Ω Gal(Ω/L) g := by
    have hg : (g.restrictScalars E : Ω →+* Ω) = (g : Ω →+* Ω) :=
      RingHom.ext fun a ↦ by simp only [RingHom.coe_coe, AlgEquiv.restrictScalars_apply]
    rw [hσs, specComap_algEquiv, specComap_algEquiv, hg]
  -- `L` is the fixed field of `Gal(Ω/L)` by the instance `TauCeti.IsAlgClosed.isGaloisGroup`.
  obtain ⟨q, hq, -⟩ := existsUnique_comp_eq_and_isPullback_of_isInvariant hσs' hP₀
    (fun g ↦ hσπ₀ _ (L.restrictScalars_mem_fixingSubgroup g)) hP fun g ↦ hσπ _
  exact ⟨X, f, π, q, hX, hP, hσπ, hq⟩

end AlgebraicGeometry.Scheme
