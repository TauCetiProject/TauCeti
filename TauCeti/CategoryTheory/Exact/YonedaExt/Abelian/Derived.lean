/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
public import TauCeti.Algebra.Homology.Ext.Realization
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Basic

/-!
# Comparing Yoneda extensions with derived Ext

In an abelian category, the class of a conflation in any exact structure determines a
Mathlib degree-one Ext class. This comparison is injective and respects base and cobase
change, the Baer sum and scalar multiplication. Thus computations with derived Ext can detect
equality and splitting of Yoneda extensions with prescribed endpoints.

For the canonical abelian exact structure the comparison is a linear equivalence whenever the
final object admits a projective presentation.

The construction uses `ShortComplex.ShortExact.extClass` and the realization and equality
criteria in `TauCeti/Algebra/Homology/Ext/Realization.lean`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Section 3.4, for the
  description of degree-one Ext by short exact sequences.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {E : ExactStructure C} {X X' Z Z' : C}

namespace Extension

/-- Two conflations with prescribed end terms have the same derived extension class
exactly when they are Yoneda equivalent. -/
theorem extClass_eq_iff_rel (e e' : E.Extension Z X) :
    e.isKernelCokernelPair.shortExact.extClass =
      e'.isKernelCokernelPair.shortExact.extClass ↔ e.Rel e' := by
  rw [Extension.rel_def]
  constructor
  · intro h
    obtain ⟨φ, h₁, h₃⟩ := (e.isKernelCokernelPair.shortExact.exists_hom_iff_extClass_comp_eq
      e'.isKernelCokernelPair.shortExact (𝟙 X) (𝟙 Z)).mpr (by simpa using h)
    exact ⟨φ.τ₂, by simpa [h₁] using φ.comm₁₂.symm,
      by simpa [h₃] using φ.comm₂₃⟩
  · rintro ⟨φ, h₁, h₂⟩
    let ψ : e.shortComplex ⟶ e'.shortComplex :=
      ⟨𝟙 X, φ, 𝟙 Z, by simpa using h₁.symm, by simpa using h₂⟩
    simpa [ψ] using
      e.isKernelCokernelPair.shortExact.extClass_naturality e'.isKernelCokernelPair.shortExact ψ

end Extension

namespace Ext1

/-- The derived extension class of a Yoneda extension in an abelian category. -/
noncomputable def toExt (ξ : E.Ext1 Z X) : Ext.{w} Z X 1 :=
  lift (fun e ↦ e.isKernelCokernelPair.shortExact.extClass)
    (fun e e' h ↦ (e.extClass_eq_iff_rel e').mpr h) ξ

/-- On a representative, the comparison is Mathlib's short exact extension class. -/
@[simp]
theorem toExt_mk (e : E.Extension Z X) :
    (mk e).toExt = e.isKernelCokernelPair.shortExact.extClass := by
  simp [toExt]

/-- The Yoneda extension of a short exact sequence represents its derived extension class. -/
@[simp high] -- Use the original short complex before `toExt_mk` expands the representative.
theorem _root_.CategoryTheory.ShortComplex.ShortExact.toExt_mk_ofShortExact
    {S : ShortComplex C} (hS : S.ShortExact) :
    (mk (Extension.ofShortExact S hS)).toExt = hS.extClass := by
  rw [toExt_mk]
  congr! 1
  exact Extension.ofShortExact_shortComplex S hS

/-- The derived extension class determines the Yoneda class. -/
theorem toExt_injective : Function.Injective (toExt : E.Ext1 Z X → Ext.{w} Z X 1) := by
  intro ξ η h
  induction ξ using induction with
  | h e =>
    induction η using induction with
    | h e' =>
      rw [toExt_mk, toExt_mk] at h
      exact (mk_eq_mk_iff e e').mpr ((e.extClass_eq_iff_rel e').mp h)

/-- Cobase change of Yoneda extensions agrees with postcomposition in derived Ext. -/
@[simp]
theorem toExt_pushout (ξ : E.Ext1 Z X) (f : X ⟶ X') :
    (ξ.pushout f).toExt = ξ.toExt.comp (Ext.mk₀ f) (add_zero 1) := by
  induction ξ using induction with
  | h e =>
    let φ : e.shortComplex ⟶ (e.pushout f).shortComplex :=
      ⟨f, e.pushoutInl f, 𝟙 Z, (e.f_pushoutInl f).symm, by simp⟩
    simpa [φ] using (e.isKernelCokernelPair.shortExact.extClass_naturality
      (e.pushout f).isKernelCokernelPair.shortExact φ).symm

/-- Base change of Yoneda extensions agrees with precomposition in derived Ext. -/
@[simp]
theorem toExt_pullback (ξ : E.Ext1 Z X) (g : Z' ⟶ Z) :
    (ξ.pullback g).toExt = (Ext.mk₀ g).comp ξ.toExt (zero_add 1) := by
  induction ξ using induction with
  | h e =>
    let φ : (e.pullback g).shortComplex ⟶ e.shortComplex :=
      ⟨𝟙 X, e.pullbackFst g, g, by simp, e.pullbackFst_g g⟩
    simpa [φ] using (e.pullback g).isKernelCokernelPair.shortExact.extClass_naturality
      e.isKernelCokernelPair.shortExact φ

/-- The split Yoneda extension has zero derived extension class. -/
@[simp]
theorem toExt_zero : (0 : E.Ext1 Z X).toExt = (0 : Ext.{w} Z X 1) := by
  have h := toExt_pushout (0 : E.Ext1 Z X) (0 : X ⟶ X)
  simpa using h

/-- Vanishing of the derived extension class detects split Yoneda extensions. -/
@[simp]
theorem toExt_eq_zero_iff (ξ : E.Ext1 Z X) : ξ.toExt = (0 : Ext.{w} Z X 1) ↔ ξ = 0 := by
  rw [← toExt_zero]
  exact toExt_injective.eq_iff

/-- The derived extension class sends the Baer sum to addition. -/
@[simp]
theorem toExt_add (ξ η : E.Ext1 Z X) : (ξ + η).toExt = ξ.toExt + η.toExt := by
  obtain ⟨θ, rfl, rfl⟩ := exists_pushout_fst_eq_and_pushout_snd_eq ξ η
  simp only [← pushout_add, toExt_pushout, Ext.mk₀_add, Ext.comp_add]

/-- The derived extension class respects the scalar action. -/
@[simp]
theorem toExt_smul {R : Type*} [Ring R] [Linear R C] (r : R) (ξ : E.Ext1 Z X) :
    (r • ξ).toExt = r • ξ.toExt := by
  rw [smul_eq_pushout, toExt_pushout, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]

/-- The comparison with derived `Ext¹` preserves negation. -/
@[simp]
theorem toExt_neg (ξ : E.Ext1 Z X) : (-ξ).toExt = -ξ.toExt := by
  rw [neg_eq_pushout, toExt_pushout, Ext.mk₀_neg, Ext.comp_neg, Ext.comp_mk₀_id]

/-- The comparison with derived `Ext¹` preserves subtraction. -/
@[simp]
theorem toExt_sub (ξ η : E.Ext1 Z X) : (ξ - η).toExt = ξ.toExt - η.toExt := by
  rw [sub_eq_add_neg, toExt_add, toExt_neg, sub_eq_add_neg]

/-- Every derived degree-one class out of the end of a projective presentation is represented
by a Yoneda extension for the canonical abelian exact structure. -/
theorem toExt_surjective_of_shortExact {S : ShortComplex C}
    (hS : S.ShortExact) [Projective S.X₂] (X : C) :
    Function.Surjective
      (toExt : (ExactStructure.abelian C).Ext1 S.X₃ X → Ext.{w} S.X₃ X 1) := by
  intro α
  obtain ⟨Y, i, p, h, hT, hα⟩ := hS.exists_extClass_eq X α
  refine ⟨mk ⟨Y, i, p, h, (abelian_conflation _).mpr hT⟩, ?_⟩
  simpa only [toExt_mk] using hα

/-- If `Z` admits a projective presentation, every derived degree-one class out of `Z`
is represented by a Yoneda extension for the canonical abelian exact structure. -/
theorem toExt_surjective (Z X : C) [Nonempty (CategoryTheory.ProjectivePresentation Z)] :
    Function.Surjective
      (toExt : (ExactStructure.abelian C).Ext1 Z X → Ext.{w} Z X 1) := by
  obtain ⟨P⟩ := ‹Nonempty (CategoryTheory.ProjectivePresentation Z)›
  have : Projective (ShortComplex.kernelSequence P.f).X₂ := P.projective
  exact toExt_surjective_of_shortExact (kernelSequence_shortExact P.f) X

variable (R : Type*) [Ring R] [Linear R C]

/-- Yoneda extensions for the abelian exact structure agree linearly with derived degree-one Ext
when the final object `Z` admits a projective presentation. -/
noncomputable def abelianLinearEquiv (Z X : C)
    [Nonempty (CategoryTheory.ProjectivePresentation Z)] :
    (ExactStructure.abelian C).Ext1 Z X ≃ₗ[R] Ext.{w} Z X 1 :=
  LinearEquiv.ofBijective
    ⟨⟨toExt, toExt_add⟩, toExt_smul⟩ ⟨toExt_injective, toExt_surjective Z X⟩

/-- The comparison equivalence sends an extension to its derived class. -/
@[simp]
theorem abelianLinearEquiv_apply [Nonempty (CategoryTheory.ProjectivePresentation Z)]
    (ξ : (ExactStructure.abelian C).Ext1 Z X) :
    abelianLinearEquiv R Z X ξ = ξ.toExt := by
  unfold abelianLinearEquiv
  exact LinearEquiv.ofBijective_apply ..

/-- The inverse comparison recovers a Yoneda class from its derived class. -/
@[simp]
theorem abelianLinearEquiv_symm_toExt [Nonempty (CategoryTheory.ProjectivePresentation Z)]
    (ξ : (ExactStructure.abelian C).Ext1 Z X) :
    (abelianLinearEquiv R Z X).symm ξ.toExt = ξ := by
  simpa only [abelianLinearEquiv_apply] using (abelianLinearEquiv R Z X).symm_apply_apply ξ

/-- The inverse comparison represents the given derived extension class. -/
@[simp]
theorem toExt_abelianLinearEquiv_symm [Nonempty (CategoryTheory.ProjectivePresentation Z)]
    (α : Ext.{w} Z X 1) :
    ((abelianLinearEquiv R Z X).symm α).toExt = α := by
  simpa only [abelianLinearEquiv_apply] using (abelianLinearEquiv R Z X).apply_symm_apply α

end Ext1

end TauCeti.ExactStructure
