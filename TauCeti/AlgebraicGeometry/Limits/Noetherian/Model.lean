/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Limits.Descent
public import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Proper

/-!
# Noetherian models of finitely presented families

A finitely presented scheme over an affine base is the Cartesian base change of a
finitely presented scheme over a Noetherian affine base. The model scheme is Noetherian as well.
The base may be arbitrary: it need not be Noetherian. If the original source is affine,
the model can also be chosen affine. A proper smooth family with a section has a proper smooth
model with a section, compatibly with the given one.

References: The Stacks Project, Proposition 32.5.4 (Tag 01ZA) and Lemma 32.10.1 (Tag 01ZM).
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- An affine finitely presented family over an affine base has an affine Noetherian model. -/
theorem Scheme.Hom.exists_isPullback_over_noetherian_of_isAffine
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S)
    [LocallyOfFinitePresentation f] :
    ∃ (S₀ : Scheme.{u}) (_ : IsAffine S₀) (_ : IsNoetherian S₀)
      (X₀ : Scheme.{u}) (_ : IsAffine X₀) (_ : IsNoetherian X₀) (f₀ : X₀ ⟶ S₀)
      (_ : LocallyOfFinitePresentation f₀) (a : X ⟶ X₀) (b : S ⟶ S₀),
      IsPullback a f f₀ b := by
  obtain ⟨I, hI, hcof, D, π, ⟨hc⟩, _htrans, hstage⟩ :=
    S.exists_isLimit_noetherian_of_isAffine
  let := hI
  let := hcof
  have (i : I) : IsAffine (D.obj i) := (hstage i).1
  have (i : I) : IsNoetherian (D.obj i) := (hstage i).2.1
  obtain ⟨i, X₀, haff, f₀, hfp, a, hsquare⟩ :=
    CategoryTheory.Functor.exists_isPullback_of_locallyOfFinitePresentation_of_isAffine D _ hc f
  have := haff
  have := hfp
  exact ⟨D.obj i, inferInstance, inferInstance, X₀, haff,
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType f₀, f₀, hfp, a, π.app i, hsquare⟩

/-- Every finitely presented family over an affine base has a finitely presented model over a
Noetherian affine base, and the model itself is Noetherian. -/
theorem Scheme.Hom.exists_isPullback_over_noetherian_of_finitePresentation
    {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] :
    ∃ (S₀ : Scheme.{u}) (_ : IsAffine S₀) (_ : IsNoetherian S₀)
      (X₀ : Scheme.{u}) (_ : IsNoetherian X₀) (f₀ : X₀ ⟶ S₀)
      (_ : LocallyOfFinitePresentation f₀) (_ : QuasiCompact f₀) (_ : QuasiSeparated f₀)
      (a : X ⟶ X₀) (b : S ⟶ S₀), IsPullback a f f₀ b := by
  obtain ⟨I, hI, hcof, D, π, ⟨hc⟩, htrans, hstage⟩ :=
    S.exists_isLimit_noetherian_of_isAffine
  let := hI
  let := hcof
  let := htrans
  have (i : I) : IsAffine (D.obj i) := (hstage i).1
  have (i : I) : IsNoetherian (D.obj i) := (hstage i).2.1
  obtain ⟨baseStage⟩ : Nonempty I := IsCofiltered.nonempty
  obtain ⟨i, _, X₀, f₀, hfp, hqc, hqs, a, hsquare⟩ :=
    CategoryTheory.Limits.IsLimit.exists_isPullback_of_finitePresentation hc baseStage f
  have := hfp
  have := hqc
  exact ⟨D.obj i, inferInstance, inferInstance, X₀,
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType f₀,
    f₀, hfp, hqc, hqs, a, π.app i, hsquare⟩

/-- A proper smooth family with a section over an affine base is the Cartesian base change of a
proper smooth family with a section over a Noetherian affine base, by a square that carries the
given section to the base change of the model's section. -/
theorem Scheme.Hom.exists_isPullback_over_noetherian_of_isProper_of_smooth
    {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [IsProper f] [Smooth f] {s : S ⟶ X}
    (hs : s ≫ f = 𝟙 S) :
    ∃ (S₀ : Scheme.{u}) (_ : IsAffine S₀) (_ : IsNoetherian S₀) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ S₀)
      (_ : IsProper f₀) (_ : Smooth f₀) (s₀ : S₀ ⟶ X₀) (a : X ⟶ X₀) (b : S ⟶ S₀),
      s₀ ≫ f₀ = 𝟙 S₀ ∧ IsPullback a f f₀ b ∧ s ≫ a = b ≫ s₀ := by
  obtain ⟨I, _, _, D, τ, ⟨hc⟩, htrans, hstage⟩ := S.exists_isLimit_noetherian_of_isAffine
  have : ∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a) := fun a ↦ htrans a
  have (i : I) : IsAffine (D.obj i) := (hstage i).1
  have (i : I) : IsNoetherian (D.obj i) := (hstage i).2.1
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  -- The family descends to a proper model of finite presentation.
  obtain ⟨i, X₀, f₀, _, _, a₀, H₀⟩ := hc.exists_isPullback_of_isProper i₀ f
  -- Smoothness holds at a later stage.
  have : Smooth (pullback.snd f₀ (τ.app i)) := by
    rw [← H₀.isoPullback_inv_snd]
    infer_instance
  obtain ⟨k, t, _⟩ := hc.exists_smooth_pullback_snd f₀
  let f₁ := pullback.snd f₀ (D.map t)
  obtain ⟨a₁, H₁⟩ : ∃ a₁, IsPullback a₁ f f₁ (τ.app k) :=
    ⟨_, (show IsPullback a₀ f f₀ (τ.app k ≫ D.map t) by rwa [(Cone.mk _ τ).w t]).of_right'
      (IsPullback.of_hasPullback f₀ (D.map t))⟩
  -- The section descends to a still later stage.
  obtain ⟨j, g, b, hb, hbf⟩ := hc.exists_π_app_comp_eq_of_locallyOfFinitePresentation f₁
    (s ≫ a₁) (by rw [Category.assoc, H₁.w, reassoc_of% hs])
  have H₂ := (show IsPullback a₁ f f₁ (τ.app j ≫ D.map g) by rwa [(Cone.mk _ τ).w g]).of_right'
    (IsPullback.of_hasPullback f₁ (D.map g))
  refine ⟨D.obj j, inferInstance, inferInstance, _, pullback.snd f₁ (D.map g), inferInstance,
    inferInstance, pullback.lift b (𝟙 _) (by simp [f₁, hbf]), _, τ.app j, pullback.lift_snd .., H₂,
    ?_⟩
  apply pullback.hom_ext
  · simpa using hb.symm
  · simp [H₂.w, reassoc_of% hs]

end AlgebraicGeometry
