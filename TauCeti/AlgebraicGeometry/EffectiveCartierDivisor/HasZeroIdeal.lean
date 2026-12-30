/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.HasZeroIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism

/-!
# Effective Cartier zero ideals

For a morphism of line bundles and an effective Cartier ideal `I`,
`AlgebraicGeometry.Scheme.Modules.Hom.HasZeroIdeal` says that the morphism vanishes exactly
along the divisor of `I`. The criterion `hasZeroIdeal_iff_imageIdealSheaf_twistedToUnit_eq`
compares the ideal with the image of the functional obtained by twisting by the target dual.

## Main results

* `hasZeroIdeal_ker`: if a map of line bundles vanishes along `i` and every local-ring point
  where it vanishes lifts through `i`, then it has zero ideal `i.ker` whenever this ideal is
  effective Cartier.

The recognition criteria are adapted from
Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {I : X.IdealSheafData}

section InvertibleSheaf

open TauCeti.AlgebraicGeometry

/-- A functional on a line bundle has the effective Cartier zero ideal `I` if and only if its image
is `I`. -/
theorem hasZeroIdeal_iff_imageIdealSheaf_eq {L : InvertibleSheaf X} (φ : L.obj ⟶ 𝟙_ X.Modules)
    (hI : I.IsEffectiveCartier) : HasZeroIdeal φ I ↔ φ.imageIdealSheaf = I := by
  refine ⟨HasZeroIdeal.imageIdealSheaf_eq, ?_⟩
  rintro rfl
  have : SheafOfModules.isInvertible X φ.imageIdealSheaf.sheaf := hI.isInvertible_sheaf
  have : IsIso φ.toImageIdealSheaf := isIso_of_epi_of_isInvertible _
  refine hasZeroIdeal_iff_exists_iso_sheaf.mpr ⟨asIso φ.toImageIdealSheaf, ?_⟩
  simp [Scheme.IdealSheafData.sheafιUnit_def]

/-- A morphism of line bundles has the effective Cartier zero ideal `I` if and only if `I` is the
image of the functional `L₁ ⊗ L₂^∨ ⟶ 𝒪_X` that it defines. -/
theorem hasZeroIdeal_iff_imageIdealSheaf_twistedToUnit_eq {L₁ L₂ : InvertibleSheaf X}
    (ψ : L₁.obj ⟶ L₂.obj) (hI : I.IsEffectiveCartier) :
    HasZeroIdeal ψ I ↔ (InvertibleSheaf.twistedToUnit L₁ L₂ ψ).imageIdealSheaf = I := by
  rw [← hasZeroIdeal_iff_imageIdealSheaf_eq _ hI, InvertibleSheaf.twistedToUnit_def]
  refine ⟨fun h ↦ ((h.whiskerRight _).comp_iso _).iso_comp _, fun h ↦ ?_⟩
  refine .of_whiskerRight (E := L₂.dual.obj) ?_ (β_ _ _ ≪≫ InvertibleSheaf.evaluationDualIso L₂)
  simpa using (h.iso_comp (InvertibleSheaf.tensorProductObjIso L₁ L₂.dual).symm).comp_iso
    (InvertibleSheaf.evaluationDualIso L₂).symm

/-- **Recognition of zero ideals.** Let `i : Z ⟶ X` be a morphism whose kernel is effective
Cartier. If a morphism `ψ` of line bundles pulls back to zero along `i`, and every map from
the spectrum of a local ring along which it pulls back to zero factors through `i`, then `ψ` has
zero ideal `i.ker`. -/
theorem hasZeroIdeal_ker {Z : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X} (ψ : L₁.obj ⟶ L₂.obj)
    (i : Z ⟶ X) (hi : i.ker.IsEffectiveCartier)
    (hψ : (Scheme.Modules.pullback i).map ψ = 0)
    (h : ∀ {B : Type u} [CommRing B] [IsLocalRing B] (t : Spec (.of B) ⟶ X),
      (Scheme.Modules.pullback t).map ψ = 0 → ∃ l : Spec (.of B) ⟶ Z, l ≫ i = t) :
    HasZeroIdeal ψ i.ker := by
  rw [hasZeroIdeal_iff_imageIdealSheaf_twistedToUnit_eq ψ hi]
  set K := (InvertibleSheaf.twistedToUnit L₁ L₂ ψ).imageIdealSheaf
  have hK {T : Scheme.{u}} (t : T ⟶ X) : K ≤ t.ker ↔ (Scheme.Modules.pullback t).map ψ = 0 :=
    (K.le_ker_iff_comap_eq_bot t).trans
      (InvertibleSheaf.comap_imageIdealSheaf_twistedToUnit_eq_bot_iff L₁ t L₂ ψ)
  refine (Scheme.IdealSheafData.ker_eq_of_forall_le_ker_iff_exists_lift fun _ _ _ a ↦
    ⟨fun ha ↦ h a ((hK a).mp ha), ?_⟩).symm
  rintro ⟨g, rfl⟩
  exact ((hK i).mpr hψ).trans (g.le_ker_comp i)

end InvertibleSheaf

end AlgebraicGeometry.Scheme.Modules.Hom
