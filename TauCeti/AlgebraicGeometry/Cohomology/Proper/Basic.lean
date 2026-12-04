/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Induction
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.RelativeProjective
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Comparison
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Linear
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-!
# Finite coherent cohomology for proper schemes

Let `X` be proper over the spectrum of a Noetherian ring `R`. Then the cohomology of
every coherent module on `X` is finite over `R` in every degree.

Chow's lemma gives a modification of `X` by a projective scheme. The direct image of a
sufficiently positive twist on the projective scheme is coherent and has the same
cohomology as the twist. A coordinate power gives a comparison that is an isomorphism on
a nonempty open. Applying this construction on closed subschemes supplies the
comparisons for Noetherian induction.

## References

* [The Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]

private theorem exists_finite_cohomology_comparison [Nonempty X]
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (N : X.Modules) (_ : N.IsFinitePresentation)
      (f : M ⟶ N) (W : X.Opens),
      (W : Set X).Nonempty ∧ IsIso ((restrictFunctor W.ι).map f) ∧
        ∀ q, Module.Finite R (Cohomology N q) := by
  let p := X ↘ Spec (.of R)
  have : IsNoetherian X := isNoetherian_of_finiteType p
  obtain ⟨Y, _, π, _, _, _, hY⟩ := exists_projectiveModification p
  have : π.IsOver (Spec (.of R)) := ⟨hY.symm⟩
  obtain ⟨n, i, _, _⟩ := IsProjectiveOver.exists_isClosedImmersion_pi R (X := Y)
  let W₀ := Fin (n + 2) → R
  have hi : i ≫ TauCeti.SymmetricAlgebra.projToSpec R W₀ = π ≫ p :=
    (comp_over i (Spec (.of R))).trans hY
  obtain ⟨U, hU, _, _⟩ := IsModification.exists_isIso_morphismRestrict (f := π)
  obtain ⟨x, W, hW, _, hIso⟩ :=
    π.exists_nonempty_open_isIso_twistedComparison i M U hU.nonempty
  let F := (pullback π).obj M
  obtain ⟨m₀, hVan⟩ :=
    π.exists_isZero_higherDirectImage_tensor_pullback_twistingSheaf_of_isSeparated p i hi F
  let d := m₀.toNat
  have hd : m₀ ≤ (d : ℤ) := by dsimp [d]; omega
  let O := Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R W₀) (d : ℤ)
  let E := F ⊗ (pullback i).obj O
  let N := (pushforward π).obj E
  have : N.IsFinitePresentation := by
    exact π.isFinitePresentation_pushforward_of_projectiveEmbedding p i hi E
  refine ⟨N, inferInstance, π.twistedComparison i M x d, W, hW, hIso d, fun q ↦ ?_⟩
  exact (π.moduleFinite_cohomology_pushforward_iff_of_isZeroHigherDirectImage R E
    (fun j ↦ hVan _ hd (j + 1) (Nat.succ_pos j)) q).mpr
    (finite_cohomology_of_isProjectiveOver R E q)

/-- Coherent modules on a proper scheme over a Noetherian ring have finite cohomology in
every degree. -/
theorem finite_cohomology_of_isProper (M : X.Modules) [M.IsFinitePresentation]
    (q : ℕ) : Module.Finite R (Cohomology M q) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  refine finite_cohomology_of_generic_approximation R M (fun I _ F _ ↦ ?_) q
  have : IsProper (I.subscheme ↘ Spec (.of R)) :=
    inferInstanceAs (IsProper (I.subschemeι ≫ X ↘ Spec (.of R)))
  exact exists_finite_cohomology_comparison R F

/-- The ring of global functions on a proper scheme over a Noetherian ring is finite over
that ring. -/
theorem finite_baseRingToGlobalSections_of_isProper :
    (baseRingToGlobalSections R X).Finite := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have := finite_cohomology_of_isProper R M 0
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (Opposite.op ⊤)).hom.toAlgebra
  have h : Module.Finite R Γ(X, ⊤) := Module.Finite.equiv
    ((cohomologyZeroBaseLinearEquiv R X M).trans (structureSheafSectionsBaseLinearEquiv R X))
  have hfin := RingHom.finite_algebraMap.mpr h
  rwa [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top,
    CommRingCat.hom_ofHom] at hfin

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

/-- On an affine open of a locally Noetherian target, a proper morphism induces a finite map
from the ring of sections to the ring of sections on its inverse image. -/
theorem finite_app_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [IsLocallyNoetherian Y] {U : Y.Opens} (hU : IsAffineOpen U) : (f.app U).hom.Finite := by
  let V := f ⁻¹ᵁ U
  let R := Γ(Y, U)
  let g : V.toScheme ⟶ Spec (.of R) := (f ∣_ U) ≫ hU.isoSpec.hom
  let : V.toScheme.Over (Spec (.of R)) := ⟨g⟩
  have : IsProper (V.toScheme ↘ Spec (.of R)) :=
    inferInstanceAs (IsProper ((f ∣_ U) ≫ hU.isoSpec.hom))
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hfin := finite_baseRingToGlobalSections_of_isProper R (X := V.toScheme)
  have he : CommRingCat.ofHom (baseRingToGlobalSections R V.toScheme) =
      (f.app U) ≫ V.topIso.inv := by
    have hg : (Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop = f.app U ≫ V.topIso.inv := by
      have hcomp : g.appTop = hU.isoSpec.hom.appTop ≫ (f ∣_ U).appTop :=
        Scheme.Hom.comp_appTop (f ∣_ U) hU.isoSpec.hom
      have hrestrict : (f ∣_ U).appTop = U.topIso.hom ≫ f.app U ≫ V.topIso.inv := by
        rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
          Scheme.Hom.appLE_eq_app]
      rw [hcomp, hU.isoSpec_hom_appTop, hrestrict]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact Iso.inv_hom_id_assoc (Scheme.ΓSpecIso Γ(Y, U)) _
    ext r
    rw [CommRingCat.ofHom_apply, baseRingToGlobalSections_apply]
    exact congr($(hg) r)
  rw [← CommRingCat.hom_ofHom (baseRingToGlobalSections R V.toScheme), he,
    CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso] at hfin
  exact hfin

end AlgebraicGeometry.Scheme.Hom
