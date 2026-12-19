/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Induction
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.RelativeProjective
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Comparison
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Linear
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Separated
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

## Main results

* `AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper`: the cohomology of a coherent
  module on a proper scheme over a Noetherian ring is finite over that ring.
* `AlgebraicGeometry.Scheme.Modules.finite_cohomology_trivial_of_isProper`: the instance form
  for the structure sheaf, so that over a field the cohomology `Hⁿ(X, 𝒪_X)` is found to be
  finite-dimensional, and the arithmetic genus `X.genus K = dim_K H¹(X, 𝒪_X)` is defined.
* `AlgebraicGeometry.Scheme.Modules.finite_baseRingToGlobalSections_of_isProper`: in degree zero,
  the ring of global functions of such a scheme is finite over the base ring.
* `AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_pos_iff_of_isProper`: over a field, a
  coherent module has a nonzero global section exactly when its zeroth cohomology has positive
  dimension.
* `AlgebraicGeometry.Scheme.Hom.finite_cohomology_preimageOverAffineOpen`: coherent cohomology on
  the preimage of an affine open of a locally Noetherian base is finite over the chart ring for a
  proper morphism. The compactness and separation of the preimage follow separately from
  `compactSpace_preimage_of_isAffineOpen` and `isSeparated_preimage_of_isAffineOpen`.
* `AlgebraicGeometry.Scheme.Hom.affineChartHypotheses_of_isProper`: a proper family with
  finitely presented, base-flat coefficients satisfies the affine cohomology hypotheses on
  each affine chart of a locally Noetherian base.
* `AlgebraicGeometry.Scheme.Hom.finite_app_of_isProper`: for a proper morphism to a locally
  Noetherian scheme, `Γ(Y, U) ⟶ Γ(X, f⁻¹ U)` is finite on every affine open `U`. This gives the
  finiteness of the relative normalization of a proper morphism.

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

/-- The cohomology of the structure sheaf of a proper scheme over a Noetherian ring is finite over
that ring in every degree. Over a field `K` this makes `Hⁿ(X, 𝒪_X)` finite-dimensional, so that the
arithmetic genus `X.genus K = dim_K H¹(X, 𝒪_X)` is defined. -/
instance finite_cohomology_trivial_of_isProper (n : ℕ) :
    Module.Finite R (Cohomology (InvertibleSheaf.trivial X).obj n) :=
  finite_cohomology_of_isProper R _ n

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

/-- On a scheme proper over a field `K`, a coherent module has positive-dimensional zeroth
cohomology over `K` exactly when it has a nonzero global section. -/
theorem finrank_cohomology_zero_pos_iff_of_isProper (K : Type u) [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [IsProper (Y ↘ Spec (.of K))] (M : Y.Modules)
    [M.IsFinitePresentation] :
    0 < Module.finrank K (Cohomology M 0) ↔ ∃ s : Γ(M, ⊤), s ≠ 0 := by
  have := finite_cohomology_of_isProper K M 0
  rw [Module.finrank_pos_iff_exists_ne_zero]
  exact (cohomologyZeroEquiv M).exists_congr fun s ↦ by simp

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

/-- A finitely presented module on a proper family over a locally Noetherian base has finite
cohomology over the coordinate ring of each affine chart. -/
theorem finite_cohomology_preimageOverAffineOpen {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [IsLocallyNoetherian S] (M : X.Modules) [M.IsFinitePresentation]
    {U : S.Opens} (hU : IsAffineOpen U) (n : ℕ) :
    let := f.preimageOverAffineOpen hU
    Module.Finite Γ(S, U) (Cohomology ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) n) := by
  intro
  let R := Γ(S, U)
  let W := f ⁻¹ᵁ U
  have : IsProper (W.toScheme ↘ Spec (.of R)) :=
    f.property_preimageOverAffineOpen hU @IsProper inferInstance
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact finite_cohomology_of_isProper R ((Scheme.Modules.pullback W.ι).obj M) n

/-- The conditions on the restriction of a family and its coefficients to an affine chart
used by the affine cohomology and base-change theorems. -/
structure AffineChartHypotheses {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)
    {U : S.Opens} (hU : IsAffineOpen U) : Prop where
  /-- The chart ring is Noetherian. -/
  isNoetherianRing : IsNoetherianRing Γ(S, U)
  /-- The inverse image of the chart is compact. -/
  compactSpace : CompactSpace (f ⁻¹ᵁ U)
  /-- The inverse image of the chart is separated. -/
  isSeparated : (f ⁻¹ᵁ U).toScheme.IsSeparated
  /-- The restricted coefficient stalks are flat over the chart ring. -/
  flatStalks : let := f.preimageOverAffineOpen hU
    ∀ x : (f ⁻¹ᵁ U).toScheme, Module.Flat Γ(S, U)
      (((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M).presheaf.stalk x)
  /-- Cohomology of the restricted coefficients is finite over the chart ring. -/
  finiteCohomology : let := f.preimageOverAffineOpen hU
    ∀ n, Module.Finite Γ(S, U) (Cohomology ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) n)

/-- On an affine chart of a locally Noetherian base, a proper family with finitely
presented base-flat coefficients satisfies `AffineChartHypotheses`. -/
theorem affineChartHypotheses_of_isProper {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [IsLocallyNoetherian S] (M : X.Modules) [M.IsFinitePresentation]
    {U : S.Opens} (hU : IsAffineOpen U)
    (hM : ∀ x : X,
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) :
    f.AffineChartHypotheses M hU where
  isNoetherianRing := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  compactSpace := f.compactSpace_preimage_of_isAffineOpen hU
  isSeparated := f.isSeparated_preimage_of_isAffineOpen hU
  flatStalks x := (M.flat_stalk_iff_flat_stalk_pullback_preimageOverAffineOpen f hU x).mp
    (hM ((f ⁻¹ᵁ U).ι x))
  finiteCohomology := f.finite_cohomology_preimageOverAffineOpen M hU

/-- On an affine open of a locally Noetherian target, a proper morphism induces a finite map
from the ring of sections to the ring of sections on its inverse image. -/
theorem finite_app_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [IsLocallyNoetherian Y] {U : Y.Opens} (hU : IsAffineOpen U) : (f.app U).hom.Finite := by
  let V := f ⁻¹ᵁ U
  let R := Γ(Y, U)
  let := f.preimageOverAffineOpen hU
  have : IsProper (V.toScheme ↘ Spec (.of R)) :=
    f.property_preimageOverAffineOpen hU @IsProper inferInstance
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hfin := finite_baseRingToGlobalSections_of_isProper R (X := V.toScheme)
  have he : baseRingToGlobalSections R V.toScheme = (f.app U ≫ V.topIso.inv).hom :=
    RingHom.ext (f.baseRingToGlobalSections_preimage hU)
  rw [he, CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso] at hfin
  exact hfin

end AlgebraicGeometry.Scheme.Hom
