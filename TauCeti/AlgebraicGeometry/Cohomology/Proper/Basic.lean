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

end AlgebraicGeometry.Scheme.Modules
